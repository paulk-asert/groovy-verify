/*
 * SPDX-License-Identifier: Apache-2.0
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

import org.codehaus.groovy.ast.ASTNode
import org.codehaus.groovy.ast.ClassCodeVisitorSupport
import org.codehaus.groovy.ast.MethodNode
import org.codehaus.groovy.ast.expr.ArgumentListExpression
import org.codehaus.groovy.ast.expr.BinaryExpression
import org.codehaus.groovy.ast.expr.BooleanExpression
import org.codehaus.groovy.ast.expr.ClosureExpression
import org.codehaus.groovy.ast.expr.ConstantExpression
import org.codehaus.groovy.ast.expr.ConstructorCallExpression
import org.codehaus.groovy.ast.expr.DeclarationExpression
import org.codehaus.groovy.ast.expr.Expression
import org.codehaus.groovy.ast.expr.MethodCallExpression
import org.codehaus.groovy.ast.expr.PostfixExpression
import org.codehaus.groovy.ast.expr.PrefixExpression
import org.codehaus.groovy.ast.expr.RangeExpression
import org.codehaus.groovy.ast.expr.StaticMethodCallExpression
import org.codehaus.groovy.ast.stmt.BlockStatement
import org.codehaus.groovy.ast.stmt.ExpressionStatement
import org.codehaus.groovy.ast.stmt.IfStatement
import org.codehaus.groovy.ast.stmt.ReturnStatement
import org.codehaus.groovy.ast.stmt.Statement
import org.codehaus.groovy.control.CompilationUnit
import org.codehaus.groovy.control.CompilerConfiguration
import org.codehaus.groovy.control.MultipleCompilationErrorsException
import org.codehaus.groovy.control.Phases
import org.codehaus.groovy.control.SourceUnit
import org.codehaus.groovy.control.messages.SyntaxErrorMessage

import java.lang.reflect.Method
import java.lang.reflect.Modifier
import java.lang.reflect.ParameterizedType
import java.lang.reflect.Type
import java.security.MessageDigest
import java.util.concurrent.Callable
import java.util.concurrent.Executors
import java.util.concurrent.TimeUnit
import java.util.concurrent.TimeoutException

/**
 * Phase 555 — contract strength measured by mutation (after Bartocci et al., "Property-Based Mutation Testing", 2023;
 * Phase 553's spike, made a harness). Each method with an {@code @Ensures} in a verified source is mutated one change at
 * a time and re-verified; a mutant the verifier still accepts is run beside the original to see whether the contract
 * let a different behaviour through.
 *
 * <p>Verdicts, one per mutant:
 * <ul>
 *   <li>{@code killed} — the verifier rejects it (a refutation; a counterexample found by bounded testing counts);</li>
 *   <li>{@code undecided} — nothing refuted, something the solver couldn't decide;</li>
 *   <li>{@code skipped} — nothing refuted or undecided, but an obligation was skipped (outside the fragment);</li>
 *   <li>{@code verifier-error} — nothing refuted, and the verifier hit an internal error: a bug to report;</li>
 *   <li>{@code weak} — accepted, and on some input it behaves differently from the original (the input is shown);</li>
 *   <li>{@code unsound} — accepted, yet its own postcondition fails at run time: a verifier bug;</li>
 *   <li>{@code same-on-grid} — accepted, and no grid input tells it apart: equivalence unknown, not proved;</li>
 *   <li>{@code unrun} — accepted, but it couldn't be run (parameter types the grid lacks, a receiver it can't build);</li>
 *   <li>{@code invalid} — the mutant doesn't compile even without the verifier: not a mutant, not counted.</li>
 * </ul>
 * Internal errors are listed on their own whatever the verdict, since a kill doesn't excuse one.
 */
class ContractStrength {

    // ── mutation operators ────────────────────────────────────────────────────────────────────────────────────

    static final Map<String, List<String>> SWAPS = [
        '<': ['<='], '<=': ['<'], '>': ['>='], '>=': ['>'], '==': ['!='], '!=': ['=='],
        '+': ['-'], '-': ['+'], '*': ['+'], '&&': ['||'], '||': ['&&'],
    ]

    /** Calls whose integer argument is a count or an index, so off by one is the likely slip. */
    static final Set<String> OFF_BY_ONE_CALLS = ['drop', 'take', 'dropRight', 'takeRight', 'subList', 'substring'] as Set

    /** What a mutated method may return instead, by declared return type (the replaced text is skipped). */
    static List<String> returnReplacements(String type) {
        switch (type) {
            case ['int', 'long', 'short', 'byte', 'Integer', 'Long', 'Short', 'Byte']: return ['0', '1', '-1']
            case ['boolean', 'Boolean']: return ['true', 'false']
            case 'String': return ["''"]
            case ['List', 'ArrayList', 'Collection', 'Iterable']: return ['[]']
            case 'Set': return ['[] as Set']
            case ['Map', 'LinkedHashMap']: return ['[:]']
            case ['int[]', 'long[]', 'boolean[]', 'char[]']: return ["new ${type.replace('[]', '[0]')}".toString()]
            case ['void', 'double', 'float', 'Double', 'Float', 'BigDecimal', 'char', 'Character', 'Object', 'def']: return []
            default: return ['null']
        }
    }

    /**
     * Every one-change mutation in the bodies of methods carrying an @Ensures, as maps of
     * [from, to, text, op, desc, line, method]: the source between {@code from} and {@code to} becomes {@code text}.
     * Contracts, loop invariants and closures stay as written.
     */
    static List<Map> sites(String src) {
        def cu = new CompilationUnit(new CompilerConfiguration(), null, new GroovyClassLoader(Thread.currentThread().contextClassLoader))
        SourceUnit su = cu.addSource('Mutant.groovy', src)
        cu.compile(Phases.CONVERSION)
        List<Integer> lineStart = [0]
        src.eachWithIndex { ch, i -> if (ch == '\n') lineStart << i + 1 }
        def off = { int line, int col -> lineStart[line - 1] + col - 1 }
        def start = { ASTNode n -> n.lineNumber > 0 ? off(n.lineNumber, n.columnNumber) : -1 }
        def end = { ASTNode n -> n.lastLineNumber > 0 ? off(n.lastLineNumber, n.lastColumnNumber) : -1 }
        def text = { ASTNode n -> int a = start(n), b = end(n); a >= 0 && b > a ? src.substring(a, b) : null }
        List<Map> found = []
        su.AST.classes.each { cn ->
            cn.methods.findAll { MethodNode mn -> mn.annotations.any { it.classNode.nameWithoutPackage == 'Ensures' } && mn.code }.each { MethodNode mn ->
                def add = { int a, int b, String r, String op, String desc, int line ->
                    found << [from: a, to: b, text: r, op: op, desc: desc, line: line, method: mn.name]
                }
                String rtype = mn.returnType.array ? mn.returnType.componentType.nameWithoutPackage + '[]' : mn.returnType.nameWithoutPackage
                // the method's last statement, when it is an expression, is its implicit return
                Statement last = mn.code instanceof BlockStatement ? ((BlockStatement) mn.code).statements.with { it ? it.last() : null } : null
                Expression implicitReturn = last instanceof ExpressionStatement && !(((ExpressionStatement) last).expression instanceof DeclarationExpression) && rtype != 'void' ?
                    ((ExpressionStatement) last).expression : null
                def replaceReturn = { Expression e ->
                    String t = text(e)
                    if (t == null) return
                    returnReplacements(rtype).findAll { it != t.trim() }.each { r ->
                        add(start(e), end(e), r, 'return', "return ${t.take(30)} → return $r", e.lineNumber)
                    }
                }
                def v = new ClassCodeVisitorSupport() {
                    SourceUnit getSourceUnit() { su }
                    void visitClosureExpression(ClosureExpression e) { }
                    void visitBinaryExpression(BinaryExpression e) {
                        String op = e.operation.text
                        if (SWAPS[op] && e.leftExpression.lastLineNumber > 0 && e.rightExpression.lineNumber > 0) {
                            int a = end(e.leftExpression), b = start(e.rightExpression)
                            if (a < b) {
                                String gap = src.substring(a, b)
                                int at = gap.indexOf(op)
                                if (gap.trim() == op) {
                                    SWAPS[op].each { r -> add(a + at, a + at + op.length(), r, 'operator', "`$op` → `$r`", e.lineNumber) }
                                }
                            }
                        }
                        super.visitBinaryExpression(e)
                    }
                    void visitConstantExpression(ConstantExpression e) {
                        if (e.value instanceof Integer && e.lineNumber > 0 && text(e) == "${e.value}") {
                            int v0 = (int) e.value
                            [v0 + 1, v0 - 1].each { r -> add(start(e), end(e), "$r", 'constant', "constant $v0 → $r", e.lineNumber) }
                        }
                    }
                    void visitIfElse(IfStatement s) {
                        def e = s.booleanExpression.expression
                        String t = text(e)
                        if (t) add(start(e), end(e), "!($t)", 'negate', "negate if (${t.take(40)})", e.lineNumber)
                        super.visitIfElse(s)
                    }
                    void visitReturnStatement(ReturnStatement s) {
                        if (!s.returningNullOrVoid) replaceReturn(s.expression)
                        super.visitReturnStatement(s)
                    }
                    void visitExpressionStatement(ExpressionStatement s) {
                        def e = s.expression
                        if (e.is(implicitReturn)) {
                            replaceReturn(e)
                        } else if (!(e instanceof DeclarationExpression)) {
                            // `assert true` parses in every position and stays inside the verified fragment: `;` breaks
                            // an if's body, `{ }` after a statement is a closure argument to it, and a bare `null` takes a
                            // loop out of the fragment (Phase 555's first run: 54 of 59 deletions skipped, not judged)
                            String t = text(e)
                            if (t) add(start(e), end(e), 'assert true', 'delete', "delete ${t.take(40)}", e.lineNumber)
                        }
                        super.visitExpressionStatement(s)
                    }
                    void visitMethodCallExpression(MethodCallExpression e) {
                        swapArguments(e.arguments)
                        offByOne(e.methodAsString, e.arguments)
                        super.visitMethodCallExpression(e)
                    }
                    void visitStaticMethodCallExpression(StaticMethodCallExpression e) {
                        swapArguments(e.arguments)
                        super.visitStaticMethodCallExpression(e)
                    }
                    void visitConstructorCallExpression(ConstructorCallExpression e) {
                        swapArguments(e.arguments)
                        super.visitConstructorCallExpression(e)
                    }
                    void visitRangeExpression(RangeExpression e) {
                        int a = end(e.from), b = start(e.to)
                        if (a >= 0 && b > a && !e.exclusiveLeft) {
                            String gap = src.substring(a, b), op = gap.trim(), r = op == '..' ? '..<' : op == '..<' ? '..' : null
                            if (r) {
                                int at = gap.indexOf(op)
                                add(a + at, a + at + op.length(), r, 'range', "`$op` → `$r`", e.lineNumber)
                            }
                        }
                        super.visitRangeExpression(e)
                    }
                    void visitPostfixExpression(PostfixExpression e) {
                        String t = text(e), op = e.operation.text
                        if (t && t.endsWith(op) && op in ['++', '--']) {
                            add(end(e) - 2, end(e), op == '++' ? '--' : '++', 'step', "`$t` → `${t[0..-3]}${op == '++' ? '--' : '++'}`", e.lineNumber)
                        }
                        super.visitPostfixExpression(e)
                    }
                    void visitPrefixExpression(PrefixExpression e) {
                        String t = text(e), op = e.operation.text
                        if (t && t.startsWith(op) && op in ['++', '--']) {
                            add(start(e), start(e) + 2, op == '++' ? '--' : '++', 'step', "`$t` → `${op == '++' ? '--' : '++'}${t.substring(2)}`", e.lineNumber)
                        }
                        super.visitPrefixExpression(e)
                    }
                    void swapArguments(Expression args) {
                        if (!(args instanceof ArgumentListExpression)) return
                        List<Expression> xs = ((ArgumentListExpression) args).expressions
                        for (int i = 0; i + 1 < xs.size(); i++) {
                            String p = text(xs[i]), q = text(xs[i + 1])
                            if (p == null || q == null || p == q) continue
                            int a = start(xs[i]), b = end(xs[i + 1])
                            String gap = src.substring(end(xs[i]), start(xs[i + 1]))
                            if (gap.trim() != ',') continue
                            add(a, b, q + gap + p, 'swap', "swap arguments $p, $q", xs[i].lineNumber)
                        }
                    }
                    void offByOne(String name, Expression args) {
                        if (!(name in OFF_BY_ONE_CALLS) || !(args instanceof ArgumentListExpression)) return
                        ((ArgumentListExpression) args).expressions.each { Expression x ->
                            String t = text(x)
                            if (t == null || x instanceof ConstantExpression) return   // a constant is the constant operator's
                            ['+ 1', '- 1'].each { k -> add(start(x), end(x), "($t) $k", 'off-by-one', "$name($t) → $name(($t) $k)", x.lineNumber) }
                        }
                    }
                }
                mn.code.visit(v)
            }
        }
        found.unique { [it.from, it.to, it.text] }.sort { it.from }
    }

    static String apply(String src, Map site) { src.substring(0, site.from) + site.text + src.substring(site.to) }

    // ── verify, and classify what the verifier said ───────────────────────────────────────────────────────────

    /** Compile with the verifier; the error messages, empty when it verifies. */
    static List<String> errors(String src) {
        def gcl = new GroovyClassLoader(Thread.currentThread().contextClassLoader, new CompilerConfiguration(tolerance: 1000))
        try {
            gcl.parseClass(src, 'Mutant.groovy')
            return []
        } catch (MultipleCompilationErrorsException e) {
            return e.errorCollector.errors.collect { it instanceof SyntaxErrorMessage ? it.cause.message : it.toString() }
        } catch (Throwable t) {
            return ["(internal: ${t.class.simpleName}: ${t.message})".toString()]
        } finally {
            try { gcl.close() } catch (ignored) { }
        }
    }

    /** The same source with the verifier turned off, whatever extension spelling it uses. */
    static String unverified(String src) {
        src.replaceAll(/@TypeChecked\(extensions = 'verification\.VerifyChecker[^']*'\)/, '@TypeChecked')
    }

    /** One message's kind: refuted, undecided, skipped or internal. */
    static String kind(String msg) {
        if (msg.contains('(internal: ') || msg.contains('(an internal error: ')) return 'internal'
        if (msg.contains('counterexample found by bounded testing')) return 'refuted'
        if (msg =~ /(?i)could not decide/) return 'undecided'
        if (msg.contains('Skipped ')) return 'skipped'
        'refuted'
    }

    /** A rejected mutant's verdict: one refutation kills it; otherwise the worst of what's left. */
    static String verdictOf(List<String> errs) {
        Set<String> kinds = errs.collect { kind(it) } as Set
        kinds.contains('refuted') ? 'killed' : kinds.contains('internal') ? 'verifier-error' :
            kinds.contains('undecided') ? 'undecided' : 'skipped'
    }

    // ── run a survivor beside the original ────────────────────────────────────────────────────────────────────

    static final Map<String, List> DOMAIN = [
        'int'          : [-3, -1, 0, 1, 2, 5, 9],
        'long'         : [-3L, 0L, 1L, 5L],
        'Integer'      : [-3, 0, 1, 2, 5],
        'boolean'      : [true, false],
        'int[]'        : [[] as int[], [4] as int[], [1, 3] as int[], [3, 1] as int[], [1, 2, 2, 5] as int[], [-2, 0, 7] as int[], [5, 5] as int[]],
        'List<Integer>': [[], [4], [1, 3], [3, 1], [1, 2, 2, 5], [-2, 0, 7], [5, 5]],
        'String'       : ['', 'a', 'ab', 'aba', 'hello'],
    ]

    /** A parameter's grid key, element type included; null when the grid has none (the mutant is then unrun). */
    static String key(Class p, Type g) {
        if (p == int) return 'int'
        if (p == long) return 'long'
        if (p == Integer) return 'Integer'
        if (p == boolean) return 'boolean'
        if (p == int[]) return 'int[]'
        if (p == String) return 'String'
        if (List.isAssignableFrom(p)) {
            // a raw List, or one of anything but Integer, isn't fed Integer lists: that made filter_by_prefix's
            // List<String> throw in both versions and read as equivalent (Phase 553)
            Type el = g instanceof ParameterizedType ? ((ParameterizedType) g).actualTypeArguments[0] : null
            return el == Integer ? 'List<Integer>' : null
        }
        null
    }

    static Map compare(String src, String mutant, String name) {
        Class orig, mut
        try {
            orig = load(src, name); mut = load(mutant, name)
        } catch (Throwable t) { return [verdict: 'unrun', detail: "load: ${t.message?.take(60)}"] }
        Method mo = orig.declaredMethods.find { it.name == name }, mm = mut.declaredMethods.find { it.name == name }
        if (!Modifier.isStatic(mo.modifiers)) {
            try { orig.getDeclaredConstructor() } catch (NoSuchMethodException e) { return [verdict: 'unrun', detail: 'no no-argument constructor for the receiver'] }
        }
        List<String> keys = (0..<mo.parameterCount).collect { int i -> key(mo.parameterTypes[i], mo.genericParameterTypes[i]) }
        if (keys.any { it == null }) return [verdict: 'unrun', detail: "parameter types ${mo.genericParameterTypes*.typeName*.replace('java.lang.', '')*.replace('java.util.', '')}"]
        List<List> inputs = keys ? keys.collect { DOMAIN[it] }.combinations().take(3000) : [[]]
        def pool = Executors.newSingleThreadExecutor { r -> def t = new Thread(r); t.daemon = true; t }
        try {
            int ran = 0
            for (List in : inputs) {
                def a = outcome(orig, mo, in)
                if (a.pre) continue
                def b = pool.submit({ outcome(mut, mm, in) } as Callable).get(2, TimeUnit.SECONDS)
                ran++
                if (b.post) return [verdict: 'unsound', detail: "proved, yet its postcondition fails at run time on ${name}(${show(in)}): ${b.post}"]
                if (a.value != b.value) return [verdict: 'weak', detail: "${name}(${show(in)}) gives ${b.value}, the original ${a.value}"]
            }
            return ran ? [verdict: 'same-on-grid', detail: "same on all ${ran} grid inputs that meet @Requires"] : [verdict: 'unrun', detail: 'no grid input meets @Requires']
        } catch (TimeoutException e) {
            return [verdict: 'weak', detail: 'it does not terminate on some grid input']
        } finally { pool.shutdownNow() }
    }

    static Class load(String src, String method) {
        def gcl = new GroovyClassLoader(Thread.currentThread().contextClassLoader)
        gcl.parseClass(unverified(src), 'Mutant.groovy')
        gcl.loadedClasses.find { c -> c.declaredMethods.any { it.name == method } }
    }

    static Map outcome(Class c, Method m, List in) {
        List args = in.collect { it instanceof int[] ? ((int[]) it).clone() : it instanceof List ? new ArrayList(it) : it }
        try {
            def target = Modifier.isStatic(m.modifiers) ? null : c.getDeclaredConstructor().newInstance()
            def r = m.invoke(target, args as Object[])
            [value: norm([r] + args)]
        } catch (java.lang.reflect.InvocationTargetException e) {
            String n = e.cause.class.simpleName
            if (n == 'PreconditionViolation') return [pre: true]
            if (n == 'PostconditionViolation' || n == 'ClassInvariantViolation') return [post: e.cause.message?.readLines()?.first()]
            [value: "throws $n".toString()]
        }
    }

    static Object norm(Object v) { v instanceof int[] ? ((int[]) v).toList() : v instanceof List ? v.collect { norm(it) } : v }

    static String show(List in) { in.collect { it instanceof int[] ? "new int[] ${((int[]) it).toList()}" : it instanceof String ? "'$it'" : "$it" }.join(', ') }

    // ── one mutant, start to finish, cached ───────────────────────────────────────────────────────────────────

    /**
     * The verdict for one mutant of a verified source: [verdict, detail, internal (the internal-error messages)].
     * With a cache directory, a verdict is kept under a hash of the verifier's own classes, the Groovy version, the
     * original and the mutant, so a re-run after an unrelated change costs nothing and one after a verifier change
     * recomputes everything.
     */
    static Map judge(String src, Map site, File cacheDir = null) {
        String mutant = apply(src, site)
        File cached = cacheDir != null ? new File(cacheDir, sha256(verifierFingerprint() + '\u0000' + src + '\u0000' + mutant)) : null
        if (cached?.exists()) {
            def p = new Properties(); cached.withReader('UTF-8') { p.load(it) }
            return [verdict: p.verdict, detail: p.detail ?: null, internal: p.internal ? p.internal.split('\u0001') as List : [], cached: true]
        }
        Map r
        if (errors(unverified(mutant))) {
            r = [verdict: 'invalid', detail: null, internal: []]
        } else {
            List<String> errs = errors(mutant)
            List<String> internal = errs.findAll { kind(it) == 'internal' }
            if (errs) {
                String v = verdictOf(errs)
                String first = (errs.find { kind(it) == (v == 'killed' ? 'refuted' : v == 'verifier-error' ? 'internal' : v) } ?: errs[0]).readLines()[0]
                r = [verdict: v, detail: first.take(140), internal: internal]
            } else {
                Map run
                try { run = compare(src, mutant, site.method) } catch (Throwable t) { run = [verdict: 'unrun', detail: t.toString().take(90)] }
                r = run + [internal: []]
            }
        }
        if (cached != null) {   // not `if (cached)`: Groovy 6 makes a File that doesn't exist yet false
            cacheDir.mkdirs()
            def p = new Properties()
            p.verdict = r.verdict
            if (r.detail) p.detail = r.detail.toString()
            if (r.internal) p.internal = r.internal.join('\u0001')
            cached.withWriter('UTF-8') { p.store(it, null) }
        }
        r
    }

    private static String fingerprint

    /** A hash of the verifier's compiled classes and resources, and the Groovy version. */
    static synchronized String verifierFingerprint() {
        if (fingerprint == null) {
            def md = MessageDigest.getInstance('SHA-256')
            md.update(GroovySystem.version.bytes)
            File classes = new File(verification.VerifyChecker.protectionDomain.codeSource.location.toURI())
            List<File> roots = [classes]
            File resources = new File(classes.parentFile.parentFile.parentFile, 'resources/main')
            if (resources.directory) roots << resources
            roots.each { File root ->
                if (root.file) { md.update(root.bytes); return }
                List<File> files = []
                root.eachFileRecurse(groovy.io.FileType.FILES) { files << it }
                files.sort { it.path }.each { File f -> md.update(f.path.substring(root.path.length()).bytes); md.update(f.bytes) }
            }
            fingerprint = md.digest().encodeHex().toString()
        }
        fingerprint
    }

    static String sha256(String s) { MessageDigest.getInstance('SHA-256').digest(s.getBytes('UTF-8')).encodeHex().toString() }
}
