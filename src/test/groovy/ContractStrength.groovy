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
 *   <li>{@code same-on-inputs} — accepted, and no input tells it apart (the declared types' grid, the precondition's
 *       seeds, the solver's models of {@code @Requires}): equivalence unknown, not proved;</li>
 *   <li>{@code unrun} — accepted, but no input could run it (no grid and no model for a parameter, no receiver);</li>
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

    // ── inputs: the declared types' grid, the precondition's seeds, the solver's models ───────────────────────

    static final List<Integer> INTS = [0, 1, 2, 3, 5, -1, -2, 10]   // RuntimeRung's int grid
    static final List<List<Integer>> INT_LISTS = [[], [4], [1, 3], [3, 1], [1, 2, 2, 5], [-2, 0, 7], [5, 5]]   // ties and orders
    static final List<String> STRINGS = ['', 'a', 'ab', 'aba', 'hello']
    static final List<List<String>> STRING_LISTS = [[], ['a'], ['ab', 'b'], ['', 'aba', 'a'], ['hello', 'help']]

    /**
     * The grid for one declared parameter type, its element type respected: a {@code List<String>} gets String lists,
     * never the Integer lists that made both versions of filter_by_prefix throw and read as equivalent (Phase 553).
     * A reference type's grid includes null. Null when there is no grid for the type: the solver's models may
     * still supply inputs.
     */
    static List gridFor(Class t, Type g, boolean withNull = true) {
        List vs
        Type el = g instanceof ParameterizedType ? ((ParameterizedType) g).actualTypeArguments[0] : null
        if (t == int || t == Integer) vs = new ArrayList(INTS)
        else if (t == int[]) vs = INT_LISTS.collect { it as int[] }
        else if (t == String) vs = new ArrayList(STRINGS)
        else if (List.isAssignableFrom(t) || t == Collection || t == Iterable) {
            vs = el == Integer ? INT_LISTS.collect { new ArrayList(it) } : el == String ? STRING_LISTS.collect { new ArrayList(it) } : null
        } else if (Set.isAssignableFrom(t)) {
            vs = el == Integer ? RuntimeRung.makeIntSet() : el == String ? STRING_LISTS.collect { new LinkedHashSet(it) } : null
        } else if (Map.isAssignableFrom(t)) {
            vs = RuntimeRung.mapIsIntInt(g) ? RuntimeRung.makeIntMap() : null
        } else {
            vs = RuntimeRung.valuesFor(t, g)   // long, boolean, double, float, BigDecimal, char and their boxes
        }
        if (vs != null && withNull && !t.primitive) vs = vs + [null]
        vs
    }

    /** At most {@code cap} combinations of the grids, in order, without building the whole product. */
    static List<List> product(List<List> grids, int cap) {
        List<List> out = []
        if (grids.any { !it }) return out
        int[] ix = new int[grids.size()]
        while (out.size() < cap) {
            out << (0..<grids.size()).collect { int i -> grids[i][ix[i]] }
            int k = grids.size() - 1
            while (k >= 0 && ++ix[k] == grids[k].size()) { ix[k] = 0; k-- }
            if (k < 0) break
        }
        out
    }

    /**
     * Inputs that meet {@code @Requires}, asked of the solver: the method's body becomes {@code assert !(E)} for a
     * spread of conditions E (each number negative, zero, positive; each array, list and string of a few sizes; each
     * boolean both ways), and its {@code @Ensures} go. Each assertion the verifier refutes comes with a failing call,
     * a model of {@code @Requires ∧ E} rendered as Groovy: {@code f([1, 2, 2] as int[], 3)}. Its argument text is
     * kept, to be evaluated in each version's class loader. This reaches what a grid rarely does, a sorted array
     * or a list of a given shape, and a type the grid lacks.
     */
    static List<String> models(String src, String method) {
        def cu = new CompilationUnit(new CompilerConfiguration(), null, new GroovyClassLoader(Thread.currentThread().contextClassLoader))
        SourceUnit su = cu.addSource('Probe.groovy', src)
        cu.compile(Phases.CONVERSION)
        List<Integer> lineStart = [0]
        src.eachWithIndex { ch, i -> if (ch == '\n') lineStart << i + 1 }
        def off = { int line, int col -> lineStart[line - 1] + col - 1 }
        MethodNode mn = su.AST.classes.collectMany { it.methods }.find { MethodNode m -> m.name == method && m.code && m.annotations.any { it.classNode.nameWithoutPackage == 'Ensures' } }
        if (mn == null || mn.code.lineNumber < 0) return []
        List<String> conds = []
        mn.parameters.each { p ->
            String n = p.name, t = p.type.nameWithoutPackage
            if (p.type.array) t = p.type.componentType.nameWithoutPackage + '[]'
            if (t in ['int', 'long', 'short', 'byte', 'Integer', 'Long']) conds += ["$n < 0", "$n == 0", "$n == 1", "$n > 1"]
            else if (t in ['boolean', 'Boolean']) conds += [n, "!$n"]
            else if (t.endsWith('[]')) conds += (0..4).collect { "$n != null && ${n}.length == $it" }
            else if (t in ['List', 'ArrayList', 'Set', 'Collection', 'Map']) conds += (0..4).collect { "$n != null && ${n}.size() == $it" }
            else if (t == 'String') conds += [0, 1, 3].collect { "$n != null && ${n}.length() == $it" }
            else if (!p.type.primitive) conds += ["$n == null", "$n != null"]
        }
        conds << 'true'
        String rtype = mn.returnType.nameWithoutPackage
        String ret = rtype == 'void' ? '' : '\n        return ' + (rtype in ['int', 'long', 'short', 'byte'] ? '0' : rtype == 'boolean' ? 'false' :
            rtype == 'char' ? '(char) 0' : rtype in ['double', 'float'] ? '0' : 'null')
        String body = '{\n' + conds.collect { "        assert !($it)" }.join('\n') + ret + '\n    }'
        List<Map> cuts = [[from: off(mn.code.lineNumber, mn.code.columnNumber), to: off(mn.code.lastLineNumber, mn.code.lastColumnNumber), text: body]]
        mn.annotations.findAll { it.classNode.nameWithoutPackage == 'Ensures' && it.lineNumber > 0 }.each { a ->
            cuts << [from: off(a.lineNumber, a.columnNumber), to: off(a.lastLineNumber, a.lastColumnNumber), text: '']
        }
        String probe = src
        cuts.sort { -it.from }.each { c -> probe = probe.substring(0, c.from) + c.text + probe.substring(c.to) }
        List<String> out = []
        errors(probe).each { String e ->
            int at = e.indexOf("fails on: ${method}(")
            if (at < 0) return
            int open = at + "fails on: ${method}(".length(), depth = 1, i = open
            while (i < e.length() && depth > 0) { char ch = e.charAt(i); if (ch == '(' as char) depth++ else if (ch == ')' as char) depth--; i++ }
            if (depth == 0) out << e.substring(open, i - 1)
        }
        out.unique()
    }

    /** Ways to build the receiver of an instance method: its no-argument constructor, else up to four calls of its
     *  others with grid arguments that construct. Each is [parameter types, arguments]. */
    static List<List> receivers(Class c) {
        if (c.declaredConstructors.any { it.parameterCount == 0 }) return [[[], []]]
        List<List> out = []
        c.declaredConstructors.sort { it.parameterCount }.each { java.lang.reflect.Constructor k ->
            if (out.size() >= 4) return
            List<List> grids = (0..<k.parameterCount).collect { int i -> gridFor(k.parameterTypes[i], k.genericParameterTypes[i], false) }
            product(grids, 40).each { List args ->
                if (out.size() >= 4) return
                try { k.newInstance(copy(args) as Object[]); out << [k.parameterTypes as List, args] } catch (Throwable ignored) { }
            }
        }
        out
    }

    /** Every input for one method, worked out once and shared by all its mutants. */
    static final Map<String, Map> INPUTS = [:].asSynchronized()

    static Map inputsFor(String src, Class orig, Method mo) {
        INPUTS.computeIfAbsent(sha256(src + '\u0000' + mo.name)) { String k ->
            List<List> recvs = Modifier.isStatic(mo.modifiers) ? [null] : receivers(orig)
            List<List> grids = (0..<mo.parameterCount).collect { int i -> gridFor(mo.parameterTypes[i], mo.genericParameterTypes[i]) }
            Map<Integer, List> seeds = [:]
            try { seeds = RuntimeRung.seedGrids(src, mo) } catch (Throwable ignored) { }
            seeds.each { Integer i, List vs -> if (grids[i] != null) grids[i] = vs + grids[i] }
            List<String> fromSolver = []
            try { fromSolver = models(src, mo.name) } catch (Throwable ignored) { }
            List<Map> inputs = []
            int derivedCount = 0
            // the grid first, so a difference is shown on the plainest input that has one; then the solver's models,
            // for what the grid misses; then what is derived from those of either that meet @Requires (Phase 559)
            recvs.each { List r ->
                List<Map> plain = product(grids, recvs.size() > 1 ? 750 : 3000).collect { List args -> [recv: r, args: args] }
                List<Map> models = fromSolver.collect { String m -> [recv: r, model: m] }
                List<Map> more = []
                try { more = derived(src, orig, mo, plain, models) } catch (Throwable ignored) { }
                derivedCount += more.size()
                inputs.addAll(plain); inputs.addAll(models); inputs.addAll(more)
            }
            [inputs: inputs, solver: fromSolver.size(), derived: derivedCount, noReceiver: recvs.isEmpty()]
        }
    }

    /** How many inputs meeting {@code @Requires} are varied, how many positions of each, and how many random fills. */
    static final int DERIVE_BASES = 4, DERIVE_POSITIONS = 32, DERIVE_RANDOM = 64

    /**
     * Phase 559 — inputs derived from the ones that already meet {@code @Requires}, for an {@code int[]} or
     * {@code List<Integer>} parameter. A seed built from the precondition is uniform (twenty-one 2s for a bowling
     * sheet): it never reaches a branch on an element's value (a strike, {@code rolls[i] == 10}), and a mutant reading
     * {@code a[i + 2]} for {@code a[i + 1]} sees the same number. The values tried are the integer constants written
     * in the source, each with its neighbours, and the grid's; those are kept that the precondition accepts in a
     * base's first and last positions. Each base then gives one variant per position and value, and
     * {@link #DERIVE_RANDOM} fills drawn from those values with a fixed seed, so a run repeats. Nothing here is
     * checked against {@code @Requires}: the comparison skips an input the original refuses.
     */
    static List<Map> derived(String src, Class orig, Method mo, List<Map> plain, List<Map> models) {
        List<Integer> seqs = (0..<mo.parameterCount).findAll { int i ->
            mo.parameterTypes[i] == int[] || (List.isAssignableFrom(mo.parameterTypes[i]) &&
                mo.genericParameterTypes[i] instanceof ParameterizedType &&
                ((ParameterizedType) mo.genericParameterTypes[i]).actualTypeArguments[0] == Integer)
        }
        if (!seqs) return []
        Map<String, List> evaluated = evalModels(orig, models)
        def meets = { Map input -> Map o = outcome(orig, mo, input, evaluated); !o.pre && !o.skip }
        def elems = { v -> v instanceof int[] ? ((int[]) v).toList() : v instanceof List ? new ArrayList((List) v) : null }
        def back = { List<Integer> xs, Class t -> t == int[] ? (xs as int[]) : new ArrayList<Integer>(xs) }
        // the bases: argument lists that meet @Requires, the solver's first (they are the shaped ones), then the grid's
        List<Map> bases = []
        for (Map input : models + plain) {
            if (bases.size() >= DERIVE_BASES) break
            List args = input.model != null ? evaluated[input.model] : (List) input.args
            if (args == null || args.size() != mo.parameterCount) continue
            if (!seqs.any { int i -> elems(args[i]) }) continue
            if (meets(input)) bases << [recv: input.recv, args: copy(args)]
        }
        Set<Integer> pool = new TreeSet<Integer>(INTS)
        (src =~ /(?<![\w.])\d{1,6}(?![\w.])/).each { String d -> int c = d as int; pool.addAll([c - 1, c, c + 1]) }
        List<Map> out = []
        Set<String> seen = new HashSet<String>()
        def add = { Map base, int i, List<Integer> xs ->
            List args = copy((List) base.args)
            args[i] = back(xs, mo.parameterTypes[i])
            if (seen.add(norm(args).toString())) out << [recv: base.recv, args: args]
        }
        Random random = new Random(559)
        bases.each { Map base ->
            seqs.each { int i ->
                List<Integer> xs = elems(((List) base.args)[i])
                if (!xs) return
                def with = { int at, int v -> List<Integer> ys = new ArrayList<Integer>(xs); ys[at] = v; ys }
                def accepted = { List<Integer> ys -> List args = copy((List) base.args); args[i] = back(ys, mo.parameterTypes[i]); meets([recv: base.recv, args: args]) }
                List<Integer> values = pool.findAll { int v -> accepted(with(0, v)) && accepted(with(xs.size() - 1, v)) } as List<Integer>
                if (!values) return
                (0..<Math.min(xs.size(), DERIVE_POSITIONS)).each { int at -> values.each { int v -> if (xs[at] != v) add(base, i, with(at, v)) } }
                DERIVE_RANDOM.times { add(base, i, xs.collect { values[random.nextInt(values.size())] }) }
            }
        }
        out
    }

    // ── run a survivor beside the original ────────────────────────────────────────────────────────────────────

    static Map compare(String src, String mutant, String name) {
        Class orig, mut
        try {
            orig = load(src, name); mut = load(mutant, name)
        } catch (Throwable t) { return [verdict: 'unrun', detail: "load: ${t.message?.take(60)}"] }
        Method mo = orig.declaredMethods.find { it.name == name }, mm = mut.declaredMethods.find { it.name == name }
        Map in = inputsFor(src, orig, mo)
        if (in.noReceiver) return [verdict: 'unrun', detail: 'no constructor call builds the receiver']
        if (!in.inputs) return [verdict: 'unrun', detail: "no grid for parameter types ${mo.genericParameterTypes*.typeName*.replace('java.lang.', '')*.replace('java.util.', '')}, and no model from the solver"]
        Map<String, List> origModels = evalModels(orig, in.inputs), mutModels = evalModels(mut, in.inputs)
        def pool = Executors.newSingleThreadExecutor { r -> def t = new Thread(r); t.daemon = true; t }
        try {
            int ran = 0, solver = 0, origFails = 0
            String origFail = null
            for (Map input : (List<Map>) in.inputs) {
                def a = outcome(orig, mo, input, origModels)
                if (a.pre || a.skip) continue
                // an input the original itself fails at run time (an overflow the unbounded-int model doesn't see) is
                // the runtime rung's business, not a measure of the mutant: no comparison on it, but it is counted and
                // shown, since an unsound original looks the same
                if (a.post) {
                    if (origFails++ == 0) origFail = "${call(orig, name, input)}: ${a.post}"
                    continue
                }
                def b = pool.submit({ outcome(mut, mm, input, mutModels) } as Callable).get(2, TimeUnit.SECONDS)
                if (b.skip) continue
                ran++
                if (input.model != null) solver++
                if (b.post) return [verdict: 'unsound', detail: "proved, yet its postcondition fails at run time on ${call(orig, name, input)}: ${b.post}"]
                if (a.value != b.value) return [verdict: 'weak', detail: "${call(orig, name, input)} gives ${b.value.inspect()}, the original ${a.value.inspect()}"]
            }
            String fails = origFails ? "; the original itself fails at run time on ${origFails}, first ${origFail}" : ''
            return ran ? [verdict: 'same-on-inputs', detail: "same on all ${ran} inputs that meet @Requires (${solver} of them the solver's)${fails}"] :
                [verdict: 'unrun', detail: "no input meets @Requires${fails}"]
        } catch (TimeoutException e) {
            return [verdict: 'weak', detail: 'it does not terminate on some input']
        } finally { pool.shutdownNow() }
    }

    static Class load(String src, String method) {
        def gcl = new GroovyClassLoader(Thread.currentThread().contextClassLoader)
        gcl.parseClass(unverified(src), 'Mutant.groovy')
        gcl.loadedClasses.find { c -> c.declaredMethods.any { it.name == method } }
    }

    /** The solver's argument texts evaluated in one version's class loader (a record or class they build is that
     *  version's own), one script for them all; a text that doesn't evaluate is left out. */
    static Map<String, List> evalModels(Class c, List<Map> inputs) {
        List<String> texts = inputs.findResults { it.model }.unique()
        Map<String, List> out = [:]
        def shell = new GroovyShell(c.classLoader)
        texts.each { String t ->
            try { out[t] = (List) shell.evaluate("[$t]") } catch (Throwable ignored) { }
        }
        out
    }

    static Map outcome(Class c, Method m, Map input, Map<String, List> models) {
        List args
        if (input.model != null) {
            if (!models.containsKey(input.model)) return [skip: true]
            args = copy(models[input.model])
        } else {
            args = copy(input.args)
        }
        def target = null
        if (!Modifier.isStatic(m.modifiers)) {
            List<Class> ptypes = input.recv[0]
            def k = c.declaredConstructors.find { it.parameterTypes*.name == ptypes*.name }
            if (k == null) return [skip: true]
            try { target = k.newInstance(copy(input.recv[1]) as Object[]) } catch (Throwable t) { return [skip: true] }
        }
        try {
            def r = m.invoke(target, args as Object[])
            // the receiver's fields after the call are part of what it did: `count = count + 1` deleted returns the
            // same value and leaves a different object
            [value: norm([r] + args) + (target != null ? [state(target)] : [])]
        } catch (java.lang.reflect.InvocationTargetException e) {
            String n = e.cause.class.simpleName
            if (n == 'PreconditionViolation') return [pre: true]
            if (n == 'PostconditionViolation' || n == 'ClassInvariantViolation') return [post: e.cause.message?.readLines()?.first()]
            [value: "throws $n".toString()]
        } catch (IllegalArgumentException e) {
            [skip: true]   // a model's value of another type than the parameter's
        }
    }

    static List copy(List xs) {
        xs.collect { it instanceof int[] ? ((int[]) it).clone() : it instanceof Set ? new LinkedHashSet(it) : it instanceof List ? new ArrayList(it) :
            it instanceof Map ? new LinkedHashMap(it) : it }
    }

    /** An object's own instance fields, by name. */
    static Map state(Object o) {
        o.class.declaredFields.findAll { f ->
            !Modifier.isStatic(f.modifiers) && !f.synthetic && !f.name.contains('$') && f.name != 'metaClass'
        }.collectEntries { f -> f.accessible = true; [f.name, norm(f.get(o))] }
    }

    static Object norm(Object v) { v instanceof int[] ? ((int[]) v).toList() : v instanceof List ? v.collect { norm(it) } : v }

    /** The input as a call someone could run: the solver's text as it gave it, a grid value as a literal. */
    static String call(Class c, String name, Map input) {
        String recv = input.recv ? "new ${c.simpleName}(${literals(input.recv[1])})." : ''
        "$recv$name(${input.model != null ? input.model : literals(input.args)})".toString()
    }

    /** Values as Groovy literals, each evaluating back to what was passed: {@code ['a'] as Set}, {@code 'x' as char}. */
    static String literals(List vs) { vs.collect { literal(it) }.join(', ') }

    static String literal(Object v) {
        v instanceof int[] ? "${((int[]) v).toList()} as int[]" :
            v instanceof Set ? "[${((Set) v).collect { literal(it) }.join(', ')}] as Set" :
            v instanceof List ? "[${((List) v).collect { literal(it) }.join(', ')}]" :
            v instanceof Map ? (((Map) v) ? "[${((Map) v).collect { k, e -> "(${literal(k)}): ${literal(e)}" }.join(', ')}]" : '[:]') :
            v instanceof Character ? "${v.toString().inspect()} as char" :
            v instanceof Long ? "${v}L" :
            v instanceof Double ? (((Double) v).naN || ((Double) v).infinite ? "Double.${v == Double.POSITIVE_INFINITY ? 'POSITIVE_INFINITY' : v == Double.NEGATIVE_INFINITY ? 'NEGATIVE_INFINITY' : 'NaN'}" : "${v}d") :
            v instanceof Float ? (((Float) v).naN || ((Float) v).infinite ? "Float.${v == Float.POSITIVE_INFINITY ? 'POSITIVE_INFINITY' : v == Float.NEGATIVE_INFINITY ? 'NEGATIVE_INFINITY' : 'NaN'}" : "${v}f") :
            v.inspect()
    }

    // ── one mutant, start to finish, cached ───────────────────────────────────────────────────────────────────

    /**
     * The verdict for one mutant of a verified source: [verdict, detail, internal (the internal-error messages),
     * cached]. With a cache directory, what the verifier said of the mutant is kept under a hash of the verifier's own
     * classes, the Groovy version and the mutant: the verifier's part is the slow one, and only a verifier change
     * alters it. Reading those messages and running a survivor are the harness's part, done afresh each time, so a
     * harness change (new inputs, a new verdict) never meets a stale verdict.
     */
    static Map judge(String src, Map site, File cacheDir = null) {
        String mutant = apply(src, site)
        Map said = verifierSays(mutant, cacheDir)
        if (said.invalid) return [verdict: 'invalid', detail: null, internal: [], cached: said.cached]
        List<String> errs = said.errors
        List<String> internal = errs.findAll { kind(it) == 'internal' }
        Map r
        if (errs) {
            String v = verdictOf(errs)
            String first = (errs.find { kind(it) == (v == 'killed' ? 'refuted' : v == 'verifier-error' ? 'internal' : v) } ?: errs[0]).readLines()[0]
            r = [verdict: v, detail: first.take(140)]
        } else {
            try { r = compare(src, mutant, site.method) } catch (Throwable t) { r = [verdict: 'unrun', detail: t.toString().take(90)] }
        }
        r + [internal: internal, cached: said.cached]
    }

    /**
     * [invalid] when the mutant doesn't compile without the verifier, else [errors]: the verifier's messages. Cached in
     * a folder named for the verifier's fingerprint; the first use of a cache folder clears what an earlier verifier
     * (or the slice-1 layout, loose files keyed with the original's text) left there, entries nothing reads again.
     */
    static Map verifierSays(String mutant, File cacheDir) {
        File cached = cacheDir != null ? new File(cacheShard(cacheDir), sha256(mutant)) : null
        if (cached?.exists()) {
            def p = new Properties(); cached.withReader('UTF-8') { p.load(it) }
            return p.invalid ? [invalid: true, cached: true] : [errors: p.errors ? p.errors.split('\u0001') as List : [], cached: true]
        }
        Map said = errors(unverified(mutant)) ? [invalid: true] : [errors: errors(mutant)]
        if (cached != null) {   // not `if (cached)`: Groovy 6 makes a File that doesn't exist yet false
            cached.parentFile.mkdirs()
            def p = new Properties()
            if (said.invalid) p.invalid = 'true' else if (said.errors) p.errors = said.errors.join('\u0001')
            cached.withWriter('UTF-8') { p.store(it, null) }
        }
        said + [cached: false]
    }

    private static final Set<String> PRUNED = ([] as Set<String>).asSynchronized()

    /**
     * This verifier's folder in a cache, the others pruned on first use. Only what the harness writes is removed: a
     * 64-hex-digit file, and a 16-hex-digit folder's 64-hex-digit files, so a STRENGTH_CACHE pointed elsewhere by
     * mistake loses nothing of its own.
     */
    static File cacheShard(File cacheDir) {
        String fp = verifierFingerprint().take(16)
        File shard = new File(cacheDir, fp)
        if (PRUNED.add(cacheDir.canonicalPath)) {
            cacheDir.listFiles()?.each { File f ->
                if (f.file && f.name ==~ /\p{XDigit}{64}/) f.delete()
                else if (f.directory && f.name != fp && f.name ==~ /\p{XDigit}{16}/) {
                    f.listFiles()?.each { File e -> if (e.file && e.name ==~ /\p{XDigit}{64}/) e.delete() }
                    f.delete()   // only if now empty
                }
            }
        }
        shard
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
