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
import org.codehaus.groovy.ast.expr.BinaryExpression
import org.codehaus.groovy.ast.expr.BooleanExpression
import org.codehaus.groovy.ast.expr.ClosureExpression
import org.codehaus.groovy.ast.expr.ConstantExpression
import org.codehaus.groovy.ast.stmt.IfStatement
import org.codehaus.groovy.control.CompilationUnit
import org.codehaus.groovy.control.CompilerConfiguration
import org.codehaus.groovy.control.MultipleCompilationErrorsException
import org.codehaus.groovy.control.Phases
import org.codehaus.groovy.control.SourceUnit
import org.codehaus.groovy.control.messages.SyntaxErrorMessage
import org.junit.jupiter.api.Assumptions
import org.junit.jupiter.api.Test

import java.lang.reflect.Method
import java.lang.reflect.Modifier
import java.util.concurrent.Executors
import java.util.concurrent.TimeUnit

/**
 * SPIKE (Phase 553; a harness, not a gate: skipped unless SPIKE_OUT is set): contract strength measured by
 * mutation, after Bartocci et al., "Property-Based Mutation Testing" (2023). Each method with an @Ensures in a
 * verified case is mutated one operator at a time; the mutant is re-verified. A refuted mutant is KILLED by the
 * contract. A mutant that still proves SURVIVES; it is then run beside the original on an input grid: a differing
 * output means the contract is too weak to tell them apart (a WEAK spot, with the input that shows it); no difference
 * on the grid means the mutant is POSSIBLY EQUIVALENT (unreliable: the grid isn't type-faithful, see Phase 553).
 * Run: SPIKE_GROUPS='LemmaScript port;Dafny port' SPIKE_OUT=/path/report.txt \
 *      ./gradlew --no-daemon :test --tests ContractStrengthSpike
 */
class ContractStrengthSpike {

    static final List<String> GROUPS = (System.getenv('SPIKE_GROUPS') ?: 'LemmaScript port').split(';')*.trim()
    static final String VERIFY = "@TypeChecked(extensions = 'verification.VerifyChecker')"

    static final Map<String, List> DOMAIN = [
        'int'    : [-3, -1, 0, 1, 2, 5, 9],
        'long'   : [-3L, 0L, 1L, 5L],
        'Integer': [-3, 0, 1, 2, 5],
        'boolean': [true, false],
        'int[]'  : [[] as int[], [4] as int[], [1, 3] as int[], [3, 1] as int[], [1, 2, 2, 5] as int[], [-2, 0, 7] as int[], [5, 5] as int[]],
        'List'   : [[], [4], [1, 3], [3, 1], [1, 2, 2, 5], [-2, 0, 7], [5, 5]],
        'String' : ['', 'a', 'ab', 'aba', 'hello'],
    ]

    static final Map<String, List<String>> SWAPS = [
        '<': ['<='], '<=': ['<'], '>': ['>='], '>=': ['>'], '==': ['!='], '!=': ['=='],
        '+': ['-'], '-': ['+'], '*': ['+'], '&&': ['||'], '||': ['&&'],
    ]

    @Test
    void probe() {
        String dir = System.getenv('SPIKE_PROBE')
        Assumptions.assumeTrue(dir != null, 'set SPIKE_PROBE to compile probe sources')
        def log = new StringBuilder()
        new File(dir).listFiles().findAll { it.name.endsWith('.txt') }.sort { it.name }.each { File f ->
            def errs = errors(cases.CaseDsl.tc(f.text))
            log << "PROBE ${f.name}: ${errs ? 'ERRORS' : 'clean'}\n"
            errs.each { log << '    ' + it.readLines().take(8).join('\n    ') + '\n' }
        }
        new File(dir, 'out.log').text = log.toString()
    }

    @Test
    void spike() {
        String out = System.getenv('SPIKE_OUT')
        Assumptions.assumeTrue(out != null, 'set SPIKE_OUT to run the spike')
        def report = new StringBuilder()
        def tally = [undecided: 0, killed: 0, weak: 0, equivalent: 0, invalid: 0, unrun: 0, unsound: 0]
        def cases = VerifyHarness.CASES.findAll { Map c -> c.group in GROUPS && c.ok == true && !c.extraSources && c.src instanceof String && c.src.contains('@Ensures') }
        report << "Contract-strength spike: ${cases.size()} verified cases with an @Ensures, groups ${GROUPS}\n"
        cases.each { Map c ->
            String src = c.src
            if (errors(src)) { report << "\n## ${c.name}: baseline did not verify, skipped\n"; return }
            def sites = sites(src)
            report << "\n## ${c.name} (${sites.size()} mutants)\n"
            sites.each { Map m ->
                String mutant = src.substring(0, m.from) + m.text + src.substring(m.to)
                String where = "line ${m.line}: ${m.desc}"
                if (errors(mutant.replace(VERIFY, '@TypeChecked'))) { tally.invalid++; return }
                def errs = errors(mutant)
                if (errs && errs.every { it =~ /Could not decide|Skipped verification|could not decide/ }) {
                    tally.undecided++
                    report << "  undecided   $where — ${errs[0].readLines()[0].take(110)}\n"
                    return
                }
                if (errs) {
                    tally.killed++
                    report << "  killed      $where — ${errs[0].readLines()[0].take(110)}\n"
                    return
                }
                Map run
                try { run = compare(src, mutant, m.method) } catch (Throwable t) { run = [verdict: 'unrun', detail: t.toString().take(90)] }
                tally[run.verdict]++
                report << "  ${run.verdict.toUpperCase().padRight(11)} $where${run.detail ? ' — ' + run.detail : ''}\n"
            }
        }
        report << "\nTotals: ${tally}\n"
        new File(out).text = report.toString()
        println report
    }

    // ── mutation sites ────────────────────────────────────────────────────────────────────────────────────────

    /** Every one-operator mutation in the bodies of methods carrying an @Ensures: [from, to, text, desc, line, method]. */
    static List<Map> sites(String src) {
        def cu = new CompilationUnit(new CompilerConfiguration(), null, new GroovyClassLoader(Thread.currentThread().contextClassLoader))
        SourceUnit su = cu.addSource('Spike.groovy', src)
        cu.compile(Phases.CONVERSION)
        List<Integer> lineStart = [0]
        src.eachWithIndex { ch, i -> if (ch == '\n') lineStart << i + 1 }
        def off = { int line, int col -> lineStart[line - 1] + col - 1 }
        List<Map> found = []
        su.AST.classes.each { cn ->
            cn.methods.findAll { MethodNode mn -> mn.annotations.any { it.classNode.name.tokenize(".").last() == "Ensures" } && mn.code }.each { MethodNode mn ->
                def v = new ClassCodeVisitorSupport() {
                    SourceUnit getSourceUnit() { su }
                    void visitClosureExpression(ClosureExpression e) { }   // contracts and closures stay as written
                    void visitBinaryExpression(BinaryExpression e) {
                        String op = e.operation.text
                        if (SWAPS[op] && e.leftExpression.lastLineNumber > 0 && e.rightExpression.lineNumber > 0) {
                            int a = off(e.leftExpression.lastLineNumber, e.leftExpression.lastColumnNumber)
                            int b = off(e.rightExpression.lineNumber, e.rightExpression.columnNumber)
                            String gap = src.substring(a, b)
                            int at = gap.indexOf(op)
                            if (a < b && gap.trim() == op) {
                                SWAPS[op].each { r -> found << [from: a + at, to: a + at + op.length(), text: r, desc: "`$op` → `$r`", line: e.lineNumber, method: mn.name] }
                            }
                        }
                        super.visitBinaryExpression(e)
                    }
                    void visitConstantExpression(ConstantExpression e) {
                        if (e.value instanceof Integer && e.lineNumber > 0) {
                            int a = off(e.lineNumber, e.columnNumber), b = off(e.lastLineNumber, e.lastColumnNumber)
                            int v0 = (int) e.value
                            if (src.substring(a, b) == "$v0") {
                                [v0 + 1, v0 - 1].each { r -> found << [from: a, to: b, text: "$r", desc: "constant $v0 → $r", line: e.lineNumber, method: mn.name] }
                            }
                        }
                    }
                    void visitIfElse(IfStatement s) {
                        BooleanExpression be = s.booleanExpression
                        def e = be.expression
                        if (e.lineNumber > 0) {
                            int a = off(e.lineNumber, e.columnNumber), b = off(e.lastLineNumber, e.lastColumnNumber)
                            found << [from: a, to: b, text: "!(${src.substring(a, b)})", desc: "negate if (${src.substring(a, b).take(40)})", line: e.lineNumber, method: mn.name]
                        }
                        super.visitIfElse(s)
                    }
                }
                mn.code.visit(v)
            }
        }
        found.unique { [it.from, it.to, it.text] }.sort { it.from }
    }

    // ── verify ────────────────────────────────────────────────────────────────────────────────────────────────

    static List<String> errors(String src) {
        def cfg = new CompilerConfiguration(tolerance: 1000)
        def gcl = new GroovyClassLoader(Thread.currentThread().contextClassLoader, cfg)
        try {
            gcl.parseClass(src, 'Spike.groovy')
            return []
        } catch (MultipleCompilationErrorsException e) {
            return e.errorCollector.errors.collect { it instanceof SyntaxErrorMessage ? it.cause.message : it.toString() }
        } catch (Throwable t) {
            return ["${t.class.simpleName}: ${t.message}".toString()]
        } finally {
            try { gcl.close() } catch (ignored) { }
        }
    }

    // ── run a survivor beside the original ────────────────────────────────────────────────────────────────────

    static Map compare(String src, String mutant, String name) {
        Class orig, mut
        try {
            orig = load(src, name); mut = load(mutant, name)
        } catch (Throwable t) { return [verdict: 'unrun', detail: "load: ${t.message?.take(60)}"] }
        Method mo = orig.declaredMethods.find { it.name == name }, mm = mut.declaredMethods.find { it.name == name }
        List<List> domains = mo.parameterTypes.collect { Class p -> DOMAIN[key(p)] }
        if (domains.any { it == null }) return [verdict: 'unrun', detail: "parameter types ${mo.parameterTypes*.simpleName}"]
        List<List> inputs = domains ? domains.combinations().take(3000) : [[]]
        def pool = Executors.newSingleThreadExecutor { r -> def t = new Thread(r); t.daemon = true; t }
        try {
            int ran = 0
            for (List in : inputs) {
                def a = outcome(orig, mo, in), b
                if (a.pre) continue
                b = pool.submit({ outcome(mut, mm, in) } as java.util.concurrent.Callable).get(2, TimeUnit.SECONDS)
                ran++
                if (b.post) return [verdict: 'unsound', detail: "proved, yet its postcondition fails at run time on ${show(in)}: ${b.post}"]
                if (a.value != b.value) return [verdict: 'weak', detail: "${name}(${show(in)}) gives ${b.value}, original ${a.value}"]
            }
            return ran ? [verdict: 'equivalent', detail: "same on all ${ran} valid grid inputs"] : [verdict: 'unrun', detail: 'no grid input meets @Requires']
        } catch (java.util.concurrent.TimeoutException e) {
            return [verdict: 'weak', detail: 'mutant does not terminate on some grid input']
        } finally { pool.shutdownNow() }
    }

    static Class load(String src, String method) {
        def gcl = new GroovyClassLoader(Thread.currentThread().contextClassLoader)
        gcl.parseClass(src, 'Spike.groovy')
        gcl.loadedClasses.find { c -> c.declaredMethods.any { it.name == method } }
    }

    static String key(Class p) {
        p == int ? 'int' : p == long ? 'long' : p == Integer ? 'Integer' : p == boolean ? 'boolean' : p == int[] ? 'int[]' :
            List.isAssignableFrom(p) ? 'List' : p == String ? 'String' : null
    }

    static Map outcome(Class c, Method m, List in) {
        List args = in.collect { it instanceof int[] ? ((int[]) it).clone() : it instanceof List ? new ArrayList(it) : it }
        try {
            def target = Modifier.isStatic(m.modifiers) ? null : c.getDeclaredConstructor().newInstance()
            def r = m.invoke(target, args as Object[])
            [value: norm([r] + args)]
        } catch (java.lang.reflect.InvocationTargetException e) {
            def t = e.cause
            String n = t.class.simpleName
            if (n == 'PreconditionViolation') return [pre: true]
            if (n == 'PostconditionViolation' || n == 'ClassInvariantViolation') return [post: t.message?.readLines()?.first()]
            [value: "throws $n".toString()]
        }
    }

    static Object norm(Object v) { v instanceof int[] ? ((int[]) v).toList() : v instanceof List ? v.collect { norm(it) } : v }

    static String show(List in) { in.collect { it instanceof int[] ? ((int[]) it).toList().toString() : it instanceof String ? "'$it'" : "$it" }.join(', ') }
}
