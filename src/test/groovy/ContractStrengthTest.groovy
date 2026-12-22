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

import org.junit.jupiter.api.Test

import static cases.CaseDsl.tc

/** Phase 555 — the contract-strength harness's own checks: its operators, its verdicts, its cache. */
class ContractStrengthTest {

    static final String PRUNE = tc('''class C {
        @Requires({ log != null })
        @Ensures({ result.every { int t -> now - w < t } })
        static List<Integer> prune(List<Integer> log, int now, int w) {
            List<Integer> out = []
            int i = 0
            @Invariant({ 0 <= i && i <= log.size() && out.every { int t -> now - w < t } })
            @Decreases({ log.size() - i })
            while (i < log.size()) {
                if (log[i] > now - w) out.add(log[i])
                i++
            }
            return out
        }
        @Ensures({ result >= 0 })
        static int abs(int x) {
            if (x < 0) return -x
            Math.max(x, 0)
        }
    }''')

    static List<String> descs(String src) { ContractStrength.sites(src)*.desc }

    @Test
    void operatorsReachEveryKindOfChange() {
        def d = descs(PRUNE)
        // the change Phase 553's spike lacked, and the one that shows pruneWindow's contract weak
        assert 'return out → return []' in d
        assert 'return -x → return 0' in d && 'return -x → return -1' in d
        assert 'return Math.max(x, 0) → return 1' in d          // the implicit return of the last expression
        assert 'delete out.add(log[i])' in d                     // inside an if's body, braces or none
        assert '`i++` → `i--`' in d
        assert 'swap arguments x, 0' in d
        assert '`<` → `<=`' in d && 'constant 0 → 1' in d && 'negate if (log[i] > now - w)' in d
        // contracts and loop invariants stay as written
        assert !d.any { it.contains('result') || it.contains('every') }
        // no deletion of a declaration, and no "replace with itself"
        assert !d.any { it.startsWith('delete') && it.contains('=') && it.contains('[]') }
        assert ContractStrength.sites(PRUNE).every { it.text != PRUNE.substring(it.from, it.to) }
    }

    @Test
    void rangesAndCountsGoOffByOne() {
        def d = descs(tc('''class C {
            @Ensures({ result != null })
            static List<Integer> f(List<Integer> xs, int n) {
                List<Integer> a = xs.take(n)
                List<Integer> b = xs[0..<n]
                a + b
            }
        }'''))
        assert 'take(n) → take((n) + 1)' in d && 'take(n) → take((n) - 1)' in d
        assert '`..<` → `..`' in d
    }

    @Test
    void everyMutantParses() {
        ContractStrength.sites(PRUNE).each { m ->
            String mutant = ContractStrength.unverified(ContractStrength.apply(PRUNE, m))
            assert ContractStrength.errors(mutant).every { !it.contains('Unexpected') && !it.contains('Missing') }, m.desc
        }
    }

    @Test
    void messagesClassify() {
        assert ContractStrength.kind('Cannot prove postcondition of f') == 'refuted'
        assert ContractStrength.kind('Postcondition of f fails (solver could not decide; counterexample found by bounded testing)') == 'refuted'
        assert ContractStrength.kind('Could not decide postcondition of f') == 'undecided'
        assert ContractStrength.kind('Skipped verification of postcondition for f (it calls itself, …)') == 'skipped'
        assert ContractStrength.kind('Skipped verification of postcondition for f (internal: Cannot cast object)') == 'internal'
        assert ContractStrength.kind('Skipped the implicit safety checks of f (an internal error: boom)') == 'internal'
        assert ContractStrength.verdictOf(['Could not decide x', 'Cannot prove y']) == 'killed'
        assert ContractStrength.verdictOf(['Could not decide x', 'Skipped verification of z (internal: e)']) == 'verifier-error'
        assert ContractStrength.verdictOf(['Skipped verification of z (outside)', 'Could not decide x']) == 'undecided'
        assert ContractStrength.verdictOf(['Skipped verification of z (outside)']) == 'skipped'
    }

    @Test
    void gridKeepsToDeclaredElementTypes() {
        def m = Holder.getDeclaredMethods().find { it.name == 'f' }
        def grid = { int i -> ContractStrength.gridFor(m.parameterTypes[i], m.genericParameterTypes[i]) }
        assert grid(0).findAll { it }.every { it.every { e -> e instanceof Integer } }
        assert grid(1).findAll { it }.every { it.every { e -> e instanceof String } }   // never Integers (Phase 553)
        assert grid(2) == null                                                          // raw: the solver's models only
        assert null in grid(1) && !(null in grid(3))                                    // a reference may be null; an int not
        assert grid(4).findAll { it != null }.every { it instanceof Set && it.every { e -> e instanceof String } }
    }

    static class Holder { static void f(List<Integer> a, List<String> b, List c, int n, Set<String> s) { } }

    @Test
    void solverModelsMeetRequires() {
        String src = tc('''class C {
            @Requires({ a != null && a.isSorted() && k > 2 })
            @Ensures({ result >= -1 })
            static int f(int[] a, int k) { return -1 }
        }''')
        List<String> ms = ContractStrength.models(src, 'f')
        assert ms.size() >= 5, ms
        def shell = new GroovyShell()
        ms.each { String t ->
            List args = (List) shell.evaluate("[$t]")
            int[] a = (int[]) args[0]
            assert args[1] > 2 && (a as List) == (a as List).sort(false), t   // every model meets @Requires
        }
        // the spread reaches each requested size
        assert (0..4).every { n -> ms.any { ((int[]) shell.evaluate("[$it]")[0]).length == n } }, ms
    }

    @Test
    void inputsReachABranchOnAnElement() {
        // a bowling sheet in small: the precondition's seed is uniform, so it never has a 10 first, and where it did,
        // a[1] and a[2] would be the same number
        String src = tc('''class C {
            @Requires({ a.length >= 6 && (0..<a.length).every { a[it] >= 0 && a[it] <= 10 } })
            @Ensures({ result >= 0 && result <= 20 })
            static int first(int[] a) {
                if (a[0] == 10) return a[1] + a[2]
                return a[0]
            }
        }''')
        Map site = ContractStrength.sites(src).find { it.desc == 'constant 2 → 1' }
        Map r = ContractStrength.judge(src, site)
        assert r.verdict == 'weak', r                         // was same-on-inputs: no input took the branch
        assert r.detail =~ /^first\(\[10, /, r               // shown on a sheet whose first roll is 10
        // every derived input is one the original accepts or the comparison skips; none is outside the pool
        Class c = ContractStrength.load(src, 'first')
        def m = c.declaredMethods.find { it.name == 'first' }
        Map in = ContractStrength.inputsFor(src, c, m)
        assert in.derived > 0 && in.inputs.any { it.args && ((int[]) it.args[0]).toList().toSet().size() > 2 }, in.derived
    }

    @Test
    void aReceiverIsBuiltThroughItsConstructor() {
        String src = tc('''class Counter {
            int count = 0
            final int max
            Counter(int max) { this.max = max }
            @Requires({ count < max })
            @Ensures({ result == old.count })
            int increment() { int o = count; count = count + 1; return o }
        }''')
        Map site = ContractStrength.sites(src).find { it.desc == 'return o → return 0' }
        Map r = ContractStrength.judge(src, site)
        assert r.verdict == 'killed', r   // the count on entry is any below max, not the constructor's 0
        Map dropped = ContractStrength.judge(src, ContractStrength.sites(src).find { it.desc == 'delete count = count + 1' })
        // the result is the same; the receiver isn't: "result == old.count" never says the count must advance
        // (was unrun: no no-argument constructor); the fields are matched one by one, their order being the JVM's
        assert dropped.verdict == 'weak', dropped
        def (mutantSide, originalSide) = dropped.detail.split(', the original ') as List
        assert mutantSide =~ /^new Counter\(\d+\)\.increment\(\) gives / && mutantSide.contains("'count':0"), dropped
        assert originalSide.contains("'count':1"), dropped
    }

    @Test
    void aListOfStringsRuns() {
        // HumanEval 029's stronger port, verbatim: every result starts with the prefix, nothing says one must be kept
        String src = tc('''class C {
            @Requires({ xs != null && prefix != null })
            @Ensures({ Forall.range(0, result.size(), { int k -> result[k].startsWith(prefix) }) })
            static List<String> filterByPrefix(List<String> xs, String prefix) {
                List<String> result = []
                int i = 0
                @Invariant({ result != null && 0 <= i && i <= xs.size() &&
                             Forall.range(0, result.size(), { int k -> result[k].startsWith(prefix) }) })
                @Decreases({ xs.size() - i })
                while (i < xs.size()) {
                    if (xs[i] != null && xs[i].startsWith(prefix)) {
                        result.add(xs[i])
                    }
                    i = i + 1
                }
                return result
            }
        }''')
        assert ContractStrength.errors(src) == []
        Map r = ContractStrength.judge(src, ContractStrength.sites(src).find { it.desc == 'delete result.add(xs[i])' })
        assert r.verdict == 'weak', r   // was unrun: List<String> had no grid
        // the input is shown as a call that runs: its Strings quoted, inside the list too
        assert r.detail.startsWith("filterByPrefix(['a'], '') gives "), r
    }

    @Test
    void inputsAreShownAsLiteralsThatEvaluateBack() {
        List vs = [['a', ''] , ['x'] as Set, [1: 'b'], [:], 'q' as char, 5L, 1.5d, Double.NaN, 2.5f, new BigDecimal('1.5'),
                   [1, 2] as int[], null, "it's"]
        String text = ContractStrength.literals(vs)
        List back = (List) new GroovyShell().evaluate("[$text]")
        assert back.size() == vs.size(), text
        vs.eachWithIndex { v, i ->
            def b = back[i]
            assert (v == null ? b == null : b.getClass() == v.getClass() || (v instanceof Set && b instanceof Set) || (v instanceof Map && b instanceof Map)), "$i: $text"
            assert (v instanceof int[] ? (b as List) == (v as List) : v instanceof Double && v.naN ? b.naN : b == v), "$i: $text"
        }
    }

    @Test
    void verdictsEndToEnd() {
        String abs = tc('''class C {
            @Ensures({ result >= 0 })
            static int abs(int x) {
                if (x < 0) return -x
                return x
            }
        }''')
        Map<String, Map> by = ContractStrength.sites(abs).collectEntries { [it.desc, it] }
        // a contract of "non-negative" lets 0 through for a negative input: weak, with the input that shows it
        Map weak = ContractStrength.judge(abs, by['return -x → return 0'])
        assert weak.verdict == 'weak' && weak.detail.startsWith('abs(-1) gives [0, -1], the original [1, -1]'), weak   // the grid's plainest
        assert ContractStrength.judge(abs, by['return x → return -1']).verdict == 'killed'
        assert ContractStrength.judge(abs, by['`<` → `<=`']).verdict == 'same-on-inputs'
    }

    @Test
    void aDeletedStatementIsJudgedNotSkipped() {
        // dropping every in-window entry meets "every kept entry is in the window": weak, not outside the fragment
        Map site = ContractStrength.sites(PRUNE).find { it.desc == 'delete out.add(log[i])' }
        Map r = ContractStrength.judge(PRUNE, site)
        assert r.verdict == 'weak', r.detail
    }

    @Test
    void cacheKeepsAVerdict() {
        String src = tc('''class C {
            @Ensures({ result >= 0 })
            static int one() { return 1 }
        }''')
        Map site = ContractStrength.sites(src).find { it.desc == 'return 1 → return -1' }
        File root = File.createTempDir(), dir = new File(root, 'cache')   // not there yet, as on a first run
        try {
            Map first = ContractStrength.judge(src, site, dir), second = ContractStrength.judge(src, site, dir)
            assert first.verdict == 'killed' && !first.cached
            assert second.verdict == 'killed' && second.cached && second.detail == first.detail
        } finally { root.deleteDir() }
    }

    @Test
    void cachePrunesWhatNothingReadsAgain() {
        String src = tc('''class C {
            @Ensures({ result >= 0 })
            static int one() { return 1 }
        }''')
        Map site = ContractStrength.sites(src).find { it.desc == 'return 1 → return -1' }
        File dir = File.createTempDir()
        try {
            File loose = new File(dir, 'a' * 64), stale = new File(dir, 'b' * 16), mine = new File(dir, 'notes.txt')
            loose.text = 'verdict=killed'                                    // slice 1's layout
            stale.mkdirs(); new File(stale, 'c' * 64).text = 'errors=x'      // an earlier verifier's folder
            mine.text = 'kept'                                               // not the harness's: never touched
            assert ContractStrength.judge(src, site, dir).verdict == 'killed'
            assert !loose.exists() && !stale.exists() && mine.text == 'kept'
            assert new File(dir, ContractStrength.verifierFingerprint().take(16)).listFiles().size() == 1
        } finally { dir.deleteDir() }
    }
}
