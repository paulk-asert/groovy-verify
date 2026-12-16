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
        assert ContractStrength.key(m.parameterTypes[0], m.genericParameterTypes[0]) == 'List<Integer>'
        assert ContractStrength.key(m.parameterTypes[1], m.genericParameterTypes[1]) == null   // List<String>: unrun, not "equivalent"
        assert ContractStrength.key(m.parameterTypes[2], m.genericParameterTypes[2]) == null   // raw List
    }

    static class Holder { static void f(List<Integer> a, List<String> b, List c) { } }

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
        assert weak.verdict == 'weak' && weak.detail.startsWith('abs(-3) gives [0, -3], the original [3, -3]')
        assert ContractStrength.judge(abs, by['return x → return -1']).verdict == 'killed'
        assert ContractStrength.judge(abs, by['`<` → `<=`']).verdict == 'same-on-grid'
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
}
