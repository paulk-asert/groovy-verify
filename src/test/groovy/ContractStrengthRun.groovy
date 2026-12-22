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

import org.junit.jupiter.api.Assumptions
import org.junit.jupiter.api.Test

/**
 * Phase 555 — the contract-strength run over the corpus ({@link ContractStrength}). A harness, not a gate: skipped
 * unless STRENGTH_OUT names the report file.
 * <pre>
 * STRENGTH_GROUPS='LemmaScript port;Dafny port' STRENGTH_OUT=/path/report.txt \
 *     ./gradlew --no-daemon :test --tests ContractStrengthRun
 * </pre>
 * STRENGTH_CASES narrows the groups to the cases whose name contains it.
 * Verdicts are cached under build/contract-strength/cache (STRENGTH_CACHE to move it, 'none' to turn it off), keyed
 * by the verifier's own classes, so only a verifier change recomputes them.
 */
class ContractStrengthRun {

    static final List<String> VERDICTS = ['killed', 'undecided', 'skipped', 'verifier-error', 'weak', 'unsound', 'same-on-inputs', 'unrun']

    @Test
    void run() {
        String out = System.getenv('STRENGTH_OUT')
        Assumptions.assumeTrue(out != null, 'set STRENGTH_OUT to run the contract-strength harness')
        List<String> groups = (System.getenv('STRENGTH_GROUPS') ?: 'LemmaScript port').split(';')*.trim()
        String only = System.getenv('STRENGTH_CASES')   // a substring of the case names to run, all when unset
        String cacheEnv = System.getenv('STRENGTH_CACHE')
        File cacheDir = cacheEnv == 'none' ? null : new File(cacheEnv ?: 'build/contract-strength/cache')

        def report = new StringBuilder()
        Map<String, Integer> tally = VERDICTS.collectEntries { [it, 0] } + [invalid: 0]
        Map<String, Map<String, Integer>> byOp = [:].withDefault { [:].withDefault { 0 } }
        List<String> internal = []
        int cachedCount = 0
        long t0 = System.currentTimeMillis()

        def cases = VerifyHarness.CASES.findAll { Map c ->
            c.group in groups && c.ok == true && !c.extraSources && c.src instanceof String && c.src.contains('@Ensures') &&
                (only == null || ((String) c.name).contains(only))
        }
        report << "Contract strength: ${cases.size()} verified cases with an @Ensures, groups ${groups}\n"
        cases.each { Map c ->
            String src = c.src
            if (ContractStrength.errors(src)) { report << "\n## ${c.name}: the original does not verify, skipped\n"; return }
            List<Map> sites = ContractStrength.sites(src)
            report << "\n## ${c.name} (${sites.size()} mutants)\n"
            sites.each { Map m ->
                Map r = ContractStrength.judge(src, m, cacheDir)
                if (r.cached) cachedCount++
                tally[r.verdict]++
                byOp[m.op][r.verdict]++
                r.internal.each { internal << "${c.name}, ${m.method} line ${m.line}, ${m.desc}: ${it.readLines()[0].take(160)}".toString() }
                if (r.verdict != 'invalid') {
                    report << "  ${r.verdict.padRight(15)} line ${m.line}: ${m.desc}${r.detail ? ' — ' + r.detail : ''}\n"
                }
            }
        }

        int counted = tally.findAll { it.key != 'invalid' }.values().sum(0) as int
        report << "\nTotals: ${counted} mutants (${tally.invalid} more didn't compile without the verifier)\n"
        VERDICTS.each { v -> if (tally[v]) report << "  ${v.padRight(15)} ${tally[v]}\n" }
        report << "\nBy operator (killed / survived: weak, same-on-inputs, unrun / other):\n"
        byOp.sort().each { String op, Map<String, Integer> t ->
            int survived = t.weak + t.'same-on-inputs' + t.unrun + t.unsound
            int other = t.undecided + t.skipped + t.'verifier-error'
            report << "  ${op.padRight(12)} ${t.killed} / ${survived} (${t.weak} weak, ${t.'same-on-inputs'} same-on-inputs, ${t.unrun} unrun${t.unsound ? ", ${t.unsound} UNSOUND" : ''}) / ${other}\n"
        }
        if (internal) {
            report << "\nInternal errors (${internal.size()}), each a verifier bug to report:\n"
            internal.each { report << "  $it\n" }
        }
        report << "\n${cachedCount} verdicts from the cache; ${((System.currentTimeMillis() - t0) / 1000) as int} s\n"
        new File(out).text = report.toString()
        println report
    }
}
