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

/** Phase 557 — what a printed counterexample promises: values its precondition allows, in reading order. */
class CounterexampleDisplayTest {

    private static List<String> errors(String src) { VerifyHarness.compile('CexDisplay' + Math.abs(src.hashCode()), tc(src)) }

    /** The elements of {@code a} each counterexample line shows. */
    private static List<List<Integer>> cells(List<String> errs) {
        errs.join('\n').readLines().findAll { it.contains('counterexample:') }.collect { String line ->
            (line =~ /a\[\d+\] = (-?\d+)/).collect { it[1] as int }
        }
    }

    @Test
    void elementsMeetThePreconditionWhenNoRunIsFound() {
        // the bound is checked without `every`; past the witness search, the check's own model is what is shown
        def errs = errors('''class C {
            @Requires({ a.length >= 20 && (0..<a.length).every { a[it] >= 1000 && a[it] <= 1010 } })
            static int f(int[] a) {
                int s = 0
                int i = 0
                @Invariant({ 0 <= i && i <= 20 })
                @Decreases({ 20 - i })
                while (i < 20) { if (a[i] != 7 && i == 19) s = a[i + 1]; i = i + 1 }
                s
            }
        }''')
        assert errs.join('\n').contains('no failing call')
        def shown = cells(errs)
        assert shown.any { it }
        shown.flatten().each { assert it in 1000..1010 }
        def line = errs.join('\n').readLines().find { it.contains('counterexample:') && it.contains('a[10] =') }
        assert line.indexOf('a[2] =') < line.indexOf('a[10] =')   // by index, not as text
    }

    @Test
    void aRunKeepsTheContentsItsPathNeeds() {
        // a[0] + a[1] == 10 is on the path: elements put in to meet `every` alone would leave it (zeros, no failure)
        def text = errors('''class C {
            @Requires({ a.length == 2 && (0..<a.length).every { a[it] >= 0 && a[it] <= 10 } })
            static int f(int[] a) {
                int s = 0
                int i = 0
                @Invariant({ 0 <= i && i <= 1 })
                @Decreases({ 1 - i })
                while (i < 1) {
                    if (a[i] + a[i + 1] == 10) s = a[i + 2]
                    i = i + 1
                }
                s
            }
        }''').join('\n')
        def call = (text =~ /fails on: f\(\[(\d+), (\d+)\] as int\[\]\)/)
        assert call.find(), text
        assert (call.group(1) as int) + (call.group(2) as int) == 10
    }

    @Test
    void elementsReadInIndexOrder() {
        def keys = ['a[10] = 1', 'a[2] = 1', 'a.length = 11', 'a[1] = 1', 'x2 = 0', 'x10 = 0', 'x = 0']
        assert keys.toSorted { x, y -> verification.Reporter.naturalOrder(x, y) } ==
            ['a.length = 11', 'a[1] = 1', 'a[2] = 1', 'a[10] = 1', 'x = 0', 'x2 = 0', 'x10 = 0']
        assert verification.Reporter.naturalOrder('a[02]', 'a[2]') != 0   // equal numbers, different text: not merged
    }
}
