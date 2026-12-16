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
package cases

import static cases.CaseDsl.*

/** 'P554 list failing calls' — Phase 554: two false failing calls found by Phase 553's strengthened ports. A list or
 *  array longer than 16 had no elements read from the model, so the call filled them in (`getPositive([null, …])` under
 *  a precondition that no element is null). And a list or array a call returns was never tainted as Phase 548 taints a
 *  scalar, so the model's pick for it was shown as a run's (the recursive pruneWindow's `rest`, 450 elements long). */
class G594_p554_list_failing_calls {

    /** The one-line capability description for this group — harvested into catalog.json (see Harvester). */
    static final String DESCRIPTION = 'Phase 554: a failing call on a list or array longer than 16 shows the elements the model gives it; a failure that reads a list or array a call returns, which its contract allows but doesn\'t pin, names no failing call.'

    static final String G = 'P554 list failing calls'

    static String r(String body) { tc("class R {\n${body}\n}") }

    static String mkNote(String callee) {
        "no failing call: the failure rests on what ${callee}(…) returns, which the verifier knows only from its @Ensures, " +
            'so no run is known to fail — strengthen the contract if the claim should follow from it'
    }

    static final String OOB = 'Possible IndexOutOfBoundsException'

    static final List<Map> CASES = [
        // Before: `fails on: f([null, null, …])` (20 of them), breaking the @Requires; xs[0] was never read back.
        [group: G, name: 'a list of 20 shows the element the failure needs', refute: 'null,',
         expect: ['Division by zero', 'fails on: f([0, '],
         src: r('''    @Requires({ xs != null && xs.size() >= 20 && xs.every { it != null } })
    static int f(List<Integer> xs) { 10.intdiv(xs[0]) }''')],
        // Before: `fails on: f(new int[20])`, which passes: a[3] is 0 there.
        [group: G, name: 'an array of 20 shows the element the failure needs', refute: 'new int[20]',
         expect: ['Assertion may not hold', 'fails on: f([', '] as int[])'],
         src: r('''    @Requires({ a != null && a.length >= 20 })
    static int f(int[] a) {
        assert a[3] != 5
        0
    }''')],
        // The strengthened get_positive (Phase 553) with its 1s dropped: the run that breaks the invariant has xs[0] == 1.
        [group: G, name: 'get_positive dropping its 1s fails on a run that has one', refute: 'null,',
         expect: ['Cannot prove loop invariant is preserved by the loop body in getPositive', 'fails on: getPositive([1, '],
         src: r('''    @Requires({ xs != null && xs.every { it != null } })
    @Ensures({ result.every { int x -> x > 0 } })
    @Ensures({ xs.every { int x -> x <= 0 || result.contains(x) } })
    static List<Integer> getPositive(List<Integer> xs) {
        List<Integer> positive = []
        int i = 0
        @Invariant({ positive != null && 0 <= i && i <= xs.size() })
        @Invariant({ positive.every { int x -> x > 0 } })
        @Invariant({ (0..<i).every { int j -> xs[j] <= 0 || positive.contains(xs[j]) } })
        @Decreases({ xs.size() - i })
        while (i < xs.size()) {
            int x = xs[i]
            if (x > 1) {
                positive.add(x)
            }
            i = i + 1
        }
        return positive
    }''')],
        // Before: `fails on: run()`; mk returns three elements, and a[2] is read.
        [group: G, name: 'an array a contract bounds but doesn\'t size names no call', expect: [OOB, mkNote('mk')], refute: 'fails on',
         src: r('''    @Ensures({ result != null && result.length <= 3 })
    static int[] mk() { new int[3] }
    static int run() {
        int[] a = mk()
        a[2]
    }''')],
        [group: G, name: '… nor a list whose elements it leaves open', expect: ['Division by zero', mkNote('mk')], refute: 'fails on',
         src: r('''    @Ensures({ result != null && result.size() >= 1 })
    static List<Integer> mk() { [7] }
    static int run() {
        List<Integer> xs = mk()
        10.intdiv(xs[0])
    }''')],
        // A failure that doesn't read the result keeps its call (the contract is a fact of every run of mk, not a
        // dependence of the failure).
        [group: G, name: 'a failure that doesn\'t read the result keeps its call', expect: ['Division by zero', 'fails on: run(0)'],
         src: r('''    @Ensures({ result != null && result.length <= 3 })
    static int[] mk() { new int[3] }
    static int run(int n) {
        int[] a = mk()
        10.intdiv(n)
    }''')],
        [group: G, name: '… nor one that doesn\'t read a returned list', expect: ['Division by zero', 'fails on: run(0)'],
         src: r('''    @Ensures({ result != null && result.size() <= 3 })
    static List<Integer> mk() { [1, 2, 3] }
    static int run(int n) {
        List<Integer> xs = mk()
        10.intdiv(n)
    }''')],
        // The size pinned, and the failure reads only the size: every run fails, the call stays.
        [group: G, name: 'an array whose length the contract pins keeps its call', expect: [OOB, 'fails on: run()'],
         src: r('''    @Ensures({ result != null && result.length == 2 })
    static int[] mk() { new int[2] }
    static int run() {
        int[] a = mk()
        a[2]
    }''')],
        // Phase 553's recursive pruneWindow with completeness: the verifier can't carry it through drop(1), and refuted
        // with `fails on: pruneWindow([-2147475928, -2147475927], 0, 2147475928)`, which passes.
        [group: G, name: 'a recursive pruneWindow resting on its own result names no call', refute: 'fails on',
         expect: ['Cannot prove postcondition of pruneWindow', mkNote('pruneWindow')],
         src: r('''    @Requires({ log != null && log.every { int t -> t <= now } })
    @Ensures({ log.every { int t -> t <= now - w || result.contains(t) } })
    @Decreases({ log.size() })
    static List<Integer> pruneWindow(List<Integer> log, int now, int w) {
        if (log.isEmpty()) return []
        List<Integer> rest = pruneWindow(log.drop(1), now, w)
        if (log[0] > now - w) return [log[0]] + rest
        return rest
    }''')],
    ]
}
