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

/**
 * 'P550 pure call sorts' — Phase 550: a same-class call whose actual has another sort than its formal (`sb(Object o)`
 * called as `sb('k')`: an Object is an Int handle, a String literal a String term) crashed the method's implicit checks,
 * `Sort mismatch at argument #1 for function (declare-fun sb (Int) Int) supplied sort is String`, found probing the
 * Pekko guardian side. Phase 8a's shared symbol can't take it, so the call is declined as a pure term and read as any
 * other call is: through its contract, or as unknown.
 */
class G591_p550_pure_call_sorts {

    /** The one-line capability description for this group — harvested into catalog.json (see Harvester). */
    static final String DESCRIPTION = 'Phase 550: a same-class call given an actual of another sort than its formal (a String to an Object) is read through its contract, not as a pure term: the implicit checks no longer crash on it.'

    static final String G = 'P550 pure call sorts'

    static String r(String body) { tc("class R {\n${body}\n}") }

    static final List<Map> CASES = [
        // Before: `Skipped the implicit safety checks of run (an internal error: Sort mismatch …)`.
        [group: G, name: 'a String given to an Object formal: checked, not crashed',
         expect: ['Possible NullPointerException', 'no failing call: the failure rests on sb(…) returning null'],
         refute: ['internal error', 'fails on'],
         src: r('''    static StringBuilder sb(Object o) { new StringBuilder() }
    static void run() {
        StringBuilder b = sb('k')
        b.append('x')
    }''')],
        [group: G, name: '… and with the contract the note suggests, verified', ok: true,
         src: r('''    @Ensures({ result != null })
    static StringBuilder sb(Object o) { new StringBuilder() }
    static void run() {
        StringBuilder b = sb('k')
        b.append('x')
    }''')],
        [group: G, name: 'an int helper given a String, its result held in a local, read through its @Ensures', ok: true,
         src: r('''    @Ensures({ result == 3 })
    static int three(Object o) { 3 }
    static int run() {
        int[] a = new int[4]
        int k = three('k')
        a[k]
    }''')],
        // Boundary: an index isn't hoisted to a local, so the declined call there is outside the fragment, loudly
        [group: G, name: '… used as an index directly, skipped loudly', expect: 'Skipped array index safety check (index \'R.three(\'k\')\' is outside fragment)',
         src: r('''    @Ensures({ result == 3 })
    static int three(Object o) { 3 }
    static int run() {
        int[] a = new int[4]
        a[three('k')]
    }''')],
        [group: G, name: 'an actual of the formal\'s own sort is still a pure term', ok: true,
         src: r('''    static int twice(int n) { n * 2 }
    @Requires({ n >= 0 && n < 2 })
    static int run(int n) {
        int[] a = new int[4]
        a[twice(n)]
    }''')],
    ]
}
