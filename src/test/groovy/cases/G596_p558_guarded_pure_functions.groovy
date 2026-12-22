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

/** 'P558 guarded pure functions' — Phase 558: a contracted {@code @Pure} method is contract vocabulary. Only a
 *  contract-free method was a function to the encoder (Phase 8a); one with a {@code @Requires} was left to the
 *  inter-procedural path, which has no term for a call inside a contract, so `@Invariant({ s == tri(i) })` was outside
 *  the fragment. The call is now the same shared term, defined by the method's body where its @Requires holds. And a call
 *  written in a loop's @Invariant has its precondition checked under the invariants before it. */
class G596_p558_guarded_pure_functions {

    /** The one-line capability description for this group — harvested into catalog.json (see Harvester). */
    static final String DESCRIPTION = 'Phase 558: a @Pure method with a @Requires (and a @Decreases if it recurses) is usable in contracts and loop invariants, defined by its body where its precondition holds and unknown elsewhere; a call in a loop @Invariant is checked against the function\'s precondition under the invariants written before it.'

    static final String G = 'P558 guarded pure functions'

    static final String TRI = '''
                        @Pure
                        @Requires({ n >= 0 })
                        @Decreases({ n })
                        static int tri(int n) { n == 0 ? 0 : n + tri(n - 1) }
'''

    static final List<Map> CASES = [
        [group: G, name: 'a contracted @Pure function in a loop invariant', ok: true,
         src: tc('''class Tri {''' + TRI + '''
                        @Requires({ 0 <= n && n <= 1000 })
                        @Ensures({ result == tri(n) })
                        static int sum(int n) {
                            int s = 0
                            int i = 0
                            @Invariant({ 0 <= i && i <= n })
                            @Invariant({ s == tri(i) })
                            @Decreases({ n - i })
                            while (i < n) {
                                i = i + 1
                                s = s + i
                            }
                            return s
                        }
                    }''')],
        // teeth: the same loop adding i before stepping it sums 0..n-1
        [group: G, name: 'a wrong loop refutes against it', expect: 'Cannot prove loop invariant is preserved',
         src: tc('''class Tri {''' + TRI + '''
                        @Requires({ 0 <= n && n <= 1000 })
                        @Ensures({ result == tri(n) })
                        static int sum(int n) {
                            int s = 0
                            int i = 0
                            @Invariant({ 0 <= i && i <= n })
                            @Invariant({ s == tri(i) })
                            @Decreases({ n - i })
                            while (i < n) {
                                s = s + i
                                i = i + 1
                            }
                            return s
                        }
                    }''')],
        // Soundness: outside its @Requires the function has no equation. This one's body, read at n < 0, says
        // f(n) == f(n) + 1, which no value satisfies: asserted unguarded, every claim naming f(-1) would prove. The
        // measure is proved under the @Requires, where that branch is dead.
        [group: G, name: 'no equation outside the precondition', expect: 'Cannot prove postcondition of two',
         src: tc('''class Partial {
                        @Pure
                        @Requires({ n >= 0 })
                        @Decreases({ n })
                        static int f(int n) { n == 0 ? 0 : (n < 0 ? f(n) + 1 : f(n - 1)) }

                        @Ensures({ f(-1) == 0 ? result == 1 : result == 1 })
                        static int two() { return 2 }
                    }''')],
        // inside it, the equation is there: f(n) is 0 for every n >= 0
        [group: G, name: 'the equation inside the precondition', ok: true,
         src: tc('''class Partial {
                        @Pure
                        @Requires({ n >= 0 })
                        @Decreases({ n })
                        static int f(int n) { n == 0 ? 0 : (n < 0 ? f(n) + 1 : f(n - 1)) }

                        @Ensures({ result == f(2) })
                        static int zero() { return 0 }
                    }''')],
        // A call in an @Invariant runs as each iteration begins. tri(i - 1) at the first is tri(-1). The state is an
        // arbitrary iteration's, so no failing call is claimed.
        [group: G, name: 'an invariant calling outside the precondition is reported',
         expect: ['Cannot prove precondition of tri', 'no failing call: the call is in a loop @Invariant'],
         src: tc('''class Tri {''' + TRI + '''
                        @Requires({ 0 <= n && n <= 1000 })
                        static int sum(int n) {
                            int s = 0
                            int i = 0
                            @Invariant({ 0 <= i && i <= n })
                            @Invariant({ s == i + tri(i - 1) })
                            @Decreases({ n - i })
                            while (i < n) {
                                i = i + 1
                                s = s + i
                            }
                            return s
                        }
                    }''')],
        // the same call behind a short-circuit that keeps it inside
        [group: G, name: 'an invariant call guarded by a short-circuit', ok: true,
         src: tc('''class Tri {''' + TRI + '''
                        @Requires({ 0 <= n && n <= 1000 })
                        static int sum(int n) {
                            int s = 0
                            int i = 0
                            @Invariant({ 0 <= i && i <= n })
                            @Invariant({ i == 0 ? s == 0 : s == i + tri(i - 1) })
                            @Decreases({ n - i })
                            while (i < n) {
                                i = i + 1
                                s = s + i
                            }
                            return s
                        }
                    }''')],
        // Edges kept loud. A recursive function with no @Decreases has no proof its equation has a solution.
        [group: G, name: 'a recursive function without a measure is not admitted', expect: 'outside',
         src: tc('''class NoMeasure {
                        @Pure
                        @Requires({ n >= 0 })
                        static int tri(int n) { n == 0 ? 0 : n + tri(n - 1) }

                        @Requires({ n >= 0 })
                        @Ensures({ result == tri(n) + 0 })
                        static int same(int n) { return tri(n) }
                    }''')],
        // Without @Pure a contracted method is what it was: its @Ensures at a call, no term in a contract.
        [group: G, name: 'a contracted method not marked @Pure is not admitted', expect: 'outside',
         src: tc('''class Unmarked {
                        @Requires({ n >= 0 })
                        static int twice(int n) { 2 * n }

                        @Requires({ 0 <= n && n <= 1000 })
                        @Ensures({ result == twice(n) + 0 })
                        static int same(int n) { return n + n }
                    }''')],
        [group: G, name: 'a non-recursive guarded function', ok: true,
         src: tc('''class Marked {
                        @Pure
                        @Requires({ n >= 0 })
                        static int twice(int n) { 2 * n }

                        @Requires({ 0 <= n && n <= 1000 })
                        @Ensures({ result == twice(n) + 0 })
                        static int same(int n) { return n + n }
                    }''')],
        // mutual recursion: no measure is checked across the cycle
        [group: G, name: 'mutually recursive functions are not admitted', expect: 'outside',
         src: tc('''class Mutual {
                        @Pure
                        @Requires({ n >= 0 })
                        @Decreases({ n })
                        static int even(int n) { n == 0 ? 1 : odd(n - 1) }

                        @Pure
                        @Requires({ n >= 0 })
                        @Decreases({ n })
                        static int odd(int n) { n == 0 ? 0 : even(n - 1) }

                        @Ensures({ result == even(4) })
                        static int one() { return 1 }
                    }''')],
    ]
}
