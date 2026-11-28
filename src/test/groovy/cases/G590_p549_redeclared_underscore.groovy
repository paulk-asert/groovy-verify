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
 * 'P549 redeclared underscore' — Phase 549: since Groovy 6.0.1 (GROOVY-11744) `_` may be declared again while an earlier
 * `_` is in scope. Both were one SMT name, so an inner block's `int _ = 2` was an assignment to the outer, and false
 * claims about the outer proved. Such a method is refused, loudly, when `_` is read and the two can differ.
 */
class G590_p549_redeclared_underscore {

    /** The one-line capability description for this group — harvested into catalog.json (see Harvester). */
    static final String DESCRIPTION = 'Phase 549: a method that reads `_` and declares it again in an inner scope (Groovy 6.0.1) is refused rather than take the two as one; a repeat in the same block, of one type, verifies as a replacement.'

    static final String G = 'P549 redeclared underscore'
    static final String S = 'Skipped verification of f: \'_\' is declared again'

    static final List<Map> CASES = [
        [group: G, name: 'an inner block\'s `_` no longer overwrites the outer', expect: [S, 'in an inner scope'],
         src: tc('''class A {
    @Requires({ b }) @Ensures({ result == 2 }) static int f(boolean b) { int _ = 1; if (b) { int _ = 2 }; return _ }
}''')],
        [group: G, name: '… nor a loop body\'s', expect: [S, 'in an inner scope'],
         src: tc('''class A {
    @Ensures({ result == 7 }) static int f() { int _ = 1; int i = 0; @Invariant({ 0 <= i && i <= 3 && (i == 0 || _ == 7) }) @Decreases({ 3 - i }) while (i < 3) { int _ = 7; i++ }; return _ }
}''')],
        [group: G, name: '… nor a loop variable', expect: [S, 'as a loop variable'],
         src: tc('''class A {
    @Ensures({ result == 5 }) static int f() { int _ = 1; for (int _ in [5]) { }; return _ }
}''')],
        [group: G, name: '… nor a catch variable', expect: [S, 'as a catch variable'],
         src: tc('''class A {
    @Requires({ x != 0 }) @Ensures({ result == 1 }) static int f(int x) { int _ = 1; try { int z = 6.intdiv(x) } catch (ArithmeticException _) { }; return _ }
}''')],
        [group: G, name: '… nor a closure parameter', expect: [S, 'as a closure parameter'],
         src: tc('''class A {
    @Requires({ xs != null }) @Ensures({ result }) static boolean f(List<Integer> xs) { int _ = 1; return xs.every { _ -> _ == _ } && _ == 1 }
}''')],
        [group: G, name: 'a closure keeps the `_` it captured', expect: [S, 'in the same scope'],
         src: tc('''class A {
    @Ensures({ result == 2 }) static int f() { int _ = 1; Closure<Integer> c = { _ }; int _ = 2; return c() }
}''')],
        [group: G, name: 'a parameter replaced by a local', expect: [S, 'in an inner scope'],
         src: tc('''class A {
    @Ensures({ result == _ }) static int f(int _) { if (_ > 3) { int _ = 2 }; return _ }
}''')],
        [group: G, name: 'a loop\'s contract is a read', expect: [S, 'in an inner scope'],
         src: tc('''class A {
    static void f() { int _ = 1; int i = 0; @Invariant({ 0 <= i && i <= 3 && _ == 1 }) @Decreases({ 3 - i }) while (i < 3) { int _ = 7; i++ } }
}''')],
        [group: G, name: 'another type in the same block', expect: [S, 'with another type'],
         src: tc('''class A {
    @Ensures({ result == 2 }) static int f() { String _ = \'a\'; int _ = 2; return _ }
}''')],
        [group: G, name: 'a repeat in the same block replaces the value', ok: true,
         src: tc('''class A {
    @Ensures({ result == 2 }) static int f() { int _ = 1; int _ = 2; return _ }
}''')],
        [group: G, name: 'a repeat in a multiple assignment too', ok: true,
         src: tc('''class A {
    @Ensures({ result == 5 }) static int f() { def (int _, int y, int _) = [3, 4, 5]; return _ }
}''')],
        [group: G, name: '… and its first value is gone', expect: 'Cannot prove postcondition',
         src: tc('''class A {
    @Ensures({ result == 3 }) static int f() { def (int _, int y, int _) = [3, 4, 5]; return _ }
}''')],
        [group: G, name: 'an unread `_` is no matter', ok: true,
         src: tc('''class A {
    @Requires({ b }) @Ensures({ result == 1 }) static int f(boolean b) { int _ = 1; if (b) { int _ = 2 }; return 1 }
}''')],
        [group: G, name: 'siblings\' `_` don\'t overlap', ok: true,
         src: tc('''class A {
    @Requires({ xs != null && xs.every { it != null && it > 0 } }) @Ensures({ result }) static boolean f(List<Integer> xs) { return xs.every { _ -> _ > 0 } && xs.every { _ -> _ > -1 } }
}''')],
    ]
}
