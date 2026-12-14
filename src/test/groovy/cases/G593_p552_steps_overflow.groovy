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

import static cases.CaseDsl.*

/** 'P552 steps overflow' — Phase 552: `c++`, `c--`, `c += x`, `c *= x` and `c <<= k` on a local had no overflow
 *  obligation under @CheckOverflow, where `c = c + x` had. Found porting PAL C#'s `Multiply`, whose loop is written
 *  `total += x; i++`: without its bound it verified, and returns 0 for 65536 * 65536. A step on a byte, short or char
 *  wraps at its own width. */
class G593_p552_steps_overflow {

    /** The one-line capability description for this group — harvested into catalog.json (see Harvester). */
    static final String DESCRIPTION = 'Under @CheckOverflow a compound assignment or an increment/decrement owes what its long form does, in loops and expressions too; a byte, short or char steps within its own width.'

    static final String G = 'P552 steps overflow'

    /** One @CheckOverflow method `f` with {@code body}. */
    static String one(String params, String body, String ann = '') { tc("class T { @CheckOverflow $ann static int f($params) { $body } }") }

    static String multiply(String bound) { tc("""class Example {
    @CheckOverflow
    @Requires({ 0 <= x && 0 <= y$bound })
    @Ensures({ result == x * y })
    static int multiply(int x, int y) {
        int total = 0
        int i = 0
        @Invariant({ 0 <= i && i <= y && total == x * i })
        @Decreases({ y - i })
        while (i < y) {
            total += x
            i++
        }
        return total
    }
}""") }

    static final List<Map> CASES = [
        [group: G, name: 'multiply by repeated addition, its product in range', ok: true,
         src: multiply(' && x * y <= Integer.MAX_VALUE')],
        [group: G, name: '… without the bound, the sum overflows', src: multiply(''),
         expect: ['Possible ArithmeticException: addition overflows 32-bit signed range', '(total + x)']],
        [group: G, name: 'c++ on a local', src: one('int b', 'int c = b; c++; return c'),
         expect: ['addition overflows 32-bit', 'fails on: f(2147483647)']],
        [group: G, name: '… bounded', ok: true,
         src: one('int b', 'int c = b; c++; return c', '@Requires({ b < Integer.MAX_VALUE })')],
        [group: G, name: 'c-- on a local', src: one('int b', 'int c = b; c--; return c'),
         expect: ['subtraction overflows 32-bit', 'fails on: f(-2147483648)']],
        [group: G, name: 'c += x', src: one('int b, int x', 'int c = b; c += x; return c'), expect: 'addition overflows 32-bit'],
        [group: G, name: 'c -= x', src: one('int b, int x', 'int c = b; c -= x; return c'), expect: 'subtraction overflows 32-bit'],
        [group: G, name: 'c *= x', src: one('int b, int x', 'int c = b; c *= x; return c'), expect: 'multiplication overflows 32-bit'],
        [group: G, name: 'c <<= k', src: one('int b', 'int c = b; c <<= 1; return c'), expect: 'left shift overflows 32-bit'],
        [group: G, name: '… on a parameter', src: one('int b', 'b += 1; return b'),
         expect: ['addition overflows 32-bit', 'fails on: f(2147483647)']],
        [group: G, name: '++c returned', src: one('int b', 'int c = b; return ++c'), expect: 'addition overflows 32-bit'],
        [group: G, name: 'a second step from the first one\'s value', ok: true,
         src: one('int b', 'int c = b; c++; c++; return c', '@Requires({ b < Integer.MAX_VALUE - 1 })')],
        [group: G, name: '… one short of the bound it needs',
         src: one('int b', 'int c = b; c++; c++; return c', '@Requires({ b < Integer.MAX_VALUE })'),
         expect: 'fails on: f(2147483646)'],
        [group: G, name: 'a counter in a loop, unbounded', src: tc('''class T { @CheckOverflow @Requires({ n >= 0 }) static int f(int n, int s) {
    int t = s
    int i = 0
    @Invariant({ 0 <= i && i <= n }) @Decreases({ n - i })
    while (i < n) { t++; i++ }
    return t } }'''), expect: ['addition overflows 32-bit', '(t + 1)'], refute: '(i + 1)'],
        [group: G, name: 'a for-loop\'s own i++ is bounded by its guard', ok: true, src: tc('''class T { @CheckOverflow @Requires({ n >= 0 }) @Ensures({ result == n }) static int f(int n) {
    int t = 0
    @Invariant({ 0 <= i && i <= n && t == i }) @Decreases({ n - i })
    for (int i = 0; i < n; i++) { t += 1 }
    return t } }''')],
        [group: G, name: 'a long steps in 64 bits', ok: true,
         src: tc('class T { @CheckOverflow @Requires({ b < 9223372036854775807L }) static long f(long b) { long c = b; c++; return c } }')],
        [group: G, name: '… past which it overflows',
         src: tc('class T { @CheckOverflow static long f(long b) { long c = b; c++; return c } }'), expect: 'addition overflows 64-bit'],
        [group: G, name: 'a byte steps in 8 bits', src: one('byte b', 'byte c = b; c++; return c'),
         expect: 'overflows 8-bit signed range'],
        [group: G, name: '… bounded', ok: true,
         src: one('byte b', 'byte c = b; c++; return c', '@Requires({ b < 127 })')],
        [group: G, name: 'a byte parameter is in its range', ok: true,
         src: tc('class T { @Ensures({ result }) static boolean f(byte b) { b >= -128 && b <= 127 } }')],
        [group: G, name: '… and no tighter', src: tc('class T { @Ensures({ result }) static boolean f(short b) { b > -32768 } }'),
         expect: 'fails on: f(-32768)'],
        [group: G, name: 'a short steps in 16 bits', src: one('short b', 'short c = b; c--; return c'),
         expect: 'overflows 16-bit'],
        [group: G, name: 'a byte field', src: tc('class T { byte c; @CheckOverflow @Modifies({ this.c }) void f() { c++ } }'),
         expect: 'overflows 8-bit signed range'],
        [group: G, name: 'a byte array element', expect: 'overflows 8-bit signed range',
         src: tc('class T { @CheckOverflow @Requires({ a != null && a.length > 0 }) static void f(byte[] a) { a[0]++ } }')],
        [group: G, name: 'a String step or append owes nothing', ok: true,
         src: tc("class T { @CheckOverflow static String f(String s) { String t = s; t += 'x'; return t } }")],
        [group: G, name: '… in its long form', ok: true,
         src: tc("class T { @CheckOverflow static String f(String s) { return s + 'x' } }")],
        [group: G, name: 'a double sum owes nothing', ok: true,
         src: tc('class T { @CheckOverflow static double f(double s) { return s + 1.5d } }')],
        [group: G, name: 'a local\'s x %= d needs d non-zero', src: tc('class T { static int f(int b, int d) { int c = b; c = c + 1; c %= d; return c } }'),
         expect: 'ArithmeticException'],
        [group: G, name: 'without @CheckOverflow a step owes nothing', ok: true,
         src: tc('class T { static int f(int b) { int c = b; c++; c += 2; c *= 3; return c } }')],
    ]
}
