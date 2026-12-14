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

/** 'P-trait' — 11 case(s). Split per-group from the original VerifyHarness tables; the
 *  shared import header and @TypeChecked wrappers (HDR, tc, …) come from {@link CaseDsl}. */
class G127_p_trait {

    /** The one-line capability description for this group — harvested into catalog.json (see Harvester). */
    static final String DESCRIPTION = 'An implementing class\'s @Invariant over trait state, and a trait\'s contracted default methods, are verified on every implementing class.'

    static final List<Map> CASES = [
        // ---------- Phase 121: traits ----------
        // Groovy 6.0.1 (GROOVY-12741) rejects a groovy-contracts annotation on a trait, or on a trait method with a
        // body, so the invariant sits on the implementing class, and a default method's contract is the String-valued
        // twin. A trait property (`count`) is woven onto the implementer as a field, so an implementing method that
        // breaks the invariant refutes:
        [group: 'P-trait', name: 'class @Invariant over trait state enforced on implementing method (refutes)', ok: false, expect: 'Cannot prove class invariant',
         src: HDR + """
trait Counting { int count }
@TypeChecked(extensions = 'verification.VerifyChecker')
@groovy.contracts.Invariant({ count >= 0 })
class C implements Counting {
    void dec() { count = count - 1 }
}
"""],
        // With a guard the implementing method preserves the invariant.
        [group: 'P-trait', name: 'class @Invariant over trait state preserved by guarded implementing method', ok: true,
         src: HDR + """
trait Counting { int count }
@TypeChecked(extensions = 'verification.VerifyChecker')
@groovy.contracts.Invariant({ count >= 0 })
class C implements Counting {
    @Requires({ count > 0 })
    void dec() { count = count - 1 }
}
"""],
        // An implementing method gets full functional verification over the woven trait field, with the
        // invariant in force.
        [group: 'P-trait', name: 'implementing method functional proof over trait field', ok: true,
         src: HDR + """
trait Counting { int count }
@TypeChecked(extensions = 'verification.VerifyChecker')
@groovy.contracts.Invariant({ count >= 0 })
class C implements Counting {
    @Requires({ count >= 0 })
    @Ensures({ result == count + 1 })
    int next() { count + 1 }
}
"""],
        // Phase 122 — a trait's *concrete default method* is now verified too: its CONVERSION-snapshot body is
        // recovered, the woven `((FieldHelper) $self).Trait__f$get()/$set(v)` accessors are rewritten back to
        // plain field reads/writes, and the result is checked in the implementing class's context. So a trait
        // default method's @Ensures proves...
        [group: 'P-trait', name: 'trait default-method @Ensures is verified (proven)', ok: true,
         src: HDR + """
@TypeChecked(extensions = 'verification.VerifyChecker')
trait Clamp {
    @verification.Ensures('result >= 0')
    int nonNeg(int x) { x < 0 ? 0 : x }
}
@TypeChecked(extensions = 'verification.VerifyChecker')
class C implements Clamp { }
"""],
        // ...and a FALSE @Ensures on a trait default method refutes (caught via the implementer).
        [group: 'P-trait', name: 'false @Ensures on a trait default method refutes', ok: false, expect: 'Cannot prove postcondition',
         src: HDR + """
@TypeChecked(extensions = 'verification.VerifyChecker')
trait Clamp {
    @verification.Ensures('result >= 1')
    int nonNeg(int x) { x < 0 ? 0 : x }
}
@TypeChecked(extensions = 'verification.VerifyChecker')
class C implements Clamp { }
"""],
        // The full wrap-around counter: the trait owns the state, a wrapping `inc` (9 -> 0) and a `getCount`;
        // the implementing class adds the invariant `count in 0..9` and a wrapping `dec` (0 -> 9). BOTH the trait's
        // `inc` and the class's `dec` are proven to preserve the class's invariant.
        [group: 'P-trait', name: 'wrap-around counter: trait inc + class dec both preserve invariant', ok: true,
         src: HDR + """
trait Counter {
    int count
    int getCount() { count }
    void inc() { count = (count == 9 ? 0 : count + 1) }
}
@TypeChecked(extensions = 'verification.VerifyChecker')
@groovy.contracts.Invariant({ 0 <= count && count <= 9 })
class WrapCounter implements Counter {
    void dec() { count = (count == 0 ? 9 : count - 1) }
}
"""],
        // A trait `inc` that forgets to wrap breaks the invariant at count == 9 — now caught (not skipped).
        [group: 'P-trait', name: 'non-wrapping trait inc breaks the invariant (refutes)', ok: false, expect: 'Cannot prove class invariant',
         src: HDR + """
trait Counter {
    int count
    void inc() { count = count + 1 }
}
@TypeChecked(extensions = 'verification.VerifyChecker')
@groovy.contracts.Invariant({ 0 <= count && count <= 9 })
class WrapCounter implements Counter { }
"""],
        // A contract on an abstract trait method binds the class's implementation of it.
        [group: 'P-trait', name: 'an abstract trait method\'s @Ensures, met by the implementation', ok: true,
         src: HDR + """
trait Clamp {
    @Ensures({ result >= 0 })
    abstract int nonNeg(int x)
}
@TypeChecked(extensions = 'verification.VerifyChecker')
class C implements Clamp {
    int nonNeg(int x) { x < 0 ? 0 : x }
}
"""],
        [group: 'P-trait', name: 'an abstract trait method\'s @Ensures, broken by the implementation', expect: 'Cannot prove postcondition',
         src: HDR + """
trait Clamp {
    @Ensures({ result >= 1 })
    abstract int nonNeg(int x)
}
@TypeChecked(extensions = 'verification.VerifyChecker')
class C implements Clamp {
    int nonNeg(int x) { x < 0 ? 0 : x }
}
"""],
        // GROOVY-12741 (6.0.1): groovy-contracts' own rejections.
        [group: 'P-trait', name: 'an @Invariant on the trait itself is rejected by groovy-contracts',
         expect: '@Invariant is not supported on a trait (Counting)',
         src: HDR + """
@groovy.contracts.Invariant({ count >= 0 })
trait Counting { int count }
"""],
        [group: 'P-trait', name: 'a contract on a trait method with a body is rejected by groovy-contracts',
         expect: '@Ensures is not supported on a trait method with a body (Clamp.nonNeg)',
         src: HDR + """
trait Clamp {
    @Ensures({ result >= 0 })
    int nonNeg(int x) { x < 0 ? 0 : x }
}
"""],
    ]
}
