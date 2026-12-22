<!--
  SPDX-License-Identifier: Apache-2.0

  Licensed under the Apache License, Version 2.0 (the "License");
  you may not use this file except in compliance with the License.
  You may obtain a copy of the License at

      https://www.apache.org/licenses/LICENSE-2.0

  Unless required by applicable law or agreed to in writing, software
  distributed under the License is distributed on an "AS IS" BASIS,
  WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
  See the License for the specific language governing permissions and
  limitations under the License.
-->

# The fragment

The complete, itemised description of what groovy-verify can and cannot model. For the high-level
summary and positioning, see [README.md](README.md#the-fragment); for the increment history,
[ROADMAP.md](ROADMAP.md).

Verification is sound *within* a deliberately **modest** fragment and **loudly
unsound outside it**: anything the encoder cannot model emits a "skipped"
warning rather than passing silently. It is modest by *intent*, not by size — the
bullets below were each chosen because they line up with proofs people actually
write (bounds, aggregation, sortedness, state machines, recurrences), not to chase
a coverage metric. In expressions the fragment is:

- integer `+`, `-`, `*` (variable products dispatch to Z3's NIA solver under a per-VC timeout, with
  closed subterms folded first; Phase 48 — a query that also carries quantified axioms, such as a prefix sum beside
  `s * W <= total * p`, and times out is retried on sound slices that can only turn it into a proof, Phase 321 — and **`BigInteger`**, Groovy's arbitrary-precision integer, flows in
  this same unbounded Int sort, the *most* faithful integer type since Z3's `Int` has no width or overflow, modulo
  a literal wider than 64 bits which skips loudly; Phase 124; the free value of an `int`/`long` parameter, field or
  local, including a loop-written local read at an arbitrary iteration, is assumed in its JVM range, Phases 44c/333), and Groovy-faithful `.intdiv`/`%`/`.mod` (Phase 50); the
  `/` operator is `BigDecimal` division, modelled with Z3's exact **Real** sort (Phase 61) **only when the divisor
  terminates** — a constant whose unscaled integer has just the prime factors 2 and 5 (`/2`, `/1000`, `/0.25`), so
  `5 / 2 == 2.5` and a `metres / 1000` unit conversion prove exactly; a non-terminating divisor (`/3`, `/7`, a
  symbolic one) is Groovy's **rounded quotient** (Phase 529; it skipped loudly from Phase 152, since an exact-Real
  model would prove runtime-false facts): a value within `0.5e-10 · (|q| + 1)` of the exact `q`, of its sign or
  zero, exact for an integer quotient and never across an integer for integral operands, and exact for a numeral
  divisor's quotient of at most 10 places — so `10 / n > 1` bounds `n` and an average stays in bounds, while
  `(1 / 3) * 3 == 1` is refuted as Groovy refutes it. For integral operands (Phase 530) it is also within
  `0.55e-10` of `q` and on the `1e-10` grid unless the exact divide succeeded (off the grid only for `|b| >= 2048`),
  so a symbolic divisor's short quotient is exact (`10 / n == 2.5` at `n == 4`) and a non-terminating one has
  Groovy's HALF_UP digits (`2 / n == 0.6666666667` at `n == 3`); a terminating quotient of more than 10 places over
  a symbolic divisor (`1 / 2048`) isn't derivable. Int operands are coerced; only `BigDecimal` is exact-Real — `double`/`float` take the IEEE-754 FP
  path, below; divide-by-zero and
  `.mod`-non-positive obligations fire; `**` lowers to an axiomatised `pow$` (Phase 93) — a literal
  exponent folds to a value (`(2 ** 3).intValue() == 8` proves) and the doubling recurrence
  `2 ** (n+1) == 2 * (2 ** n)` proves for *symbolic* `n`, though a false symbolic-exponent value claim
  is refute-hostile (soft-fails to "could not decide", like the `Fib`/`Gcd` recurrences);
- bitwise / shift operators `& | ^ << >> >>>` and complement `~` (Phase: bitwise; Phase 125 for `~` / `>>>`) —
  shifts by a non-negative literal stay in unbounded Int arithmetic (`x << k` is `x * 2^k`, `x >> k` is
  `⌊x / 2^k⌋`), while `& | ^` and variable shifts lower to Z3's **bit-vector theory at Java's 32-bit width**
  (faithful two's-complement; bit-blasted, so timeout-gated and refute-hostile on symbolic claims). `~x` is the
  exact Int identity `-x - 1` (no bit-vector, not refute-hostile); the logical / unsigned `>>>` always goes
  through the 32-bit bit-vector — its zero-fill result depends on the sign pattern, so unlike `<<` / `>>` it has
  no unbounded-Int form even for a literal count, but `x >>> 1 >= 0` still *proves* (bit-vectors are complete);
- straight-line `double`/`float` on Z3's IEEE-754 **FP theory** (Phase 73) — bit-exact (NaN, ±∞, RNE),
  with `Math.sqrt`/`Math.abs`; `0.1d + 0.2d != 0.3d` and no-NaN/finiteness prove, FP loops/transcendentals
  skip;
- `xs.max()` / `xs.min()` as the witnessed-extremum spec — `r` bounds every element and is achieved by one
  of them, so `result == a.max()` means what you'd write by hand — over Int (Phase 60), `BigDecimal`/Real
  (Phase 76) **and** `double` lists/arrays (Phase 77, guarded all-non-NaN since FP isn't totally ordered); a
  body `a.max()`/`a.min()` carries an implicit **non-empty obligation** (an empty primitive array's throws
  `UnsupportedOperationException`, the same `0 < size` shape as `first()`/`pop()`; an empty list's answers
  null, which the nullity model carries), so it's refused unless the receiver is provably non-empty; the same
  call in a contract (Phase 527) is a filter where the contract filters — a `@Requires` or an entry invariant
  that held was evaluated without throwing, so its array is non-empty for the body, as a dereferenced
  reference is non-null — and an obligation where the contract is checked: an `@Ensures` or exit invariant owes
  `0 < a.length` where the call is reached, under the `&&`/`||`/ternary guards before it, refused as "the
  postcondition may throw" rather than as the claim failing. A contract's other partial operations follow the
  same rule (Phase 528): an array's subscript (`0 <= i < a.length` owed, as the body's is; a list's reads null
  past its end and isn't one), a receiver's array field's (`t.a[i]`, Phase 531), a String's subscript
  (`-s.length() <= i < s.length()`) and `charAt` (`0 <= i < s.length()`) on any String the verifier reads, a
  name or not (`t.name[0]`, `s.trim()[0]`, `(s + t)[0]`, `'abc'[i]`; Phases 529 and 531), and an integral or
  decimal `/`, `%`, `intdiv`, `remainder` (divisor non-zero) or `mod` (divisor positive); an IEEE-754 division
  owes nothing;
  `double[]` / `List<Double>` element predicates ride the same FP theory (a hand-written extremum *loop*
  stays Int/`BigDecimal` only — FP comparisons are bit-blasted, so a quantified FP loop invariant doesn't close);
- aggregation specs carried by a loop invariant: `xs.sum()` and the `inject(1){ a, x -> a * x }` product fold
  (Phases 51/52) over Int and `String` (concatenation on the `str.++` monoid), and `List<BigDecimal>` decimal
  sums with N-account *conservation* (`bal.sum() == old.bal.sum()`; Phases 68–70), and a store into an `Int` array
  shifts every range sum over it by the stored delta, in loop bodies as well as method bodies, so a fill loop keeps
  `s == r[0..<i].sum(0)` and a bump loop keeps `r.sum() + left` (Phase 321) — with Groovy's duck-typed
  empty-fold honoured: a numeric **array**'s `[].sum()` is `0`, but a **List**/sublist's `[].sum()` is *`null`*
  (the no-arg fold has no zero element, the way `['', 1, 2, 3].sum() == '123'`), so a bare `a[0..<k].sum()` over a
  possibly-empty sublist is modelled as unconstrained at empty and a spec like `int == a[0..<k].sum()` *refuses*
  to prove at the empty edge — the seeded `a[0..<k].sum(0)`, a guaranteed-non-empty range, or the int[]-returning
  `Arrays.copyOf(a, len).sum()` (a fresh array, so empty is 0) are the empty-safe forms. A related documented
  edge: Groovy ranges **auto-reverse** when the upper bound drops below the lower (`0..-1` is `[0, -1]`,
  `0..<-1` is `[0]`), while the verifier's quantifier model reads such ranges as *empty* (forward-only; a range
  *for-in* is different, Phase 345: its establishment proves `lo <= hi`, so `for (i in 1..n)` refutes at `n == 0`) —
  so at the degenerate edge (`(0..<n-1).every { a[it] <= a[it+1] }` with `n == 0`) the contract itself can
  crash at *runtime* where the proof read a vacuous ∀. The runtime rung triages these as `range-edge`
  (corroborating that the body's value is correct). **Reversal-immune spellings** for the
  adjacent-pairs idiom — all four prove identically and are runtime-total at the empty edge:
  `xs.indices.every { it == 0 || xs[it-1] <= xs[it] }` (the house preference — `indices` is
  `0..<length`, which never reverses), the implication twin
  `xs.indices.every { it > 0 ==> xs[it-1] <= xs[it] }` (the most spec-like read — groovy-contracts'
  `==>` sugar works inside the quantifier closure), the same with an explicit `(0..<xs.length)`
  range, or `Forall.range(0, xs.length - 1) { xs[it] <= xs[it+1] }` (half-open by contract, so it
  keeps the natural `n−1` bound and is vacuously true when the bound drops below `lo`). An explicit
  `n < 2 || …` guard also works but reads worst. The **prefix count**
  `xs[0..<k].count(v)` is the counting sibling (Phase 208): a bounded range count with base/step axioms and a
  quantified range-store law (a store at `k` provably leaves the `[0,k)` count untouched) — the permutation
  spelling a merge/fill loop's invariant carries; whole-array `xs.count(v)` keeps its per-store law, and on an array the
  two agree at the full length, `a.count(v) == a[0..<a.length].count(v)` for every `v` (Phase 322). The recurrence spec helpers
  `Fib.of(i)` / `Trib.of(i)` / `Gcd.of(a, b)` / `Lcm.of(a, b)` lower to axiomatised primitives (Phases 55/56/87);
- `String` on Z3's native theory of strings (Phase 47): predicates (`startsWith` / `endsWith` / `contains` /
  `isEmpty`), `length` / `size` / `charAt` / `substring` / `indexOf`, composition (`+` / `concat` /
  regex `matches` / `==~` with a literal pattern, as `java.util.regex` decides it, Phase 534) and GString
  interpolation, plus `Integer.toString` / `parseInt` conversion. The
  string-*rewriting* ops are uninterpreted (literal-pinned / weak-axiom) — `toUpperCase` / `toLowerCase` /
  `reverse` (Phase 47i — `"abc".reverse() == "cba"` and literal involution fold; symbolic algebra
  stays out). The three substitution methods (Phase 47b/47f) are sound by construction: an **all-constant**
  call folds through the *real* JDK method, so `"hello".replace("l","P") == "hePPo"` (replace-*all*) and
  `"hello".replaceAll("[aeiou]","X") == "hXllX"` (the regex resolved exactly). A **symbolic** receiver keeps
  only the facts the string theory can prove soundly: `replace` (literal replace-all) carries the weak axioms
  *absent ⇒ no-op* and *equal-length ⇒ length-preserving*; `replaceFirst` with a **plain-literal** regex
  lowers to Z3's first-occurrence `str.replace`; `replaceAll` with a plain-literal regex keeps the same weak
  axioms. A *real* regex (metacharacters) over a symbolic receiver **skips loudly** rather than be mis-modelled
  as a literal substring. A regex `matches` (Phase 534) translates a pattern that compiles, exactly as Java matches
  it: the escapes (`\t`, `\x41`, `\u0041`, `\0101`, `\cA`, …), `.` excluding the line terminators, `\d`/`\w`/`\s` and
  their negations, classes and ranges, `\Q…\E`, lazy quantifiers, `(?:…)` and named groups, `(?i)` (ASCII case
  folding) and `(?s)`, scoped as Java scopes them, `^` / `$` at an alternative's edge, and `\b` / `\B` at an
  alternative's top level. A code-point atom (`.`, `[^…]`, `\D`, `\W`, `\S`) is exact over non-surrogate BMP
  strings, and `\b` over ASCII ones (its word characters depend on the JDK); outside that the match is an unknown
  predicate, and a failure resting on one names no call. Back-references, lookaround, atomic groups, possessive
  quantifiers, `\p{…}`, `\h`, `\v`, `\R`, `\A`/`\z`/`\Z`/`\G`, class intersection or nesting, other flags, a
  malformed pattern and a non-literal one **skip loudly**;
  plus **read-only per-character loops** — a quantified loop invariant over `s.charAt(i)` (the string analogue
  of the array ∀-element proofs), with the char literal spelled `('a' as char)` (Phase 105). *Building* a
  string char-by-char times out on the seq theory, so a constructed buffer goes through `char[]` (an
  Int-element array) instead — e.g. OpenJML `ChangeCase` (Phase 106);
- array construction: a fixed-arity literal `new int[]{a, b}` (the array dual of a list literal — folds
  `result[k]` / `.length` / component-wise `==`) and a sized allocation `new int[n]` (a fresh, Java-zero-filled
  array: `sizeOf == n`, non-null, const-0 contents, so an unwritten element reads `0` and a body store
  bounds-checks); an `int[]`-typed return accepts a coerced list literal `[a, b]` or `new int[]{a, b}` (Phase 78);
- structured returns and products: a list-literal return binds `result` for constant-index `result[k]`
  (Phase 78); `Tuple` / `TupleN` fixed-arity typed products with `.vN` slot access, tuple parameters and
  component-wise `==` (Phases 79–82) — including a tuple returned from an **early-exit** path (`return
  Tuple.tuple(i, j)` mid-loop; Phase 110) and a tuple-returning call bound to a **local** whose slots are then
  used in the body, as an index / call argument / return (`Tuple2 r = f(a); … a[r.v1] …`; the
  **inter-procedural** case, Phase 113); and Groovy's map-as-named-tuple (`return [sum: s, …]`, `result.sum`;
  Phases 83/84) — generic-typed component accessors keep their declared type in the contract closure
  (GROOVY-12071), so *arithmetic* and *ordering* on a slot / map value / generic-list element type-check with
  no cast;
- infinite-stream `every` / `any` over `Stream.iterate(seed, f)` with a required `.limit(n)` / `.take(n)`: a
  literal limit *unrolls*, a symbolic limit proves the property of *every* element by induction (base +
  preservation); an unbounded terminal `every` skips loudly (Phase 75);
- range membership — `(a..b).containsWithinBounds(v)` as a pure bounds check over all four range forms
  (Phase 74), and the `in` operator (and `.contains`) over an **integer** range `i in lo..hi` and a
  **single-character `String`** range `c in 'a'..'z'` (Phases 99 / 99b), the spelling a `switch`/`case` range
  label desugars to;
- a **range as a list** — a constant integer range `lo..hi` (`..` inclusive / `..<` exclusive) assigned to a
  local is modelled element-for-element (`r[k]` reads `lo + k`, size pinned), and it honours Groovy's
  **immutability**: a bare range is read-only, so an element write `(4..8)[2] = -1` is *refused* (it throws
  `UnsupportedOperationException` at runtime), while the mutable copies `[*lo..hi]` (spread) and
  `(lo..hi).toList()` bind the same contents into a writable array, so a store threads through and the
  other elements keep their range values — and a whole-list `result == [a, b, c]` against a list literal folds
  to size-equality ∧ element-wise equality (so the returned mutated copy compares against the literal);
- `switch` *expressions* — the arrow form `switch (x) { case 1 -> …; default -> … }` with simple `int`/`String`
  literal (and integer-range) labels folds to an `ite`-chain; the statement form and pattern/guarded cases
  stay out (Phase 102);
- comparisons (including the spaceship `<=>`, Phase 58), the boolean connectives `&&`/`||`/`!` and logical
  implication `==>` / `.implies()` (Phase 57), and the conditional `?:` — all short-circuit-aware, so a guard's
  left operand protects accesses in its right (`i > 0 && a[i - 1] < a[i]`) and a `?:` branch is checked under
  its condition;
- the size / nullity / membership oracles from the table above
  (`xs.size()`, `x == null`, `xs.contains(y)`, `x.equals(y)`, `isEmpty()`);
- array/list contents under Z3's array theory (`a[i]` reads, `a[i] = v` updates) with
  bounded **universal** *and* **existential** quantifiers — `Forall.range` / `(lo..<hi).every{…}` /
  `xs.indices.every{…}` / `xs.every{ it… }` and the existential `(lo..<hi).any{…}` / `xs.any{ it… }` — which
  **nest** (a `∀∀` "nothing-found-yet" invariant whose negation at loop exit contradicts an `∃∃` precondition
  is how a search is proven *total*, Phase 111); a **content-dependent index** `a[b[k]]` (gather / scatter /
  histogram, where the index is itself an array read) bounds against the value-range invariant inside a loop,
  not just outside it (Phase 108);
- finite `Set<Integer>` membership (`x in s`, `s.contains(x)`), mutation (`s.add(x)` /
  `s.remove(x)`, threaded through the body) and cardinality (`s.size()`) — a set is a
  characteristic array, and `size()` carries a per-mutation update law (`add` of an absent
  element raises it by one), which drives a set-valued `@Decreases` measure (`n - s.size()`,
  the DFS-shaped termination argument); subset (`s.containsAll(t)`) and equality (`s.equals(t)`)
  are in for enum-element sets and for Int-element sets under `Sets.boundedBy(t, n)`; the full
  **set algebra** — union (`a + b` / `a | b`), intersection (`a.intersect(b)` / `a & b`), difference
  (`a - b`) and symmetric difference (`a ^ b`) — is in both *inline* (`x in (a op b)`, `containsAll` on a
  binop receiver) **and *materialised*** (`Set<X> u = a op b` mints `u` as a first-class set with the
  membership iff axiom), for enum-element sets (finite domain) and Int-element sets (`Sets.boundedBy` bound);
- finite `Map<Integer,Integer>` — value lookup (`m[k]`, `m.get(k)`), key membership (`k in m`,
  `m.containsKey(k)`), mutation (`m.put(k,v)` / `m[k] = v`) and size (`m.size()`): a map is a
  value array plus a key-set, so a put both stores the value and adds the key (with the same
  cardinality law), and `m.size()` likewise drives a recursive measure over the key domain;
  `m.containsValue(v)` is in for enum-keyed maps (finite disjunction over key constants);
  **`Map<K, Set<V>>` nesting is in for reads** (`m[k].contains(x)`, `m[k].containsAll(s)`,
  `x in m[k]`) via a nested array sort `Array<K, Array<V, Int>>`; `keySet`/`values` projections
  and nested-set mutation remain outside;
- list element nullability: `xs[i].method()` / `xs.get(i).method()` is an implicit NPE obligation
  against a per-element nullity oracle, discharged by `@Requires({ xs[i] != null })` or an
  `if` guard; an element's nullity follows its stores and survives calls (Phases 445–446, 487–490), a
  literal list's elements carry theirs (Phases 484, 509), and a map's values are null for a missing key or a
  null put (Phases 482–486, the unboxing of one an obligation);
- the rest of the null surface (Phases 414–430, 479–480): a subscript's receiver, an array's `length`, a
  property read and `xs << v` may each be on null and carry the obligation; `x?.m()` is obligated only
  where its null would throw (an unboxing, an arithmetic operand — Phase 422); a boxed local, a local
  declared without a value, a reassigned local and a `new` value each have their own nullity; and only a
  null equals a null — two reference parameters compare as Groovy compares them (Phases 423, 515);
- a receiver's state through an object parameter: its arrays (Phase 413), lists (Phases 500–506, with writes,
  removals and insertions), boolean and enum fields (Phases 431, 522), and the nullity of any reference
  field (`b.s == null`, a String field a String value — Phases 521, 526), under the receiver's class
  invariant in Phase 496's receiver scope. A call on such an object with no body or contract to read havocs its
  fields only when its class is compiled here; on an object of a **library** type (`Random`, `java.sql.Connection`)
  it is unmodelled, loudly (Phase 536), since the object may be a subclass compiled anywhere whose method writes
  anything it reaches; a skeleton gives such a method its frame;
- `src.findAll { t -> p(t) }` over an `Int`-element list or array (Phase 320): a fresh non-null list with
  `0 <= size <= src.size()` whose every element passes `p` and is drawn from `src`, so `result.every { … }`
  claims and size bounds prove. Not modelled: completeness (every passing element is kept), order and
  duplicates, so a claim needing them doesn't prove;
- list values over `Int` elements (Phase 323): `src.drop(k)` for a literal `k >= 0` (size `max(0, n - k)`,
  `d[j] == src[j + k]`), and a concatenation of list literals and named lists, spelt `a + b` or as the spread
  literal `[x, *rest]` (each segment at its offset). Bound to a local, returned, or passed as an argument (hoisted
  to a named list), so a recursion over `xs.drop(1)` that rebuilds with `[x] + rest` proves, termination
  included. `xs + 1` (append), `xs - ys`, `xs * n` and `xs << x` used as a value skip loudly (the statement
  `xs << x` is `xs.add(x)`, Phase 341);
- immutable container factories — `List.of(args)` / `Set.of(args)` / `Map.of(k,v,…)` and Groovy
  literals `[a, b, c]` / `[k: v]` (and `as Set` casts) peephole-fold to ground SMT terms on
  `.size()`, `.contains` / `containsKey` / `containsValue` / `in`, and `.get(literal_i)` —
  and the same folds lift across a local binding (`xs = List.of(…); xs.size()`), with the
  factory's nullity and size pinned on the assignment so implicit checks pass too;
- fuel-bounded inlining of contract-free pure functions (a closed call like
  `pow2(10)` is evaluated to a literal, a symbolic one unfolded);
- contracted `@Pure` functions as contract vocabulary (Phase 558): a same-class `@Pure` method with a `@Requires`
  (and a `@Decreases` if it calls itself) is a term in contracts and loop invariants, equal to its body where its
  `@Requires` holds and unknown elsewhere. Not admitted, and a loud skip as before: one not marked `@Pure`, a
  recursive one with no `@Decreases`, mutually recursive ones, one whose body doesn't fold to an expression (a loop,
  a `switch`), and another class's;
- higher-order functions and algebraic carriers, for *law* proofs: a `java.util.function.Function`'s
  `f.apply(x)` is an uninterpreted function — numeric-returning applications are Int-sorted terms that
  partake in arithmetic (the trace-function machinery of the liveness proofs, Phase 173), a
  `BiFunction`'s two-argument `g.apply(a, b)` is the 2-ary twin (the time×process trace state
  `cs(i, r)`, Phase 200), the SAM call-operator shorthand `f(x)` / `cs(i, r)` is normalised to the same
  terms, and lemmas over function formals are reusable under renamed actuals (call-site aliasing,
  Phase 185); a `@Monadic` carrier — a
  single-value immutable wrapper *or* a two-case `Some(v) | None` — is modelled as a Z3 datatype, so the
  monad / functor laws (left/right identity, associativity, functor identity/composition) derive from the
  annotation alone (Phases 133–141); the combiner analogue inlines an `@Reducer`/`@Associative` method as
  its `@Ensures` equation at call sites and derives the monoid laws (Phase 130) — both worked through in
  [Relationship to Groovy's other checkers](README.md#relationship-to-groovys-other-checkers);
- scalar instance-field reads (`this.count` / bare `count`) in contracts and bodies.
- **logging calls** (Phase 535) — a call on an slf4j, `java.util.logging`, `System.Logger`, log4j2 or
  commons-logging logger changes nothing the program reads: as a statement, in a loop or after one, in a method a
  caller frames, and in the guarded form Groovy's `@Slf4j` / `@Log` write (`log.isInfoEnabled() ? log.info("…") :
  null`). It is a **trusted** fact about the logging implementation, recorded in the ledger as an external spec, and
  taken only where the logger can't reach the program's state: the arguments are constants, values of an immutable
  type (`String`, numbers, `Boolean`, `Character`), a GString of those, or a `Level` constant; the receiver is a name,
  a property chain or library getters (`getContext().getLog()`); and no class of the unit implements a logger type.
  An object, a `Throwable`, an array or a `Marker` argument (whose `toString()` may run program code) leaves the call
  to the general rules, which skip it loudly. A level check (`isDebugEnabled()`, `isLoggable(Level.FINE)`) is a
  boolean the configuration decides, so unknown: a refutation resting on it names no call. With it, a ternary in
  statement position is an `if`/`else` (only the arm its condition picks runs), and a call typed `boolean` is a
  condition as it stands (the type checker's `(boolean)` cast on it was an untranslatable guard).

The unit of verification is a **method** (static or instance) carrying contracts — the enclosing definition is
*context*, not itself a proof target. The engine models a **class** (instance fields, SSA-tracked across a
mutator's pre/post state, and a class `@Invariant` assumed-on-entry / checked-preserved-on-exit), an **enum**
(a finite uninterpreted sort with a known value-count, for membership / pigeonhole / cardinality — and a null
value that equals no constant, as `null == L.Low` is false in Groovy: a null enum parameter, map key or field is
no constant, Phases 516–522; a nested enum's constant is read through its outer class too, `C.L.A`, and two
enums of one simple name are two sorts whose values are never equal, Phases 523–525), and a
**record** (its components are final fields, so they read like any class field, and a record may carry its own
contracts) — but it does *not* in general verify the definition itself: deconstruction / pattern matching and
generated `equals`/`toString`/`hashCode` aren't modelled, and an `enum` or `record` is understood only through
the fields and finite domain its methods actually touch. A **record's canonical constructor is the exception** —
it is modelled as a one-constructor Z3 datatype, so it **round-trips**: a single-component record (Phase 150)
gives `new R(v).f == v`, and a **multi-component** record (Phase 151, ≥2 final fields — the `TupleN` analogue)
gives `new R(a, b).f`, both by datatype theory; a wrong component refutes. A `result`-typed `new R(…)` with a
contract over `.f` verifies — including through **carrier-typed locals** and the **`+` / `*` operators** when the
record carries an instance `plus` / `multiply` with an `@Ensures` and no `@Requires` (`a + b` is routed to
`a.plus(b)` and discharged via the cross-class instance contract; `*` may return a *different* record type, the
type-changing `Length × Length → Area`). The fullest form is one **dimension-carrying** record —
`Quantity(value, l, m, t)` — whose `multiply` scales the value and composes the `(L, M, T)` exponent vector
(`Quantity(2,[1,0,0]) × Quantity(3,[1,0,0]) == Quantity(6,[2,0,0])`), the whole dimensional algebra in a single
type. A **guarded** operator routes soundly too (Phase 151b): the precondition hook fires for `a + b` and checks
`plus`'s `@Requires` at the site, so a `Quantity` `plus` guarded `@Requires({ l == o.l && … })` makes `a + b`
require matching dimensions — same-dimension addition verifies, a Length-plus-Mass refutes — completing the
algebra (`×`/`/` compose exponents, `+`/`−` require them equal). In-record **conversion/scale** is in too: a
`Length.km(v)` factory scales to SI and the read-out divides back when the divisor terminates (Phases 142c/143).
That precondition-check at the `a + b` site **replays the straight-line prefix**, and the replay models a
carrier-returning contracted call — a factory like `Quantity.km(1)`, or a routed operator — as a fresh
carrier-sorted handle constrained by the callee's `@Ensures` (not havoced to an `Int`). So **factory-built operands feed a guarded operator**: `Quantity.km(1) + Quantity.mile(1)`
proves `2609.344` in metres, the dimension guard firing across the factory boundary (Phase 153). A carrier-returning
call is also a value **in expression position** (Phase 154), so the whole thing collapses to a single fluent
**chain** — `Quantity.km(1).plus(Quantity.mile(1))`, receiver and argument both factory calls — modelled by one
recursive primitive (`carrierValueOf`, minting a fresh carrier handle constrained by the callee's `@Ensures`) wired
into the assume side, the precondition discharge (so the guarded `.plus` stays sound), and the return path. A
**read-out in the same expression** works too (Phase 155): a component read on a chain result —
`Quantity.km(1).plus(Quantity.mile(1)).value` (the bespoke `.to(METRE).getValue()`) — hoists each maximal carrier
call to a temp local so the `.value` becomes an ordinary component read, proving `2609.344` as a `BigDecimal` with
no intermediate locals (composes with decimal arithmetic and a local-RHS read-out). **Units-as-data** composes from
these with no new support (Phase 156): a `Unit(scale, l, m, t)` is itself a record value, `Quantity.of(v, unit)` a
factory reading the unit's fields off the carrier-typed formal, and a metric prefix a `Unit → Unit` factory — so the
literal JSR 385 shape `Quantity.of(1, Unit.kilo(Unit.metre())).plus(Quantity.of(1, Unit.mile())).value == 2609.344`
verifies (a read-out in a *non-SI* named unit divides by a symbolic scale and skips). The `1.km + 1.mile` **DSL**
verifies too, *experimentally* (Phase 157): registered Groovy extension methods build JSR 385 quantities, and the
C₁ reader's curated by-name recogniser was extended to the unit-suffix sugar (`m`/`km`/`mile`/`kg`), the `+`/`-`
operators, and `*` (`multiply`) — soundly tracking the unit, so `(1.km + 1.mile).value == 2609.344` *refutes* (it is
`2.609344` in km), and `(1.km * 1.km).value == 1_000_000` *refutes* (it is one km², value `1`, not the metre² number
— an area the erased `Quantity<?>` can't police). Quantity-to-quantity `==` is in too (Phase 159): a dimension
table (`[L,M,T]` exponent vectors) joins the magnitude layer, so the literal `@Ensures({ result == 1.km })` verifies
soundly — *different* dimensions are never equal (`1.m == 1.kg` throws at runtime; folded to `false`), *equal*
dimensions compare magnitude — and the area-vs-length `Quantity squareKm() { 1.km * 1.km }` refutes on dimension.
**Division and locals** (Phase 160): `/` subtracts the dimension exponents (Length−Time = Speed) and divides
magnitudes, quantity-typed locals are aliased to their RHS, and `s` (seconds) joins the vocabulary — so
`def s = 1.s; def d = 1.m; return d / s` with `@Ensures({ result == 1.m / 1.s })` verifies; a `quantity/quantity` is
a Quantity op (no divide-by-zero obligation), and a non-terminating divisor over a decimal (`1.5.m / 3.s`) skips.
Indriya's number system (Phases 531, 533, measured on 2.2.4) decides what a quantity's value is. An integer-typed
value (Integer, Long, BigInteger) stays an exact rational through every operation: a division multiplies by the
divisor's exact reciprocal, a conversion by an exact factor, and an integral result narrows back to an integer, so
`10 km / 3 · 3` is exactly 10000 m and two rationals compare exactly. A `BigDecimal` value is exact until a
RationalNumber meets it, as 34 significant digits (DECIMAL128): a reciprocal (`1.5 m / 3 · 3` is `1.4999…85`), a
conversion factor (`1.5 m` to miles and back is `1.4999…948`), and the SI round trip a non-SI unit's arithmetic takes
(`1.5 mile + 0 mile` is `1.4999…948`), so a decimal value is modelled only where every such factor reads exactly at 34
digits (the metric prefixes, not the mile, yard, foot or inch). The read-outs follow the runtime type:
`getValue() as BigDecimal` reads a RationalNumber as its 34 digits (`1 m / 3` is `0.333…3`, computed exactly when
closed), while a bare `getValue() == x` on a non-integral RationalNumber is `equals` (it isn't Comparable), false
against any other number, so it skips. Quantity `==` with a decimal side converts the argument into the receiver's
unit and compares a rational at 34 digits (`1.5 mile == 2414.016 m` is false, the reverse true), and skips unless
that is exact. A symbolic integer value (`n km / 3 · 3 == n km`) compares exactly; its non-integral read-out skips.
`METRE_PER_SECOND` is a curated unit (Phase 532: scale 1, Speed), and `q.asType(K)` over a curated kind keeps the
magnitude and unit (indriya checks the kind and returns the quantity itself), so a quotient's `Quantity<?>` reads out
in m/s as `asType(Speed).to(METRE_PER_SECOND)`; a kind mismatch, which throws, or an uncurated kind skips.
A coherent-derived-unit suffix `mps` (Speed, scale 1) lets a contract name a speed directly — `@Ensures({ result ==
1.mps })` over `d / s` verifies — the statically-checkable form, since `1.m/s` referencing the body local is rejected
by `@TypeChecked` first (the contract closure is checked in signature scope, not body scope — upstream, not a verifier gap).
It needs the extension module on the classpath, so it lives in the standalone `examples-dsl` subproject. Still out: a
parameter quantity (unknown unit/dimension), deconstruction / pattern-matching, and generated `equals`/`hashCode`.

Verification also follows the **type hierarchy**: a subclass method is proved against its ancestors' conjoined
class `@Invariant`s, a `super.m(…)` call composes with the parent's contract, an override that redeclares its
contract is checked for **behavioral subtyping** (Liskov — precondition weakened, postcondition strengthened),
and a **trait**'s state and contracted *default methods* are verified on every implementer, against the
implementer's `@Invariant` — worked
through in [Inheritance, traits & behavioral subtyping](examples/miscellaneous.md#inheritance-traits--behavioral-subtyping).
Likewise an **`interface`** method's `@Requires` / `@Ensures` is inherited by every implementer (Phase 123 — the
contract-inheritance walk traverses implemented interfaces, not just the superclass), so an interface-declared
precondition guards the implementer's body and an interface-declared postcondition is checked against it. An interface
method with a body (`default`, `static`, `private`) is verified against its own contract, which groovy-contracts also
checks at runtime from Groovy 6.0.2 (GROOVY-12843; a call to one failed before). Honest
boundaries: each class needs its own `@TypeChecked` (it isn't inherited); a method is verified only against the
contract it *declares* — an inherited `@Ensures` isn't re-checked against an *uncontracted* override
(groovy-contracts still enforces it at runtime); and when a method inherits a contract from *both* a superclass
and an implemented interface, the nearer superclass declaration is used (the two aren't conjoined).

**Dynamic Groovy** is outside the fragment *by construction* — the front door is `@TypeChecked`, so
runtime metaprogramming (metaclass changes, `methodMissing`, categories, dynamic dispatch) is rejected by
the type checker before the encoder sees it, with one deliberate exception (Phase 209): a **statically
visible, same-class `ExpandoMetaClass` registration** — `Integer.metaClass.getFizzBuzz = { … }` or an
operator method `Integer.metaClass.multiply = { String s -> … }` — is typed *and* modelled by the
metaprogramming pack (the registered closure inlined at each use site; a value arm outside the String
sort becomes a sound opaque per-receiver term that refuses to prove claims about it). v1 scope: `Integer`
receivers, single-expression pure closure bodies, one parameter. Everything not backed by a visible
registration stays a compile error — cross-class registrations, runtime-conditional reshaping, and
`methodMissing` included ([examples/metaprogramming.md](examples/metaprogramming.md)).

**External specifications** (Phase 215) extend contracts to code you don't own — JML's `.jml` files in
the project's own dialect: a library class re-declared as an ordinary Groovy *skeleton* (gc annotations,
empty bodies), discovered lazily at `META-INF/groovy-verify/specs/<fqn>.groovy` on the classpath (or a
`VERIFY_SPECS` directory), parsed AST-only. The spec's `@Requires` becomes an obligation at every call
site and its `@Ensures` is assumed for the result — `Math.abs(a)` proves `result >= 0` and refuses the
unguarded `Integer.MIN_VALUE` edge, from a small skeleton. Every registry spec is **trusted** by
definition (nobody proves the JDK's bodies) and its consumption recorded in the **trusted-spec
ledger** (one inventory across in-place spec-only contracts — `woven = false, direct = false` — and
registry consumption, printed beside the harness perf line, linted by DocLint's trusted-inventory
section); `@Pure`-marked spec methods are admitted **into contract
positions** (Phase 218): `@Ensures({ result == Math.abs(a) })` models the call as an uninterpreted
function axiomatised by the spec's own guarded contract — ensures-free specs stay opaque, unspecced
methods stay loud skips, int-like and boolean signatures. Collection-shaped consumption (Phases
225/226): list/array **element contents tie across the call boundary** (so `Collections.binarySearch`'s
sortedness precondition discharges from the caller's own), list-returning callees in assign position
instantiate their `@Ensures` **directly over the assigned local** (`List l = Collections.emptyList()`
carries `l != null && l.size() == 0`), and `Collection`-typed formals alias a named list actual's
size/array/nullity oracles (`Collections.max`'s `coll.every { result >= it }` reaches the caller's
elements). `@ThrowsIf` arms in skeletons are consumed three
ways: at *verification* of the annotated method (both directions of the iff), as *survival facts*
(Phase 222 — an executed call the program moved past did not throw, so no arm condition held;
must-throw direction, valid in both modes), and as *catch-entry facts* (Phase 223 —
`catch (ArithmeticException e)` after `Math.floorDiv(a, b)` knows `b == 0`; the only-when /
JML-`signals` direction, gated on fully `exhaustive` matching arms, every try-block call being
arm-characterised, no native source of the caught type, and prefix-independent conditions).
Catch-reachability leans on one documented convention: a registry skeleton's arm types are read as
its complete throw-type story — the implicit `signals_only` of an external spec, true of every
shipped skeleton and rung-monitored. User-method arm-sets make no such type claim. And no `@ThrowsIf`
claim, however `exhaustive`, reasons about VM resource conditions — an `OutOfMemoryError` or
`StackOverflowError` is outside contract semantics entirely (the model has no resource limits;
`@Decreases` termination reasoning is a separate mechanism), and the rung never judges a
`VirtualMachineError` against the arms. Instance-method
specs are consumed too (Phase 220), under the receiver-independence rule: an instance contract may
state facts about `result` and the arguments only — the `java.time` value-getter ranges are the debut
(`t.getHour()` is `0..23` wherever it flows); receiver-*state* ensures land in Phase 221:
`s.indexOf(c)` carries `result >= -1 && result < length()` with `length()` substituted onto the actual
receiver — the indexOf-then-charAt idiom proves its bounds from the registry fact plus the found-check.

Beyond `@Requires`, a method-entry precondition can also come from a **Jakarta / `javax.validation` constraint** on
a parameter or field — `@Positive` / `@PositiveOrZero` / `@Negative` / `@NegativeOrZero` / `@Min(n)` / `@Max(n)` on
`int` / `long`, and `@Size(min, max)` / `@NotEmpty` on an array / `List` / `String` — read as the obvious bound and
assumed like a precondition (matched by fully-qualified name, so no dependency on the validation API; `@NotEmpty`
also implies non-null, `@Size` does not; a contradictory pair is flagged vacuous). So an annotation written for
runtime validation also discharges the compile-time obligation (Phase 145). *Out of this slice:* `Set`/`Map`
`@Size`, `@DecimalMin`/`@DecimalMax`, and call-site enforcement of the constraint (it's assumed, like `@NonNull`).

In the same vein, a **`@NonNull`-style annotation** (the NullChecker / Checker Framework / JSR-305 vocabulary —
`@NonNull` / `@NotNull` / `@Nonnull`, matched by *simple* name) on a reference parameter or field is read as a
`!= null` precondition, assumed in the body the same way `@Requires({ x != null })` would be — so `@NonNull String s`
discharges `s.length()` and `@NonNull Function g` discharges `g.apply(x)`, with NullChecker still enforcing it at
call sites (Phase 146). It does not replace `@Requires`, which additionally emits a GContracts *runtime* check.

For method bodies: straight-line code, `if`/`else`, locals and instance fields (re-assignable,
tracked in SSA so a mutator's pre/post state differ), compound assignment (`+= -= *= /= %=`, and since Phase 354 `**=`, the shift and the bitwise compounds — also inside a pure helper) and pre/post
`++`/`--` both as statements and **in expression position** (`x = i++` / `x = ++i` / `a[i++] = v` /
`x = a[i++]` — the side-effecting inc/dec is hoisted to its old/new value plus the increment, so the array-fill
loop `while (i < n) a[i++] = 0` verifies and an out-of-bounds `a[i++]` refutes; Phases 85/86), multiple
assignment — both the declaration `def (a, b) = [1, 2]` and the bare parallel **swap** `(a, b) = [b, a]`
(the right-hand side is snapshotted before any target is written; Phases 79 / 90), and annotated
loops — `while`, `do … while` (Phase 88), a classic `for (init; cond; update)`, `for (x in xs)` over a named
collection, `for (i in lo..<hi)` / `lo..hi` and `(lo..<hi).each { i -> … }` over a range (Phase 345: a counting
loop with `i` itself the counter, so an `@Invariant` over `i` is a loop-head invariant; establishment checks the
range runs forwards, below), `xs.each { x -> … }` / `xs.each { … it … }` (Phase 161, modelled as that same for-in — the explicit
element param *or* the implicit `it`), or `xs.eachWithIndex { x, i -> … }` (the closure's second param becomes the
loop's *user-named* index, with `x = xs[i]`), all desugaring to the same machinery (Phases 59 & 63; the for-in's
index is synthesised and hidden — except for `eachWithIndex`, where the developer named it — and the loop variable
keeps its name). Each loop gets its own establishment, preservation and `@Decreases`, and is summarised as havoc
of what it writes + `inv ∧ ¬guard` wherever later code sees it.

- **Where a loop may sit.** Loops may follow one another (Phase 207); a later loop keeps every earlier loop's exit
  fact over state it leaves alone (Phase 319, as in Dafny) and must restate only a fact over state it writes, the
  OpenJML `maintaining` discipline. A loop body may hold nested loops, any number in sequence (Phases 91/330),
  and the outer loop's summary havocs everything they write — scalars, array contents, fields and collections
  (Phases 338/340); a nested loop is checked under the outer invariant and guard conjuncts nothing on the way
  writes, and the outer loop's frame facts (Phase 336). A loop may sit in a branch of a top-level `if` — the method
  is verified once per branch, with its condition assumed (Phase 334) — or in a branch of a loop body, where it
  gets the nested-loop checks along its path (Phase 335); what a branch assumes, a nested loop's summary or an
  `assert`, holds only on that branch's path (Phase 344). Nesting goes to any depth, each loop checked against
  the one around it (Phase 397). *Loud skips:* a nested do-while that itself holds loops, an unannotated nested
  loop, and a branch condition that writes (`x++`).
- **Leaving early.** A loop may leave by `return` (Phases 49/49b/49c; from a nested loop, Phase 109; in any of
  several sequential loops or between them, Phase 329) or by an unlabelled **`break`** under any nesting of `if`s
  and blocks, in a top-level or nested loop (Phases 312/324/326/339). The code after the loop is checked from
  each `break` as well as the natural exit, a nested loop's summary carries each break's exit state, and the
  breaking iteration needn't preserve the invariant or decrease the variant; an earlier sequential loop that
  breaks keeps the invariant conjuncts over state nothing before its breaks writes, but not its negated guard. An
  unlabelled **`continue`** at any depth of `if`s (Phases 324/325/327) jumps to the loop head: the continuing
  iteration must preserve the invariant (a `for` loop's update still runs), as in Dafny. A `return` inside a
  `.each` / `.eachWithIndex` closure only ends that element, so a bare one, or one of a constant or variable, is
  that `continue` (Phase 328). An exit may come before a nested loop: a flagged `continue` or `break` puts the loop
  in a branch, and a top-level exit before it is not taken on the way in (Phase 344). *Loud skips:* a labelled
  `break` or `continue`; a `break`/`continue` under a `try`/`switch`; a buried `break` beside a `return` in a
  non-tail `if`; any other `.each` return, or one in a nested loop.
- **What a loop changes and keeps.** A loop body may assign locals and `this.f`, store into arrays, `put` into a
  map, `set` and `add` (or `<<`) list elements, and `add`/`remove`/`<<` set elements, which update membership and
  cardinality (Phases 340–342; a set's `clear` skips loudly). What the loop can't change is **framed**, as in
  Dafny (Phase 318): a local the prefix assigns and the loop never writes keeps that value at the loop head, in
  the body and after the loop (`int n = len - str.length()` needs no invariant restating it), and an allocation
  the loop only stores into keeps `x != null`, plus `x.length` for an array. A list's size, an array's contents,
  anything the loop or a closure reassigns, and every fact when the loop's writes can't be bounded are not
  framed. `@Requires` describes the entry state: inside a loop and after it, only the conjuncts nothing written
  so far can have changed are assumed (a never-reassigned value parameter's, a parameter's nullness, an array's
  length; Phase 343). A for-in / `.each` carries an auto **bounds invariant** (`0 <= idx <= size`) and a
  `size - idx` **variant**, so a body asserting a **per-element property** (or reading bounded slots) verifies
  with no hand-written `@Invariant` — only an *accumulating* body needs one, and since a statement-level
  `@Invariant` is a Groovy parse error on a `.each` call, such a body **loud-skips** (honest, not silently
  passed).

A `do … while` is `B; while (G) B` — its body runs once
unconditionally, so the invariant is checked *after* that first iteration, not at entry (modelling it as a
plain `while` was silently unsound — a false invariant established pre-body could prove a wrong spec). An
explicit **`throw`** ends its path — a postcondition is vacuous on a non-returning path (groovy-contracts
checks `@Ensures` only on normal completion), so the ubiquitous guard-throw prologue
(`if (bad) throw new IllegalArgumentException(...)`) verifies with the guard's negation as a path fact — and
**`try`/`catch` (no `finally`)** forks like an `if`: the happy path is walked exactly, while each handler is a
separate path entered with every try-assigned local **havocked** (the try may have executed any prefix before
throwing, so the handler provably relies on nothing the try wrote; a rethrowing handler contributes no path at
all). Heap mutation inside a `try` (array/field stores, call statements) can't be framed per-name at catch
entry and loud-skips, as does `finally` (Phase 192). An **implicit obligation whose exception the handler
covers** (`try { Integer.parseInt(s) } catch (NumberFormatException e) { … }`) is suppressed — the throw is
defined behaviour, landing on the modelled catch path — via a curated type table (exact types, their JDK
supertypes, `RuntimeException`/`Exception`/`Throwable`); a wrong-type handler, a handler-body obligation, or
the same expression outside the try still refutes (Phase 193). A **`shouldFail(E) { … }` block**
(the groovy-test idiom) is a provable *ground exceptional claim* (Phase 212): a same-class call with
constant arguments is inlined and closed-evaluated, and the claim verifies (the path provably throws
`E` or a subtype), refutes (completes normally / wrong type — with the concrete reason), or loud-skips
when non-closed — groovy-test still checks it at runtime. The UNIVERSAL form is
**`groovy.contracts.ThrowsIf`** — upstream since GROOVY-12135, consumed directly (Phase 224 retired
the in-tree prototype): `@Repeatable` arms of `@ThrowsIf(value = { x == null }, exception = E)`, the
method throwing (a subtype of) `E` *exactly when* the condition holds at entry. Per-arm modes, in the
upstream spelling: **woven** (default — groovy-contracts generates the entry guard itself, so
must-throw holds *by construction* and the verifier proves only the only-when direction over the
body), **woven = false** (the body implements it — hand-written or `Objects.requireNonNull`, which
the checker models — and the full iff is proved with concrete witnesses), and
**woven = false, direct = false** (specification-only for third-party throws — the old `trusted`:
not woven, not proved, not warned; vacuity-checked and rung-monitored). Bare gc-style condition
closures are normalised pre-STC (so the rung can bind them by parameter name); unmodelled calls
loud-skip; loops stay outside the v1 fragment. The runtime rung is
repeatable-aware and counts a declared throw justified by some arm as a positive cross-validation. Across method boundaries: a callee's `@Ensures` is assumed at its call site — including a **tuple-returning**
call bound to a local, whose slots then carry the callee's postcondition into the caller's body
(`Tuple2 r = f(a); … r.v1 …`; Phase 113), and a **non-Int-returning call in return position** (the hoist
local is minted in the callee's return sort, so a String-returning recursion — the functional leftpad —
carries its `@Ensures` as the induction hypothesis; Phase 206) — a method-level
`@Decreases` lets the method's own `@Ensures` be assumed at a recursive call (proof by induction — and a
`void` lemma proven once then applied by calling it), and a call is **framed by what it may write** (Phase 347):
a declared `@Modifies` wins (it is frame-checked, so trusting it is sound; `@Modifies({ [] })` declares that nothing
is written; a declaration whose body the check can't bound is reported, naming the construct — Phase 348),
a callee with a body and no `@Modifies` has its frame inferred from the body — the fields it assigns,
the parameters it stores into or mutates (`xs << v` included, Phase 349), transitively through same-class calls —
and a body whose writes can't be bounded makes the call skip loudly. A location the body may RESIZE (an append,
`add`, `clear`, an unknown method on it) loses its size at the call too; an element store, an in-place `sort` and a
registry spec keep it, and an array's length never changes. The caller havocs exactly that frame, in straight-line
code, inside expressions and in loop bodies, while `old.x` snapshots pre-state field and array contents (and a
resized location's size); a contract-free method is a pure
function only when its frame is empty (so is a contracted `@Pure` one, where its `@Requires` holds: Phase 558). A bodiless callee (a registry skeleton, an interface method) keeps the
trusted reading "writes nothing" unless it declares otherwise. A call on a class-typed parameter (`c.bump()`) is
framed the same way onto the receiver's fields, its `@Ensures` assumed under the receiver and the receiver's
invariants re-assumed (Phase 350), and likewise on an object field or a local holding one; any other explicit receiver
whose callee writes or reads its fields is loud, and a static on another class writes only its own statics (Phase
351). A write through the parameter owes its class invariant at the exit (Phases 432–434, 503), and a call on one
of its fields that isn't a known read — or a field handed to a method, static or constructor that may write it —
counts as a write of the field (Phases 519–520), so an invariant over it is re-proved, not assumed. A class-level
`@Invariant` on a mutable object is **assumed on entry and checked preserved on exit** of every method, so a
data structure verifies as a unit — a mutator that breaks it refutes (Phases 45 / 107, the ring buffer). When the
solver returns *UNKNOWN* on a
postcondition (a quantifier/recurrence-axiom timeout), a bounded property-based pass runs the
executable contract over a small grid of integer inputs and reports any concrete failing input as a
best-effort `fails on:` repro (Phase 62). See `Encoder` and the roadmap for the exact boundaries.

Groovy 6's **concurrency sugar** has its own fragment, structural as well as value-level (the SEQ/PAR
ladder — full treatment in [the concurrency gallery](examples/concurrency.md), [the
Kerridge gallery](examples/kerridge.md), and the per-phase [CAPABILITIES](CAPABILITIES.md) rows). The
value model: a *safe* `async { e }` reads out as `e` (gathers as the value list, racing combinators as a
nondeterministic choice), a `DataflowVariable` as a write-once scalar, and an `AsyncChannel` as the
sequence its producer sends — one-shot traffic as a bounded FIFO (the k-th receive is the k-th send);
a specified unit-counter producer loop as a **stream** (the channel is the list the loop builds, literal,
symbolic, or infinite — a `while (true)` process is certified for safety and, under weak fairness, for
liveness); consumer and stage loops reading element k; `for (v in c)` drains ending at the close; loops
that answer each other (client–server pairs, rings, fair servers) by **rely/guarantee** over append-stable
facts, with the histories nameable in an `@Invariant` as the `c.taken` / `c.sent` ghosts, terminating
members held to their static totals, and a partner's drain read as the counter loop it is; an ALT
(`ChannelSelect`) as a choice among ready branches, modelled with the selection semantics of the runtime
that hosts the checker (priority and re-sent losers before Groovy 6.0.0-beta-4; the claim-based select
with a held `fair()` / `random()` from GROOVY-12320 on), guarded replies as conditional streams. The
structural rules are checked on top, not assumed: task/window interference (240); one live process per
channel end, `BroadcastChannel.subscribe()` the sanctioned fan-out (241); Bean Validation element bounds
as the channel's contract (242); wait-for **well-foundedness** — one-shot networks as a DAG, looping
networks per iteration index — with a cycle, an unsatisfiable receive, or an iteration over a
never-closed channel a named error (243, 245, 255), and the close an iteration waits for required to be
*reached*: a producer that can throw before it withholds the certificate unless a `finally` or a twinned
`catch` closes it too (313); `java.util.concurrent.Phaser` barriers with a literal party count, each process's
sync count checked against every other's (a round that can never fill is refuted, a sync in an `if` / loop /
closure skips loudly, and a literal-bounded loop is counted by unrolling), with the enroll / resign discipline
of dynamic enrolment (277, 278, 315, 316), and a barrier transparent to the value model (317); `@Guarantee` proved (244); starvation hazards and
per-client liveness decided by the selection policy's own arithmetic, quantitative bounds as claims
(`@ServedWithin`, `@DeliveredWithin` — head-of-line service, queueing loudly not claimed); and a
`@Protocol` session type (a Groovy closure, or text) projected onto each role and enforced by
conformance, `par` interleaving independent sub-sessions and a mixed choice held to one initiator.

**Actors** are the other half of `groovy.concurrent`, and their fragment is structural rather than
value-level: what is modelled is the message ORDER, not the payload. An `Actor` is a monitor whose mutual
exclusion comes from processing one message at a time, so a class `@Invariant` is checked preserved by each
handler with no lock annotation. On top of that the behaviours themselves are read — the handler, every
`become` target, the `onError` recovery edge — as a graph whose arms are `if (m == LIT)` branches, which
makes the message sequence checkable against a `@Protocol` role the actor plays: what it must take, what a
stash defers and when it must be replayed, and the REPLY a `sendAndGet` is completed with. The runtime's own
rules are measured, not assumed — a bounded mailbox blocks or drops by its policy, a stash returns only
through `unstashAll()`, a timer fires into whichever behaviour is current rather than the one that armed it,
and an `onError` observes an error without rescuing the reply. The actor may be a local of the method or a
field of the class (initialiser, constructor, `static` block). *Out:* the payload of a message beyond a
literal label, an actor whose behaviours are not all visible (an opaque `become` target, a context handed
on), and anything that would need two competing definitions of the same actor resolved by guessing.

*Out, and said so:* queueing delay (arrival rates); a barrier sync, channel op or drain inside a
parallel-collection callback (`eachParallel` and the other `*Parallel` methods, or a `@Parallel` loop), whose
callbacks are pool tasks rather than processes, so weak fairness doesn't hold (314, GROOVY-12457); and the
scheduler, the JMM, and atomicity, which stay with the runtime rungs in [CONCURRENCY.md](CONCURRENCY.md). (Racing arbitration was on this list while
output guards were only proposed upstream; GROOVY-12323 landed the arbitrated select, so a racing mixed
choice is now certified where the runtime carries it and refused with the exact missing piece otherwise.)
