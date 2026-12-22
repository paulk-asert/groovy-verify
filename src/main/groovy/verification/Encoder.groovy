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
package verification

import groovy.transform.CompileStatic
import org.apache.groovy.ast.tools.ExpressionUtils
import org.codehaus.groovy.ast.ClassHelper
import org.codehaus.groovy.ast.CodeVisitorSupport
import org.codehaus.groovy.ast.ClassNode
import org.codehaus.groovy.ast.FieldNode
import org.codehaus.groovy.ast.AnnotationNode
import org.codehaus.groovy.ast.MethodNode
import org.codehaus.groovy.ast.ModuleNode
import org.codehaus.groovy.ast.Parameter
import org.codehaus.groovy.ast.expr.ArgumentListExpression
import org.codehaus.groovy.ast.expr.ArrayExpression
import org.codehaus.groovy.ast.expr.BinaryExpression
import org.codehaus.groovy.ast.expr.BooleanExpression
import org.codehaus.groovy.ast.expr.CastExpression
import org.codehaus.groovy.ast.expr.EmptyExpression
import org.codehaus.groovy.ast.expr.ListExpression
import org.codehaus.groovy.ast.expr.MapEntryExpression
import org.codehaus.groovy.ast.expr.MapExpression
import org.codehaus.groovy.ast.expr.ClassExpression
import org.codehaus.groovy.ast.expr.ClosureExpression
import org.codehaus.groovy.ast.expr.ConstantExpression
import org.codehaus.groovy.ast.expr.ConstructorCallExpression
import org.codehaus.groovy.ast.expr.DeclarationExpression
import org.codehaus.groovy.ast.expr.AttributeExpression
import org.codehaus.groovy.ast.expr.Expression
import org.codehaus.groovy.ast.expr.GStringExpression
import org.codehaus.groovy.ast.expr.MethodCall
import org.codehaus.groovy.ast.expr.MethodCallExpression
import org.codehaus.groovy.ast.expr.BitwiseNegationExpression
import org.codehaus.groovy.ast.expr.NotExpression
import org.codehaus.groovy.ast.expr.PostfixExpression
import org.codehaus.groovy.ast.expr.PrefixExpression
import org.codehaus.groovy.ast.expr.PropertyExpression
import org.codehaus.groovy.ast.expr.RangeExpression
import org.codehaus.groovy.ast.expr.StaticMethodCallExpression
import org.codehaus.groovy.ast.expr.ElvisOperatorExpression
import org.codehaus.groovy.ast.expr.TernaryExpression
import org.codehaus.groovy.ast.expr.TupleExpression
import org.codehaus.groovy.ast.expr.SpreadExpression
import org.codehaus.groovy.ast.expr.SpreadMapExpression
import org.codehaus.groovy.ast.expr.UnaryMinusExpression
import org.codehaus.groovy.ast.expr.UnaryPlusExpression
import org.codehaus.groovy.ast.expr.VariableExpression
import org.codehaus.groovy.ast.stmt.BlockStatement
import org.codehaus.groovy.ast.stmt.CaseStatement
import org.codehaus.groovy.ast.stmt.EmptyStatement
import org.codehaus.groovy.ast.stmt.ExpressionStatement
import org.codehaus.groovy.ast.stmt.ReturnStatement
import org.codehaus.groovy.ast.stmt.Statement
import org.codehaus.groovy.ast.stmt.BreakStatement
import org.codehaus.groovy.ast.stmt.SwitchStatement
import org.codehaus.groovy.ast.stmt.YieldStatement
import org.codehaus.groovy.ast.expr.SwitchExpression
import org.codehaus.groovy.syntax.Token
import org.codehaus.groovy.syntax.Types

/**
 * Translates the supported fragment of Groovy expressions into SMT
 * via {@link SmtSession}. Returns {@code null} for anything outside
 * the fragment — the caller treats that as "skipped: outside
 * fragment" and emits a warning rather than passing silently.
 *
 * Supported:
 *   - integer literals
 *   - variable references (declared on demand as integer constants)
 *   - unary +/-
 *   - binary +, -, * (multiplication only if at least one side is
 *     a literal; pure NIA is a documented non-goal of v1)
 *   - comparisons ==, !=, <, <=, >, >=
 *   - boolean &&, ||, !
 *   - collection/array size: {@code xs.size()}, {@code xs.length},
 *     {@code xs.isEmpty()} via a {@link #sizeOf size oracle} (an integer
 *     constant {@code <name>.size >= 0} shared with the array-bounds checks)
 *   - nullity: {@code x == null} / {@code x != null} via a {@link #nullityOf
 *     nullity oracle} (a boolean "is null" flag per reference)
 *   - {@code x.equals(y)} as a synonym for {@code x == y}
 *   - {@code xs.contains(y)} as precise membership over the modelled contents
 *   - finite {@code Set<Integer>} membership ({@code x in s}, {@code s.contains(x)}),
 *     mutation ({@code s.add(x)}/{@code s.remove(x)}) and cardinality ({@code s.size()}):
 *     a set is a characteristic {@code Array Int -> Int}, and {@code size()} carries a
 *     per-mutation update law (see {@link #cardOf}); set names are supplied by the checker
 *   - finite {@code Map<Integer,Integer>}: value lookup ({@code m[k]}, {@code m.get(k)}),
 *     key membership ({@code k in m}, {@code m.containsKey(k)}) and size ({@code m.size()}) —
 *     a value array plus a key-set (so size and its law come from the set machinery above)
 *

 * Not supported (yet, deliberately):
 *   - the *value* of an indexed access {@code arr[i]} or a quotient
 *     {@code a / b} (only their safety side-conditions are checked, in
 *     {@link VerifyChecker}); array contents are not modelled
 *   - bitwise ops, shifts
 *   - quantifiers
 */
@CompileStatic
class Encoder implements TheoryApi {

    final SmtSession session

    /** Phase 232 — pack-axiom attribution for VERIFY_EXPLAIN: the pack currently dispatched to (its
     *  {@code name()}), the last {@code axiomsOnce} key it opened, and the attributing session wrapper
     *  handed out through {@link #getSession} while a pack is on-stack. Encoder-internal code reads the
     *  {@code session} FIELD directly, so only pack-issued assertions are labelled. */
    String explainPackName
    String explainLastAxiomKey
    private SmtSession attributingSession

    @Override
    SmtSession getSession() {
        if (Reporter.EXPLAIN && explainPackName != null) {
            if (attributingSession == null) attributingSession = new PackAttributingSession(this, session)
            return attributingSession
        }
        session
    }

    /** Phase 232 — a delegating session that labels every pack-issued assertion with its provenance
     *  ({@code pack <name> axiom (<axiomsOnce key>)}), so the explain read-out's ablation can report a
     *  pack axiom as load-bearing exactly like an authored clause. Only ever handed out when
     *  {@code VERIFY_EXPLAIN} is on and a pack is dispatching. */
    @CompileStatic
    static class PackAttributingSession implements SmtSession {
        @Delegate SmtSession target
        private final Encoder owner
        PackAttributingSession(Encoder owner, SmtSession target) { this.owner = owner; this.target = target }
        @Override
        void assertExpr(Object boolExpr) {
            target.assertExpr(boolExpr)
            String key = owner.explainLastAxiomKey
            target.explainNoteFact("pack ${owner.explainPackName} axiom${key ? ' (' + key + ')' : ''}".toString(), boolExpr)
        }
    }
    /** Variable name in source scope -> SMT handle. */
    private final Map<String, Object> env = [:]
    /**
     * Phase 75 — stream-{@code every} call nodes (by identity) sitting in <em>positive</em> polarity of
     * the proof goal currently being translated (set by {@link #translateGoal}). The unbounded-stream
     * induction encoding ({@code base ∧ step}) is only <em>sound</em> when proven, not when assumed, so
     * it fires only for nodes in this set; elsewhere an unbounded stream {@code every} skips loudly.
     */
    private final Set<Expression> goalPositiveEvery =
        Collections.newSetFromMap(new IdentityHashMap<Expression, Boolean>())
    /** Max element count for the bounded-unroll path; a larger / symbolic limit takes the induction path. */
    private static final int STREAM_UNROLL_CAP = 256
    /** Cache of size-oracle constants, keyed by their SMT name. */
    private final Map<String, Object> sizeEnv = [:]
    /** Cache of nullity-oracle booleans, keyed by reference name. */
    private final Map<String, Object> nullEnv = [:]
    /** Cache of array-content handles ({@code Array Int -> Int}), keyed by source name. */
    private final Map<String, Object> arrEnv = [:]
    /** Cache of set handles (characteristic {@code Array Int -> Int}), keyed by source name / {@code old$name}. */
    private final Map<String, Object> setEnv = [:]
    /**
     * Source-level names known to be {@code java.util.Set}-typed (params/fields), each mapped to its
     * declared element type (Phase 27). Membership/size/{@code contains} on these names lower to set
     * semantics rather than the list/array oracles — the one place the otherwise shape-based encoder
     * needs a type hint, because set operations are syntactically indistinguishable from list ones.
     * The element type drives non-Int sort routing: a {@code Set<String>}'s element constants live in
     * an uninterpreted Z3 {@code String!Sort}, a {@code Set<Integer>}'s in {@code Int} (the default).
     */
    private final Map<String, ClassNode> setElementTypes
    /**
     * Source-level names known to be {@code java.util.Map}-typed, each mapped to its declared
     * {@code [keyType, valueType]} pair (Phase 27). A map is modelled as a value array (its contents,
     * {@code m[k]}) <em>plus</em> a key-set (a characteristic array, giving {@code m.containsKey}/
     * {@code m.size()} and the cardinality law) — so it builds directly on the set machinery.
     */
    private final Map<String, ClassNode[]> mapTypes
    /**
     * Phase 36 — for each {@code Map<K, Set<V>>} param/field, the inner {@code Set}'s element type
     * {@code V}. The map's value sort routes through {@link SmtSession#arraySort} to the
     * characteristic-array sort {@code Array<V, Int>}, so {@code m[k]} reads as an array term the
     * encoder lowers downstream membership/{@code containsAll} through.
     */
    private final Map<String, ClassNode> nestedSetValueTypes
    /**
     * Phase 41 — every {@link java.util.List}-typed parameter/field, regardless of element type.
     * The {@code .count(v)} dispatch routes List receivers through bounded count
     * {@code bcount(arr, v, 0, sizeOf)}; arrays keep the unbounded {@link SmtSession#count}.
     */
    private final Set<String> listNames
    /**
     * Source-level names known to be {@code java.util.List}-typed, each mapped to its declared
     * element type (Phase 27). The encoder defaults Lists to Int-element when no type hint is supplied
     * (today's behaviour), so this map is populated only for non-Int element domains.
     */
    private final Map<String, ClassNode> listElementTypes
    /**
     * Non-Int scalar parameter/field names (Phase 27 step 9). A {@code String s} parameter looked up
     * via {@link #varFor} dispatches to {@link #varForOfSort} on the declared sort here, so
     * {@code s == "admin"} translates as {@code (String!Sort eq String!Sort)} rather than the
     * sort-mismatched {@code (Int eq String!Sort)}.
     */
    private final Map<String, ClassNode> scalarTypes
    /**
     * Phase 28 — same-module enum classes, mapped from simple name (and inner-class-stripped
     * name) to value count. Used by {@link #enumValuesCountFor} to fold a
     * {@code Color.values().length} (or {@code .size()}) re-parsed-contract expression to the
     * literal constant count when the receiver appears as an unresolved {@link VariableExpression}.
     * The post-resolution {@link ClassExpression} shape doesn't need this map — the count comes
     * from walking the type's fields directly.
     */
    private final Map<String, Integer> enumDomainSizes
    private final Set<String> ambiguousEnumNames   // Phase 524 — simple names two of the module's enums share
    /**
     * Phase 38b — local variables bound to a recognised immutable-container factory: {@code xs}
     * after {@code xs = List.of(1, 2, 3)} (or {@code [1, 2, 3]} / {@code Map.of(…)} / {@code Set.of(…)}).
     * The Assign-step handler in {@link VerifyChecker} calls {@link #tryRecordFactoryAssign} on
     * each declaration before falling through to the int-SSA path, so subsequent receiver lookups
     * by {@link #factoryContainerFor} resolve the local to its recorded factory and the same
     * peephole folds (.size, .contains, .get(literal_i), …) apply across the variable boundary.
     * Per-session — fresh on each new {@link Encoder} — which matches the body-replay rhythm.
     */
    private final Map<String, FactoryContainer> localFactories = new LinkedHashMap<String, FactoryContainer>()
    /**
     * Phase 31 — side-effect populated by {@link #translateSetsBounded}: when the user writes
     * {@code Sets.boundedBy(t, n)} for an Int-element set, the translator records {@code t}'s set key
     * → {@code n}'s Z3 handle here. Then a later {@code s.containsAll(t)} translation on Int sets
     * consults this map to bound the universal {@code ∀i. 0<=i<n ⟹ (i ∈ t ⟹ i ∈ s)}. Without a
     * registered bound, Int subset skips honestly (the universal would be unbounded — the
     * trigger-cliff non-goal).
     */
    private final Map<String, Object> intSubsetBounds = new LinkedHashMap<String, Object>()
    /**
     * A variable name → the pack-domain *expression* it was bound from (e.g. {@code result} → a
     * Quantity-returning method's {@code 1.km * 1.km}). A pack-domain value has no scalar Z3 handle, so
     * the checker registers this alias — gated on a pack's {@code claimsValueSource} — and the pack's
     * readers resolve the name back to its construction via {@link TheoryApi#sourceAlias} (Phase 151/188).
     */
    private final Map<String, Expression> sourceAliases = new LinkedHashMap<String, Expression>()
    /**
     * Phase 153 — Groovy 6 async/await. A local name → the value-expression of the `async { e }` it was bound from.
     * `async { e }` lowers (at parse time) to {@code AsyncSupport.async({ e })}, and `await x` to
     * {@code AsyncSupport.await(x)}. A *safe* async closure — one that returns a pure value (the discipline the
     * Groovy async docs prescribe) — is observationally just its value, driven synchronously, so a later `await fa`
     * reads out `e`. This proves the functional contract while *assuming* the structural (scheduling) half — the same
     * posture as the lock/agent examples. A closure that mutates shared state is the unsafe/structural case and skips.
     */
    private final Map<String, Expression> asyncSource = new LinkedHashMap<String, Expression>()
    /** Set handles whose {@code card >= 0} has already been asserted (mint-once, like the size oracle). */
    private final Set<Object> cardConstrained = new HashSet<Object>()
    /**
     * While translating a quantifier body, the {@code (select arr i)} terms are
     * collected here to serve as the quantifier's instantiation triggers; null
     * outside a quantifier.
     */
    private List<Object> triggerSink = null
    /** Counter for minting unique bound-variable names across nested/multiple quantifiers. */
    private int quantCounter = 0

    /**
     * Phase 45 — receiver-qualified field translation context. While translating a contract
     * expression on behalf of a foreign receiver (e.g. assuming {@code b}'s class invariants
     * after a call), bare {@code field} references that name a field of the receiver's class
     * are rewritten to {@code recv$field} entities. Empty context (the default) is the normal
     * "this-class" translation regime: bare {@code field} means {@code this.field}.
     */
    private String receiverPrefix = null
    private Set<String> receiverFields = Collections.<String>emptySet()

    /**
     * Phase 496 — under a receiver context, a name rooted at a receiver field is the receiver's ({@code xs} →
     * {@code b$xs}, {@code xs$nullElem} → {@code b$xs$nullElem}), for every oracle: only {@link #varFor} mapped it, so a
     * foreign invariant's {@code xs != null} (its nullity, size, elements) read the CALLER's own {@code xs}. The
     * body's {@code b.xs} is {@code b$xs} too (Phase 413's receiver arrays). Otherwise the name itself.
     */
    private String scoped(String name) {
        if (receiverPrefix == null || name == null || receiverFields.isEmpty()) return name
        int cut = name.indexOf('$')
        String base = cut < 0 ? name : name.substring(0, cut)
        receiverFields.contains(base) ? receiverPrefix + '$' + name : name
    }
    /**
     * Phase 45 — class-typed (object) parameter names visible to the current method, each
     * paired with its declared {@link ClassNode}. Lets {@code b.field} on a known-class
     * receiver translate to a receiver-qualified entity {@code b$field}, distinct from any
     * same-named field of the declaring class. Sound only under the no-aliasing assumption
     * the project takes as a non-goal.
     */
    private final Map<String, ClassNode> objectParams
    private final Map<String, String> objectAliases
    /**
     * Phase 80 — tuple-typed parameters/fields ({@code Tuple2<Integer,String> t}), name → the {@code TupleN}
     * {@link ClassNode}. Unlike a constructed/returned tuple (a factory container with known slot
     * expressions), a tuple parameter's slots are the caller's values, so {@code t.vN}/{@code t[k]} mint a
     * fresh typed entity {@code t$vN} in the slot's sort (the slot type from the generic arguments).
     */
    private final Map<String, ClassNode> tupleParams
    /**
     * Phase 116 — equational *combiner* registry: a same-unit method `f(a, b)` with no `@Requires` and an
     * `@Ensures({ result == E(a, b) })` (a monoid/semigroup combiner). Keyed `name/arity` → `[formalNames, E]`.
     * A call `f(x, y)` is translated as `E[a:=x, b:=y]`, so a reduction `acc = f(acc, x)` matches the inline
     * sum/product/extremum patterns. Sound: `f`'s `@Ensures` is verified when `f` is checked, no `@Requires`.
     */
    private final Map<String, Object[]> combiners

    /** Phase B — wrapper-carrier types in scope: simple name → resolved {@link ClassNode}. A single-field
     *  immutable {@code @Monadic} carrier is modelled as a one-constructor datatype (see {@link #wrapperContentField}). */
    private final Map<String, ClassNode> carrierTypes

    /** Phase C — declared return type of a {@code Function}-typed parameter (its second generic), so {@code
     *  f.apply(x)} can range over the right sort (e.g. a bind function returns the carrier). */
    private final Map<String, ClassNode> functionReturnTypes
    private final Map<String, ClassNode> biFunctionReturnTypes

    /** Phase 185 — call-site function aliasing: a Function-typed FORMAL name → the ACTUAL argument's
     *  name. Registered by the checker when discharging a callee @Requires / assuming a callee @Ensures
     *  with a named Function actual, so the contract's `g.apply(x)` mints the CALLER's `apply$csAF`
     *  symbol. This is the lemma-reuse (α-renaming) bridge: a Function formal has no scalar handle to
     *  equate across the call boundary — the UF symbol IS its identity — so without the alias, only
     *  same-named formals lined up with the caller's facts (the Phase-175 aligned-names footgun). */
    private final Map<String, String> functionAliases = new HashMap<String, String>()

    /** Register a formal→actual function alias for this encoder's (per-VC) translations. */
    void aliasFunction(String formal, String actual) {
        if (formal != null && actual != null) functionAliases.put(formal, actual)
    }

    /** Resolve a name through the call-site function aliases (identity when unaliased). */
    private String fnName(String n) { functionAliases.getOrDefault(n, n) }

    /** Optional pure-function evaluator/unfolder (Phase 8a); null disables both. */
    private final PureEvaluator pureEvaluator
    /** Phase 401 — a contracted call's value inside a pure helper's body (VerifyChecker binds it by the callee's
     *  @Ensures), or null; and how deep the translation is in such bodies. */
    Closure<Object> contractedValue = null
    private int pureBodyDepth = 0
    /** Phase 454 — is the translation inside a pure helper's body (where {@link #contractedValue} also applies)? */
    boolean inPureBody() { pureBodyDepth > 0 }
    /**
     * Per-*term* unfolding depth for the defining-equation expansion (Phase 8a). A {@code f#(args)} term
     * asserts its equation and unfolds its body's recursive calls to {@code depth - 1}, restoring the
     * counter afterwards — so each *top-level* call (e.g. the goal {@code chain(u,d)} and the hypothesis's
     * {@code chain(next[u],d-1)}) gets the same depth independently, rather than draining one shared budget
     * (which the drifting recursion of an inductive function would exhaust before the goal is even defined).
     */
    private static final int MAX_UNFOLD_DEPTH = 6
    private int unfoldDepth = MAX_UNFOLD_DEPTH
    /** Call terms {@code f#(args)} whose defining equation has already been asserted (assert-once per term). */
    private final Set<Object> definedCalls = new HashSet<Object>()

    /**
     * Phase 48b — names of boolean locals (set by VerifyChecker from a clean-body scan). Used
     * by {@link #varFor} so a fresh-session reference to a body-local boolean mints a
     * {@code boolVar} rather than the default {@code intVar} — without this, a loop guard
     * like {@code !composite} hits {@code session.not(intExpr)} and crashes Z3.
     */
    private final Set<String> booleanLocals
    /**
     * Phase 61 — names (params, fields, locals, and {@code result}) whose declared type is a decimal
     * (BigDecimal / Double / Float / double / float). A reference to one of these — or any {@code /}
     * operation, or arithmetic touching a decimal literal — is translated in Z3's Real sort.
     */
    private final Set<String> decimalNames

    /** The name→type scope travels as one {@link TypeEnvironment} (named fields, all non-null) — a new
     *  scope fact is a field there + one assignment here, not a positional-signature change. The encoder
     *  keeps the environment's map <i>references</i> (not copies), so a checker that keeps enriching a map
     *  while this encoder is live is seen — the same aliasing as the old parameter threading. */
    Encoder(SmtSession session, PureEvaluator pureEvaluator = null, TypeEnvironment env = null) {
        env = env != null ? env : new TypeEnvironment()
        this.session = session
        this.pureEvaluator = pureEvaluator
        this.vcMethod = env.method
        this.setElementTypes = env.setElementTypes
        this.mapTypes = env.mapTypes
        this.listElementTypes = env.listElementTypes
        this.scalarTypes = env.scalarTypes
        this.enumDomainSizes = env.enumDomainSizes
        this.ambiguousEnumNames = env.ambiguousEnumNames
        this.nestedSetValueTypes = env.nestedSetValueTypes
        this.listNames = env.listNames
        this.objectParams = env.objectParams
        this.objectAliases = env.objectAliases
        this.booleanLocals = env.booleanLocals
        this.decimalNames = env.decimalNames
        this.fpNames = env.fpNames
        this.tupleParams = env.tupleParams
        this.combiners = env.combiners
        this.carrierTypes = env.carrierTypes
        this.functionReturnTypes = env.functionReturnTypes
        this.biFunctionReturnTypes = env.biFunctionReturnTypes
        this.atomicNames = env.atomicNames
        this.integralNames = env.integralNames
    }

    /** Phase 333 — {@code int}/{@code long} names → bit width; see {@link #assumeIntegralRange}. */
    private final Map<String, Integer> integralNames

    /** Phase 73 — {@code double}/{@code float} names mapped to precision ({@code true} = double/Float64,
     *  {@code false} = float/Float32). Modelled with Z3's faithful IEEE-754 FP theory in straight-line
     *  code; an FP construct outside the fragment (a loop, a transcendental, int-mixing) still skips. */
    private final Map<String, Boolean> fpNames

    /**
     * Names (fields / params / typed locals) of {@code AtomicInteger} / {@code AtomicLong} type, modelled as
     * plain int <i>cells</i> for the operations a contract/body actually uses: {@code a.get()} reads the cell,
     * and {@code a.incrementAndGet()} / {@code set} / {@code compareAndSet} / … write it (the write side lives in
     * VerifyChecker's step replay). Partial by design — atomicity itself is rung-1-transparent (see CONCURRENCY.md),
     * so this proves the same <i>sequential</i> invariant an {@code int} field would. Set by VerifyChecker per method.
     */
    Set<String> atomicNames = new HashSet<String>()

    /** If {@code recv} names an atomic cell (a bare field/var or {@code this.field} in {@link #atomicNames}), its
     *  simple name — the int-cell key shared with the SSA write path; else null. */
    String atomicCellNameOf(Expression recv) {
        if (recv instanceof VariableExpression) {
            String n = ((VariableExpression) recv).name
            return atomicNames.contains(n) ? n : null
        }
        if (recv instanceof PropertyExpression && isThisExpr(((PropertyExpression) recv).objectExpression)) {
            String n = ((PropertyExpression) recv).propertyAsString
            return atomicNames.contains(n) ? n : null
        }
        null
    }

    /** Current SMT value of an atomic cell — the raw int handle the SSA write path rebinds, so a read after a
     *  modelled mutation sees the updated value (exactly as a plain int field's reads track its writes). */
    Object atomicCellRead(String name) { varForRaw(name) }

    /**
     * Phase 45 — run a translation under a foreign-receiver context: bare {@code field} references
     * that name a field of the receiver's class are rewritten to {@code recv$field}. Used when
     * assuming foreign-class invariants, asserting a callee's @Ensures across classes, or
     * discharging a callee's @Requires from the call site. The context is unwound on return so
     * subsequent translations resume the normal this-class regime.
     */
    Object translateUnderReceiver(Expression e, String recvName, Set<String> fieldNames) {
        String savedPrefix = receiverPrefix
        Set<String> savedFields = receiverFields
        try {
            receiverPrefix = recvName
            receiverFields = fieldNames ?: Collections.<String>emptySet()
            return translate(e)
        } finally {
            receiverPrefix = savedPrefix
            receiverFields = savedFields
        }
    }

    /** Phase 350 — {@link #translateWith} under a receiver context: a cross-class callee's {@code @Ensures}, whose
     *  bare field names are the RECEIVER's ({@code recv$field}) while its formals and {@code result} come from
     *  {@code bindings}. */
    Object translateWithUnderReceiver(Expression e, Map<String, Object> bindings, String recvName, Set<String> fieldNames) {
        String savedPrefix = receiverPrefix
        Set<String> savedFields = receiverFields
        try {
            receiverPrefix = recvName
            receiverFields = fieldNames ?: Collections.<String>emptySet()
            return translateWith(e, bindings)
        } finally {
            receiverPrefix = savedPrefix
            receiverFields = savedFields
        }
    }

    /** Phase 45 — true if {@code name} is a known class-typed parameter visible to the current method. */
    boolean isObjectParam(String name) { objectParams.containsKey(name) }

    /** Phase 45 — declared field names of an object parameter, used to drive the receiver-context substitution. */
    Set<String> fieldsOfObjectParam(String name) {
        ClassNode t = objectParams.get(name)
        if (t == null) return Collections.<String>emptySet()
        Set<String> out = new LinkedHashSet<String>()
        List<FieldNode> fs = t.fields
        if (fs != null) for (FieldNode f : fs) out.add(f.name)
        out
    }

    // ── Phase 89 (slice 1) — reference identity + identity-keyed field reads ──────────────────────
    // An object parameter whose class is shared by *another* object parameter is "alias-modelled":
    // its Int fields are read through a per-(class, field) heap map indexed by the object's identity,
    // so `a.f` and `b.f` coincide *exactly* when `a === b` / `a.is(b)` (identity equality). Methods with
    // a single object param (or distinct classes) keep the per-name `b$field` model untouched — zero
    // regression. Slice 1 is read-only (Int fields): field *writes* through references are a follow-on.
    private Set<String> aliasModeledCache = null
    private Set<String> aliasModeledParams() {
        if (aliasModeledCache != null) return aliasModeledCache
        Map<String, Integer> byClass = new LinkedHashMap<String, Integer>()
        for (ClassNode c : objectParams.values()) {
            String k = c?.name
            if (k != null) byClass.put(k, (byClass.containsKey(k) ? byClass.get(k) : 0) + 1)
        }
        Set<String> out = new LinkedHashSet<String>()
        for (Map.Entry<String, ClassNode> e : objectParams.entrySet()) {
            String k = e.value?.name
            if (k != null && byClass.get(k) >= 2) out.add(e.key)
        }
        aliasModeledCache = out
        out
    }

    /** Phase 89 — true if {@code name} is an object param whose class is shared by another object param. */
    private boolean isAliasModeled(String name) { aliasModeledParams().contains(name) }

    /** Phase 434 — {@link #isAliasModeled}, for the checker's field-write step. */
    boolean aliasModeled(String name) { isAliasModeled(name) }

    /**
     * Phase 89 — the object identity of an alias-modelled reference: a {@code name$id} Int. Phase 480 — null is identity
     * 0, and only null: `a.is(b)` holds when both are null ({@code null.is(b)} is {@code b == null}) or both are one
     * object, so with {@code a != null} it gives {@code b != null} (an unconstrained identity said nothing of nullity).
     */
    private Object objId(String name) {
        Object id = varForRaw(name + '$id')
        if (idNullLinked.add(name)) session.assertExpr(session.eq(nullityOf(name), session.eq(id, session.intLit(0L))))
        id
    }
    private final Set<String> idNullLinked = new HashSet<String>()

    /** Phase 89 — the per-(class, field) heap map for an Int field — an {@code Int → Int} array.
     *  Routed through {@link #arrayFor} (the SSA-able array env) so a field *write* (Phase 89 slice 2)
     *  rebinds it and subsequent reads — including through an aliased reference — see the store. */
    private String fieldMapKey(String className, String field) { '$fmap$' + className + '$' + field }
    private Object fieldMap(String className, String field) { arrayFor(fieldMapKey(className, field)) }

    /**
     * Phase 89 slice 2 — {@code obj.field = val} for an alias-modelled object's Int (Phase 436: or boolean) field: store into
     * the identity-keyed heap map, so a later read of {@code obj.field} (or {@code other.field} when
     * {@code other === obj}) sees it. Returns false when not applicable (caller then skips loudly).
     */
    boolean storeField(String objName, String field, Object valHandle) {
        if (valHandle == null || !isAliasModeled(objName)) return false
        ClassNode ft = fieldTypeOfObjectParam(objName, field)
        if (ft == null) return false
        Object cell
        if (isIntLikeType(ft) && !session.isBool(valHandle)) cell = valHandle
        else if (ClassHelper.isPrimitiveBoolean(ft) && session.isBool(valHandle)) cell = boolCell(valHandle)   // Phase 436
        else return false
        String key = fieldMapKey(objectParams.get(objName).name, field)
        showEntryCell(objName, field, ft)
        bindArray(key, session.store(arrayFor(key), objId(objName), cell))
        true
    }

    /** Phase 436 — capture every alias-modelled parameter's int and boolean field maps now, at the method's entry,
     *  before a store or a call's frame rebinds one (a lazy first read could come after either). */
    void pinEntryFieldMaps() {
        for (String recv : aliasModeledParams()) {
            ClassNode t = objectParams.get(recv)
            if (t?.fields == null) continue
            for (FieldNode f : t.fields) {
                if (f.isStatic() || !(isIntLikeType(f.type) || ClassHelper.isPrimitiveBoolean(f.type))) continue
                String key = fieldMapKey(t.name, f.name)
                if (!entryFieldMaps.containsKey(key)) entryFieldMaps.put(key, arrayFor(key))   // shown once read (an unread cell's value is the model's filler)
            }
        }
    }

    /** Phase 437 — set while an entry assumption (a parameter's class invariant) is translated: a cell it reads is
     *  constrained, not part of the failure, so it isn't shown for that read. */
    boolean assumingCells = false

    /** Phase 436 — each identity map as the method entered: its first handle, taken before any store rebinds it. */
    private final Map<String, Object> entryFieldMaps = new HashMap<String, Object>()

    /**
     * Phase 436 — show {@code recv.field}'s entry value under {@code recv$field}, the name a lone parameter's field has,
     * so the counterexample shows it and the failing call builds it ({@code new C(n: 5)}); a map cell isn't a model
     * variable of its own, so the call was built without it (and could break the method's own @Requires).
     */
    private void showEntryCell(String recv, String field, ClassNode ft) {
        String key = fieldMapKey(objectParams.get(recv).name, field)
        Object entry = entryFieldMaps.get(key)
        if (entry == null) { entry = arrayFor(key); entryFieldMaps.put(key, entry) }
        Object cell = session.select(entry, objId(recv))
        session.displayAs(recv + '$' + field, ClassHelper.isPrimitiveBoolean(ft) ? session.eq(cell, session.intLit(1L)) : cell)
    }

    /**
     * Phase 543 — show a record parameter's component, as read, under {@code r$n}: the name a class parameter's field
     * has (Phase 436), so the counterexample shows {@code r.n = -1} and the failing call builds {@code new R(-1)}. A
     * record is immutable, so the read is the entry value, as long as the parameter itself is never reassigned. An int
     * or boolean component only: those are the values the model pins. Phase 551 — a String one too, shown (not built
     * into the call: Phase 543's call takes int and boolean components only) as the text the model gives it.
     */
    private void showRecordComponent(Expression obj, FieldNode comp, Object sel) {
        if (assumingCells || comp == null || vcMethod == null || !(obj instanceof VariableExpression)) return
        if (!(isIntLikeType(comp.type) || ClassHelper.isPrimitiveBoolean(comp.type) ||
              comp.type?.name == 'java.lang.String')) return
        String n = ((VariableExpression) obj).name
        if (!vcMethod.parameters.any { it.name == n } || reassignsParameter(n)) return
        session.displayAs(n + '$' + comp.name, sel)
    }

    private final Map<String, Boolean> reassignedParams = new HashMap<String, Boolean>()

    private boolean reassignsParameter(String name) {
        Boolean known = reassignedParams.get(name)
        if (known != null) return known
        boolean r = assignsName(vcMethod, name)
        reassignedParams.put(name, r)
        r
    }

    /** Phase 543 — does {@code m}'s body assign {@code name} anywhere (`r = …`, `r += …`)? */
    static boolean assignsName(MethodNode m, String name) {
        boolean[] found = [false] as boolean[]
        m?.code?.visit(new org.codehaus.groovy.ast.CodeVisitorSupport() {
            @Override
            void visitBinaryExpression(BinaryExpression be) {
                if (Types.ofType(be.operation.type, Types.ASSIGNMENT_OPERATOR) && be.leftExpression instanceof VariableExpression &&
                        ((VariableExpression) be.leftExpression).name == name) found[0] = true
                super.visitBinaryExpression(be)
            }
        })
        found[0]
    }

    /** Phase 436 — a boolean as its identity-map cell: 1 for true, 0 for false. */
    private Object boolCell(Object b) { session.ite(b, session.intLit(1L), session.intLit(0L)) }

    /**
     * Phase 89 — an alias-modelled receiver's field read through the identity-keyed heap map, so {@code a.f} /
     * {@code b.f} coincide iff {@code id(a) == id(b)}: an int field's cell as stored; Phase 436 — a boolean field's
     * cell is 1 when true. Null when {@code recv} isn't alias-modelled or the field is neither.
     */
    private Object mapFieldRead(String recv, String field) {
        ClassNode ft = fieldTypeOfObjectParam(recv, field)
        if (ft == null || !isAliasModeled(recv)) return null
        if (!assumingCells && (isIntLikeType(ft) || ClassHelper.isPrimitiveBoolean(ft))) showEntryCell(recv, field, ft)
        Object cell = session.select(fieldMap(objectParams.get(recv).name, field), objId(recv))
        if (isIntLikeType(ft)) return cell
        if (ClassHelper.isPrimitiveBoolean(ft)) return session.eq(cell, session.intLit(1L))
        null
    }

    /** Phase 89 — declared type of {@code field} on object parameter {@code name}, or null. */
    private ClassNode fieldTypeOfObjectParam(String name, String field) {
        ClassNode t = objectParams.get(name)
        if (t == null || t.fields == null) return null
        for (FieldNode f : t.fields) if (f.name == field) return f.type
        null
    }

    /** Phase 89 — {@code id(a) == id(b)} when both sides are object-parameter references; null otherwise. */
    private Object refIdentityEq(Expression l, Expression r) {
        if (!(l instanceof VariableExpression) || !(r instanceof VariableExpression)) return null
        String ln = ((VariableExpression) l).name
        String rn = ((VariableExpression) r).name
        if (!objectParams.containsKey(ln) || !objectParams.containsKey(rn)) return null
        session.eq(objId(ln), objId(rn))
    }

    /**
     * Phase 46a — true if {@code recv} is a String-typed expression: a String parameter / local
     * recorded in {@link #scalarTypes}, or a String literal. {@code translateMethodCall} consults
     * this to route {@code startsWith} / {@code endsWith} / {@code contains} / {@code isEmpty} to
     * the string-predicate uninterpreted functions instead of the list-style array dispatch.
     * {@code PropertyExpression} forms (a String field on a known object) are intentionally not
     * routed here yet — they'd need to compose with the receiver-context machinery; out of scope
     * for this slice.
     */
    /**
     * Phase 369 — the index a subscript of the list or array {@code recvName} reads or writes. Groovy counts a negative
     * index from the end ({@code xs[-1]} is the last element, measured by the encoder audit), so a negative CONSTANT
     * {@code -k} is the index {@code size - k}; any other index translates as itself (a negative non-constant one is
     * still bounded below by the obligation, so it's never mis-read). Maps and strings are untouched.
     */
    Object indexTerm(String recvName, Expression index) {
        Long k = negativeConstant(index)
        if (k != null && recvName != null && !isMapName(recvName) && !isStringReceiver(new VariableExpression(recvName))) {
            return session.plus(sizeOf(recvName), session.intLit(k))
        }
        translate(index)
    }

    /** Phase 369 — {@code -k} for a negative integer constant index ({@code -1}, {@code -(2)}); null otherwise. */
    static Long negativeConstant(Expression e) {
        if (e instanceof ConstantExpression && (((ConstantExpression) e).value instanceof Integer || ((ConstantExpression) e).value instanceof Long)) {
            long v = ((Number) ((ConstantExpression) e).value).longValue()
            return v < 0 ? v : null
        }
        if (e instanceof UnaryMinusExpression && ((UnaryMinusExpression) e).expression instanceof ConstantExpression) {
            Object v = ((ConstantExpression) ((UnaryMinusExpression) e).expression).value
            if ((v instanceof Integer || v instanceof Long) && ((Number) v).longValue() > 0) return -((Number) v).longValue()
        }
        null
    }

    /** Phase 529 — {@code s[i]} on a String {@code s} with a scalar index (a range or list index is a slice). */
    private boolean isStringSubscript(Expression e) {
        e instanceof BinaryExpression && ((BinaryExpression) e).operation.type == Types.LEFT_SQUARE_BRACKET &&
            !(((BinaryExpression) e).rightExpression instanceof RangeExpression) &&
            !(((BinaryExpression) e).rightExpression instanceof ListExpression) &&
            isStringReceiver(((BinaryExpression) e).leftExpression)
    }

    /** Phase 529 — {@code s[i]}: {@code substr(s, i < 0 ? i + len : i, 1)}, null when not a String subscript or outside
     *  the fragment. Its bounds ({@code -len <= i < len}) are the body's obligation (Phase 416) or a contract's (528). */
    private Object stringSubscript(BinaryExpression be) {
        if (!isStringSubscript(be)) return null
        Object sH = translateInSort(be.leftExpression, session.declareSort('String'))
        Object i = translate(be.rightExpression)
        if (sH == null || i == null || !session.isInt(i)) return null
        Object len = session.stringLength(sH)
        Object at = session.ite(session.lt(i, session.intLit(0L)), session.plus(i, len), i)
        session.stringSubstring(sH, at, session.intLit(1L))
    }

    /** Phase 531 — {@code e} is read as a String (the receiver test, for a contract's partial-operation sites). */
    boolean isStringValued(Expression e) { isStringReceiver(e) }

    private boolean isStringReceiver(Expression recv) {
        if (recv == null) return false
        if (isStringSubscript(recv)) return true   // Phase 529
        if (recv instanceof ConstantExpression) {
            return ((ConstantExpression) recv).value instanceof String
        }
        // Phase 47h — a GString {@code "hello $name"} produces a {@code CharSequence} at runtime
        // and equals a {@code String} by content. The encoder translates GString to chained
        // {@code stringConcat}, yielding a Seq Char term — same sort, same equality semantics.
        if (recv instanceof GStringExpression) return true
        if (recv instanceof VariableExpression) {
            String n = ((VariableExpression) recv).name
            ClassNode t = scalarTypes.get(n)
            return t != null && t.name == 'java.lang.String'
        }
        // Phase 526 — a receiver's String field (`b.s`), the String-sorted `b$s`
        String rf = receiverRefFieldKey(recv)
        if (rf != null) return receiverFieldType(rf)?.name == 'java.lang.String'
        // {@code xs[i].startsWith(...)} where {@code xs} is a {@code List<String>} — the GDK
        // {@code getAt} shape and the bracketed binary form both reach here. Routing on element
        // type lets the user filter strings without first assigning to a String-typed local
        // (locals aren't recorded in {@code scalarTypes}).
        if (recv instanceof BinaryExpression) {
            BinaryExpression be = (BinaryExpression) recv
            if (be.operation.type == Types.LEFT_SQUARE_BRACKET) {
                Expression listRecv = be.leftExpression
                if (listRecv instanceof VariableExpression) {
                    ClassNode et = listElementTypes.get(((VariableExpression) listRecv).name)
                    return et != null && et.name == 'java.lang.String'
                }
            }
            // Phase 47 — {@code s + t} yields a String when both operands are String-typed.
            // Lets {@code (s + "x").length()} translate through, with the encoder's binary-
            // dispatch then routing to {@code stringConcat}.
            if (be.operation.type == Types.PLUS) {
                return isStringReceiver(be.leftExpression) && isStringReceiver(be.rightExpression)
            }
        }
        if (recv instanceof MethodCallExpression) {
            MethodCallExpression mc = (MethodCallExpression) recv
            String m = mc.methodAsString
            if (m == 'get' && argList(mc).size() == 1 &&
                mc.objectExpression instanceof VariableExpression) {
                ClassNode et = listElementTypes.get(((VariableExpression) mc.objectExpression).name)
                return et != null && et.name == 'java.lang.String'
            }
            // Phase 47 — string-returning methods on a String receiver. {@code substring},
            // {@code concat}, and {@code replace} all return String, so a chained
            // {@code s.substring(1, 4).length()} or {@code s.replace("a", "b").length()}
            // resolves correctly through the string-receiver path.
            if ((m == 'substring' || m == 'concat' || m == 'replace' || m == 'replaceAll' ||
                 m == 'toUpperCase' || m == 'toLowerCase' || m == 'reverse' || m == 'trim') &&   // Phase 427 — trim
                isStringReceiver(mc.objectExpression)) {
                return true
            }
            // Phase 211 — a same-class PURE helper whose declared return type is String (`pads(pad, k)`)
            // is a String receiver: `pad + pads(pad, k - 1)` routes to stringConcat, and
            // `pads(pad, k).length()` reaches the length oracle over the helper's UF term.
            if (pureEvaluator != null) {
                PureEvaluator.Call pc = pureEvaluator.callInfo(mc)
                if (pc != null) {
                    ClassNode rt = pureEvaluator.returnType(pc)
                    if (rt != null && rt.name == 'java.lang.String') return true
                }
            }
            // Phase 47e — static int→string conversions also produce String values.
            Expression mcRecv = mc.objectExpression
            boolean isIntCls = (mcRecv instanceof VariableExpression && ((VariableExpression) mcRecv).name == 'Integer') ||
                               (mcRecv instanceof PropertyExpression && ((PropertyExpression) mcRecv).propertyAsString == 'Integer') ||
                               (mcRecv instanceof ClassExpression && ((ClassExpression) mcRecv).type?.nameWithoutPackage == 'Integer')
            boolean isStrCls = (mcRecv instanceof VariableExpression && ((VariableExpression) mcRecv).name == 'String') ||
                               (mcRecv instanceof PropertyExpression && ((PropertyExpression) mcRecv).propertyAsString == 'String') ||
                               (mcRecv instanceof ClassExpression && ((ClassExpression) mcRecv).type?.nameWithoutPackage == 'String')
            if (isIntCls && m == 'toString' && argList(mc).size() == 1) return true
            if (isStrCls && m == 'valueOf' && argList(mc).size() == 1) return true
        }
        return false
    }

    /**
     * Phase 47h — translate a {@link GStringExpression} ({@code "hello $name"}) to chained
     * {@code stringConcat}. The expression carries parallel lists of static text
     * ({@code strings}, all {@code ConstantExpression}s of String type) and interpolated
     * values ({@code values}, arbitrary expressions). Interleaved as
     * {@code strings[0] · values[0] · strings[1] · values[1] · … · strings[n]}, the static
     * texts always sandwiching the values. Empty static parts are common at the start / end
     * ({@code "$name"} produces {@code strings=["", ""]}, {@code values=[name]}).
     *
     * <p>Returns null if any value can't be coerced to a String term — the dispatch then
     * surfaces "outside fragment" cleanly.
     */
    private Object translateGString(GStringExpression gs) {
        Object strSort = session.declareSort('String')
        List<ConstantExpression> strs = gs.strings
        List<Expression> vals = gs.values
        List<Object> parts = new ArrayList<Object>(strs.size() + vals.size())
        for (int i = 0; i < strs.size(); i++) {
            Object lit = translateInSort(strs.get(i), strSort)
            if (lit == null) return null
            parts.add(lit)
            if (i < vals.size()) {
                Object val = translateValueAsString(vals.get(i))
                if (val == null) return null
                parts.add(val)
            }
        }
        // Fold concat from left. Z3's varargs accepts the whole list; we chain pairwise
        // through the existing {@link SmtSession#stringConcat} which already handles the
        // {@code mkConcat} overload disambiguation.
        Object acc = parts.get(0)
        for (int i = 1; i < parts.size(); i++) {
            acc = session.stringConcat(acc, parts.get(i))
        }
        acc
    }

    /**
     * Phase 47h — coerce an interpolated value into a String term. Strategy:
     * <ul>
     *   <li>If {@link #isStringReceiver} recognises the expression (String literal, String
     *       parameter, {@code s + t}, {@code s.substring(...)}, etc., plus a nested GString),
     *       translate as String via {@link #translateInSort}.</li>
     *   <li>Otherwise try {@link #translate} (yielding an Int handle in the common case) and
     *       convert via {@link SmtSession#stringFromInt} — same Z3 {@code intToString} the
     *       Phase 47e {@code Integer.toString} dispatch uses. Carries the same semantic gap
     *       for negative inputs (Z3 yields the empty string).</li>
     * </ul>
     * Boolean and other types aren't recognised yet; null returned → honest skip.
     */
    private Object translateValueAsString(Expression v) {
        if (isStringReceiver(v)) {
            Object strSort = session.declareSort('String')
            return translateInSort(v, strSort)
        }
        Object h = translate(v)
        if (h == null) return null
        return session.stringFromInt(h)
    }

    /**
     * Phase 47c / 534 — {@code s.matches(regex)} (and {@code s ==~ regex}) for a regex literal, as Java's
     * {@code Pattern.matches} decides it, or null (an honest skip). The pattern must compile under
     * {@code java.util.regex} (a malformed one throws at runtime, so nothing is claimed) and contain no surrogate,
     * and {@link RegexParser} must translate all of it exactly; anything else it can't is a skip.
     *
     * <p>Phase 534: Java matches by code point, and {@code \b} reads a word character JDK-dependently (ASCII
     * {@code [A-Za-z0-9_]} from JDK 19, {@code isLetterOrDigit} before). A pattern with a code-point atom
     * ({@code .}, a negated class, {@code \D}/{@code \W}/{@code \S}) is exact over a subject of non-surrogate BMP
     * characters, and one with {@code \b}/{@code \B} over an ASCII subject; outside that the match is an unknown
     * uninterpreted predicate of the subject, one per pattern.
     */
    private Object regexMatch(Object sH, Expression arg, Expression subject) {
        if (sH == null || !(arg instanceof ConstantExpression)) return null
        Object v = ((ConstantExpression) arg).value
        if (!(v instanceof String)) return null
        String pattern = (String) v
        for (char ch : pattern.toCharArray()) if (Character.isSurrogate(ch)) return null
        try {
            java.util.regex.Pattern.compile(pattern)
        } catch (Throwable t) {
            return null   // a malformed regex throws at runtime: claim nothing
        }
        RegexParser p
        Object re
        try {
            p = new RegexParser(pattern, session)
            re = p.parseAlt()
            if (p.pos != pattern.length()) return null   // didn't consume all — unsupported
        } catch (Throwable t) {
            return null   // any unsupported feature → honest skip
        }
        Object inRe = session.stringInRegex(sH, re)
        Object guard = p.usesBoundary ? session.stringInRegex(sH, session.reStar(p.asciiChar())) :
            p.usesCodePoint ? session.stringInRegex(sH, session.reStar(p.bmpChar())) : null
        if (guard == null) return inRe
        // a literal subject: Java's own answer, exact wherever it is JDK-independent (all but \b over non-ASCII)
        String lit = constStr(subject)
        if (lit != null && (!p.usesBoundary || lit.chars().allMatch { int c -> c < 0x80 })) {
            return session.boolLit(java.util.regex.Pattern.matches(pattern, lit))
        }
        // the model's value of the guard is shown under a hidden name: a failing call whose subject is outside it is no
        // run Java is known to fail on, and VerifyChecker withholds it
        session.displayAs('regex$outside$' + (p.usesBoundary ? 'ascii' : 'bmp') + '#' + (havocCounter++), guard)
        // outside the guard, Java's answer is some fixed function of the subject: one uninterpreted predicate per
        // pattern (so the same match in a precondition and a postcondition agrees), sound inside a quantifier too
        Integer id = REGEX_IDS.computeIfAbsent(pattern) { String k -> REGEX_NEXT_ID.getAndIncrement() }
        session.ite(guard, inRe, session.applyUF('regex$java#' + id, [sH], session.boolSort()))
    }
    private static final java.util.concurrent.ConcurrentHashMap<String, Integer> REGEX_IDS = new java.util.concurrent.ConcurrentHashMap<>()
    private static final java.util.concurrent.atomic.AtomicInteger REGEX_NEXT_ID = new java.util.concurrent.atomic.AtomicInteger()

    /** The String value of a {@code ConstantExpression}, or null if {@code e} isn't a compile-time string. */
    private static String constStr(Expression e) {
        (e instanceof ConstantExpression && ((ConstantExpression) e).value instanceof String) ?
            (String) ((ConstantExpression) e).value : null
    }

    /**
     * True when {@code p} is a regex with no metacharacters — i.e. it matches exactly itself, so a
     * {@code replaceFirst}/{@code replaceAll} regex coincides with a literal-substring match and the
     * string model is sound. Any of {@code \ . [ ] {@literal {} } ( ) * + ? ^ $ |} makes it a real regex.
     */
    private static boolean isPlainLiteralRegex(String p) {
        for (char c : p.toCharArray()) if ('\\.[]{}()*+?^$|'.indexOf((int) c) >= 0) return false
        true
    }

    /**
     * Phase 47c / 47d / 534 — a recursive-descent translator from a Java regex to a Z3 {@code ReExpr} with the same
     * whole-string language. Grammar:
     * <pre>
     *   regex  ::= alt
     *   alt    ::= concat ( '|' concat )*
     *   concat ::= ( quant | '\b' | '\B' )*             -- an empty concat is the empty-string regex
     *   quant  ::= atom ( ( '*' | '+' | '?' | '{n}' | '{n,}' | '{n,m}' ) '?'? )?
     *   atom   ::= LIT | '.' | ESC | '\Q' … '\E' | '(' regex ')' | '(?:' regex ')' | '(?&lt;name&gt;' regex ')'
     *            | '(?' FLAGS ')' | '(?' FLAGS ':' regex ')' | '[' '^'? class ']' | '^' | '$'
     * </pre>
     * Exact, Java's way (each measured against {@code Pattern.matches}): {@code .} is any character but a line
     * terminator ({@code \n \r \u0085    }) unless {@code (?s)}; {@code \t \n \r \f \a \e},
     * {@code \0ooo}, {@code \xhh}, {@code \x{h…}}, {@code \uhhhh} and {@code \cX} are their characters; a backslash
     * before a non-letter is that character; {@code \d \w \s} and their negations are ASCII; {@code \Q…\E} is
     * literal; a lazy quantifier has its greedy twin's language; {@code (?i)} folds ASCII letters (a range by
     * Java's rule: a character matches if it, its ASCII upper or its ASCII lower case is in the range), scoped to
     * its group or the rest of the enclosing one. {@code ^} only at the start and {@code $} only at the end of a
     * top-level alternative (no-ops under {@code matches}). {@code \b}/{@code \B} only at the top level of an
     * alternative, as a constraint on the characters either side (the start and end read as non-word).
     * Everything else throws (a skip): back-references, lookaround, atomic groups, possessive quantifiers,
     * {@code \p}, {@code \h}, {@code \v}, {@code \R}, {@code \X}, {@code \N}, {@code \A}, {@code \z}, {@code \Z},
     * {@code \G}, class intersection or nesting, and flags other than {@code i} and {@code s}.
     */
    @CompileStatic
    private static class RegexParser {
        final String src
        int pos = 0
        final SmtSession session
        final Object strSort
        /** The current {@code (?i)} / {@code (?s)} flags, saved and restored around each group. */
        boolean ci = false
        boolean dotall = false
        /** Group nesting: {@code ^}, {@code $} and {@code \b} are translated only at depth 0. */
        int depth = 0
        /** A code-point atom was used: the match is exact only over non-surrogate BMP subjects. */
        boolean usesCodePoint = false
        /** A word boundary was used: the match is exact only over ASCII subjects. */
        boolean usesBoundary = false

        /** A single-character set over the BMP, and whether it reaches the supplementary code points
         *  (true exactly for a complemented set, as a positive one names only BMP non-surrogates). */
        static final class CharSet {
            final Object re; final boolean supp
            CharSet(Object re, boolean supp) { this.re = re; this.supp = supp }
        }
        /** Markers in a concat's piece list. */
        static final Object BOUNDARY = new Object(), NOT_BOUNDARY = new Object(), FLAGS = new Object()

        RegexParser(String src, SmtSession session) {
            this.src = src
            this.session = session
            this.strSort = session.declareSort('String')
        }

        private char peek() { src.charAt(pos) }
        private boolean done() { pos >= src.length() }
        private Object str(String s) { session.litOfSort(strSort, s) }
        private Object reLitStr(String s) { session.reToRe(str(s)) }
        private Object range(int lo, int hi) { session.reRange(str(String.valueOf((char) lo)), str(String.valueOf((char) hi))) }
        private Object union(Object a, Object b) { a == null ? b : session.reUnion(a, b) }
        private Object notSingle(Object re) { session.reIntersect(session.reAllChar(), session.reComplement(re)) }
        Object bmpChar() { session.reUnion(range(0, 0xD7FF), range(0xE000, 0xFFFF)) }
        Object asciiChar() { range(0, 0x7F) }
        private Object empty() { reLitStr('') }

        private CharSet posSet(Object re) { new CharSet(re, false) }
        private CharSet neg(CharSet s) { new CharSet(notSingle(s.re), !s.supp) }
        private CharSet digit() { posSet(range((int) ('0' as char), (int) ('9' as char))) }
        private CharSet word() {
            posSet(union(union(union(range(0x61, 0x7A), range(0x41, 0x5A)), range(0x30, 0x39)), reLitStr('_')))
        }
        private CharSet space() {   // Java's \s: [ \t\n\x0B\f\r]
            Object acc = null
            for (int c : [0x20, 0x09, 0x0A, 0x0B, 0x0C, 0x0D]) acc = union(acc, reLitStr(String.valueOf((char) c)))
            posSet(acc)
        }
        /** One character {@code c}, folded under {@code (?i)} when it is an ASCII letter. */
        private Object ch(int c) {
            Object one = reLitStr(String.valueOf((char) c))
            if (ci && c < 0x80 && Character.isLetter(c)) {
                int other = Character.isUpperCase(c) ? Character.toLowerCase(c) : Character.toUpperCase(c)
                return session.reUnion(one, reLitStr(String.valueOf((char) other)))
            }
            one
        }
        /** The range {@code lo-hi}, with Java's {@code (?i)} rule: c matches if c, its ASCII upper or its ASCII
         *  lower case is in range — so the extra members are the ASCII letters whose other case is in range. */
        private Object rangeFolded(int lo, int hi) {
            Object acc = range(lo, hi)
            if (!ci) return acc
            int runStart = -1
            for (int c = 0x41; c <= 0x7B; c++) {   // the extra letters, coalesced into runs (one range each)
                boolean extra = false
                if (c <= 0x7A && Character.isLetter(c) && !(c >= lo && c <= hi)) {
                    int other = Character.isUpperCase(c) ? Character.toLowerCase(c) : Character.toUpperCase(c)
                    extra = other >= lo && other <= hi
                }
                if (extra && runStart < 0) runStart = c
                if (!extra && runStart >= 0) { acc = session.reUnion(acc, range(runStart, c - 1)); runStart = -1 }
            }
            acc
        }
        /** A set as one code point's atom: its BMP non-surrogate members (a supplementary member reaches only
         *  subjects the caller's guard leaves unknown). */
        private Object atomOf(CharSet s) {
            if (!s.supp) return s.re
            usesCodePoint = true
            session.reIntersect(s.re, bmpChar())
        }

        Object parseAlt() {
            Object first = parseConcat()
            while (!done() && peek() == '|' as char) {
                pos++
                first = session.reUnion(first, parseConcat())
            }
            first
        }

        Object parseConcat() {
            List<Object> pieces = []
            boolean atStart = true
            while (!done() && peek() != ')' as char && peek() != '|' as char) {
                char c = peek()
                if (c == '^' as char) {
                    if (depth != 0 || !atStart) throw new IllegalStateException('^ not at the start')
                    pos++
                    continue
                }
                if (c == '$' as char) {
                    pos++
                    if (depth != 0 || !(done() || peek() == '|' as char)) throw new IllegalStateException('$ not at the end')
                    continue
                }
                if (c == '\\' as char && pos + 1 < src.length() && (src.charAt(pos + 1) == 'b' as char || src.charAt(pos + 1) == 'B' as char)) {
                    if (depth != 0) throw new IllegalStateException('word boundary inside a group')
                    pieces << (src.charAt(pos + 1) == 'b' as char ? BOUNDARY : NOT_BOUNDARY)
                    pos += 2
                    usesBoundary = true
                    atStart = false
                    continue
                }
                Object q = parseQuantified()
                if (q.is(FLAGS)) continue   // an inline flag group: no characters, the flags now set
                pieces << q
                atStart = false
            }
            if (!pieces.any { it.is(BOUNDARY) || it.is(NOT_BOUNDARY) }) {
                Object acc = null
                for (Object q : pieces) acc = acc == null ? q : session.reConcat(acc, q)
                return acc == null ? empty() : acc
            }
            withBoundaries(pieces)
        }

        /**
         * Phase 534 — a concat with word boundaries. A boundary constrains the characters either side of its
         * position ({@code \b}: one word, one not; {@code \B}: both or neither; the start and end read as
         * non-word). Pieces between boundaries may match empty, so two boundaries can share a position: the
         * state carries the last character's class and the classes still allowed for the next one.
         */
        private Object withBoundaries(List<Object> pieces) {
            Object w = word().re
            Object nw = notSingle(w)
            Object any = session.reStar(session.reAllChar())
            // state key: (last is word) × (next may be word) × (next may be non-word) → the language so far
            Map<List<Boolean>, Object> states = [:]
            states.put([false, true, true], empty())
            List<Object> seg = []
            Closure<Void> applySegment = { List<Object> parts ->
                Object s = null
                for (Object q : parts) s = s == null ? q : session.reConcat(s, q)
                if (s == null) s = empty()
                Map<List<Boolean>, Object> next = [:]
                states.each { List<Boolean> k, Object lang ->
                    // the segment matches empty: the state carries over, its pending constraint too
                    Object e = session.reConcat(lang, session.reIntersect(s, empty()))
                    next.put(k, next.containsKey(k) ? session.reUnion(next.get(k), e) : e)
                    for (boolean firstWord : [true, false]) {
                        if (firstWord ? !k[1] : !k[2]) continue
                        for (boolean lastWord : [true, false]) {
                            Object shaped = session.reIntersect(s, session.reIntersect(
                                session.reConcat(firstWord ? w : nw, any), session.reConcat(any, lastWord ? w : nw)))
                            Object l = session.reConcat(lang, shaped)
                            List<Boolean> nk = [lastWord, true, true]
                            next.put(nk, next.containsKey(nk) ? session.reUnion(next.get(nk), l) : l)
                        }
                    }
                }
                states = next
                return null
            }
            for (Object q : pieces) {
                if (q.is(BOUNDARY) || q.is(NOT_BOUNDARY)) {
                    applySegment(seg)
                    seg = []
                    boolean b = q.is(BOUNDARY)
                    Map<List<Boolean>, Object> next = [:]
                    states.each { List<Boolean> k, Object lang ->
                        // \b: the next is word iff the last isn't; \B: iff it is
                        boolean nextWord = b ? !k[0] : k[0]
                        List<Boolean> nk = [k[0], k[1] && nextWord, k[2] && !nextWord]
                        if (!nk[1] && !nk[2]) return
                        next.put(nk, next.containsKey(nk) ? session.reUnion(next.get(nk), lang) : lang)
                    }
                    states = next
                } else {
                    seg << q
                }
            }
            applySegment(seg)
            Object acc = null
            states.each { List<Boolean> k, Object lang -> if (k[2]) acc = union(acc, lang) }   // the end reads non-word
            acc == null ? session.reIntersect(empty(), session.reComplement(empty())) : acc
        }

        Object parseQuantified() {
            Object atom = parseAtom()
            if (atom.is(FLAGS)) return atom
            if (!done()) {
                char c = peek()
                Object q = null
                if (c == '*' as char) { pos++; q = session.reStar(atom) }
                else if (c == '+' as char) { pos++; q = session.rePlus(atom) }
                else if (c == '?' as char) { pos++; q = session.reOption(atom) }
                else if (c == '{' as char) q = parseBraceQuantified(atom)
                if (q != null) {
                    if (!done() && peek() == '?' as char) pos++   // lazy: the same language under matches()
                    else if (!done() && peek() == '+' as char) throw new IllegalStateException('possessive quantifier')
                    return q
                }
            }
            atom
        }

        /** Phase 47d — parse {@code {n}} / {@code {n,m}} / {@code {n,}} following an atom. */
        Object parseBraceQuantified(Object atom) {
            pos++   // consume '{'
            int lo = parseInt()
            int hi = lo
            boolean hasHi = false
            boolean openUpper = false
            if (!done() && peek() == ',' as char) {
                pos++
                if (!done() && peek() == '}' as char) {
                    openUpper = true
                } else {
                    hi = parseInt()
                    hasHi = true
                }
            }
            if (done() || peek() != '}' as char) throw new IllegalStateException('expected }')
            pos++
            if (openUpper) return session.reLoopAtLeast(atom, lo)
            if (hi < lo) throw new IllegalStateException('bad range')
            return session.reLoop(atom, lo, hasHi ? hi : lo)
        }

        private int parseInt() {
            int start = pos
            while (!done() && Character.isDigit(peek())) pos++
            if (start == pos || pos - start > 6) throw new IllegalStateException('expected digits')
            Integer.parseInt(src.substring(start, pos))
        }

        Object parseAtom() {
            if (done()) throw new IllegalStateException('unexpected end')
            char c = peek()
            if (c == '(' as char) return parseGroup()
            if (c == '[' as char) {
                pos++
                return atomOf(parseCharClass())
            }
            if (c == '.' as char) {
                pos++
                Object terms = null
                if (!dotall) for (int t : [0x0A, 0x0D, 0x85, 0x2028, 0x2029]) terms = union(terms, reLitStr(String.valueOf((char) t)))
                return atomOf(terms == null ? new CharSet(session.reAllChar(), true) : neg(posSet(terms)))
            }
            if (c == '\\' as char) {
                if (pos + 1 < src.length() && src.charAt(pos + 1) == 'Q' as char) return parseQuoted()
                Object e = parseEscape()
                return e instanceof CharSet ? atomOf((CharSet) e) : ch((Integer) e)
            }
            if (c == ')' as char || c == ']' as char || c == '|' as char || c == '*' as char ||
                c == '+' as char || c == '?' as char || c == '{' as char || c == '^' as char || c == '$' as char) {
                throw new IllegalStateException('unexpected metacharacter')
            }
            pos++
            ch((int) c)
        }

        /** {@code \Q…\E} (or to the end): its characters, literally. A quantifier after it applies, in Java, to the
         *  last character only, so one following it is a skip. */
        private Object parseQuoted() {
            pos += 2
            int end = src.indexOf('\\E', pos)
            String lit = end < 0 ? src.substring(pos) : src.substring(pos, end)
            pos = end < 0 ? src.length() : end + 2
            if (!done() && '*+?{'.indexOf((int) peek()) >= 0) throw new IllegalStateException('quantified \\Q…\\E')
            Object acc = null
            for (char x : lit.toCharArray()) { Object one = ch((int) x); acc = acc == null ? one : session.reConcat(acc, one) }
            acc == null ? empty() : acc
        }

        /** {@code (…)}, {@code (?:…)}, {@code (?<name>…)}, and the flag groups {@code (?is-is)} / {@code (?is-is:…)}. */
        private Object parseGroup() {
            pos++
            boolean saveCi = ci, saveDot = dotall
            if (!done() && peek() == '?' as char) {
                pos++
                if (done()) throw new IllegalStateException('bad group')
                char k = peek()
                if (k == ':' as char) {
                    pos++
                } else if (k == '<' as char && pos + 1 < src.length() && Character.isLetter(src.charAt(pos + 1))) {
                    int close = src.indexOf('>', pos)
                    if (close < 0) throw new IllegalStateException('bad name')
                    pos = close + 1
                } else {
                    boolean on = true
                    boolean newCi = ci, newDot = dotall
                    while (!done() && peek() != ')' as char && peek() != ':' as char) {
                        char f = peek()
                        pos++
                        if (f == '-' as char) on = false
                        else if (f == 'i' as char) newCi = on
                        else if (f == 's' as char) newDot = on
                        else throw new IllegalStateException('unsupported group or flag ' + f)
                    }
                    if (done()) throw new IllegalStateException('bad flags')
                    if (peek() == ')' as char) {   // inline: applies to the rest of the enclosing group
                        pos++
                        ci = newCi; dotall = newDot
                        return FLAGS
                    }
                    pos++   // ':' — scoped to this group
                    ci = newCi; dotall = newDot
                }
            }
            depth++
            Object inner = parseAlt()
            depth--
            if (done() || peek() != ')' as char) throw new IllegalStateException('expected )')
            pos++
            ci = saveCi; dotall = saveDot
            inner
        }

        /** An escape at {@code pos} (the backslash): a character's code (Integer) or a predefined set (CharSet). */
        private Object parseEscape() {
            pos++
            if (done()) throw new IllegalStateException('dangling backslash')
            char e = src.charAt(pos)
            pos++
            switch (e) {
                case 't' as char: return 0x09
                case 'n' as char: return 0x0A
                case 'r' as char: return 0x0D
                case 'f' as char: return 0x0C
                case 'a' as char: return 0x07
                case 'e' as char: return 0x1B
                case 'd' as char: return digit()
                case 'D' as char: return neg(digit())
                case 'w' as char: return word()
                case 'W' as char: return neg(word())
                case 's' as char: return space()
                case 'S' as char: return neg(space())
                case '0' as char:
                    int v = 0, n = 0
                    while (!done() && n < 3 && peek() >= ('0' as char) && peek() <= ('7' as char) && (n < 2 || v <= 31)) {
                        v = v * 8 + (((int) peek()) - 0x30); pos++; n++
                    }
                    if (n == 0) throw new IllegalStateException('bad octal')
                    return v
                case 'x' as char:
                    int x
                    if (!done() && peek() == '{' as char) {
                        int close = src.indexOf('}', pos)
                        if (close < 0) throw new IllegalStateException('bad \\x{}')
                        x = Integer.parseInt(src.substring(pos + 1, close), 16)
                        pos = close + 1
                    } else {
                        x = Integer.parseInt(src.substring(pos, pos + 2), 16)
                        pos += 2
                    }
                    if (x > 0xFFFF || Character.isSurrogate((char) x)) throw new IllegalStateException('non-BMP escape')
                    return x
                case 'u' as char:
                    int u = Integer.parseInt(src.substring(pos, pos + 4), 16)
                    pos += 4
                    if (Character.isSurrogate((char) u)) throw new IllegalStateException('surrogate escape')
                    return u
                case 'c' as char:
                    if (done()) throw new IllegalStateException('bad \\c')
                    int cx = ((int) peek()) ^ 64
                    pos++
                    return cx
            }
            if (Character.isLetterOrDigit(e)) throw new IllegalStateException('unsupported escape \\' + e)
            (int) e   // a backslash before a non-alphanumeric is that character
        }

        CharSet parseCharClass() {
            // A negated class [^…]: the complement of the positive set, one code point wide.
            boolean negated = false
            if (!done() && peek() == '^' as char) {
                negated = true
                pos++
            }
            Object acc = null
            boolean supp = false
            boolean first = true
            while (!done() && (peek() != ']' as char || first)) {
                if (peek() == ']' as char || peek() == '[' as char) throw new IllegalStateException('nested or leading ] class')
                if (peek() == '&' as char && pos + 1 < src.length() && src.charAt(pos + 1) == '&' as char) {
                    throw new IllegalStateException('class intersection')
                }
                first = false
                Object lo = classChar()
                if (lo instanceof CharSet) {
                    CharSet s = (CharSet) lo
                    acc = union(acc, s.re)
                    supp = supp || s.supp
                    continue
                }
                int loC = (Integer) lo
                // {@code c-c} range, but only if the dash isn't the last char of the class.
                if (!done() && peek() == '-' as char && pos + 1 < src.length() && src.charAt(pos + 1) != ']' as char) {
                    pos++   // consume '-'
                    if (peek() == '[' as char) throw new IllegalStateException('range to a class')
                    Object hi = classChar()
                    if (hi instanceof CharSet) throw new IllegalStateException('range to a class')
                    int hiC = (Integer) hi
                    if (hiC < loC) throw new IllegalStateException('bad range')
                    acc = union(acc, rangeFolded(loC, hiC))
                } else {
                    acc = union(acc, ch(loC))
                }
            }
            if (done() || peek() != ']' as char) throw new IllegalStateException('expected ]')
            pos++
            if (acc == null) throw new IllegalStateException('empty character class')
            CharSet s = new CharSet(acc, supp)
            negated ? neg(s) : s
        }

        /** One class member: a character's code or, for {@code \d}-style escapes, a set. */
        private Object classChar() {
            char c = peek()
            if (c == '\\' as char) {
                if (pos + 1 < src.length() && 'bBQE'.indexOf((int) src.charAt(pos + 1)) >= 0) {
                    throw new IllegalStateException('unsupported class escape')
                }
                return parseEscape()
            }
            pos++
            (int) c
        }
    }

    /** Phase 41 — true if {@code name} is a List-typed parameter/field (use bcount, not count). */
    /** Phase 228 — register a name as list-typed mid-session (a spec formal aliased to a list actual),
     *  so list-name-dispatched translations (`count` → bounded {@code bcount}) match the caller's. */
    void registerListName(String name) { if (name != null) listNames.add(name) }

    private static boolean declaredCollection(VariableExpression v) {
        ClassNode t = v.accessedVariable != null ? v.accessedVariable.originType : v.originType
        try {
            return t != null && (t.name in ['java.util.List', 'java.util.Set', 'java.util.Collection'] ||
                                 t.implementsInterface(ClassHelper.make(Collection)))
        } catch (Throwable ignored) {
            return false
        }
    }

    /** Phase 341 — a list-typed parameter or field, or a local declared with a List type ({@code List<Integer> out = []}). */
    boolean isListTyped(String name) {
        name = scoped(name)   // Phase 496
        if (name == null) return false
        if (isListName(name) || listElementTypes.containsKey(name)) return true
        if (listLocals == null) listLocals = declaredListLocals(vcMethod)
        listLocals.contains(name)
    }
    private Set<String> listLocals

    /** The locals {@code m}'s body declares with a {@code java.util.List} type (closures aside). */
    private static Set<String> declaredListLocals(MethodNode m) {
        Set<String> out = new HashSet<String>()
        Statement body = m == null ? null : ((Statement) m.getNodeMetaData(ContractExpansionTransform.ORIGINAL_BODY_KEY) ?: m.code)
        if (body == null) return out
        body.visit(new CodeVisitorSupport() {
            @Override void visitClosureExpression(ClosureExpression ce) { }
            @Override void visitDeclarationExpression(DeclarationExpression de) {
                if (de.leftExpression instanceof VariableExpression) {
                    VariableExpression v = (VariableExpression) de.leftExpression
                    ClassNode t = v.originType ?: v.type
                    try {
                        if (t != null && (t.name == 'java.util.List' || t.implementsInterface(ClassHelper.make(List)))) out.add(v.name)
                    } catch (Throwable ignored) { }
                }
                super.visitDeclarationExpression(de)
            }
        })
        out
    }

    /** Phase 375 — an array-typed parameter, local or field of the method (or a pre-call snapshot of one). */
    boolean isArrayTyped(String name) {
        name = scoped(name)   // Phase 496
        if (name == null) return false
        if (arraySnapshots.contains(name)) return true
        if (arrayNames == null) arrayNames = declaredArrayNames(vcMethod)
        arrayNames.contains(name)
    }
    private Set<String> arrayNames
    private final Set<String> arraySnapshots = new HashSet<String>()
    private int reassignCounter = 0

    private static Set<String> declaredArrayNames(MethodNode m) {
        Set<String> out = new HashSet<String>()
        if (m == null) return out
        for (Parameter p : m.parameters) if (p.type?.isArray()) out.add(p.name)
        for (ClassNode c = m.declaringClass; c != null && c.name != 'java.lang.Object'; c = c.superClass) {
            for (FieldNode f : c.fields) if (f.type?.isArray()) out.add(f.name)
        }
        Statement body = (Statement) m.getNodeMetaData(ContractExpansionTransform.ORIGINAL_BODY_KEY) ?: m.code
        body?.visit(new CodeVisitorSupport() {
            @Override void visitClosureExpression(ClosureExpression ce) { }
            @Override void visitDeclarationExpression(DeclarationExpression de) {
                if (de.leftExpression instanceof VariableExpression) {
                    VariableExpression v = (VariableExpression) de.leftExpression
                    ClassNode t = v.originType ?: v.type
                    if (t?.isArray()) out.add(v.name)
                }
                super.visitDeclarationExpression(de)
            }
        })
        out
    }

    /**
     * Phase 375 — {@code name} now holds a different array: fresh contents, length and nullity, and no factory record.
     * A re-assignment used to rebind only its scalar handle, so `v = grow(v)` (or `v = w`) left `v.length`, `v[i]` and
     * `v.sum()` reading the OLD array's facts — a false invariant over them was preserved.
     */
    void freshArray(String name) {
        int n = reassignCounter++
        Object[] sorts = arraySortsFor(name)
        String an = name + '#arr#ra' + n
        arrEnv.put(name, sorts[0] == session.intSort() && sorts[1] == session.intSort() ? session.arrayVar(an) :
            session.arrayVarOfSort(an, sorts[0], sorts[1]))
        Object size = session.intVar(name + '#size#ra' + n)
        // Phase 554 — a domain fact: true of every array, so a failure doesn't rest on a call's unpinned result through it
        session.assertDomainFact(session.ge(size, session.intLit(0L)))
        sizeEnv.put(name + '.size', size)
        nullEnv.put(name, session.boolVar(name + '?null#ra' + n))
        freshElementNullity(name)   // Phase 445
        localFactories.remove(name)
    }

    /** Phase 375 — {@code name = src} on arrays: the same object, so the same length and nullity, and the same
     *  contents while neither is written through (a store into one rebinds only its own contents here, so once
     *  either is written the other's would go stale: they are fresh instead). */
    void aliasArray(String name, String src) {
        Object size = sizeOf(src), nul = nullityOf(src)
        boolean written = mayWriteArray(name) || mayWriteArray(src)
        if (written) {
            freshArray(name)
        } else {
            arrEnv.put(name, arrayFor(src))
            copyElementNullity(name, src)   // Phase 445
            FactoryContainer f = localFactories.get(src)
            if (f != null) localFactories.put(name, f) else localFactories.remove(name)
        }
        // an array's length never changes; a list's does, so once either is written its size is fresh too
        if (!written || (isArrayTyped(name) && isArrayTyped(src))) sizeEnv.put(name + '.size', size)
        nullEnv.put(name, nul)
    }

    /** Phase 375 — may the method write into {@code name}'s array: a store {@code name[i] = …}, a call on it, or a
     *  call handed it (which may fill it)? */
    boolean mayWriteArray(String name) {
        if (inPlaceWrites == null && inPlaceWritesSupplier != null) inPlaceWrites = inPlaceWritesSupplier.call()
        if (inPlaceWrites != null) return inPlaceWrites.contains(name)   // Phase 377 — the checker's, by callee frames
        if (writtenArrays == null) {
            writtenArrays = new HashSet<String>()
            Statement body = vcMethod == null ? null :
                (Statement) vcMethod.getNodeMetaData(ContractExpansionTransform.ORIGINAL_BODY_KEY) ?: vcMethod.code
            body?.visit(new CodeVisitorSupport() {
                @Override void visitBinaryExpression(BinaryExpression be) {
                    if (Types.ofType(be.operation.type, Types.ASSIGNMENT_OPERATOR) && be.leftExpression instanceof BinaryExpression &&
                        ((BinaryExpression) be.leftExpression).operation.type == Types.LEFT_SQUARE_BRACKET &&
                        ((BinaryExpression) be.leftExpression).leftExpression instanceof VariableExpression) {
                        writtenArrays.add(((VariableExpression) ((BinaryExpression) be.leftExpression).leftExpression).name)
                    }
                    super.visitBinaryExpression(be)
                }
                @Override void visitMethodCallExpression(MethodCallExpression mce) {
                    if (mce.objectExpression instanceof VariableExpression) writtenArrays.add(((VariableExpression) mce.objectExpression).name)
                    argNames(mce.arguments)
                    super.visitMethodCallExpression(mce)
                }
                @Override void visitStaticMethodCallExpression(StaticMethodCallExpression sce) {
                    argNames(sce.arguments)
                    super.visitStaticMethodCallExpression(sce)
                }
                void argNames(Expression args) {
                    if (args instanceof TupleExpression) for (Expression a : ((TupleExpression) args).expressions) {
                        if (a instanceof VariableExpression) writtenArrays.add(((VariableExpression) a).name)
                    }
                }
            })
        }
        writtenArrays.contains(name)
    }
    private Set<String> writtenArrays
    /** Phase 377 — from the checker, on first use: the names the method writes into, calls' arguments by their
     *  callees' frames. */
    Closure<Set<String>> inPlaceWritesSupplier
    private Set<String> inPlaceWrites

    /** Phase 378 — a fresh slot typed as {@code name} (array or list, its element sort), for a call's result to be
     *  assumed of before it becomes {@code name}'s ({@link #copyOracles}). */
    String resultSlot(String name) {
        String slot = '$res$' + name + '#' + (reassignCounter++)
        if (listElementTypes.containsKey(name)) {
            try { listElementTypes.put(slot, listElementTypes.get(name)) } catch (Throwable ignored) { }
        }
        if (isArrayTyped(name)) arraySnapshots.add(slot) else registerListName(slot)
        freshArray(slot)
        slot
    }

    /** Phase 378 — {@code name} now holds {@code from}'s array: its contents, length and nullity; no factory record. */
    void copyOracles(String name, String from) {
        arrEnv.put(name, arrayFor(from))
        copyElementNullity(name, from)   // Phase 445
        sizeEnv.put(name + '.size', sizeOf(from))
        nullEnv.put(name, nullityOf(from))
        localFactories.remove(name)
    }

    /** Phase 375 — a name standing for {@code name}'s array as it is now (a call's actual, read before its result is
     *  assigned to {@code name}): its contents, length, nullity and element type. */
    String snapshotArray(String name) {
        String tmp = '$pre$' + name + '#' + (reassignCounter++)
        arrEnv.put(tmp, arrayFor(name))   // the state now, copied: nothing writes the snapshot
        copyElementNullity(tmp, name)   // Phase 445
        sizeEnv.put(tmp + '.size', sizeOf(name))
        nullEnv.put(tmp, nullityOf(name))
        FactoryContainer f = localFactories.get(name)
        if (f != null) localFactories.put(tmp, f)
        Object v = env.get(name)
        if (v != null) env.put(tmp, v)
        if (listElementTypes.containsKey(name)) {
            try { listElementTypes.put(tmp, listElementTypes.get(name)) } catch (Throwable ignored) { }
        }
        arraySnapshots.add(tmp)
        if (isListName(name) || isListTyped(name)) registerListName(tmp)
        tmp
    }

    boolean isListName(String name) {
        name = scoped(name)   // Phase 496
        if (name == null) return false
        // Strip old$ for snapshot keys — they still refer to a List.
        String bare = name.startsWith('old$') ? name.substring('old$'.length()) : name
        listNames.contains(bare)
    }

    /**
     * The Z3 sort for a Groovy element type. Int / Integer → the built-in Int sort (the existing
     * default); String → the uninterpreted {@code String!Sort}; an enum class → a per-class
     * uninterpreted sort named after the enum's nameWithoutPackage. {@code null} or any other type
     * falls back to Int (the default-Int policy preserves today's behaviour for unannotated
     * receivers). Used by {@link #setElementSort} / {@link #mapKeySort} / {@link #mapValueSort} /
     * {@link #listElementSort}.
     */
    /**
     * Does a pure function's return type warrant a non-Int range sort for its shared symbol? True for an
     * enum (the security-lattice case) or a Boolean predicate; everything else keeps the historic Int-only
     * declaration path, so existing Int/recurrence helpers are unaffected.
     */
    private static boolean isNonIntPureRange(ClassNode t) {
        if (t == null) return false
        String n = t.name
        n == 'boolean' || n == 'java.lang.Boolean' || n == 'java.lang.String' ||   // String: Phase 211
            t.isEnum() || isEnumLikeType(t)
    }

    private Object sortFor(ClassNode t) {
        if (t == null) return session.intSort()
        String name = t.name
        if (name == 'java.lang.String') return session.declareSort('String')
        if (isDecimalElementType(t)) return session.realSort()   // Phase 70 — List<BigDecimal> contents
        if (isFpElementType(t)) return session.fpSort(isFpDoubleType(t))   // Phase 77 — double/float contents
        if (name == 'boolean' || name == 'java.lang.Boolean') return session.boolSort()
        if (isIntLikeType(t)) return session.intSort()
        if (t.isEnum() || isEnumLikeType(t)) return session.declareSort(enumSortName(t))
        FieldNode cf = wrapperContentField(t)   // Phase B — a wrapper carrier is a one-constructor datatype
        if (cf != null) return session.wrapperSort(t.nameWithoutPackage, contentSortFor(cf))
        Object[] mc = multiCaseInfo(t)          // Phase M-C — a two-case carrier (Some|None) is a two-constructor datatype
        if (mc != null) return multiCaseSort(t, (FieldNode) mc[2])
        List<FieldNode> rc = recordComponents(t) // Phase 142 — a multi-component record is a one-constructor N-field datatype
        if (rc != null) return recordDatatypeSort(t, rc)
        session.intSort()   // default — preserves today's Int-only behaviour for unrecognised types
    }

    /** Phase 142 — declare/get the one-constructor N-field datatype sort for a multi-component record. */
    private Object recordDatatypeSort(ClassNode cn, List<FieldNode> comps) {
        String name = cn.nameWithoutPackage
        List<Object[]> ctorFields = new ArrayList<Object[]>()
        for (FieldNode f : comps) ctorFields.add([f.name, sortFor(f.type)] as Object[])
        session.datatypeSort(name, [[name, ctorFields] as Object[]] as List<Object[]>)
    }

    /** Phase M-C — declare/get the {@code Some(content) | None} datatype sort for a recognised two-case carrier. */
    private Object multiCaseSort(ClassNode carrier, FieldNode contentField) {
        Object cSort = contentSortFor(contentField)
        session.datatypeSort(carrier.nameWithoutPackage, [
            ['Some', [[contentField.name, cSort] as Object[]]] as Object[],
            ['None', []] as Object[]
        ])
    }

    /** Phase C — the SMT sort of a wrapper carrier's content. An {@code Object} content field shares the
     *  {@code f.apply} value sort ({@code declareSort('Object')}) so the bind/map laws (carrier ∘ apply) compose;
     *  a concretely-typed field keeps its natural sort. */
    private Object contentSortFor(FieldNode cf) {
        (cf?.type != null && cf.type.name == 'java.lang.Object') ? session.declareSort('Object') : sortFor(cf.type)
    }

    /** Phase B / 133 — the single content field of a recognised wrapper carrier (one non-static, final field),
     *  or null. Recognised either as a {@code @Monadic} carrier or as a single-component **record** (Phase 133):
     *  both are exactly a one-constructor immutable value, modelled as a one-constructor Z3 datatype so the
     *  construct/read round-trip (`new R(v).f == v`) holds by datatype theory. Static: reads only the ClassNode. */
    static FieldNode wrapperContentField(ClassNode cn) {
        if (cn == null) return null
        List<AnnotationNode> anns = cn.annotations
        boolean monadic = anns != null && anns.any { it?.classNode?.name?.endsWith('Monadic') }
        if (!monadic && !isRecordClass(cn)) return null
        List<FieldNode> inst = new ArrayList<FieldNode>()
        List<FieldNode> fs = cn.fields
        if (fs != null) for (FieldNode f : fs) if (!f.isStatic()) inst.add(f)
        if (inst.size() != 1) return null
        FieldNode f = inst.get(0)
        f.isFinal() ? f : null
    }

    /** Phase 133 — true for a Groovy/Java {@code record} (its components are final, so a single-component record
     *  is a one-constructor immutable value). Detected by its implicit {@code java.lang.Record} supertype. */
    static boolean isRecordClass(ClassNode cn) {
        if (cn == null) return false
        ClassNode sc = cn.getUnresolvedSuperClass(false)
        if (sc != null && sc.name == 'java.lang.Record') return true
        sc = cn.superClass
        sc != null && sc.name == 'java.lang.Record'
    }

    /** The resolved wrapper-carrier ClassNode for a simple name in scope (from {@link #carrierTypes}), or null —
     *  used to recover a re-parsed contract's unresolved {@code new Res(a)} type. */
    private ClassNode carrierByName(String simpleName) {
        ClassNode cn = carrierTypes.get(simpleName)
        cn != null && (wrapperContentField(cn) != null || recordComponents(cn) != null) ? cn : null
    }

    /** The carrier ClassNode of a receiver expression: a carrier-typed variable, a freshly constructed carrier,
     *  a bind function's application {@code f.apply(x)} (returns the carrier), or a chained {@code recv.bind/map(…)}
     *  (also returns the carrier). The last two (Phase D) let an associativity nest like
     *  {@code m.chain(f).chain(g)} / {@code f.apply(x).chain(g)} resolve. */
    private ClassNode carrierTypeOf(Expression obj) {
        if (obj instanceof VariableExpression) {
            ClassNode t = scalarTypes.get(((VariableExpression) obj).name)
            return (wrapperContentField(t) != null || multiCaseInfo(t) != null || recordComponents(t) != null) ? t : null
        }
        if (obj instanceof ConstructorCallExpression && ((ConstructorCallExpression) obj).type != null)
            return carrierByName(((ConstructorCallExpression) obj).type.nameWithoutPackage)
        if (obj instanceof MethodCallExpression) {
            MethodCallExpression mc = (MethodCallExpression) obj
            String mm = mc.methodAsString
            // Phase M-C — some(v)/none() factory of a two-case carrier returns that carrier
            Object[] fac = carrierFactoryMatch(mm, argList(mc).size())
            if (fac != null) return (ClassNode) fac[0]
            // f.apply(x) where f is a Function declared to return a carrier
            if (mm == 'apply' && mc.objectExpression instanceof VariableExpression) {
                ClassNode rt = functionReturnTypes.get(((VariableExpression) mc.objectExpression).name)
                if (rt != null && isCarrier(rt)) return rt
            }
            // recv.bind(…) / recv.map(…) returns recv's carrier type
            ClassNode rct = carrierTypeOf(mc.objectExpression)
            if (rct != null && (mm == bindMethodName(rct) || mm == mapMethodName(rct))) return rct
        }
        null
    }

    /** Phase 145 — select a carrier's content/component field directly from an already-computed handle (the
     *  handle analogue of the {@code r.field} PropertyExpression translation below). A chained call's result
     *  (`a.f().g()`, where the receiver {@code a.f()} is a value with no nameable expression) needs its component
     *  fields bound for the next call's contract; this reads them off the fresh handle. Mirrors the wrapper /
     *  two-case / record cases of the property translation. Returns null if {@code prop} isn't a field of {@code mt}. */
    Object carrierField(ClassNode mt, String prop, Object handle) {
        if (mt == null || prop == null || handle == null) return null
        FieldNode cf = wrapperContentField(mt)
        if (cf != null && cf.name == prop) return session.wrapperContent(mt.nameWithoutPackage, contentSortFor(cf), handle)
        Object[] mc = multiCaseInfo(mt)
        if (mc != null && ((FieldNode) mc[2]).name == prop) {
            sortFor(mt); return session.datatypeSelect(mt.nameWithoutPackage, 'Some', prop, handle)
        }
        List<FieldNode> rc = recordComponents(mt)
        if (rc != null && rc.any { it.name == prop }) {
            sortFor(mt); return session.datatypeSelect(mt.nameWithoutPackage, mt.nameWithoutPackage, prop, handle)
        }
        null
    }

    /** True if {@code pe} reads a carrier's content field (`m.v` for a wrapper, `m.value` for a two-case carrier). */
    private boolean isCarrierContentRead(PropertyExpression pe) {
        ClassNode ct = carrierTypeOf(pe.objectExpression)
        if (ct == null) return false
        FieldNode cf = wrapperContentField(ct)
        if (cf != null) return cf.name == pe.propertyAsString
        Object[] mc = multiCaseInfo(ct)
        if (mc != null) return ((FieldNode) mc[2]).name == pe.propertyAsString
        List<FieldNode> rc = recordComponents(ct)   // Phase 142 — a multi-component record's `.field` read
        rc != null && rc.any { it.name == pe.propertyAsString }
    }

    // ---- Phase M-C: recognise a tightly-scoped two-case carrier (Some(content) | None) ----

    /** Info for a recognised two-case {@code @Monadic} carrier: {@code [someFactory(String), noneFactory(String),
     *  contentField(FieldNode)]}, or null. Tightly scoped: {@code @Monadic}, exactly two non-static fields (one
     *  {@code boolean} discriminant + one content), a static 1-arg unit/some factory and a static 0-arg none
     *  factory, both returning the carrier. (A single-field wrapper is the Phase-B path and is excluded here.) */
    /** True if {@code cn} is a recognised carrier — a single-field wrapper (Phase B) or a two-case carrier (M-C). */
    static boolean isCarrier(ClassNode cn) { wrapperContentField(cn) != null || multiCaseInfo(cn) != null || recordComponents(cn) != null }

    /**
     * Phase 142 — the components of a MULTI-component record (a {@code record} with ≥2 non-static final fields):
     * a one-constructor immutable product, modelled as an N-field Z3 datatype so {@code new R(a, b).f == a} holds
     * by datatype theory. A single-component record stays on the wrapper path ({@link #wrapperContentField}); a
     * non-record, or a record with fewer than two fields, returns null. This is the record analogue of TupleN.
     */
    static List<FieldNode> recordComponents(ClassNode cn) {
        if (cn == null || !isRecordClass(cn)) return null
        List<FieldNode> inst = new ArrayList<FieldNode>()
        List<FieldNode> fs = cn.fields
        if (fs != null) for (FieldNode f : fs) if (!f.isStatic()) inst.add(f)
        if (inst.size() < 2) return null
        for (FieldNode f : inst) if (!f.isFinal()) return null
        inst
    }

    static Object[] multiCaseInfo(ClassNode cn) {
        if (cn == null || wrapperContentField(cn) != null || monadicAnn(cn) == null) return null
        List<FieldNode> inst = new ArrayList<FieldNode>()
        for (FieldNode f : (cn.fields ?: [])) if (!f.isStatic()) inst.add(f)
        if (inst.size() != 2) return null
        FieldNode boolF = null, contentF = null
        for (FieldNode f : inst) {
            String tn = f.type?.name
            if (tn == 'boolean' || tn == 'java.lang.Boolean') boolF = f else contentF = f
        }
        if (boolF == null || contentF == null) return null
        String someName = monadicMember(cn, 'unit', 'some')
        if (staticFactory(cn, someName, 1) == null) return null
        MethodNode noneM = staticFactory(cn, null, 0)
        noneM != null ? [someName, noneM.name, contentF, boolF] as Object[] : null
    }

    /** A static method on {@code cn} returning the carrier itself, with the given arity; {@code name} null matches
     *  any name (used to find the nullary {@code none} factory). */
    private static MethodNode staticFactory(ClassNode cn, String name, int arity) {
        for (MethodNode mn : (cn.methods ?: [])) {
            if (mn.isStatic() && mn.parameters.length == arity && (name == null || mn.name == name) &&
                mn.returnType?.nameWithoutPackage == cn.nameWithoutPackage) return mn
        }
        null
    }

    /** If {@code methodName}/{@code arity} is the some (1-arg) or none (0-arg) factory of a two-case carrier in
     *  scope, return {@code [carrier(ClassNode), ctorName('Some'|'None'), contentField(FieldNode)]}; else null. */
    private Object[] carrierFactoryMatch(String methodName, int arity) {
        for (ClassNode cn : carrierTypes.values()) {
            Object[] mc = multiCaseInfo(cn)
            if (mc == null) continue
            if (arity == 1 && mc[0] == methodName) return [cn, 'Some', mc[2]] as Object[]
            if (arity == 0 && mc[1] == methodName) return [cn, 'None', mc[2]] as Object[]
        }
        null
    }

    // ---- Phase M-D: case-split flatMap/map bodies (`present ? someCase : this`) for a two-case carrier ----

    private static boolean isFieldRef(Expression e, String name) {
        if (e instanceof NotExpression) return false   // IS-A BooleanExpression: unwrap would drop the negation
        if (e instanceof BooleanExpression) e = ((BooleanExpression) e).expression
        if (e instanceof VariableExpression) return ((VariableExpression) e).name == name
        (e instanceof PropertyExpression && isThisExpr(((PropertyExpression) e).objectExpression) &&
            ((PropertyExpression) e).propertyAsString == name)
    }
    private static boolean isThisExpr(Expression e) {
        e instanceof VariableExpression && ((VariableExpression) e).name == 'this'
    }
    /** The true-branch of a `<discriminant> ? trueExpr : this` body (clean snapshot), or null. */
    private static Expression caseSplitTrueExpr(MethodNode mn, String discrimName) {
        Expression body = soleReturnExpr(mn)
        if (!(body instanceof TernaryExpression)) return null
        TernaryExpression t = (TernaryExpression) body
        (isFieldRef(t.booleanExpression, discrimName) && isThisExpr(t.falseExpression)) ? t.trueExpression : null
    }
    // A factory call in a resolved method body is a StaticMethodCallExpression (`Maybe.some(…)`); in a re-parsed
    // contract it's a MethodCallExpression (`some(…)`). These read either form uniformly.
    private static String callName(Expression e) {
        if (e instanceof StaticMethodCallExpression) return ((StaticMethodCallExpression) e).method
        if (e instanceof MethodCallExpression) return ((MethodCallExpression) e).methodAsString
        null
    }
    private static List<Expression> callArgs(Expression e) {
        Expression a = (e instanceof StaticMethodCallExpression) ? ((StaticMethodCallExpression) e).arguments :
                       (e instanceof MethodCallExpression) ? ((MethodCallExpression) e).arguments : null
        (a instanceof ArgumentListExpression) ? ((ArgumentListExpression) a).expressions : Collections.<Expression>emptyList()
    }
    /** {@code factory(param.apply(content))} — a Some-wrap of the mapped value. */
    private static boolean isFactoryOfApply(Expression e, String factory, String param, String content) {
        if (callName(e) != factory) return false
        List<Expression> actuals = callArgs(e)
        actuals.size() == 1 && isApplyOnParamToField(actuals.get(0), param, content)
    }
    /** A nullary {@code factory()} call (the none-wrap). */
    private static boolean isNullaryFactory(Expression e, String factory) {
        callName(e) == factory && callArgs(e).isEmpty()
    }
    /** {@code param.apply(content) == null}. */
    private static boolean isApplyEqNull(Expression e, String param, String content) {
        if (e instanceof NotExpression) return false   // IS-A BooleanExpression: unwrap would drop the negation
        if (e instanceof BooleanExpression) e = ((BooleanExpression) e).expression
        if (!(e instanceof BinaryExpression)) return false
        BinaryExpression b = (BinaryExpression) e
        if (b.operation.type != Types.COMPARE_EQUAL) return false
        boolean lnull = b.rightExpression instanceof ConstantExpression && ((ConstantExpression) b.rightExpression).value == null
        Expression other = lnull ? b.leftExpression : b.rightExpression
        boolean otherNull = b.leftExpression instanceof ConstantExpression && ((ConstantExpression) b.leftExpression).value == null
        (lnull || otherNull) && isApplyOnParamToField(lnull ? b.leftExpression : b.rightExpression, param, content)
    }

    /** Phase M-D — verify a carrier's bind is the lawful two-case shape `present ? (C) f.apply(content) : this`. */
    private static boolean isMultiCaseBind(ClassNode ct, String name, Object[] mc) {
        MethodNode mn = singleArgMethod(ct, name)
        if (mn == null) return false
        Expression t = caseSplitTrueExpr(mn, ((FieldNode) mc[3]).name)
        t != null && isApplyOnParamToField(t, mn.parameters[0].name, ((FieldNode) mc[2]).name)
    }
    /** Phase M-D — a carrier's map kind: 'vavr' (`present ? some(g(content)) : this`), 'optional' (`present ?
     *  (g(content)==null ? none() : some(g(content))) : this`), or null. The discriminator for the functor law. */
    private static String multiCaseMapKind(ClassNode ct, String name, Object[] mc) {
        MethodNode mn = singleArgMethod(ct, name)
        if (mn == null) return null
        Expression t = caseSplitTrueExpr(mn, ((FieldNode) mc[3]).name)
        if (t == null) return null
        String p = mn.parameters[0].name, content = ((FieldNode) mc[2]).name, some = (String) mc[0], none = (String) mc[1]
        if (isFactoryOfApply(t, some, p, content)) return 'vavr'
        if (t instanceof TernaryExpression) {
            TernaryExpression tt = (TernaryExpression) t
            if (isApplyEqNull(tt.booleanExpression, p, content) && isNullaryFactory(tt.trueExpression, none) &&
                isFactoryOfApply(tt.falseExpression, some, p, content)) return 'optional'
        }
        null
    }
    /** Phase M-D — the discriminant is wired canonically: {@code some} constructs with the discriminant arg
     *  {@code true}, {@code none} with {@code false}, so {@code present(m) ⟺ is$Some(m)} (model soundness). */
    private static boolean isCanonicalWiring(ClassNode cn, Object[] mc) {
        ctorBoolArg(staticFactory(cn, (String) mc[0], 1), Boolean.TRUE) &&
        ctorBoolArg(staticFactory(cn, (String) mc[1], 0), Boolean.FALSE)
    }
    private static boolean ctorBoolArg(MethodNode factory, Boolean expected) {
        if (factory == null) return false
        Expression body = soleReturnExpr(factory)
        if (!(body instanceof ConstructorCallExpression)) return false
        List<Expression> actuals = (((ConstructorCallExpression) body).arguments instanceof ArgumentListExpression) ?
            ((ArgumentListExpression) ((ConstructorCallExpression) body).arguments).expressions : Collections.<Expression>emptyList()
        // the boolean discriminant is the first constructor argument in the canonical idiom
        !actuals.isEmpty() && actuals.get(0) instanceof ConstantExpression && ((ConstantExpression) actuals.get(0)).value == expected
    }

    private static final Set<String> NON_NULL_NAMES = ['NonNull', 'NotNull', 'Nonnull', 'MonotonicNonNull'] as Set<String>
    /** Phase M-E — true if the content field (or its type use) carries a NullChecker-style @NonNull annotation
     *  (the Optional contract: {@code Some} never holds null). */
    static boolean hasNonNullContent(FieldNode f) {
        annHasNonNull(f?.annotations) || annHasNonNull(f?.type?.annotations)
    }
    private static boolean annHasNonNull(List<AnnotationNode> anns) {
        if (anns == null) return false
        for (AnnotationNode a : anns) {
            String n = a?.classNode?.nameWithoutPackage
            if (n != null && NON_NULL_NAMES.contains(n.substring(n.lastIndexOf('$') + 1))) return true
        }
        false
    }

    /** Phase M-E — for a *specific* carrier variable {@code handle} (a param), assume the @NonNull-content contract
     *  {@code is$Some(handle) ⟹ content(handle) != null$} (mint-once per name). A *ground* assumption, not a
     *  universal axiom — it constrains the param without forcing every constructed {@code Some(p(c))} subterm
     *  non-null (which would wrongly prove functor composition). Sound: NullChecker enforces the @NonNull. */
    private final Set<String> nnContentAsserted = new HashSet<String>()
    private void assumeNonNullContent(String name, ClassNode declared, Object handle) {
        Object[] mc = multiCaseInfo(declared)
        if (mc == null || !hasNonNullContent((FieldNode) mc[2]) || !nnContentAsserted.add(name)) return
        FieldNode cf = (FieldNode) mc[2]
        String tn = declared.nameWithoutPackage
        Object isSome = session.datatypeRecognize(tn, 'Some', handle)
        Object content = session.datatypeSelect(tn, 'Some', cf.name, handle)
        session.assertExpr(session.implies(isSome,
            session.not(session.eq(content, session.nullValue(contentSortFor(cf))))))
    }

    // ---- Phase C: the bind/map method names a carrier declares, and whether their bodies are Identity-shaped ----

    private static AnnotationNode monadicAnn(ClassNode ct) {
        ct?.annotations?.find { it?.classNode?.name?.endsWith('Monadic') }
    }
    private static String monadicMember(ClassNode ct, String member, String dflt) {
        Expression e = monadicAnn(ct)?.getMember(member)
        (e instanceof ConstantExpression && ((ConstantExpression) e).value instanceof String &&
            !((String) ((ConstantExpression) e).value).isEmpty()) ? (String) ((ConstantExpression) e).value : dflt
    }
    private static String bindMethodName(ClassNode ct) { monadicMember(ct, 'bind', 'flatMap') }
    private static String mapMethodName(ClassNode ct)  { monadicMember(ct, 'map', 'map') }

    /** Phase 136 — true if {@code cn} is a wrapper carrier whose bind AND map are the verified Identity shapes,
     *  i.e. the carrier groovy-verify can model. The auto-synthesis gates on this (others are out of scope). */
    static boolean isIdentityWrapperCarrier(ClassNode cn) {
        FieldNode cf = wrapperContentField(cn)
        cf != null && isIdentityBind(cn, bindMethodName(cn), cf) && isIdentityMap(cn, mapMethodName(cn), cf)
    }

    /** Phase M-E — true if {@code cn} is a modellable two-case carrier (canonical wiring, lawful case-split bind,
     *  a recognised map kind — Vavr or Optional). The auto-synthesis gates on this; the *verdict* (whether the
     *  laws then hold) is the synthesis's job — an Optional-style carrier is modellable yet refutes functor
     *  composition. The some-factory name (its `unit`) is {@code multiCaseInfo(cn)[0]}. */
    static boolean isModellableTwoCaseCarrier(ClassNode cn) {
        Object[] mc = multiCaseInfo(cn)
        mc != null && isCanonicalWiring(cn, mc) &&
            isMultiCaseBind(cn, bindMethodName(cn), mc) && multiCaseMapKind(cn, mapMethodName(cn), mc) != null
    }

    /** Phase M-E — the some-factory (unit) name of a recognised two-case carrier, or null. */
    static String someFactoryName(ClassNode cn) {
        Object[] mc = multiCaseInfo(cn)
        mc != null ? (String) mc[0] : null
    }

    /** The single-argument method named {@code name} on {@code ct}, or null — null too when it is overloaded
     *  (Phase 365: the name alone can't say which one the operator runs). */
    private static MethodNode singleArgMethod(ClassNode ct, String name) {
        if (ct == null) return null
        List<MethodNode> ms = (ct.methods ?: []).findAll { MethodNode mn -> mn.name == name && mn.parameters.length == 1 }
        ms.size() == 1 ? ms[0] : null
    }
    /** The (implicit-return) value expression of a single-statement method body, or null. Reads the clean
     *  pre-contract snapshot when groovy-contracts has rewritten the body (e.g. a `@Requires` guard). */
    private static Expression soleReturnExpr(MethodNode mn) {
        if (mn == null) return null
        Statement code = (Statement) mn.getNodeMetaData(ContractExpansionTransform.ORIGINAL_BODY_KEY)
        if (code == null) code = mn.code
        if (code instanceof BlockStatement) {
            List<Statement> ss = ((BlockStatement) code).statements
            if (ss.size() != 1) return null
            code = ss.get(0)
        }
        if (code instanceof ReturnStatement) return ((ReturnStatement) code).expression
        if (code instanceof ExpressionStatement) return ((ExpressionStatement) code).expression
        null
    }
    /** True if {@code e} is {@code <paramName>.apply(<fieldName>)}. */
    private static boolean isApplyOnParamToField(Expression e, String paramName, String fieldName) {
        if (e instanceof CastExpression) e = ((CastExpression) e).expression
        if (!(e instanceof MethodCallExpression)) return false
        MethodCallExpression mc = (MethodCallExpression) e
        if (mc.methodAsString != 'apply' || !(mc.objectExpression instanceof VariableExpression) ||
            ((VariableExpression) mc.objectExpression).name != paramName) return false
        List<Expression> actuals = argList(mc)
        actuals.size() == 1 && actuals.get(0) instanceof VariableExpression && ((VariableExpression) actuals.get(0)).name == fieldName
    }
    /** The single value expression of a closure literal's body, or null. */
    static Expression soleClosureExpr(ClosureExpression cl) {
        Statement code = cl?.code
        if (code instanceof BlockStatement) {
            List<Statement> ss = ((BlockStatement) code).statements
            if (ss.size() != 1) return null
            code = ss.get(0)
        }
        if (code instanceof ReturnStatement) return ((ReturnStatement) code).expression
        if (code instanceof ExpressionStatement) return ((ExpressionStatement) code).expression
        null
    }

    /** Phase C — apply a function-valued argument to {@code arg}: an uninterpreted-function symbol for a named
     *  function (the bind/map of left identity), or beta-reduction for a single-parameter closure literal — which
     *  is how the {@code unit} ({@code x -> new C(x)}) and {@code identity} ({@code x -> x}) functions of the
     *  right-/functor-identity laws reach a carrier. Returns null for forms not yet modelled (e.g. method refs). */
    /** The SMT range of {@code f.apply(...)} from {@code f}'s declared return type: an {@code Object} return uses
     *  the shared value sort (not the Int default), a carrier return its datatype, anything else its natural sort;
     *  an unknown return type falls back to {@code defaultRange}. */
    private Object functionRange(String fname, Object defaultRange) {
        ClassNode rt = functionReturnTypes.get(fname)
        if (rt == null) return defaultRange
        if (rt.name == 'java.lang.Object') return session.declareSort('Object')
        sortFor(rt)
    }

    private Object applyFunction(Expression fexpr, Object arg, Object defaultRange) {
        if (fexpr instanceof VariableExpression) {
            String fn = fnName(((VariableExpression) fexpr).name)
            return session.applyUF('apply$' + fn, [arg], functionRange(fn, defaultRange))
        }
        if (fexpr instanceof ClosureExpression) {
            ClosureExpression cl = (ClosureExpression) fexpr
            Parameter[] ps = cl.parameters
            Expression body = soleClosureExpr(cl)
            if (ps != null && ps.length == 1 && body != null) {
                Map<String, Object> b = new LinkedHashMap<String, Object>()
                b.put(ps[0].name, arg)
                return translateWith(body, b)
            }
        }
        null
    }

    /** Phase C — verify (not assume) a carrier's bind is the Identity shape `(C) f.apply(field)`. */
    private static boolean isIdentityBind(ClassNode ct, String name, FieldNode cf) {
        MethodNode mn = singleArgMethod(ct, name)
        mn != null && isApplyOnParamToField(soleReturnExpr(mn), mn.parameters[0].name, cf.name)
    }
    /** Phase C — verify a carrier's map is the Identity shape `new C(p.apply(field))`. */
    private static boolean isIdentityMap(ClassNode ct, String name, FieldNode cf) {
        MethodNode mn = singleArgMethod(ct, name)
        if (mn == null) return false
        Expression body = soleReturnExpr(mn)
        if (!(body instanceof ConstructorCallExpression)) return false
        ConstructorCallExpression cce = (ConstructorCallExpression) body
        if (cce.type?.nameWithoutPackage != ct.nameWithoutPackage) return false
        List<Expression> cargs = (cce.arguments instanceof ArgumentListExpression) ?
            ((ArgumentListExpression) cce.arguments).expressions : Collections.<Expression>emptyList()
        cargs.size() == 1 && isApplyOnParamToField(cargs.get(0), mn.parameters[0].name, cf.name)
    }

    /**
     * The Z3 sort name for an enum class — its source-level simple name with any inner-class
     * binary-name prefix stripped (so {@code C$Color} → {@code Color}). The CONTRACT-side enum
     * literal {@code Color.RED} (re-parsed from text, unresolved receiver name "Color") and the
     * BODY-side {@code Color.RED} (resolved to the inner-class binary "C$Color") then agree on
     * the same sort. Phase 524 — when two of the module's enums share the simple name, each is
     * named by its dotted nested name ({@code C.L}, {@code D.L}) instead: two sorts, their own
     * constants and counts (the contract side is normalised to the same spelling).
     */
    private String enumSortName(ClassNode t) {
        String n = t.nameWithoutPackage
        int dollar = n.lastIndexOf('$')   // String-overload — finds the last '$' separator if present
        String simple = dollar >= 0 ? n.substring(dollar + 1) : n
        ambiguousEnumNames.contains(simple) ? n.replace('$', '.') : simple
    }

    /** Phase 524 — a contract's or body snapshot's enum name as its sort is named: itself, or for a simple name two
     *  enums share, the one this method's class sees ({@code L} in {@code C} is {@code C.L}). */
    private String canonicalEnumName(String name) {
        if (name == null || !ambiguousEnumNames.contains(name)) return name
        ContractNormalizer.resolveEnumName(vcMethod?.declaringClass, name) ?: name
    }

    private static boolean isIntLikeType(ClassNode t) {
        String n = t?.name
        n == 'int' || n == 'long' || n == 'short' || n == 'byte' || n == 'char' ||
            n == 'java.lang.Integer' || n == 'java.lang.Long' || n == 'java.lang.Short' ||
            n == 'java.lang.Byte' || n == 'java.lang.Character'
    }

    /**
     * Phase 98b — Groovy truth of the first operand {@code a} of an Elvis {@code a ?: b}, as the {@code ite}
     * condition. Type-directed and sound per kind: integral {@code a != 0}; {@code String} non-null ∧
     * non-empty (seq length); a plain object reference non-null. Returns null (caller skips loudly) for
     * anything whose truth this doesn't model — a non-nameable operand (no nullity oracle), a decimal/boolean,
     * an array, a class that customises {@code asBoolean()} (its truth is whatever that returns, not non-null),
     * or a collection/{@code Map} (no single-term SMT value to thread through the {@code ite} — the operand
     * doesn't translate, so the Elvis skips before reaching here).
     */
    private Object groovyTruth(Expression operand, Object aTerm) {
        ClassNode t = declaredTypeOf(operand)
        if (isIntLikeType(t)) {
            Object nonZero = session.ne(aTerm, session.intLit(0L))
            // Phase 507 — a boxed one's null is false too: `n ?: 5` on a null `Integer n` is 5. Its int term is free
            // there, so the bare `n != 0` refuted that (`fails on: f(null)`).
            if (ClassHelper.isPrimitiveType(t) || !(operand instanceof VariableExpression)) return nonZero
            return session.and([session.not(nullityOf(((VariableExpression) operand).name)), nonZero])
        }
        if (!(operand instanceof VariableExpression)) return null      // need a name for the nullity oracle
        String name = ((VariableExpression) operand).name
        if (isStringReceiver(operand)) {
            return session.and([session.not(nullityOf(name)),
                                session.gt(session.stringLength(aTerm), session.intLit(0L))])
        }
        if (isPlainObjectTruth(t)) return session.not(nullityOf(name))
        null
    }

    /** Phase 507 — {@code e}'s type, or a name's declared one where it carries none: a contract's re-parsed name is
     *  {@code Object}, and an {@code Integer n} there was taken as a plain object, its truth non-null alone — so
     *  {@code @Ensures({ result == (n ?: 5) })} read {@code n ?: 5} as 0 for {@code n == 0}, and proved a body that
     *  returns 0. */
    private ClassNode declaredTypeOf(Expression e) {
        ClassNode t = e.getType()
        if (!(e instanceof VariableExpression) || t != null && t.name != 'java.lang.Object') return t
        String vn = ((VariableExpression) e).name
        ClassNode d = scalarTypes?.get(vn)
        if (d == null && vcMethod != null) d = vcMethod.parameters.find { Parameter p -> p.name == vn }?.type
        d ?: t
    }

    private static boolean isCollectionOrMapType(ClassNode t) {
        if (t == null) return false
        ClassNode coll = ClassHelper.make(Collection)
        ClassNode map = ClassHelper.make(Map)
        t == coll || t == map || t.implementsInterface(coll) || t.implementsInterface(map) || t.isDerivedFrom(coll)
    }

    /** Phase 98b — a reference whose Groovy truth is exactly non-null: not a primitive/number/boolean, not a
     *  String/GString or collection (those add non-emptiness), and not a class overriding {@code asBoolean()}. */
    private static boolean isPlainObjectTruth(ClassNode t) {
        if (t == null || t.isArray() || ClassHelper.isPrimitiveType(t)) return false
        String n = t.name
        if (n == 'java.lang.String' || n == 'groovy.lang.GString' || n == 'java.lang.Boolean' ||
            n == 'java.lang.Double' || n == 'java.lang.Float' || n == 'java.lang.Number' ||
            n == 'java.math.BigDecimal' || n == 'java.math.BigInteger') return false
        if (isIntLikeType(t) || isCollectionOrMapType(t)) return false
        try { if (!t.getMethods('asBoolean').isEmpty()) return false } catch (Throwable ignored) {}
        true
    }

    private static boolean isEnumLikeType(ClassNode t) {
        try {
            return t != null && t.superClass != null && t.superClass.name == 'java.lang.Enum'
        } catch (Throwable ignored) {
            return false
        }
    }

    /**
     * True if {@code name} matches an enum class that's been seen as a set/map/list element type
     * for the current method (Phase 27). Used by the default {@link #translate} path to recognise
     * a pre-resolution enum literal {@code Color.RED} (which parses as
     * PropertyExpression(VariableExpression("Color"), "RED")) outside the expected-sort dispatch
     * of {@link #translateInSort}. Computed lazily and cached on first use.
     */
    private Set<String> knownEnumNames = null
    /**
     * Phase 28 — if {@code e} is the shape {@code <EnumClass>.values()} (no arguments), return the
     * enum's constant count; null otherwise. Two receiver shapes, both for <b>body</b> expressions:
     * {@code ClassExpression} (resolved body code) counted from the type directly, and
     * {@code VariableExpression} looked up in {@link #enumDomainSizes} — needed because the
     * clean-body <i>snapshot</i> is captured at CONVERSION, so its expressions can carry the
     * unresolved receiver too (e.g. an {@code if} guard the postcondition path replays).
     * <b>Contract</b> positions no longer reach here: {@code ContractNormalizer} pre-folds the
     * re-parsed {@code values().length}/{@code .size()} to the literal count (Phase 183), so
     * {@code @Requires({ k < Color.values().length })} arrives as {@code k < 3}.
     */
    private Integer enumValuesCountFor(Expression e) {
        if (!(e instanceof MethodCallExpression)) return null
        MethodCallExpression mce = (MethodCallExpression) e
        if (mce.methodAsString != 'values') return null
        if (!argList(mce).isEmpty()) return null
        Expression recv = mce.objectExpression
        if (recv instanceof ClassExpression) {
            ClassNode t = ((ClassExpression) recv).type
            if (t != null && (t.isEnum() || isEnumLikeType(t))) {
                int count = countEnumConstants(t)
                return count > 0 ? count : null
            }
        }
        if (recv instanceof VariableExpression) {
            return enumDomainSizes.get(canonicalEnumName(((VariableExpression) recv).name))
        }
        null
    }

    /**
     * Count the actual enum constants of {@code t} — delegated to {@link ContractNormalizer}
     * (which also uses it for the values().length fold scope).
     */
    private static int countEnumConstants(ClassNode t) {
        return ContractNormalizer.countEnumConstants(t)
    }

    /**
     * Assert that a freshly-minted enum-sorted scalar inhabits its enum's finite domain:
     * {@code v == c1 ∨ … ∨ cN} over the enum's constants. Z3 models an enum as an *open* uninterpreted
     * sort, so without this fact a parameter of type {@code L} could be some element outside the declared
     * constants — which silently defeats any property that holds only because the lattice is finite (e.g.
     * a two-element security lattice's join being an upper bound). Sound (the disjunction is always true)
     * and quantifier-free (asserted per scalar, not as a {@code ∀}), so no trigger fragility. Applies only
     * to enum-typed scalars in {@link #scalarTypes}; set/map element domains keep their own coverage axioms.
     */
    private void assertEnumDomainClosure(String name, Object sort, Object v) {
        ClassNode t = scalarTypes.get(name)
        if (t == null || !(t.isEnum() || isEnumLikeType(t))) return
        List<String> consts = enumConstantNames(t)
        if (consts.isEmpty()) return
        List<Object> disj = new ArrayList<Object>()
        for (String cn : consts) disj.add(session.eq(v, session.litOfSort(sort, cn)))
        Object closed = disj.size() == 1 ? disj.get(0) : session.or(disj)
        // Phase 518 — a parameter's null is no constant: its value is the sort's own null literal (`null` can't name a
        // constant, so it's distinct from each), and a map read keyed by it (`m[p]`) is the null key's entry, as Groovy
        // reads it; two nulls are that one value. A parameter's flag here is its entry flag (minted with its value)
        if (vcMethod?.parameters?.any { it.name == name }) {
            session.assertExpr(session.ite(nullityOf(name), session.eq(v, session.litOfSort(sort, 'null')), closed))
            return
        }
        // Phase 521 — a field's too (the class's own): tied to its flag when that's still the entry
        // one, the flag nullityOf mints (a precondition's `level == null` reads it first); a later one (a write rebound
        // it) isn't this value's, so then a null is allowed, untied: sound, weaker
        if (isEnumFieldName(name)) {
            Object nl = session.eq(v, session.litOfSort(sort, 'null'))
            String key = scoped(name)
            Object entry = session.boolVar(symFor(key) + '?null')
            Object bound = nullEnv.get(key)
            session.assertExpr(bound == null || bound.equals(entry) ? session.ite(nullityOf(name), nl, closed) : session.or([nl, closed]))
            return
        }
        session.assertExpr(closed)
    }

    /** Phase 521 — {@code name} is an instance field of the method's class (not a parameter's shadowing name); Phase
     *  522 — or a receiver's ({@code b$f}) */
    private boolean isEnumFieldName(String name) {
        MethodNode m = vcMethod
        if (m == null || name == null) return false
        if (name.contains('$')) return receiverFieldType(name) != null
        if (m.parameters.any { it.name == name }) return false
        FieldNode f = fieldOf(m.declaringClass, name)
        f != null && !f.isStatic()
    }

    private static FieldNode fieldOf(ClassNode t, String n) {
        for (ClassNode c = t; c != null && c.name != 'java.lang.Object'; c = c.superClass) {
            FieldNode f = c.getDeclaredField(n)
            if (f != null) return f
        }
        null
    }

    private boolean isKnownEnumName(String name) {
        if (knownEnumNames == null) {
            knownEnumNames = new HashSet<String>()
            setElementTypes.values().each { ClassNode t ->
                if (t != null && (t.isEnum() || isEnumLikeType(t))) knownEnumNames.add(enumSortName(t))
            }
            mapTypes.values().each { ClassNode[] pair ->
                if (pair[0] != null && (pair[0].isEnum() || isEnumLikeType(pair[0]))) knownEnumNames.add(enumSortName(pair[0]))
                if (pair[1] != null && (pair[1].isEnum() || isEnumLikeType(pair[1]))) knownEnumNames.add(enumSortName(pair[1]))
            }
            listElementTypes.values().each { ClassNode t ->
                if (t != null && (t.isEnum() || isEnumLikeType(t))) knownEnumNames.add(enumSortName(t))
            }
            scalarTypes.values().each { ClassNode t ->
                if (t != null && (t.isEnum() || isEnumLikeType(t))) knownEnumNames.add(enumSortName(t))
            }
            // Phase 522 — an object parameter's enum fields' (`b.level == L.A`, a contract's `L` a name)
            objectParams?.values()?.each { ClassNode rt ->
                for (ClassNode c = rt; c != null && c.name != 'java.lang.Object'; c = c.superClass) {
                    for (FieldNode f : c.fields) if (!f.isStatic() && (f.type.isEnum() || isEnumLikeType(f.type))) knownEnumNames.add(enumSortName(f.type))
                }
            }
            // Phase 524 — the module's enums by their sorts' names (`D.L.A` in a contract on a `C.L` parameter: another
            // type's constant, never equal to it), unless a parameter has the name
            vcMethod?.declaringClass?.module?.classes?.each { ClassNode t ->
                if (t.isEnum() && !vcMethod.parameters.any { it.name == enumSortName(t) }) knownEnumNames.add(enumSortName(t))
            }
        }
        knownEnumNames.contains(canonicalEnumName(name))
    }

    /** The Z3 sort for the element type of a set receiver name, or Int if unknown / Int-element. */
    Object setElementSort(String name) { sortFor(setElementTypes.get(name)) }
    /** The Z3 sort for a map receiver's key type. */
    Object mapKeySort(String name) {
        ClassNode[] pair = mapTypes.get(name)
        sortFor(pair != null ? pair[0] : null)
    }
    /**
     * The Z3 sort for a map receiver's value type. For a nested-set map {@code Map<K, Set<V>>}
     * (Phase 36), this is the characteristic-array sort {@code Array<V, Int>} so the map's
     * declared handle has the right shape for {@code select(map, k)} to return an array term.
     */
    Object mapValueSort(String name) {
        ClassNode nestedElem = nestedSetValueTypes.get(name)
        if (nestedElem != null) {
            return session.arraySort(sortFor(nestedElem), session.intSort())
        }
        ClassNode[] pair = mapTypes.get(name)
        sortFor(pair != null ? pair[1] : null)
    }

    /**
     * Phase 36 — the inner set's element {@link ClassNode} for a {@code Map<_, Set<V>>}, or null
     * for a non-nested map. Used by the {@code m[k].contains}/{@code m[k].containsAll} lowerings
     * to route the argument through the right element sort.
     */
    ClassNode nestedSetElementTypeFor(String mapName) { nestedSetValueTypes.get(mapName) }
    /** The Z3 sort for the element type of a list receiver name, or Int if unknown. */
    Object listElementSort(String name) { sortFor(listElementTypes.get(name)) }

    /** The Z3 sort for a declared Groovy {@code ClassNode}, mirroring {@link #sortFor}. */
    Object sortForType(ClassNode t) { sortFor(t) }

    /**
     * Get-or-declare an integer SMT variable for a source-level name.
     * Idempotent — the same name returns the same handle, so a
     * variable referenced in both the path condition and the
     * precondition refers to the same SMT constant.
     */
    Object varFor(String name) {
        // Phase 45 — under a foreign-receiver context, a bare field reference (no qualifier)
        // resolves to the receiver-qualified entity. So {@code count} inside a translated copy
        // of {@code b}'s class invariant becomes {@code b$count}, distinct from this-class's
        // own {@code count}.
        if (receiverPrefix != null && receiverFields.contains(name)) {
            // Phase 89 — when the receiver is alias-modelled, a bare field reference in its assumed
            // invariant must read through the SAME identity-keyed map as an explicit `recv.field` read,
            // or the assumed invariant (`count >= 0`) wouldn't constrain the map read `select(count$, id)`.
            Object cell = mapFieldRead(receiverPrefix, name)
            if (cell != null) return cell
            return fieldVar(receiverPrefix + '$' + name)
        }
        // Phase 27 step 9 — a non-Int scalar (String, Enum) parameter/field dispatches to
        // varForOfSort, which caches in sortedEnv. The standard env stays Int-only so the
        // counterexample model walk (which iterates Z3Backend.vars) keeps pinning Int values
        // unchanged for everything else.
        ClassNode declared = scalarTypes.get(name)
        if (declared != null) {
            Object sort = sortFor(declared)
            if (sort != session.intSort()) {
                Object h = varForOfSort(name, sort)
                assumeNonNullContent(name, declared, h)   // Phase M-E — a @NonNull-content carrier param's content is non-null when Some
                return h
            }
        }
        // Phase 48b — boolean local: mint a Bool variable (not Int) so subsequent {@code not(v)},
        // {@code and([v, …])} etc. translate without a sort-mismatch crash. {@code env} caches
        // it by name, so a follow-up bind to a concrete BoolExpr (e.g. {@code composite = true}
        // in a loop body) replaces it under the same key.
        if (booleanLocals.contains(name)) {
            Object cached = env.get(name)
            if (cached != null) return cached
            Object v = session.boolVar(name)
            env.put(name, v)
            return v
        }
        return varForRaw(name)
    }

    /** Phase 433 — the object parameters this path wrote a field through ({@code c.n = v}), whose class invariant is
     *  re-proved at its exit. */
    final Set<String> writtenObjectParams = new LinkedHashSet<String>()

    /** Phase 431 — an object parameter's field {@code c$f}: Bool when the field is a boolean, Int otherwise. */
    private Object fieldVar(String name) {
        Object en = receiverSortedField(name)   // Phase 522, 526
        if (en != null) return en
        if (!booleanLocals.contains(name)) return varForRaw(name)
        Object cached = env.get(name)
        if (cached != null) return cached
        Object v = session.boolVar(name)
        env.put(name, v)
        v
    }

    /** Phase 522 — a receiver's enum field ({@code b$level}): a value of the enum's sort, not an Int, under the domain
     *  closure tied to its null flag (Phase 521's, which {@link #isEnumFieldName} takes for a receiver's field too).
     *  Phase 526 — a String field too ({@code b$s}), a value of the String sort, so {@code b.s == 'x'} and
     *  {@code b.s.length()} are the string theory's */
    private Object receiverSortedField(String name) {
        ClassNode ft = receiverFieldType(name)
        if (ft == null || !(ft.isEnum() || isEnumLikeType(ft) || ft.name == 'java.lang.String')) return null
        scalarTypes.putIfAbsent(name, ft)
        varForOfSort(name, sortForType(ft))
    }

    /** Phase 522 — {@code b$f}'s declared type, for an object parameter {@code b} with an instance field {@code f} */
    private ClassNode receiverFieldType(String name) {
        int cut = name == null ? -1 : name.indexOf('$')
        if (cut <= 0) return null
        ClassNode rt = objectParams?.get(name.substring(0, cut))
        FieldNode f = rt == null ? null : fieldOf(rt, name.substring(cut + 1))
        f == null || f.isStatic() ? null : f.type
    }

    /** Phase 45 — raw Int variable lookup without receiver-context or non-Int-sort routing. */
    private Object varForRaw(String name) {
        Object cached = env.get(name)
        if (cached != null) return cached
        Object v = session.intVar(name)
        assumeIntegralRange(name, v)
        env.put(name, v)
        v
    }

    /**
     * Phase 333 — a free value of an {@code int}/{@code long} name (its first mint, or a havoc) lies in the JVM range.
     * The loop VCs read a loop-written local at an arbitrary iteration as a fresh value constrained only by the
     * invariant, so without this a counterexample could pick {@code k = 2147483648}, which no {@code int} holds
     * (a false refutation, and a repro nobody can run). Sound by the JVM's type contract, like the size oracle's bound.
     */
    private void assumeIntegralRange(String name, Object v) {
        Integer bits = integralNames?.get(name)
        if (bits == null) return
        long lo = bits == 64 ? Long.MIN_VALUE : -(1L << (bits - 1))   // Phase 552 — a byte's 8 and a short's 16 too
        long hi = bits == 64 ? Long.MAX_VALUE : (1L << (bits - 1)) - 1
        session.assertDomainFact(session.and([session.le(session.intLit(lo), v), session.le(v, session.intLit(hi))]))   // Phase 473
    }

    /** Per-sort variable bindings (Phase 27), keyed by {@code name + ':' + sortHandle.toString()}. */
    private final Map<String, Object> sortedEnv = [:]

    /**
     * The non-Int analogue of {@link #varFor} — get-or-declare an SMT constant of the given sort for
     * {@code name}. For the Int sort, delegates to {@link #varFor} so the existing env / counterexample
     * walk continues to pin Int values. Used by {@link #translateInSort} when a variable appears in a
     * known non-Int position (set element, map key, etc.).
     */
    Object varForOfSort(String name, Object sort) {
        if (sort == session.intSort()) return varFor(name)
        // Phase 130 — honour an explicit env binding first, exactly as varForRaw does for the Int path. A
        // `translateWith` overlay (notably combiner inlining, which binds a formal to its actual-argument handle)
        // writes into `env`; without this, a String/Enum-typed name would skip that binding and mint a fresh
        // unconstrained constant from sortedEnv — silently dropping the binding when a combiner formal's name
        // collides with a surrounding String variable (e.g. inlining `op(a,b)` where `a` is also a method param).
        Object bound = env.get(name)
        if (bound != null) return bound
        String key = name + ':' + sort.toString()
        Object cached = sortedEnv.get(key)
        if (cached != null) return cached
        Object v = session.varOfSort(name, sort)
        sortedEnv.put(key, v)
        assertEnumDomainClosure(name, sort, v)
        v
    }

    /**
     * Translate {@code e} with an <em>expected sort</em>: a literal or variable in a known non-Int
     * position (e.g. the argument to {@code Set<String>.contains}) needs to dispatch to {@link
     * #varForOfSort}/{@link SmtSession#litOfSort} rather than the default Int path. For complex
     * expressions or the Int default sort, falls through to the existing {@link #translate}.
     */
    Object translateInSort(Expression e, Object expectedSort) {
        if (e == null) return null
        if (expectedSort == session.intSort()) return translate(e)
        if (expectedSort == session.realSort()) return asReal(e)   // Phase 70 — decimal element value
        // Phase C — a carrier content read (`m.v` / `new C(x).v`) is the datatype selector, not an enum constant;
        // translate it directly so it isn't mis-handled by the PropertyExpression-as-enum branch below.
        if (e instanceof PropertyExpression && isCarrierContentRead((PropertyExpression) e)) return translate(e)
        if (e instanceof ConstantExpression) {
            Object v = ((ConstantExpression) e).value
            if (v instanceof String) return session.litOfSort(expectedSort, (String) v)
            // Other literal kinds in a non-Int position are out of fragment (today).
            return null
        }
        if (e instanceof VariableExpression) {
            return varForOfSort(((VariableExpression) e).name, expectedSort)
        }
        if (e instanceof PropertyExpression) {
            // Enum constant: `Color.RED` reaches the encoder in two AST shapes — pre-resolution
            // `PropertyExpression(VariableExpression(Color), RED)` (the form a re-parsed contract
            // carries) and post-resolution `PropertyExpression(ClassExpression(C$Color), RED)` (the
            // form the live method body carries after type checking). Both must lower to the SAME
            // Z3 constant so a body's `s.add(Color.RED)` connects to a contract's `Color.RED in s`.
            // Solution: intern by the property name alone — the expected sort (passed in by the
            // caller, derived from the receiver type) already disambiguates cross-enum constants
            // (Suit.RED vs Color.RED reach distinct expected sorts, so a property key of "RED"
            // doesn't collide).
            PropertyExpression pe = (PropertyExpression) e
            Expression obj = pe.objectExpression
            // Phase 522 — not an object parameter's field (`m[b.level]`): that's the field's value, not a constant `level`;
            // Phase 526 — before the String guard below, so a String field `b.s` is the String-sorted `b$s`
            if (obj instanceof VariableExpression && objectParams?.containsKey(((VariableExpression) obj).name)) return translate(e)
            // Phase 417 — never in the String sort: a string-valued `t.name` isn't an enum constant, and was read as
            // the literal "name"
            if (expectedSort == session.declareSort('String')) return null
            if (obj instanceof ClassExpression || obj instanceof VariableExpression) {
                return session.litOfSort(expectedSort, pe.propertyAsString)
            }
        }
        // Phase 211 — a ternary in a non-Int position descends: condition in the Bool world, both
        // value branches in the expected sort (a String-valued pure helper's body is exactly this shape).
        if (e instanceof TernaryExpression) {
            TernaryExpression te = (TernaryExpression) e
            Object cnd = translate(te.booleanExpression)
            Object tv = translateInSort(te.trueExpression, expectedSort)
            Object fv = translateInSort(te.falseExpression, expectedSort)
            if (cnd == null || tv == null || fv == null) return null
            return session.ite(cnd, tv, fv)
        }
        // Anything else: best-effort fall back to the Int path (will likely return null, which the
        // caller treats as outside-fragment).
        translate(e)
    }

    /**
     * Explicit binding, used to wire formal parameters to actual-argument expressions.
     * Phase 47h — when {@code name} is recorded in {@link #scalarTypes} as a non-Int type
     * (String / Enum), also populate {@link #sortedEnv} so subsequent {@link #varForOfSort}
     * lookups (used by the GString interpolation path and other String-typed dispatches)
     * see the bound term rather than minting a fresh unconstrained constant.
     */
    void bind(String name, Object handle) {
        env.put(name, handle)
        ClassNode declared = scalarTypes.get(name)
        if (declared != null) {
            Object sort = sortFor(declared)
            if (sort != session.intSort()) {
                sortedEnv.put(name + ':' + sort.toString(), handle)
            }
        }
    }

    /** Current scalar/array binding, or null if unbound — for save/restore around a call's framing. */
    Object peekVar(String name) { env.get(name) }
    Object peekArray(String name) { arrEnv.get(name) }
    Object peekSize(String name) { sizeEnv.get(name) }
    Object peekNullity(String name) { nullEnv.get(name) }

    /** Put back a {@link #peekNullity} binding, removing one the name didn't have. */
    void restoreNullity(String name, Object saved) { if (saved != null) nullEnv.put(name, saved) else nullEnv.remove(name) }

    /** Phase 421 — the flag the last contracted call's {@code result == null} read: its own, so the name its value is
     *  assigned to can take it (set by the checker's caller-side framing, taken by whoever binds that name). */
    Object lastCallResultNullity = null

    /** Phase 323 — the list oracles bound under {@code name} (contents, size, nullity), for a save/restore around a
     *  temporary alias; {@link #restoreListOracles} puts them back, removing any the name didn't have. */
    Object[] saveListOracles(String name) {
        [arrEnv.get(name), sizeEnv.get(name + '.size'), nullEnv.get(name), arrEnv.get(name + '$nullElem'),   // Phase 446
         setEnv.get(name), arrEnv.get(mapValsKey(name)), setEnv.get(mapKeysKey(name)),                       // Phase 447
         shadowSuffix.get(name), arrEnv.get(mapVnullKey(name))] as Object[]                                     // Phase 448, 483
    }

    void restoreListOracles(String name, Object[] saved) {
        if (saved[0] != null) arrEnv.put(name, saved[0]) else arrEnv.remove(name)
        if (saved[1] != null) sizeEnv.put(name + '.size', saved[1]) else sizeEnv.remove(name + '.size')
        if (saved[2] != null) nullEnv.put(name, saved[2]) else nullEnv.remove(name)
        if (saved.length > 3) { if (saved[3] != null) arrEnv.put(name + '$nullElem', saved[3]) else arrEnv.remove(name + '$nullElem') }
        if (saved.length > 6) {   // Phase 447
            if (saved[4] != null) setEnv.put(name, saved[4]) else setEnv.remove(name)
            if (saved[5] != null) arrEnv.put(mapValsKey(name), saved[5]) else arrEnv.remove(mapValsKey(name))
            if (saved[6] != null) setEnv.put(mapKeysKey(name), saved[6]) else setEnv.remove(mapKeysKey(name))
        }
        if (saved.length > 7) { if (saved[7] != null) shadowSuffix.put(name, (String) saved[7]) else shadowSuffix.remove(name) }
        if (saved.length > 8) { if (saved[8] != null) arrEnv.put(mapVnullKey(name), saved[8]) else arrEnv.remove(mapVnullKey(name)) }   // Phase 483
    }

    /**
     * Phase 45c — snapshot the encoder's mutable binding state so it can be restored after
     * exploring a side branch. Used by {@code LoopEncoder}'s {@code if}-statement handling to
     * apply each branch in turn and then ITE-combine the resulting bindings. Captures the
     * binding maps that {@link #bind}/{@link #bindArray}/{@link #bindSize}/{@link #bindSet}/
     * {@link #tryRecordFactoryAssign} mutate; the factory record map is captured too so a
     * conditional mutation can roll back the record if the else-branch didn't make the same
     * change.
     */
    @CompileStatic
    static class EncoderSnapshot {
        Map<String, Object> env
        Map<String, Object> arrEnv
        Map<String, Object> sizeEnv
        Map<String, Object> setEnv
        Map<String, Object> nullEnv
        Map<String, FactoryContainer> localFactories
        Set<String> immutableRangeLocals
    }

    EncoderSnapshot snapshotState() {
        EncoderSnapshot snap = new EncoderSnapshot()
        snap.env = new LinkedHashMap<String, Object>(env)
        snap.arrEnv = new LinkedHashMap<String, Object>(arrEnv)
        snap.sizeEnv = new LinkedHashMap<String, Object>(sizeEnv)
        snap.setEnv = new LinkedHashMap<String, Object>(setEnv)
        snap.nullEnv = new LinkedHashMap<String, Object>(nullEnv)
        snap.localFactories = new LinkedHashMap<String, FactoryContainer>(localFactories)
        snap.immutableRangeLocals = new HashSet<String>(immutableRangeLocals)
        snap
    }

    void restoreState(EncoderSnapshot snap) {
        env.clear(); env.putAll(snap.env)
        arrEnv.clear(); arrEnv.putAll(snap.arrEnv)
        sizeEnv.clear(); sizeEnv.putAll(snap.sizeEnv)
        setEnv.clear(); setEnv.putAll(snap.setEnv)
        nullEnv.clear(); nullEnv.putAll(snap.nullEnv)
        localFactories.clear(); localFactories.putAll(snap.localFactories)
        immutableRangeLocals.clear(); immutableRangeLocals.addAll(snap.immutableRangeLocals)
    }

    /** Locals bound from a *bare* range literal `lo..hi` — immutable, so an element write throws at runtime. */
    private final Set<String> immutableRangeLocals = new HashSet<String>()
    boolean isImmutableRange(String name) { immutableRangeLocals.contains(name) }

    /**
     * Translate {@code expr} with {@code bindings} (source-name → handle) applied
     * over the current environment, then restore it. Used to assume a callee's
     * {@code @Ensures} in the caller's context — its formal parameters substituted
     * by the actual-argument handles, and {@code result} by the call's result
     * (Phase 7 inter-procedural reasoning).
     */
    Object translateWith(Expression expr, Map<String, Object> bindings) {
        Map<String, Object> prev = new LinkedHashMap<String, Object>()
        List<String> added = new ArrayList<String>()
        for (Map.Entry<String, Object> e : bindings.entrySet()) {
            if (env.containsKey(e.key)) prev.put(e.key, env.get(e.key)) else added.add(e.key)
            env.put(e.key, e.value)
        }
        try {
            return translate(expr)
        } finally {
            for (String k : added) env.remove(k)
            for (Map.Entry<String, Object> e : prev.entrySet()) env.put(e.key, e.value)
        }
    }

    /**
     * Re-bind {@code name} to a fresh, unconstrained integer — "havoc". Used by
     * symbolic execution when an assignment's right-hand side is outside the
     * fragment (e.g. {@code s = s + a[i]}): the variable's value becomes unknown
     * rather than aborting the whole analysis. Sound for the verification
     * conditions, which only ever get harder under havoc.
     */
    /** Phase 209 — the method whose VC this encoder builds (null for bare encoders); see TheoryApi. */
    private final MethodNode vcMethod

    @Override
    MethodNode currentMethod() { vcMethod }

    /** Phase 346 — {@code tag} names why: {@code havoc} (a loop's write) or {@code unmodelled} (a value the encoder
     *  can't translate), which the counterexample display and the repro builder tell apart. */
    Object havoc(String name, String tag = 'havoc') {
        // Phase 205 — havoc in the name's OWN sort: a boolean local havocked as an Int handle later
        // crashes the guard translation (`Cannot cast IntExpr to BoolExpr` — the inner-loop `found`
        // flag). The prior binding's sort is the authority; unbound names default to Int as before.
        Object prev = env.get(name)
        String hn = name + '$' + tag + '$' + (havocCounter++)
        Object v
        if (prev != null && session.isBool(prev)) v = session.boolVar(hn)
        else if (prev != null && session.isReal(prev)) v = session.realVar(hn)
        else { v = session.intVar(hn); assumeIntegralRange(name, v) }
        env.put(name, v)
        v
    }

    /** Phase 390 — {@link #havoc} in the name's own sort, named as a call's havoc ({@code havoc$<name>$<n>}), which the
     *  counterexample shows as "(after a call)". */
    Object havocByCall(String name) {
        Object prev = env.get(name)
        String hn = 'havoc$' + name + '$' + (havocCounter++)
        Object v
        if (prev != null && session.isBool(prev)) v = session.boolVar(hn)
        else if (prev != null && session.isReal(prev)) v = session.realVar(hn)
        else { v = session.intVar(hn); assumeIntegralRange(name, v) }
        env.put(name, v)
        v
    }

    /** Phase 404 — for each array the method can name (a parameter, a field, a static), the others that may be the same
     *  array (an element type it could share). A write into one is a write into whichever of them it is. */
    Map<String, Set<String>> mayShare = Collections.<String, Set<String>> emptyMap()

    /** Phase 413 — the receivers' array fields this method reads as named arrays (`h.arr` is the array `h$arr`): set
     *  by the checker only for a method that writes no array and nothing through an object parameter, so each is the
     *  same array, with the same contents, from entry to exit. */
    Set<String> receiverArrays = Collections.<String> emptySet()

    /** Phase 500 — the receivers' list fields this method reads as named lists ({@code b.xs} is the list {@code b$xs}):
     *  set by the checker, under {@link #receiverArrays}' conditions. */
    Set<String> receiverLists = Collections.<String> emptySet()

    /** Phase 500 — the named list {@code e} reads, when it is a modelled receiver's list field ({@code b.xs}). */
    String receiverFieldList(Expression e) {
        if (receiverLists.isEmpty() || !(e instanceof PropertyExpression)) return null
        PropertyExpression pe = (PropertyExpression) e
        if (!(pe.objectExpression instanceof VariableExpression) || pe.propertyAsString == null || pe.safe) return null
        String recv = ((VariableExpression) pe.objectExpression).name
        if (!objectParams.containsKey(recv) && objectAliases.containsKey(recv)) recv = objectAliases.get(recv)
        if (!objectParams.containsKey(recv) || isAliasModeled(recv)) return null
        String name = recv + '$' + pe.propertyAsString
        receiverLists.contains(name) ? name : null
    }

    /** Phase 500 — {@code e} with a receiver's list field ({@code b.xs}) read as its named list {@code b$xs}, where it is
     *  a call's receiver or an operand, so every list path takes it as it does a list parameter; else {@code e}. */
    Expression asNamedLists(Expression e) {
        if (receiverLists.isEmpty()) return e
        if (e instanceof MethodCallExpression) {
            MethodCallExpression mce = (MethodCallExpression) e
            Expression r = namedList(mce.objectExpression)
            if (r.is(mce.objectExpression)) return e
            MethodCallExpression out = new MethodCallExpression(r, mce.method, mce.arguments)
            out.implicitThis = false
            out.safe = mce.safe
            out.setSourcePosition(mce); out.copyNodeMetaData(mce)
            return out
        }
        if (e instanceof BinaryExpression && !(e instanceof DeclarationExpression)) {
            BinaryExpression be = (BinaryExpression) e
            Expression l = namedList(be.leftExpression), r = namedList(be.rightExpression)
            if (l.is(be.leftExpression) && r.is(be.rightExpression)) return e
            BinaryExpression out = new BinaryExpression(l, be.operation, r)
            out.setSourcePosition(be); out.copyNodeMetaData(be)
            return out
        }
        if (e instanceof PropertyExpression && !(e instanceof AttributeExpression)) {   // `b.xs.size` / `b.xs.empty`
            PropertyExpression pe = (PropertyExpression) e
            Expression o = namedList(pe.objectExpression)
            if (o.is(pe.objectExpression)) return e
            PropertyExpression out = new PropertyExpression(o, pe.property, pe.safe)
            out.setSourcePosition(pe); out.copyNodeMetaData(pe)
            return out
        }
        e
    }
    private Expression namedList(Expression e) {
        String n = receiverFieldList(e)
        if (n == null) return e
        VariableExpression v = new VariableExpression(n, staticTypeOf(e) ?: e.type)   // Phase 504 — `List<Integer>`, not Object
        v.setAccessedVariable(v)
        v.setSourcePosition(e); v.copyNodeMetaData(e)
        v
    }

    /** Phase 413 — the named array {@code e} reads, when it is a modelled receiver's array field ({@code h.arr}). */
    String receiverFieldArray(Expression e) {
        if (receiverArrays.isEmpty() || !(e instanceof PropertyExpression)) return null
        PropertyExpression pe = (PropertyExpression) e
        if (!(pe.objectExpression instanceof VariableExpression) || pe.propertyAsString == null) return null
        String recv = ((VariableExpression) pe.objectExpression).name
        if (!objectParams.containsKey(recv) && objectAliases.containsKey(recv)) recv = objectAliases.get(recv)
        if (!objectParams.containsKey(recv) || isAliasModeled(recv)) return null
        String name = recv + '$' + pe.propertyAsString
        receiverArrays.contains(name) ? name : null
    }

    /** Phase 404 — pairs of array names the method takes as two arrays (two parameters, or declared `x !== y` in its
     *  @Requires); `===` / `!==` between two other array names doesn't translate. */
    Closure<Boolean> arraysApart = { String a, String b -> false }

    /** Phase 404 — after an element store into {@code name}: an array that may be it has unknown contents now. */
    void storedInto(String name) {
        localFactories.remove(name)   // Phase 477 — the literal no longer describes it: reads go through the array
        Set<String> others = mayShare.get(name)
        if (others != null) for (String o : others) { havocContents(o); aliasHavocked.add(o) }
    }

    /** Phase 404 — the arrays whose contents were made unknown only because they may be an array written: a failure
     *  reading one needs the two to be one array, which the witness's fresh arguments never are. */
    final Set<String> aliasHavocked = new HashSet<String>()

    /** Phase 447 — a callee formal's name while its contract is read at a call: every oracle under it (nullity, size,
     *  contents and their nullity, set, map) a fresh symbol, so a formal named like one of the caller's variables reads
     *  nothing of that variable's (`@Ensures({ s != null })` on a formal `s` made the caller's own `s` non-null) */
    void shadowName(String name) {
        // Phase 448 — lazily: the name's oracles are dropped and its symbols take a suffix, so one is minted fresh, in
        // the sorts registered when it's read, only if the contract reads it (an eager shadow gave every formal every
        // oracle, and a tie to the actual's then minted ones the caller never had)
        shadowSuffix.put(name, '#sh' + (havocCounter++))
        nullEnv.remove(name)
        sizeEnv.remove(name + '.size')
        arrEnv.remove(name)
        arrEnv.remove(name + '$nullElem')
        setEnv.remove(name)
        arrEnv.remove(mapValsKey(name))
        setEnv.remove(mapKeysKey(name))
        arrEnv.remove(mapVnullKey(name))   // Phase 483
    }

    /** Phase 450 — while above 0, a contracted call is its @Ensures' value (see {@link #translateCondition}) */
    private int conditionDepth = 0

    /** Phase 450 — {@code cond} as a branch's condition: a contracted call in it is its @Ensures' value */
    Object translateCondition(Expression cond) {
        conditionDepth++
        try { return translate(cond) } finally { conditionDepth-- }
    }

    /** Phase 448 — the shadowed names' symbol suffixes (see {@link #shadowName}) */
    private final Map<String, String> shadowSuffix = new HashMap<String, String>()

    /** Phase 448 — the solver symbol for an oracle key: the key, or a shadowed name's own fresh one */
    private String symFor(String key) {
        if (shadowSuffix.isEmpty()) return key
        String base = key.endsWith('.size') ? key.substring(0, key.length() - 5) :
            key.endsWith('$nullElem') ? key.substring(0, key.length() - '$nullElem'.length()) :
            key.startsWith('map$vals$') || key.startsWith('map$keys$') ? key.substring(9) :
            key.startsWith('map$vnull$') ? key.substring(10) : key   // Phase 485 — a shadow's value-null flags too
        String suf = shadowSuffix.get(base)
        suf == null ? key : key + suf
    }

    /** A fresh set of the element sort {@code key}'s own would have ({@link #setFor}), under the symbol {@code sym} */
    private Object freshSetLike(String key, String sym) {
        Object elemSort = setKeySortForKey(key)
        elemSort == session.intSort() ? session.setVar(sym) : session.arrayVarOfSort(sym, elemSort, session.intSort())
    }

    /** Array analogue of {@link #havoc}: re-bind {@code name}'s contents to a fresh, unconstrained array — and, being
     *  "{@code name} may have been written", those of any array that may be it (Phase 404). */
    Object havocArray(String name) {
        Object v = havocContents(name)
        storedInto(name)
        v
    }

    private Object havocContents(String name) {
        freshElementNullity(name)   // Phase 445
        String havocName = name + '$havoc$' + (havocCounter++)
        Object[] sorts = arraySortsFor(name)
        Object kSort = sorts[0], vSort = sorts[1]
        Object v = (kSort == session.intSort() && vSort == session.intSort()) ?
            session.arrayVar(havocName) :
            session.arrayVarOfSort(havocName, kSort, vSort)
        arrEnv.put(name, v)
        v
    }
    private int havocCounter = 0
    /** Phase 373 — the next havoc's number, so a caller can tell which havocs a step made. */
    int havocMark() { havocCounter }
    private int storeLawCounter = 0
    private int instanceofCounter = 0   // Phase 238 — fresh-boolean mints for `instanceof` tests

    /**
     * The size oracle: an integer constant {@code <recv>.size}, constrained
     * {@code >= 0} on first mint, modelling the length of an array/list/string
     * named {@code recv}. The same constant backs {@code recv.length},
     * {@code recv.size()}, {@code recv.isEmpty()} in contracts AND the
     * array-bounds obligation {@code i < recv.size} in {@link VerifyChecker},
     * so a contract that bounds the size and an indexing check agree.
     */
    Object sizeOf(String recv) {
        recv = scoped(recv)   // Phase 496
        String key = recv + '.size'
        Object cached = sizeEnv.get(key)
        if (cached != null) return cached
        Object v = session.intVar(symFor(key))
        // Java's collection contract: 0 ≤ size ≤ Integer.MAX_VALUE. The upper bound (Phase 44c)
        // closes a subtle math-int unsoundness without opt-in: index arithmetic like {@code i + 1}
        // for {@code i ∈ [0, size)} cannot overflow into a wrap-around index under the model,
        // because {@code i + 1 ≤ size ≤ INT_MAX}. Asserted, not checked — the contract holds by
        // the JVM, not by anything the verifier proves.
        session.assertExpr(session.and([
            session.ge(v, session.intLit(0L)),
            session.le(v, session.intLit(2147483647L))]))
        sizeEnv.put(key, v)
        v
    }

    /**
     * Phase 40 — rebind the size oracle for {@code recv} to a fresh handle, threading size-changing
     * mutations (list {@code add}/{@code clear}/{@code removeLast}) the same way {@link #bindArray}
     * threads the array oracle and {@link #bindSet} threads a set's characteristic array. Subsequent
     * {@link #sizeOf(String)} reads return the new handle. Caller is responsible for the equality
     * relating new to old (e.g. {@code newSize == oldSize + 1} for an append).
     */
    void bindSize(String recv, Object handle) {
        sizeEnv.put(recv + '.size', handle)
    }

    /**
     * Phase 45c — raw size-oracle rebind by full key (e.g. {@code xs.size}), bypassing the
     * {@code .size}-suffix manipulation of {@link #bindSize}. Used by the snapshot/restore
     * ITE-combine in {@code LoopEncoder} where snapshot keys already carry the suffix.
     */
    void bindSizeRaw(String fullKey, Object handle) {
        sizeEnv.put(fullKey, handle)
    }

    /** True if a size oracle has already been minted for {@code recv} (i.e. a contract referenced its size). */
    boolean hasSizeOracle(String recv) { sizeEnv.containsKey(recv + '.size') }

    /** True if a nullity oracle has already been minted for {@code recv}. */
    boolean hasNullityOracle(String recv) { nullEnv.containsKey(recv) }

    /**
     * Get-or-declare the array-content handle for a source-level name. Shares its
     * key with nothing else — the size oracle ({@link #sizeOf}) bounds the valid
     * index range, this models the element values. Element sort dispatch via
     * {@link #listElementSort} (Phase 27): a non-Int element list or a non-Int
     * value-side map allocates {@code Array Int -> ElemSort}; Int-element arrays keep
     * the existing {@link SmtSession#arrayVar} storage so the counterexample model walk
     * continues to pin contents the way it does today.
     */
    Object arrayFor(String name) {
        name = scoped(name)   // Phase 496
        Object cached = arrEnv.get(name)
        if (cached != null) return cached
        Object[] sorts = arraySortsFor(name)
        Object kSort = sorts[0], vSort = sorts[1]
        Object v = (kSort == session.intSort() && vSort == session.intSort()) ?
            session.arrayVar(symFor(name)) :
            session.arrayVarOfSort(symFor(name), kSort, vSort)
        arrEnv.put(name, v)
        v
    }

    /**
     * The {@code [keySort, valueSort]} for an array handle key. Recognises the three name shapes
     * the encoder uses:
     * - {@code map$vals$<logical>} / {@code map$vals$old$<logical>} — a map's value array; key
     *   sort = the map's KEY sort, value sort = the map's VALUE sort (so a Map<String,Integer>
     *   is {@code Array String -> Int}, Map<String,String> is {@code Array String -> String}).
     * - {@code old$<name>} — entry snapshot of a list; Int-indexed, value sort = list's element sort.
     * - {@code <name>} — a regular array/list name; Int-indexed, value sort from {@code listElementTypes}.
     * Default Int/Int when not classified as non-Int, preserving the existing untyped-list path.
     */
    private Object[] arraySortsFor(String name) {
        if (name.startsWith('map$vnull$')) {   // Phase 483 — a map's value-null flags: key sort → Int (1 = a null value)
            String logical = name.substring('map$vnull$'.length())
            if (logical.startsWith('old$')) logical = logical.substring('old$'.length())
            return [mapKeySort(logical), session.intSort()] as Object[]
        }
        if (name.startsWith('map$vals$')) {
            String logical = name.substring('map$vals$'.length())
            if (logical.startsWith('old$')) logical = logical.substring('old$'.length())
            // mapValueSort handles the Phase 36 nested-set case (Array<V, Int>) — call it instead
            // of re-deriving from mapTypes so a Map<K, Set<V>> mints with the right value sort.
            return [mapKeySort(logical), mapValueSort(logical)] as Object[]
        }
        String n = name
        if (n.startsWith('old$')) n = n.substring('old$'.length())
        [session.intSort(), sortFor(listElementTypes.get(n))] as Object[]
    }

    /**
     * Re-bind an array name to a new content handle — used to thread an array
     * update {@code a[i] = v} as {@code a := (store a i v)}, so a later read of
     * {@code a[i]} sees the post-update contents (value semantics, no aliasing).
     */
    void bindArray(String name, Object handle) {
        arrEnv.put(name, handle)
    }

    /**
     * Per-store count law — the multiset bookkeeping that makes a swap (two compensating stores) preserve every
     * value's count, so a permutation property survives it: {@code count(newA, v) = count(oldA, v) -
     * [oldA[idx]==v] + [val==v]} for each tracked {@code v}. Int-element arrays use {@code count}; List receivers
     * the bounded {@code bcount} over {@code [0, size)} (Phase 41). A no-op when {@code countVals} is empty or the
     * element sort isn't Int, so ordinary stores pay nothing. Shared by the method-body store executor
     * ({@link VerifyChecker}) and the loop-body one ({@link LoopEncoder}) so the two can't drift — one law, both
     * passes (the loop pass previously omitted it, which left a permutation invariant unprovable across a loop body).
     */
    void emitStoreCountLaw(String arr, Object oldA, Object newA, Object idx, Object val,
                           Object valSort, List<Object> countVals) {
        if (countVals == null || countVals.isEmpty() || valSort != session.intSort()) return
        Object one = session.intLit(1L), zero = session.intLit(0L)
        boolean isList = isListName(arr)
        Object size = isList ? sizeOf(arr) : null
        // Phase 208 — the quantified RANGE-store law: for any value and range, the store adjusts the
        // bounded count only when the index lies inside the range. Ground in the arrays/index/value,
        // quantified over (v, l, h), triggered on the post-store term — the frame that lets a prefix
        // count `r[0..<k].count(v)` cross a store at k untouched. Gated on a range-count term actually
        // being in play: unconditional emission made pre-existing whole-array-count REFUTE VCs time out
        // (the model search pays for universals the goal never touches).
        if (rangeCountsUsed) {
        Object rv = session.boundIntVar('bcrs$v' + storeLawCounter)
        Object rl = session.boundIntVar('bcrs$l' + storeLawCounter)
        Object rh2 = session.boundIntVar('bcrs$h' + (storeLawCounter++))
        Object newTerm = session.bcount(newA, rv, rl, rh2)
        Object inRange = session.and([session.le(rl, idx), session.lt(idx, rh2)])
        Object adj = session.minus(session.ite(session.eq(val, rv), one, zero),
                                   session.ite(session.eq(session.select(oldA, idx), rv), one, zero))
        session.assertExpr(session.forall([rv, rl, rh2],
            session.eq(newTerm, session.plus(session.bcount(oldA, rv, rl, rh2),
                                             session.ite(inRange, adj, zero))), [newTerm]))
        }
        for (Object v : countVals) {
            Object removed = session.ite(session.eq(session.select(oldA, idx), v), one, zero)
            Object added = session.ite(session.eq(val, v), one, zero)
            if (isList) {
                Object oldBc = session.bcount(oldA, v, zero, size)
                Object newBc = session.bcount(newA, v, zero, size)
                session.assertExpr(session.eq(newBc, session.plus(session.minus(oldBc, removed), added)))
            } else {
                Object rhs = session.plus(session.minus(session.count(oldA, v), removed), added)
                session.assertExpr(session.eq(session.count(newA, v), rhs))
            }
        }
    }

    /**
     * Phase 321 — the per-store RANGE-sum law, the additive sibling of the range-store count law above: for any
     * range, a store at {@code idx} shifts the sum by {@code val - oldA[idx]} when {@code idx} lies inside it, and
     * leaves it alone otherwise. Ground in the arrays, index and value, quantified over {@code (l, h)}, triggered on
     * the post-store sum. It is what lets a fill loop carry {@code s == r[0..<i].sum(0)} across {@code r[i] = v}
     * (the prefix is untouched, the step axiom adds the new slot) and a bump loop carry {@code r.sum() + left}
     * across {@code r[k] += 1}. Gated on a sum term already being in play in this encoder, and on Int elements, so
     * ordinary stores pay nothing. Shared by the method-body and loop-body store executors.
     */
    void emitStoreSumLaw(Object oldA, Object newA, Object idx, Object val, Object valSort) {
        if (sumConstrained.isEmpty() || valSort != session.intSort()) return
        Object zero = session.intLit(0L)
        Object rl = session.boundIntVar('srs$l' + storeLawCounter)
        Object rh = session.boundIntVar('srs$h' + (storeLawCounter++))
        Object newTerm = session.sum(newA, rl, rh)
        Object inRange = session.and([session.le(rl, idx), session.lt(idx, rh)])
        Object adj = session.minus(val, session.select(oldA, idx))
        session.assertExpr(session.forall([rl, rh],
            session.eq(newTerm, session.plus(session.sum(oldA, rl, rh), session.ite(inRange, adj, zero))), [newTerm]))
    }

    /**
     * Get-or-declare the set handle for a name / {@code old$name} — a characteristic
     * {@code Array <elem-sort> -> Int}. Element sort comes from the receiver type collected by
     * {@link VerifyChecker}: Int-element sets keep the existing {@link SmtSession#setVar} storage
     * (so the counterexample walk still pins them as before); non-Int element sets allocate via
     * {@link SmtSession#arrayVarOfSort}. Map key-sets (keyed {@code map$keys$<logical>}) consult
     * the map's key type, not its value type.
     */
    Object setFor(String key) {
        key = scoped(key)   // Phase 496
        Object cached = setEnv.get(key)
        if (cached != null) return cached
        Object elemSort = setKeySortForKey(key)
        Object v = (elemSort == session.intSort()) ?
            session.setVar(symFor(key)) :
            session.arrayVarOfSort(symFor(key), elemSort, session.intSort())
        setEnv.put(key, v)
        assertEnumDomainAxioms(key, v)
        v
    }

    /**
     * For an enum-element set, assert the three facts the finite enum domain gives, once per
     * set handle:
     * (a) **pigeonhole** {@code card(s) <= N} (Phase 29),
     * (b) **full-coverage iff** {@code card(s) == N ⟺ c1 ∈ s ∧ … ∧ cN ∈ s} (Phase 29),
     * (c) **empty iff** {@code card(s) == 0 ⟺ c1 ∉ s ∧ … ∧ cN ∉ s} (Phase 30+) — the dual
     *     of (b) at the other endpoint, letting {@code s.size() == 0} reason about (non-)membership
     *     of every constant.
     * All three are theorems of "{@code s} is a set over an N-constant enum domain". No-op for
     * Int-element or non-enum sets, and for map key-sets (which can have enum keys but where the
     * *map's* key bound is the user-visible analog).
     */
    private void assertEnumDomainAxioms(String key, Object setH) {
        if (key.startsWith('map$keys$')) return   // map key-sets handled via the map's own axioms
        ClassNode elemType = elementTypeForSetKey(key)
        if (elemType == null) return
        if (!(elemType.isEnum() || isEnumLikeType(elemType))) return
        List<String> names = enumConstantNames(elemType)
        int n = names.size()
        if (n <= 0) return
        Object nLit = session.intLit((long) n)
        Object zero = session.intLit(0L)
        Object card = cardOf(setH)
        session.assertExpr(session.le(card, nLit))                            // pigeonhole
        Object full = finiteEnumCoverage(setH, elemType)
        session.assertExpr(session.eq(session.eq(card, nLit), full))          // card == N ⟺ full coverage
        // Empty iff: card(s) == 0 ⟺ ¬c1 ∈ s ∧ … ∧ ¬cN ∈ s.
        Object enumSort = session.declareSort(enumSortName(elemType))
        List<Object> noneIn = new ArrayList<Object>()
        for (String constName : names) {
            noneIn.add(session.not(member(setH, session.litOfSort(enumSort, constName))))
        }
        Object empty = noneIn.size() == 1 ? noneIn.get(0) : session.and(noneIn)
        session.assertExpr(session.eq(session.eq(card, zero), empty))
    }

    /**
     * The element sort for a set handle key. Three shapes:
     * - {@code map$keys$<logical>} or {@code map$keys$old$<logical>} — a map's key-set; element sort is
     *   the map's KEY sort.
     * - {@code old$<name>} — a set's entry-state snapshot; element sort is the same as {@code name}'s.
     * - {@code <name>} — a regular set name; element sort comes from {@code setElementTypes}.
     */
    private Object setKeySortForKey(String key) {
        String name = key
        if (name.startsWith('map$keys$')) {
            name = name.substring('map$keys$'.length())
            if (name.startsWith('old$')) name = name.substring('old$'.length())
            ClassNode[] pair = mapTypes.get(name)
            return sortFor(pair != null ? pair[0] : null)
        }
        if (name.startsWith('old$')) name = name.substring('old$'.length())
        sortFor(setElementTypes.get(name))
    }

    /**
     * The Groovy {@link ClassNode} for the element type of a set-handle key (Phase 29). Mirror of
     * {@link #setKeySortForKey} returning the raw type rather than the Z3 sort — used by callers
     * that need to know "is this an enum, and how many constants does it have" to apply the
     * enum-domain {@code Sets.boundedBy}/{@code Sets.boundedCount} specialisation.
     */
    private ClassNode elementTypeForSetKey(String key) {
        String name = key
        if (name.startsWith('map$keys$')) {
            name = name.substring('map$keys$'.length())
            if (name.startsWith('old$')) name = name.substring('old$'.length())
            ClassNode[] pair = mapTypes.get(name)
            return pair != null ? pair[0] : null
        }
        if (name.startsWith('old$')) name = name.substring('old$'.length())
        setElementTypes.get(name)
    }

    /** Phase 29 — enum constant names on a ClassNode (filtered by JVM {@code ACC_ENUM}). */
    private static List<String> enumConstantNames(ClassNode t) {
        List<String> names = new ArrayList<String>()
        for (FieldNode f : t.fields) {
            if ((f.modifiers & 0x4000) != 0) names.add(f.name)
        }
        names
    }

    /**
     * Phase 29 — try to fold {@code e} to a {@code Long} at translate time. Recognises ordinary
     * integer ConstantExpressions and the Phase 28 {@code <EnumClass>.values().length} /
     * {@code .size()} shapes. Used to detect whether a {@code Sets.boundedBy}/{@code Sets.boundedCount}
     * second argument matches an enum's domain size, enabling the finite-conjunction lowering.
     */
    private Long tryFoldToLong(Expression e) {
        if (e instanceof ConstantExpression) {
            Object v = ((ConstantExpression) e).value
            if (v instanceof Number) return ((Number) v).longValue()
        }
        if (e instanceof PropertyExpression && ((PropertyExpression) e).propertyAsString == 'length') {
            Integer cnt = enumValuesCountFor(((PropertyExpression) e).objectExpression)
            if (cnt != null) return cnt.longValue()
        }
        if (e instanceof MethodCallExpression && ((MethodCallExpression) e).methodAsString == 'size') {
            MethodCallExpression mce = (MethodCallExpression) e
            if (argList(mce).isEmpty()) {
                Integer cnt = enumValuesCountFor(mce.objectExpression)
                if (cnt != null) return cnt.longValue()
            }
        }
        null
    }

    /**
     * Lower {@code s.containsAll(t)} for sets sharing an element sort. Two cases:
     *
     * - **Enum** (Phase 30): finite conjunction {@code ∧ (c_i ∈ t ⟹ c_i ∈ s)} over the enum's
     *   constants — the same shape Phase 29 uses for full-coverage, with implication instead of
     *   bare membership.
     * - **Int** (Phase 31): when a bound {@code Sets.boundedBy(t, n)} has been seen earlier in the
     *   same session (registered in {@link #intSubsetBounds}), lower to the bounded universal
     *   {@code ∀i. 0 <= i < n ⟹ (i ∈ t ⟹ i ∈ s)}. Without a registered bound the universal is
     *   unbounded (trigger-cliff territory) — return null and skip.
     *
     * Returns null for sort-mismatch or any other element sort (String, …).
     */
    /**
     * Phase 32b — lower {@code s.equals(t)} to {@code s.containsAll(t) ∧ t.containsAll(s)},
     * composing the existing subset lowering in both directions. Returns null if either subset
     * translation does (the caller treats that as "outside fragment"). Note: writing
     * {@code s == t} directly in a contract uses Z3's array-equality predicate (an unbounded
     * universal on the characteristic functions); this method-form path gives the user a
     * propositionally-decomposed alternative that Z3 reasons about as ground facts.
     */
    /**
     * Phase 33 — a recognised inline set union/intersection: two known set names with matching
     * element sort, combined by {@code +} (union) or {@code .intersect(...)} (intersection).
     * The encoder never mints a new set handle for the result — that's the *materialised* mode
     * and a separate, bigger phase. Instead, methods called on the result are lowered lazily:
     * {@code (s + t).contains(x)} → {@code s.contains(x) ∨ t.contains(x)}, etc.
     */
    @CompileStatic
    private static class SetBinop {
        String leftKey
        String rightKey
        Object elemSort
        ClassNode elemType
        String kind               // 'union' (+), 'intersect' (.intersect), 'difference' (-), 'symdiff' (^)
    }

    /**
     * The membership predicate for {@code x ∈ (a <kind> b)} given {@code x∈a} ({@code inA}) and
     * {@code x∈b} ({@code inB}). The whole set algebra is just this one four-way combine, slotted into
     * the bounded-universal (Int) / finite-conjunction (enum) lowerings below.
     */
    private Object setCombineMembership(String kind, Object inA, Object inB) {
        switch (kind) {
            case 'union':      return session.or([inA, inB])
            case 'intersect':  return session.and([inA, inB])
            case 'difference': return session.and([inA, session.not(inB)])                  // a \ b
            case 'symdiff':    return session.or([session.and([inA, session.not(inB)]),
                                                  session.and([session.not(inA), inB])])     // (a\b) ∪ (b\a)
            default:           return null
        }
    }

    /**
     * True if {@code e} is a known set union ({@code +}), intersection ({@code .intersect}), difference
     * ({@code -}) or symmetric difference ({@code ^}) over two same-element-sort sets. Null otherwise.
     */
    /** Phase 35b — a name recorded as a set binop (e.g. `result` returned as `a & b`, or a local
     *  `Set u = a | b`), so membership / `contains` on the *name* folds to the inline binop. */
    private final Map<String, Expression> setBinopDefs = [:]

    /** Record {@code name = rhs} when rhs is (or aliases) a set binop, so later `x in name` folds inline.
     *  Used for a set-binop *return* (binding `result`) and for set-binop locals. */
    boolean tryRecordSetBinopAssign(String name, Expression rhs) {
        if (rhs instanceof VariableExpression) {
            Expression recorded = setBinopDefs.get(((VariableExpression) rhs).name)   // returning a set-binop local
            if (recorded != null) { setBinopDefs.put(name, recorded); return true }
            return false
        }
        if (setBinopFor(rhs) == null) return false
        setBinopDefs.put(name, rhs)
        true
    }

    private SetBinop setBinopFor(Expression e) {
        // Unwrap an outer cast — e.g. `a.intersect(b) as Set<Role>` (Groovy's GDK intersect returns
        // Collection, so a Set-typed target needs the explicit cast). The cast doesn't change the
        // set semantics; the wrapped expression is the one we recognise.
        if (e instanceof CastExpression) e = ((CastExpression) e).expression
        // A name recorded as a set binop (Phase 35b) resolves to that binop — so `x in result` where
        // `result` was returned as `a & b` folds exactly like the inline `x in (a & b)`.
        if (e instanceof VariableExpression) {
            Expression recorded = setBinopDefs.get(((VariableExpression) e).name)
            if (recorded != null) e = recorded
        }
        if (e instanceof BinaryExpression) {
            BinaryExpression be = (BinaryExpression) e
            switch (be.operation.type) {
                case Types.PLUS:        return tryMakeSetBinop(be.leftExpression, be.rightExpression, 'union')
                case Types.BITWISE_OR:  return tryMakeSetBinop(be.leftExpression, be.rightExpression, 'union')        // a | b
                case Types.BITWISE_AND: return tryMakeSetBinop(be.leftExpression, be.rightExpression, 'intersect')   // a & b
                case Types.MINUS:       return tryMakeSetBinop(be.leftExpression, be.rightExpression, 'difference')
                case Types.BITWISE_XOR: return tryMakeSetBinop(be.leftExpression, be.rightExpression, 'symdiff')
            }
        }
        if (e instanceof MethodCallExpression) {
            MethodCallExpression mce = (MethodCallExpression) e
            if (argList(mce).size() == 1) {
                // The method forms of the operators: `a & b` is `a.and(b)`, `a | b` is `a.or(b)`,
                // `a ^ b` is `a.xor(b)`, `a - b` is `a.minus(b)`; plus the GDK `a.intersect(b)`.
                String k = null
                switch (mce.methodAsString) {
                    case 'intersect': case 'and': k = 'intersect'; break
                    case 'or':                    k = 'union';     break
                    case 'xor':                   k = 'symdiff';   break
                    case 'minus':                 k = 'difference'; break
                }
                if (k != null) return tryMakeSetBinop(mce.objectExpression, argList(mce).get(0), k)
            }
        }
        null
    }

    private SetBinop tryMakeSetBinop(Expression leftExpr, Expression rightExpr, String kind) {
        String lKey = setKeyFor(leftExpr)
        String rKey = setKeyFor(rightExpr)
        if (lKey == null || rKey == null) return null
        Object lSort = setKeySortForKey(lKey)
        Object rSort = setKeySortForKey(rKey)
        if (lSort != rSort) return null
        SetBinop b = new SetBinop()
        b.leftKey = lKey
        b.rightKey = rKey
        b.elemSort = lSort
        b.elemType = elementTypeForSetKey(lKey)
        b.kind = kind
        b
    }

    /**
     * Phase 33 — lower {@code (s + t).containsAll(u)} / {@code s.intersect(t).containsAll(u)} to
     * a finite conjunction over the enum domain (or bounded Int domain), where each per-constant
     * implication says "constant ∈ u ⟹ constant ∈ s ∨/∧ constant ∈ t". For enum-element sets,
     * the constants come from the enum directly. Int-element binops would need a bound on {@code u}
     * (the universal's domain), same plumbing as Phase 31; not yet wired.
     */
    /**
     * Phase 35 — materialise {@code Set<X> u = a + b} or {@code Set<X> u = a.intersect(b)}: register
     * {@code u} as a known set local with the same element type as the operands, mint its handle,
     * and emit the per-element membership iff axiom relating {@code u} to {@code a} and {@code b}.
     * Once registered, every existing set capability (subset, equals, containsValue via map joins,
     * cardinality update laws on subsequent mutations, pigeonhole/full-coverage iff/empty iff via
     * {@link #assertEnumDomainAxioms}) picks up {@code u} as a first-class set.
     *
     * Enum-element domain only in this slice: the per-constant membership iff is a finite
     * conjunction. Int-element and uninterpreted-sort cases would need an unbounded universal with
     * trigger on {@code select(u, x)} — pulls in quantifier reasoning on every membership query,
     * deferred. Returns {@code true} on success so the caller can short-circuit the int-SSA path.
     */
    boolean tryMaterialiseSetBinopAssign(String name, Expression rhs) {
        SetBinop binop = setBinopFor(rhs)
        if (binop == null) return false
        // Int-element: materialise over the bounded [0, n) domain of a prior {@code Sets.boundedBy} on an
        // operand (the dual of Phase 31's Int subset). Emit {@code ∀i. 0<=i<n ⟹ (i∈u ⟺ i∈a ∨/∧ i∈b)} — a
        // *true sub-fact* of the full union/intersection (sound, though it only pins {@code u} within the
        // bound). {@code u} inherits a bound where provable, so a later {@code u.containsAll}/subset chains.
        if (binop.elemSort == session.intSort()) {
            Object nLeft = intSubsetBounds.get(binop.leftKey)
            Object nRight = intSubsetBounds.get(binop.rightKey)
            Object nDomain = nLeft != null ? nLeft : nRight
            if (nDomain == null) return false                          // no bound in scope → loud skip
            setElementTypes.put(name, binop.elemType)
            Object uH = setFor(name)
            Object aH = setFor(binop.leftKey)
            Object bH = setFor(binop.rightKey)
            Object iv = session.boundIntVar('setmat$i' + (quantCounter++))
            Object inRange = session.and([session.le(session.intLit(0L), iv), session.lt(iv, nDomain)])
            Object combined = setCombineMembership(binop.kind, member(aH, iv), member(bH, iv))
            Object iff = session.eq(member(uH, iv), combined)
            session.assertExpr(session.forall([iv], session.implies(inRange, iff), [session.select(uH, iv)]))
            // u inherits a bound where provable: intersection ⊆ either operand; difference a\b ⊆ a;
            // union / symdiff ⊆ a∪b (needs both operands bounded by the same n).
            Object uBound
            switch (binop.kind) {
                case 'intersect':  uBound = nDomain; break
                case 'difference': uBound = nLeft; break
                default:           uBound = (nLeft != null && nRight != null && nLeft == nRight) ? nLeft : null
            }
            if (uBound != null) intSubsetBounds.put(name, uBound)
            return true
        }
        ClassNode elemType = binop.elemType
        if (elemType == null || !(elemType.isEnum() || isEnumLikeType(elemType))) return false
        // Commit: register u's element type *before* setFor mints the handle, so its enum-domain
        // axioms (pigeonhole + full-coverage iff + empty iff, all theorems of the iff below) fire.
        setElementTypes.put(name, elemType)
        Object uH = setFor(name)
        Object aH = setFor(binop.leftKey)
        Object bH = setFor(binop.rightKey)
        Object enumSort = session.declareSort(enumSortName(elemType))
        for (String constName : enumConstantNames(elemType)) {
            Object c = session.litOfSort(enumSort, constName)
            Object inU = member(uH, c)
            Object inA = member(aH, c)
            Object inB = member(bH, c)
            Object rhsExpr = setCombineMembership(binop.kind, inA, inB)
            session.assertExpr(session.eq(inU, rhsExpr))
        }
        true
    }

    private Object translateContainsAllOnBinop(SetBinop binop, Expression uExpr) {
        String uKey = setKeyFor(uExpr)
        if (uKey == null) return null
        if (setKeySortForKey(uKey) != binop.elemSort) return null
        Object sH = setFor(binop.leftKey)
        Object tH = setFor(binop.rightKey)
        Object uH = setFor(uKey)
        // Int: a bounded universal over [0, n) from a prior {@code Sets.boundedBy} on the *argument* (the
        // universal's domain) — {@code i∈u ⟹ i∈s ∨/∧ i∈t}, the binop dual of Phase 31's Int subset.
        if (binop.elemSort == session.intSort()) {
            Object nH = intSubsetBounds.get(uKey)
            if (nH == null) return null
            Object iv = session.boundIntVar('setbinop$i' + (quantCounter++))
            Object inRange = session.and([session.le(session.intLit(0L), iv), session.lt(iv, nH)])
            Object combined = setCombineMembership(binop.kind, member(sH, iv), member(tH, iv))
            Object body = session.implies(member(uH, iv), combined)
            return session.forall([iv], session.implies(inRange, body), [session.select(uH, iv)])
        }
        // Enum case: finite conjunction over the enum's constants.
        ClassNode elemType = binop.elemType
        if (elemType == null || !(elemType.isEnum() || isEnumLikeType(elemType))) return null
        Object enumSort = session.declareSort(enumSortName(elemType))
        List<Object> conjuncts = new ArrayList<Object>()
        for (String constName : enumConstantNames(elemType)) {
            Object constLit = session.litOfSort(enumSort, constName)
            Object inS = member(sH, constLit)
            Object inT = member(tH, constLit)
            Object rhs = setCombineMembership(binop.kind, inS, inT)
            conjuncts.add(session.implies(member(uH, constLit), rhs))
        }
        conjuncts.isEmpty() ? session.boolLit(true) : session.and(conjuncts)
    }

    /**
     * Phase 36 — a recognised {@code m[k]} receiver on a {@code Map<K, Set<V>>}, resolved to the
     * inner set as an SMT array term. Carries the inner element {@link ClassNode} so containsAll
     * over an enum-V domain knows the constant set to enumerate.
     */
    @CompileStatic
    private static class NestedSetReceiver {
        Object innerSet         // SMT array term: select(map$vals, k)
        Object innerElemSort    // Z3 sort of V
        ClassNode innerElemType // Groovy type of V (for enum-domain dispatch)
    }

    /**
     * If {@code e} is {@code m[k]} for a known {@code Map<K, Set<V>>} (Phase 36), return the
     * resolved nested set; null otherwise. The key is translated in the map's key sort, so
     * an enum key like {@code Role.ADMIN} routes through {@code translateInSort} cleanly.
     */
    private NestedSetReceiver nestedSetReceiverFor(Expression e) {
        if (!(e instanceof BinaryExpression)) return null
        BinaryExpression be = (BinaryExpression) e
        if (be.operation.type != Types.LEFT_SQUARE_BRACKET) return null
        String mapName = mapLogicalFor(be.leftExpression)
        if (mapName == null) return null
        ClassNode innerType = nestedSetValueTypes.get(mapName)
        if (innerType == null) return null
        Object kSort = mapKeySort(mapName)
        Object k = translateInSort(be.rightExpression, kSort)
        if (k == null) return null
        NestedSetReceiver r = new NestedSetReceiver()
        r.innerSet = session.select(mapValsFor(mapName), k)
        r.innerElemSort = sortFor(innerType)
        r.innerElemType = innerType
        r
    }

    /**
     * Phase 36 — lower {@code m[k].containsAll(s)} for a nested-set map with enum-element V:
     * finite conjunction {@code ∧ (c ∈ s ⟹ c ∈ m[k])} over V's constants. Int-element / String-
     * element inner sets would need a bound on the subset operand (Phase 31's intSubsetBounds
     * applied to a transient receiver); not wired in this slice.
     */
    private Object translateNestedContainsAll(NestedSetReceiver nr, Expression tExpr) {
        String tKey = setKeyFor(tExpr)
        if (tKey == null) return null
        if (setKeySortForKey(tKey) != nr.innerElemSort) return null
        ClassNode elemType = nr.innerElemType
        if (elemType == null || !(elemType.isEnum() || isEnumLikeType(elemType))) return null
        Object tH = setFor(tKey)
        Object enumSort = session.declareSort(enumSortName(elemType))
        List<Object> conjuncts = new ArrayList<Object>()
        for (String constName : enumConstantNames(elemType)) {
            Object constLit = session.litOfSort(enumSort, constName)
            conjuncts.add(session.implies(member(tH, constLit), member(nr.innerSet, constLit)))
        }
        conjuncts.isEmpty() ? session.boolLit(true) : session.and(conjuncts)
    }

    /**
     * Phase 38 — a recognised immutable-container factory expression. Carries enough information
     * to fold peephole operations ({@code .size()}, {@code .isEmpty()}, {@code .contains(x)},
     * {@code .get(i)}, {@code .containsKey}, {@code m[k]}) to ground SMT terms without minting
     * any handle. For lists/sets the elements live in {@code args}; for maps the keys and values
     * live in parallel {@code keys}/{@code values} lists.
     */
    @CompileStatic
    static class FactoryContainer {
        String kind                    // 'list' | 'set' | 'map'
        List<Expression> args          // list/set elements; null for maps
        List<Expression> keys          // map keys; null for list/set
        List<Expression> values        // map values; null for list/set
        int entryCount() { args != null ? args.size() : (keys != null ? keys.size() : 0) }
    }

    /** True if {@code e} is the {@code groovy.lang.Tuple} class (the receiver of {@code Tuple.tuple(...)}). */
    private static boolean isTupleReceiver(Expression e) {
        if (e instanceof VariableExpression) return ((VariableExpression) e).name == 'Tuple'
        if (e instanceof ClassExpression) return ((ClassExpression) e).type?.nameWithoutPackage == 'Tuple'
        if (e instanceof PropertyExpression) return ((PropertyExpression) e).propertyAsString == 'Tuple'
        false
    }

    /**
     * The 0-based slot index for a tuple accessor name — {@code v1}/{@code getV1}/{@code first} → 0,
     * {@code v2}/{@code getV2}/{@code second} → 1, … {@code vN}/{@code getVN} → N-1; -1 if not a slot name.
     */
    private static int tupleSlotIndex(String name) {
        if (name == 'first') return 0
        if (name == 'second') return 1
        if (name ==~ /v\d+/) return Integer.parseInt(name.substring(1)) - 1
        if (name ==~ /getV\d+/) return Integer.parseInt(name.substring(4)) - 1
        -1
    }

    /** Arity of a {@code TupleN} type (the N), or -1 if not a tuple type. */
    private static int tupleArity(ClassNode t) {
        String n = t?.nameWithoutPackage
        (n != null && (n ==~ /Tuple\d+/)) ? Integer.parseInt(n.substring(5)) : -1
    }

    /** Phase 113 — is {@code t} a {@code TupleN} type (so its slots `.vN` are addressable)? */
    boolean isTupleType(ClassNode t) { tupleArity(t) >= 2 }

    /**
     * Phase 113 — register a tuple-typed <em>local</em> bound to a tuple-returning call, reusing the Phase-80
     * tuple-parameter machinery: {@code r.vN} then resolves to the per-slot entity {@code r$vN}. The callee's
     * {@code @Ensures}, with {@code result} renamed to this local, constrains those same entities.
     */
    void registerTupleLocal(String name, ClassNode type) { if (isTupleType(type)) tupleParams.put(name, type) }

    /**
     * Phase 133 — temporarily register names as carrier-typed (a callee's carrier formals / {@code result} /
     * {@code this} while assuming its instance @Ensures), so a {@code name.field} read in that contract resolves
     * via {@link #carrierTypeOf}. Returns the prior bindings (null = was absent) for {@link #popScalarTypes}.
     */
    Map<String, ClassNode> pushScalarTypes(Map<String, ClassNode> add) {
        Map<String, ClassNode> prev = new LinkedHashMap<String, ClassNode>()
        add.each { String k, ClassNode v -> prev.put(k, scalarTypes.get(k)); scalarTypes.put(k, v) }
        prev
    }

    /** Phase 446 — temporarily register list/array names' element types (a callee's formals while its contract
     *  translates at a call site), so a `List<String>` formal's elements are Strings; for {@link #popListElementTypes}. */
    Map<String, ClassNode> pushListElementTypes(Map<String, ClassNode> add) {
        Map<String, ClassNode> prev = new LinkedHashMap<String, ClassNode>()
        add.each { String k, ClassNode v -> prev.put(k, listElementTypes.get(k)); listElementTypes.put(k, v) }
        prev
    }

    void popListElementTypes(Map<String, ClassNode> prev) {
        prev.each { String k, ClassNode v -> if (v == null) listElementTypes.remove(k) else listElementTypes.put(k, v) }
    }

    /** Phase 447 — temporarily register set and map names' types (a callee's formals while its contract is read at a
     *  call), so `s.contains(5)` / `m.containsKey('k')` on a formal is a set / map operation in its own sorts; the
     *  prior bindings, for {@link #popCollectionTypes}. */
    Object[] pushCollectionTypes(Map<String, ClassNode> sets, Map<String, ClassNode[]> maps) {
        Map<String, ClassNode> prevSets = new LinkedHashMap<String, ClassNode>()
        Map<String, ClassNode[]> prevMaps = new LinkedHashMap<String, ClassNode[]>()
        sets.each { String k, ClassNode v -> prevSets.put(k, setElementTypes.get(k)); setElementTypes.put(k, v) }
        maps.each { String k, ClassNode[] v -> prevMaps.put(k, mapTypes.get(k)); mapTypes.put(k, v) }
        [prevSets, prevMaps] as Object[]
    }

    void popCollectionTypes(Object[] prev) {
        ((Map<String, ClassNode>) prev[0]).each { String k, ClassNode v -> if (v == null) setElementTypes.remove(k) else setElementTypes.put(k, v) }
        ((Map<String, ClassNode[]>) prev[1]).each { String k, ClassNode[] v -> if (v == null) mapTypes.remove(k) else mapTypes.put(k, v) }
    }

    /** Restore the type registry saved by {@link #pushScalarTypes}. */
    void popScalarTypes(Map<String, ClassNode> prev) {
        prev.each { String k, ClassNode v -> if (v == null) scalarTypes.remove(k) else scalarTypes.put(k, v) }
    }

    /** Phase 146 — permanently register a (fresh temp) local's carrier type, so a later {@code name.field} read
     *  resolves via {@link #carrierTypeOf}. Used when a chain's call result is hoisted to a temp local so a
     *  read-out in the same expression (`…​.plus(…​).value`) becomes an ordinary component read off the temp. */
    void registerScalarType(String name, ClassNode type) { scalarTypes.put(name, type) }

    /** The declared type of slot {@code i} of a {@code TupleN<...>} (from its generics), or null (→ Int). */
    private static ClassNode tupleSlotType(ClassNode t, int i) {
        try {
            def gens = t?.genericsTypes
            if (gens != null && i < gens.length && gens[i].type != null) return gens[i].type
        } catch (Throwable ignored) {}
        null
    }

    /**
     * Slot {@code slotIndex} of a tuple <em>parameter</em> {@code name}: a fresh typed entity {@code name$vN}
     * minted in the slot's sort (the caller's component value, uninterpreted). Null if {@code name} isn't a
     * tuple parameter or the index is out of range.
     */
    private Object tupleSlotEntity(String name, int slotIndex) {
        ClassNode t = tupleParams.get(name)
        if (t == null || slotIndex < 0 || slotIndex >= tupleArity(t)) return null
        return varForOfSort(name + '$v' + (slotIndex + 1), sortFor(tupleSlotType(t, slotIndex)))
    }

    /** A constant-slot accessor — {@code X.vN}/{@code X.first}/{@code X.second}/{@code X[k]} — as [innerExpr, slotIndex], else null. */
    private Object[] slotAccessor(Expression e) {
        if (e instanceof PropertyExpression) {
            int si = tupleSlotIndex(((PropertyExpression) e).propertyAsString)
            if (si >= 0) return [((PropertyExpression) e).objectExpression, si] as Object[]
        }
        if (e instanceof BinaryExpression) {
            BinaryExpression be = (BinaryExpression) e
            if (be.operation.type == Types.LEFT_SQUARE_BRACKET &&
                be.rightExpression instanceof ConstantExpression &&
                ((ConstantExpression) be.rightExpression).value instanceof Integer) {
                return [be.leftExpression, (Integer) ((ConstantExpression) be.rightExpression).value] as Object[]
            }
        }
        null
    }

    /**
     * Phase 80/82 — resolve a tuple <em>parameter</em> access chain to [flattenedEntityPrefix, TupleN type],
     * descending through nested tuple slots ({@code t.v1.v2} → {@code [t$v1, Tuple2<...>]}). Null unless the
     * chain bottoms out at a tuple-typed parameter and every step's slot type is itself a tuple.
     */
    private Object[] tupleParamRef(Expression e) {
        Expression t = unwrapImmutableWrap(e)
        if (t instanceof VariableExpression) {
            ClassNode tt = tupleParams.get(((VariableExpression) t).name)
            if (tt != null) return [((VariableExpression) t).name, tt] as Object[]
        }
        Object[] acc = slotAccessor(t)
        if (acc != null) {
            Object[] inner = tupleParamRef((Expression) acc[0])
            if (inner != null) {
                int k = (int) acc[1]
                ClassNode type = (ClassNode) inner[1]
                if (k >= 0 && k < tupleArity(type)) {
                    ClassNode slotType = tupleSlotType(type, k)
                    if (tupleArity(slotType) >= 0) {   // slot is itself a tuple → keep descending
                        return [((String) inner[0]) + '$v' + (k + 1), slotType] as Object[]
                    }
                }
            }
        }
        null
    }

    /** Slot {@code slot} of a (possibly nested) tuple-parameter expression {@code obj} → its typed entity, or null. */
    private Object tupleParamSlot(Expression obj, int slot) {
        Object[] ref = tupleParamRef(obj)
        if (ref == null) return null
        ClassNode type = (ClassNode) ref[1]
        if (slot < 0 || slot >= tupleArity(type)) return null
        return varForOfSort(((String) ref[0]) + '$v' + (slot + 1), sortFor(tupleSlotType(type, slot)))
    }

    /**
     * The component-value handles of {@code e} if it is a fixed-arity product — a factory container
     * (a list literal, {@code Tuple.tuple(...)}, {@code new TupleN(...)}, {@code List.of(...)}) or a tuple
     * <em>parameter</em> (its slot entities) — else null. Each component translates in its own sort.
     */
    private List<Object> tupleComponents(Expression e) {
        Expression t = unwrapImmutableWrap(e)
        FactoryContainer f = factoryContainerFor(t)
        if (f != null && f.kind == 'list' && f.args != null) {
            List<Object> out = new ArrayList<Object>()
            for (Expression a : f.args) {
                Object h = translate(a)
                if (h == null) return null
                out.add(h)
            }
            return out
        }
        if (t instanceof VariableExpression) {
            ClassNode tt = tupleParams.get(((VariableExpression) t).name)
            if (tt != null) {
                int ar = tupleArity(tt)
                List<Object> out = new ArrayList<Object>()
                for (int i = 0; i < ar; i++) {
                    Object h = tupleSlotEntity(((VariableExpression) t).name, i)
                    if (h == null) return null
                    out.add(h)
                }
                return out
            }
        }
        null
    }

    /**
     * Component-wise equality {@code a == b} (or {@code !=}) for two fixed-arity products (Phase 81):
     * a conjunction of pairwise component equalities, or {@code false} for a length mismatch (Groovy's
     * list/tuple equality). Each pairwise {@code eq} is in the component's sort; a sort mismatch (comparing
     * unlike tuple types) is a clean skip. Returns null unless <em>both</em> sides are products.
     */
    /**
     * Whole-list equality {@code xs == [a, b, c]} where one side is a list literal (its components translate
     * via {@link #tupleComponents}) and the other is a sized list-local — a variable with a size oracle and a
     * contents array, e.g. the {@code result} of a method that returns a range copy after a store. Folds to
     * {@code size(xs) == n ∧ ∀k. xs[k] == lit[k]} (and its negation for {@code !=}). Returns null otherwise.
     */
    private Object translateListLiteralEquality(BinaryExpression be, boolean isEq) {
        Expression arrE
        List<Object> comps = tupleComponents(be.leftExpression)
        if (comps != null && isSizedListLocal(be.rightExpression)) arrE = be.rightExpression
        else {
            comps = tupleComponents(be.rightExpression)
            if (comps != null && isSizedListLocal(be.leftExpression)) arrE = be.leftExpression
            else return null
        }
        String name = ((VariableExpression) arrE).name
        Object arr = arrayFor(name), sz = sizeOf(name)
        List<Object> conj = new ArrayList<Object>()
        conj.add(session.eq(sz, session.intLit((long) comps.size())))
        for (int k = 0; k < comps.size(); k++) {
            conj.add(session.eq(session.select(arr, session.intLit((long) k)), comps.get(k)))
        }
        Object c = conj.size() == 1 ? conj.get(0) : session.and(conj)
        isEq ? c : session.not(c)
    }
    private boolean isSizedListLocal(Expression e) {
        e instanceof VariableExpression && hasSizeOracle(((VariableExpression) e).name) &&
            peekArray(((VariableExpression) e).name) != null
    }

    private Object translateTupleEquality(BinaryExpression be, boolean isEq) {
        List<Object> lc = tupleComponents(be.leftExpression)
        if (lc == null) return null
        List<Object> rc = tupleComponents(be.rightExpression)
        if (rc == null) return null
        if (lc.size() != rc.size()) {
            Object f = session.boolLit(false)
            return isEq ? f : session.not(f)
        }
        try {
            List<Object> eqs = new ArrayList<Object>()
            for (int i = 0; i < lc.size(); i++) eqs.add(session.eq(lc.get(i), rc.get(i)))
            Object conj = eqs.isEmpty() ? session.boolLit(true) : (eqs.size() == 1 ? eqs.get(0) : session.and(eqs))
            return isEq ? conj : session.not(conj)
        } catch (Exception ignored) {
            return null
        }
    }

    /**
     * Phase 38 — recognise a factory call or Groovy literal that yields an immutable container of
     * known size and elements:
     *   - {@code List.of(a, b, …)} / {@code Set.of(a, b, …)} / {@code Map.of(k1, v1, …)}
     *   - Groovy list literal {@code [a, b, c]} (kind {@code list} by default; the outer cast,
     *     {@code [a, b, c] as Set<X>}, switches the kind)
     *   - Groovy map literal {@code [k1: v1, k2: v2]}
     * Returns null for anything else, so callers fall through to their default receiver handling.
     */
    /**
     * Phase 38c — true if {@code args} contains two {@link ConstantExpression}s with equal values.
     * Used to refuse {@code Set.of} folds where the literal arg list already shows a runtime
     * duplicate. Non-literal args are conservatively treated as distinct (the verifier doesn't
     * try to prove symbolic distinctness — out of scope for this peephole).
     */
    private static boolean hasDuplicateLiteralArgs(List<Expression> args) {
        if (args == null || args.size() < 2) return false
        List<Object> literals = new ArrayList<Object>()
        for (Expression a : args) {
            if (a instanceof ConstantExpression) {
                Object v = ((ConstantExpression) a).value
                if (v != null) literals.add(v)
            }
        }
        for (int i = 0; i < literals.size(); i++) {
            for (int j = i + 1; j < literals.size(); j++) {
                if (literals.get(i) == literals.get(j)) return true
            }
        }
        false
    }

    /**
     * Phase 38c — transparent immutability wrappers: {@code xs.asImmutable()} and
     * {@code Collections.unmodifiableList/Set/Map(xs)} return a wrapper around their argument
     * with identical read behaviour (only writes throw). For verification, the wrapper IS the
     * operand for {@code .size()}/{@code .contains}/{@code .get(i)}/etc. — unwrap and continue
     * dispatch on the inner expression. Returns {@code e} unchanged if it isn't a recognised
     * wrapper, so calls remain idempotent.
     */
    private static Expression unwrapImmutableWrap(Expression e) {
        if (e instanceof MethodCallExpression) {
            MethodCallExpression mce = (MethodCallExpression) e
            String m = mce.methodAsString
            // xs.asImmutable() — Groovy GDK idiom, no args.
            if (m == 'asImmutable' && argList(mce).isEmpty()) {
                return mce.objectExpression
            }
            // Collections.unmodifiableList(xs) / unmodifiableSet(xs) / unmodifiableMap(xs)
            if (mce.objectExpression instanceof ClassExpression) {
                String tn = ((ClassExpression) mce.objectExpression).type?.nameWithoutPackage
                if (tn == 'Collections' &&
                    (m == 'unmodifiableList' || m == 'unmodifiableSet' || m == 'unmodifiableMap')) {
                    List<Expression> a = argList(mce)
                    if (a.size() == 1) return a.get(0)
                }
            }
        }
        e
    }

    private FactoryContainer factoryContainerFor(Expression e) {
        Expression target = e
        String kindOverride = null
        // Phase 38c — strip transparent immutability wrappers before the cast unwrap, so a
        // {@code Collections.unmodifiableList(List.of(1, 2, 3))} still recognises as a list
        // factory of {1, 2, 3} for downstream folds.
        target = unwrapImmutableWrap(target)
        // Phase 38c — keySet / values projection on a map factory: returns a fresh
        // FactoryContainer over the inner keys (as a set) or values (as a list). Composes
        // recursively, so {@code Map.of("a", 1).keySet().contains("a")} folds via this branch
        // into a singleton set factory, then the existing .contains lowering takes over.
        if (target instanceof MethodCallExpression) {
            MethodCallExpression mce = (MethodCallExpression) target
            String mm = mce.methodAsString
            if ((mm == 'keySet' || mm == 'values') && argList(mce).isEmpty()) {
                FactoryContainer inner = factoryContainerFor(mce.objectExpression)
                if (inner != null && inner.kind == 'map') {
                    if (mm == 'keySet') return new FactoryContainer(kind: 'set', args: inner.keys)
                    return new FactoryContainer(kind: 'list', args: inner.values)
                }
            }
        }
        if (target instanceof CastExpression) {
            CastExpression ce = (CastExpression) target
            // Name check rather than isAssignableFrom — we just need to distinguish "cast to Set"
            // from "cast to something else" syntactically; generics don't change the qualifier.
            if (ce.type?.name == 'java.util.Set') kindOverride = 'set'
            target = ce.expression
        }
        // Phase 38b — a local previously bound to a factory carries the same fold across the
        // variable boundary. The kind override from the outer cast (if any) doesn't apply to a
        // recorded local; the kind is what was recorded at the assignment.
        if (target instanceof VariableExpression) {
            FactoryContainer recorded = localFactories.get(((VariableExpression) target).name)
            if (recorded != null) return recorded
        }
        // Phase 79 — Tuple.tuple(a, b, …) and new TupleN(a, b, …) are fixed-arity products; model as a
        // list-kind factory so the index/size/first/last folds apply and (Phase 78) a returned tuple binds
        // result. Heterogeneous slots translate independently — each `args[k]` is its own AST expression.
        if (target instanceof MethodCallExpression) {
            MethodCallExpression tmce = (MethodCallExpression) target
            if (tmce.methodAsString == 'tuple' && isTupleReceiver(tmce.objectExpression)) {
                return new FactoryContainer(kind: 'list', args: argList(tmce))
            }
        }
        if (target instanceof ConstructorCallExpression) {
            ConstructorCallExpression cce = (ConstructorCallExpression) target
            String tn = cce.type?.nameWithoutPackage
            if (tn != null && (tn ==~ /Tuple\d+/)) {
                return new FactoryContainer(kind: 'list', args: ctorArgList(cce))
            }
        }
        // Phase 82 — nested products: a constant-slot accessor `X.vN` / `X[k]` on a list-kind product whose
        // slot expression is *itself* a product yields that nested container (so `Tuple.tuple(p, q).v1.v2`
        // and `result.v1[0]` fold through to the leaf). Recurses on the strictly smaller inner expression.
        Object[] nestAcc = slotAccessor(target)
        if (nestAcc != null) {
            FactoryContainer outer = factoryContainerFor((Expression) nestAcc[0])
            if (outer != null && outer.kind == 'list' && outer.args != null) {
                int k = (int) nestAcc[1]
                if (k >= 0 && k < outer.args.size()) return factoryContainerFor(outer.args.get(k))
            }
        }
        if (target instanceof MethodCallExpression) {
            MethodCallExpression mce = (MethodCallExpression) target
            if (mce.methodAsString == 'of' && mce.objectExpression instanceof ClassExpression) {
                String tn = ((ClassExpression) mce.objectExpression).type?.name
                List<Expression> args = argList(mce)
                if (tn == 'java.util.List') return new FactoryContainer(kind: kindOverride ?: 'list', args: args)
                if (tn == 'java.util.Set') {
                    // Phase 38c — refuse to fold {@code Set.of(...)} when literal args collide.
                    // The runtime call throws {@code IllegalArgumentException} for duplicates and
                    // the actual set has the deduped size, so folding to {@code args.size()} would
                    // claim a size the runtime never produces. Non-literal arg pairs would need
                    // Z3 to prove distinctness — out of scope; the verifier honestly skips by
                    // continuing only when all literal pairs are distinct.
                    if (hasDuplicateLiteralArgs(args)) return null
                    return new FactoryContainer(kind: 'set', args: args)
                }
                if (tn == 'java.util.Map') {
                    if (args.size() % 2 != 0) return null
                    List<Expression> ks = new ArrayList<Expression>()
                    List<Expression> vs = new ArrayList<Expression>()
                    for (int i = 0; i < args.size(); i += 2) {
                        ks.add(args.get(i))
                        vs.add(args.get(i + 1))
                    }
                    return new FactoryContainer(kind: 'map', keys: ks, values: vs)
                }
            }
        }
        if (target instanceof ListExpression) {
            // Phase 323 — a spread element (`[x, *rest]`) contributes rest.size() entries, not one: counting it as a
            // single slot proved `[x, *xs].size() == 2` for every xs. Spread literals are concatenations
            // (tryRecordListDerivedAssign); a range spread `[*lo..hi]` is tryRecordRangeAssign's.
            if (((ListExpression) target).expressions.any { it instanceof SpreadExpression }) return null
            return new FactoryContainer(kind: kindOverride ?: 'list', args: ((ListExpression) target).expressions)
        }
        // `new int[]{a, b, …}` — an array literal with an initializer is the array dual of a list literal:
        // a fixed-arity positional container. Model it as a list-kind factory over its initializer
        // expressions so a returned/assigned array's `result[k]` / `result.length` / component-wise `==`
        // fold via the same Phase 78/81 machinery (each slot translates in its own sort). The *sized* form
        // `new int[n]` (no initializer, `sizeExpression != null`) is a fresh symbolic array, not a literal —
        // out of this slice, so it falls through to null (honest skip).
        if (target instanceof ArrayExpression) {
            ArrayExpression ae = (ArrayExpression) target
            if (ae.sizeExpression == null) {
                return new FactoryContainer(kind: kindOverride ?: 'list', args: ae.expressions)
            }
        }
        if (target instanceof MapExpression) {
            List<Expression> ks = new ArrayList<Expression>()
            List<Expression> vs = new ArrayList<Expression>()
            for (MapEntryExpression entry : ((MapExpression) target).mapEntryExpressions) {
                ks.add(entry.keyExpression)
                vs.add(entry.valueExpression)
            }
            return new FactoryContainer(kind: 'map', keys: ks, values: vs)
        }
        null
    }

    /**
     * Phase 38b — record a factory assignment on a local: if {@code rhs} is a recognised
     * immutable-container factory, stash it in {@link #localFactories} so subsequent receiver
     * lookups against {@code name} fold the same way the factory itself would. Returns true on
     * success so the caller short-circuits the int-SSA path (the local isn't an int and there's
     * nothing to bind via the size oracle — the factory's size is the literal entry count).
     */
    boolean tryRecordFactoryAssign(String name, Expression rhs) {
        // Ranges & their spread/toList copies first: `[*4..8]` is a ListExpression too, so the generic
        // list-factory below would otherwise count the single spread element as size 1.
        if (tryRecordRangeAssign(name, rhs)) return true
        if (tryRecordFindAllAssign(name, rhs)) return true                // Phase 320
        if (tryRecordListDerivedAssign(name, rhs)) return true            // Phase 323
        if (tryRecordListConstruction(name, rhs)) return true             // Phase 377
        FactoryContainer f = factoryContainerFor(rhs)
        if (f == null) return tryRecordSizedArrayAssign(name, rhs)
        localFactories.put(name, f)
        // Pin the oracles the surrounding machinery consults independently of the factory fold:
        //  (1) nullity — a factory result is non-null, so the implicit scalar-deref check on
        //      {@code xs.size()}/{@code m.get(k)}/etc. has its obligation immediately discharged.
        //  (2) size — for list/set kinds, fix {@code sizeOf(name)} to the literal entry count, so
        //      the implicit bounds check on {@code xs[i]} closes the same way (sound: this is
        //      what the factory's runtime size actually is, modulo Set dedup which is a known
        //      limit). Map factories don't need a size pin: {@code m.size()} folds via the
        //      factory fold, and the underlying map-vals/key-set handles aren't queried directly.
        // Phase 375 — bound, not asserted: on a re-assignment the handles are the old container's
        bindNullity(name, session.boolLit(false))
        if (f.kind == 'list' || f.kind == 'set') {
            bindSize(name, session.intLit((long) f.entryCount()))
        }
        if (f.kind == 'list') bindLiteralContents(name, f.args)   // Phase 477
        if (f.kind == 'map' && isMapName(name)) {   // Phase 478 — its puts drop the record: put it back
            bindMapLiteral(name, f.keys, f.values)
            localFactories.put(name, f)
        }
        true
    }

    /**
     * Phase 478 — a map literal's entries, as its map's model: the empty key-set (size 0), then a put per entry. Reads fold to the literal ({@link #localFactories}) until a put drops the record
     * ({@link #mapPut}); from then on they go through the model, which must already hold the entries. An entry that
     * doesn't translate leaves the whole map unknown.
     */
    private void bindMapLiteral(String name, List<Expression> keys, List<Expression> values) {
        Object kSort = mapKeySort(name), vSort = mapValueSort(name)
        List<Object> ks = new ArrayList<Object>(), vs = new ArrayList<Object>()
        for (int k = 0; k < keys.size(); k++) {
            Object kt = null, vt = null
            try { kt = translateInSort(keys.get(k), kSort); vt = mapValueOf(name, values.get(k)) } catch (Exception ignored) {}
            if (kt == null || vt == null) { havocMap(name); return }
            ks.add(kt); vs.add(vt)
        }
        Object empty = session.constArray(kSort, session.intLit(0L))
        session.assertExpr(session.eq(cardOf(empty), session.intLit(0L)))
        putMapKeys(name, empty)
        for (int k = 0; k < ks.size(); k++) mapPut(name, ks.get(k), vs.get(k), values.get(k))
    }

    /**
     * Phase 477 — a list or array literal's contents, as its array oracle: a fresh array whose slot {@code k} is the
     * {@code k}-th element. The literal fold ({@link #localFactories}) reads them only until a store into the local
     * ({@link #storedInto} drops the record); from then on reads go through the array, which must already hold them.
     * An element that doesn't translate (or isn't the element sort) leaves its slot unknown.
     */
    private void bindLiteralContents(String name, List<Expression> elems) {
        Object[] sorts = arraySortsFor(name)
        Object arr = sorts[0] == session.intSort() && sorts[1] == session.intSort() ?
            session.arrayVar(name + '$lit' + quantCounter) : session.arrayVarOfSort(name + '$lit' + quantCounter, sorts[0], sorts[1])
        // Phase 484 — and its elements' nullity: `[null]`'s element is null, a primitive's or a literal's isn't
        Object nulls = session.arrayVar(name + '$nullElem$lit' + quantCounter)
        quantCounter++
        for (int k = 0; k < elems.size(); k++) {
            try {
                Object x = translateInSort(elems.get(k), sorts[1])
                if (x != null) session.assertExpr(session.eq(session.select(arr, session.intLit((long) k)), x))
            } catch (Exception ignored) {
                // an untranslatable element: its slot stays unknown
            }
            Object nul = storedNullity(elems.get(k))
            if (nul != null) session.assertExpr(session.eq(session.select(nulls, session.intLit((long) k)),
                session.ite(nul, session.intLit(1L), session.intLit(0L))))
        }
        bindArray(name, arr)
        bindArray(name + '$nullElem', nulls)
    }

    /**
     * Phase 320 — {@code src.findAll { t -> p(t) }} (gap 5 of the LemmaScript ports) as a fresh list bound to
     * {@code name}: non-null, {@code 0 <= size <= src.size()}, and every element both satisfies {@code p} and is
     * drawn from {@code src} — {@code r[k] == src[idx(k)]} through a skolem index function, so membership costs a
     * single universal rather than a nested {@code ∀∃}. That is all of findAll's contract a claim like
     * {@code result.every { … }} or a size bound needs. Not modelled, so not claimable: which elements are kept
     * (completeness), their order, and duplicates. Int-element sources and a single-expression predicate the
     * encoder can translate only; anything else returns false and stays the loud skip it was.
     */
    private boolean tryRecordFindAllAssign(String name, Expression rhs) {
        Expression e = rhs instanceof CastExpression ? ((CastExpression) rhs).expression : rhs
        if (!(e instanceof MethodCallExpression) || ((MethodCallExpression) e).methodAsString != 'findAll') return false
        MethodCallExpression m = (MethodCallExpression) e
        String src = receiverArrayName(m.objectExpression)
        if (src == null) return false
        List<Expression> args = m.arguments instanceof TupleExpression ? ((TupleExpression) m.arguments).expressions : null
        if (args == null || args.size() != 1 || !(args.get(0) instanceof ClosureExpression)) return false
        ClosureExpression cl = (ClosureExpression) args.get(0)
        if (cl.parameters != null && cl.parameters.length > 1) return false
        String param = (cl.parameters != null && cl.parameters.length == 1) ? cl.parameters[0].name : 'it'
        Expression body = null
        if (cl.code instanceof BlockStatement && ((BlockStatement) cl.code).statements.size() == 1) {
            Statement st = ((BlockStatement) cl.code).statements.get(0)
            if (st instanceof ExpressionStatement) body = ((ExpressionStatement) st).expression
            else if (st instanceof ReturnStatement) body = ((ReturnStatement) st).expression
        }
        if (body == null || arraySortsFor(src)[1] != session.intSort()) return false
        try {
            Object srcArr = arrayFor(src)
            Object srcSize = sizeOf(src)
            int n = quantCounter++
            Object arr = session.arrayVar(name + '$findAll' + n)
            Object size = session.intVar(name + '$findAll$size' + n)
            Object zero = session.intLit(0L)
            Object k = session.boundIntVar('fa$k' + n)
            Object elem = session.select(arr, k)
            // Phase 487 — and its nullity, the source element's (it was fresh)
            Object nulls = session.arrayVar(name + '$findAll$null' + n)
            // Phase 488 — a parameter's or a field's element compares as a null does, so `findAll { it > 0 }` keeps none
            Object prevNull = nullEnv.get(param)
            String prevOf = quantElementOf.get(param)
            nullEnv.put(param, session.eq(session.select(nulls, k), session.intLit(1L)))
            quantElementOf.put(param, src)
            Object pk
            try {
                pk = translateWith(body, [(param): elem] as Map<String, Object>)
            } finally {
                if (prevNull == null) nullEnv.remove(param) else nullEnv.put(param, prevNull)
                if (prevOf == null) quantElementOf.remove(param) else quantElementOf.put(param, prevOf)
            }
            if (pk == null) return false
            Object idx = session.applyUF('findAllIdx$' + n, [k], session.intSort())
            Object srcNull = nonNullElementContainers.contains(src) ? session.intLit(0L) :
                session.select(elementNullityFor(src), idx)
            Object kept = session.and([pk, session.le(zero, idx), session.lt(idx, srcSize),
                                       session.eq(elem, session.select(srcArr, idx)),
                                       session.eq(session.select(nulls, k), srcNull)])
            session.assertExpr(session.and([session.ge(size, zero), session.le(size, srcSize)]))
            session.assertExpr(session.forall([k],
                session.implies(session.and([session.le(zero, k), session.lt(k, size)]), kept), [elem]))
            localFactories.remove(name)
            bindArray(name, arr)
            arrEnv.put(name + '$nullElem', nulls)   // Phase 487 — was fresh (Phase 445)
            bindSize(name, size)
            session.assertExpr(session.not(nullityOf(name)))
            return true
        } catch (UnsupportedConstructException ignored) {
            return false
        }
    }

    /**
     * Phase 323 — the list values a recursion that rebuilds a list is made of (LemmaScript's recursive
     * {@code pruneWindow}: {@code rest = pruneWindow(log.drop(1), …)}, then {@code [log[0]] + rest}), each bound to
     * {@code name} as a fresh non-null list over Int elements:
     * <ul>
     *   <li>{@code src.drop(k)}, {@code k} a non-negative literal — size {@code max(0, n - k)}, and
     *       {@code d[j] == src[j + k]} for every {@code j} in range;</li>
     *   <li>a concatenation, spelt {@code a + b} (both operands lists: a literal or a named list, nested freely) or
     *       as a spread literal {@code [x, *rest]} — each segment's elements at its running offset, the size their
     *       sum. A named segment contributes {@code ∀j. o <= j < o + m ⟹ c[j] == seg[j - o]}, triggered on
     *       {@code c[j]}; a scalar element is the ground {@code c[o] == x}.</li>
     * </ul>
     * Anything else (a symbolic or negative {@code drop}, {@code list + element}, a non-Int element) returns false
     * and stays the skip it was. {@link #isListDerivedExpr} lets the call-site paths hoist such an actual argument
     * into a synthetic local first.
     */
    boolean tryRecordListDerivedAssign(String name, Expression rhs) {
        Expression e = rhs instanceof CastExpression ? ((CastExpression) rhs).expression : rhs
        if (!isListDerivedExpr(e)) return false
        if (isListMinus(e)) return tryRecordListMinusAssign(name, (BinaryExpression) e)   // Phase 458
        try {
            int n = quantCounter++
            Object zero = session.intLit(0L)
            Object arr = session.arrayVar(name + '$list' + n)
            // Phase 490 — and each element's nullity, its source's (it was fresh)
            Object nulls = session.arrayVar(name + '$list$nullElem' + n)
            Object size
            if (e instanceof MethodCallExpression) {                       // src.drop(k)
                MethodCallExpression m = (MethodCallExpression) e
                String src = receiverArrayName(m.objectExpression)
                long k = (long) constIntOrNull(argList(m).get(0))
                Object srcArr = arrayFor(src), srcSize = sizeOf(src), kH = session.intLit(k)
                size = session.ite(session.le(srcSize, kH), zero, session.minus(srcSize, kH))
                Object j = session.boundIntVar('drop$j' + n)
                Object elem = session.select(arr, j)
                session.assertExpr(session.forall([j], session.implies(session.and([session.le(zero, j), session.lt(j, size)]),
                    session.eq(elem, session.select(srcArr, session.plus(j, kH)))), [elem]))
                tieElementNullity(nulls, zero, size, src, kH, n)
            } else {                                                         // a concatenation
                List<Expression> segs = new ArrayList<Expression>()
                if (!concatSegments(e, segs)) return false
                Object off = zero
                for (Expression seg : segs) {
                    if (seg instanceof SpreadExpression) {
                        String sn = receiverArrayName(((SpreadExpression) seg).expression)
                        Object segArr = arrayFor(sn), segSize = sizeOf(sn)
                        session.assertExpr(session.not(nullityOf(sn)))   // spreading null throws; a reached point has it non-null
                        Object j = session.boundIntVar('cat$j' + (quantCounter++))
                        Object elem = session.select(arr, j)
                        Object inSeg = session.and([session.le(off, j), session.lt(j, session.plus(off, segSize))])
                        session.assertExpr(session.forall([j], session.implies(inSeg,
                            session.eq(elem, session.select(segArr, session.minus(j, off)))), [elem]))
                        tieElementNullity(nulls, off, session.plus(off, segSize), sn, session.minus(zero, off), n)
                        off = session.plus(off, segSize)
                    } else {
                        Object x = translate(seg)
                        if (x == null) return false
                        session.assertExpr(session.eq(session.select(arr, off), x))
                        Object nul = storedNullity(seg)
                        if (nul != null) session.assertExpr(session.eq(session.select(nulls, off),
                            session.ite(nul, session.intLit(1L), session.intLit(0L))))
                        off = session.plus(off, session.intLit(1L))
                    }
                }
                size = off
            }
            localFactories.remove(name)
            registerListName(name)
            bindArray(name, arr)
            arrEnv.put(name + '$nullElem', nulls)   // Phase 490 — was fresh (Phase 445)
            bindSize(name, size)
            session.assertExpr(session.not(nullityOf(name)))
            return true
        } catch (UnsupportedConstructException ignored) {
            return false
        }
    }

    /** Phase 490 — {@code nulls[j]} is {@code src}'s element {@code j + shift}'s nullity, for {@code lo <= j < hi}: a
     *  derived list's element is null exactly when the one it was copied from is. Triggered on the flag itself, which
     *  an unboxing obligation reads without the value */
    private void tieElementNullity(Object nulls, Object lo, Object hi, String src, Object shift, int n) {
        Object j = session.boundIntVar('nulTie$j' + n + '$' + (quantCounter++))
        Object fj = session.select(nulls, j)
        Object from = nonNullElementContainers.contains(src) ? session.intLit(0L) :
            session.select(elementNullityFor(src), session.plus(j, shift))
        session.assertExpr(session.forall([j], session.implies(session.and([session.le(lo, j), session.lt(j, hi)]),
            session.eq(fj, from)), [fj]))
    }

    /** True for the list values {@link #tryRecordListDerivedAssign} models: a literal-count {@code drop} on an Int
     *  list, or a concatenation of Int list literals and named Int lists (spelt {@code +} or as a spread literal). */
    boolean isListDerivedExpr(Expression e) {
        if (e instanceof CastExpression) e = ((CastExpression) e).expression
        if (e instanceof MethodCallExpression) {
            MethodCallExpression m = (MethodCallExpression) e
            if (m.methodAsString != 'drop' || argList(m).size() != 1) return false
            Integer k = constIntOrNull(argList(m).get(0))
            String src = receiverArrayName(m.objectExpression)
            return k != null && k >= 0 && src != null && isListName(stripOld(src)) && intElements(src)
        }
        if (e instanceof BinaryExpression && ((BinaryExpression) e).operation.type == Types.PLUS) {
            return concatSegments(e, new ArrayList<Expression>())
        }
        if (e instanceof ListExpression && ((ListExpression) e).expressions.any { it instanceof SpreadExpression }) {
            return concatSegments(e, new ArrayList<Expression>())
        }
        if (repeatCount(e) != null) return concatSegments(e, new ArrayList<Expression>())   // Phase 459
        isListMinus(e)
    }

    /** Phase 458 — {@code xs - n} (an int) or {@code xs - ys}, both lists named Int lists: {@code List.minus}. */
    private boolean isListMinus(Expression e) {
        if (!(e instanceof BinaryExpression) || ((BinaryExpression) e).operation.type != Types.MINUS) return false
        BinaryExpression be = (BinaryExpression) e
        if (!isNamedIntList(be.leftExpression)) return false
        if (isNamedIntList(be.rightExpression)) return true
        ClassNode t = staticTypeOf(be.rightExpression)
        t != null && t.name == 'int'
    }

    /**
     * Phase 458 — {@code src - n} and {@code src - ys} ({@code List.minus}: every occurrence removed, the rest kept in
     * order) bound to {@code name} as a fresh non-null list: {@code 0 <= size <= src.size()}; each element is one of
     * {@code src}'s, null exactly when that one is, and not removed; the size is {@code src.size()} exactly when nothing
     * in {@code src} is removed, smaller otherwise. Phase 460 — the result's sources ({@code idx}) increase, and for
     * {@code src - n} each element of {@code src} not removed is in the result. Either
     * operand being null throws, so a point after it has both non-null.
     */
    private boolean tryRecordListMinusAssign(String name, BinaryExpression e) {
        try {
            String src = receiverArrayName(e.leftExpression)
            String ys = isNamedIntList(e.rightExpression) ? receiverArrayName(e.rightExpression) : null
            Object nH = ys == null ? translate(e.rightExpression) : null
            if (ys == null && nH == null) return false
            int n = quantCounter++
            Object zero = session.intLit(0L)
            Object srcArr = arrayFor(src), srcSize = sizeOf(src), srcNull = elementNullityFor(src)
            Object ysArr = ys == null ? null : arrayFor(ys), ysSize = ys == null ? null : sizeOf(ys)
            session.assertExpr(session.not(nullityOf(src)))
            if (ys != null) session.assertExpr(session.not(nullityOf(ys)))
            Object arr = session.arrayVar(name + '$minus' + n)
            Object nul = session.arrayVar(name + '$minus$nullElem' + n)
            Object size = session.intVar(name + '$minus$size' + n)
            // removed(v, vNull, j): the element v is taken out — by n, or by ys[j]. Phase 492 — compared as Groovy compares a null
            // (an element's `==` now is): a null element isn't an int's, and is a null's of ys (`[null, 1] - [null]` is [1])
            Object one = session.intLit(1L)
            Object srcNulls = elementNullsOf(src), ysNulls = ys == null ? null : elementNullsOf(ys)
            Closure<Object> removed = { Object v, Object vNull, Object j ->
                if (ys == null) return srcNulls == null ? session.eq(v, nH) : session.and([session.not(vNull), session.eq(v, nH)])
                Object eq = session.eq(v, session.select(ysArr, j))
                if (srcNulls != null || ysNulls != null) {
                    Object yNull = ysNulls == null ? session.boolLit(false) : session.eq(session.select(ysNulls, j), one)
                    Object xNull = srcNulls == null ? session.boolLit(false) : vNull
                    eq = session.ite(session.or([xNull, yNull]), session.and([xNull, yNull]), eq)
                }
                session.and([session.le(zero, j), session.lt(j, ysSize), eq])
            }
            session.assertExpr(session.and([session.le(zero, size), session.le(size, srcSize)]))
            // each element is src[idx(k)], with its nullity, and isn't removed
            Object k = session.boundIntVar('minus$k' + n)
            Object rk = session.select(arr, k)
            Object idx = session.applyUF('minusIdx$' + n, [k], session.intSort())
            Object inR = session.and([session.le(zero, k), session.lt(k, size)])
            session.assertExpr(session.forall([k], session.implies(inR, session.and([
                session.le(zero, idx), session.lt(idx, srcSize), session.eq(rk, session.select(srcArr, idx)),
                session.eq(session.select(nul, k), session.select(srcNull, idx)),
                ys == null ? session.not(removed(rk, session.eq(session.select(nul, k), one), null)) : session.boolLit(true)])), [rk]))
            if (ys != null) {
                Object j = session.boundIntVar('minus$j' + n)
                session.assertExpr(session.forallMultiPattern([k, j],
                    session.implies(inR, session.not(removed(rk, session.eq(session.select(nul, k), one), j))), [rk, session.select(ysArr, j)]))
            }
            // Phase 460 — in order (idx increasing), and for n complete: each element of src not removed is at pos(i),
            // whose source is i. Not for ys: with "removed" witnessed there (a skolem hit(i), or a nested ∃), a false
            // claim's counterexample search no longer finishes, and `xs - ys` may empty it was refuted
            Object k2 = session.boundIntVar('minus$k2' + n)
            Object idx2 = session.applyUF('minusIdx$' + n, [k2], session.intSort())
            session.assertExpr(session.forallMultiPattern([k, k2], session.implies(
                session.and([session.le(zero, k), session.lt(k, k2), session.lt(k2, size)]), session.lt(idx, idx2)), [idx, idx2]))
            Object ci = session.boundIntVar('minus$ci' + n)
            Object sci = session.select(srcArr, ci)
            Object pos = session.applyUF('minusPos$' + n, [ci], session.intSort())
            Object kept = session.and([session.le(zero, pos), session.lt(pos, size), session.eq(session.select(arr, pos), sci),
                session.eq(session.applyUF('minusIdx$' + n, [pos], session.intSort()), ci)])
            if (ys == null) session.assertExpr(session.forall([ci], session.implies(session.and([session.le(zero, ci), session.lt(ci, srcSize)]),
                session.or([removed(sci, session.eq(session.select(srcNull, ci), one), null), kept])), [sci]))
            // the size drops exactly when something is removed: a witness w (and wj) when it does
            Object i = session.boundIntVar('minus$i' + n)
            Object si = session.select(srcArr, i)
            Object inSrc = session.and([session.le(zero, i), session.lt(i, srcSize)])
            Object w = session.intVar(name + '$minus$w' + n), wj = session.intVar(name + '$minus$wj' + n)
            Object wHit = session.and([session.le(zero, w), session.lt(w, srcSize),
                removed(session.select(srcArr, w), session.eq(session.select(srcNull, w), one), wj)])
            session.assertExpr(session.or([session.eq(size, srcSize), wHit]))
            if (ys == null) {
                session.assertExpr(session.forall([i], session.implies(session.and([inSrc, removed(si, session.eq(session.select(srcNull, i), one), null)]),
                    session.lt(size, srcSize)), [si]))
            } else {
                Object j = session.boundIntVar('minus$hj' + n)
                session.assertExpr(session.forallMultiPattern([i, j], session.implies(session.and([inSrc, removed(si, session.eq(session.select(srcNull, i), one), j)]),
                    session.lt(size, srcSize)), [si, session.select(ysArr, j)]))
            }
            localFactories.remove(name)
            registerListName(name)
            bindArray(name, arr)
            arrEnv.put(name + '$nullElem', nul)
            bindSize(name, size)
            session.assertExpr(session.not(nullityOf(name)))
            return true
        } catch (UnsupportedConstructException ignored) {
            return false
        }
    }

    /** Flattens a list concatenation into segments: a scalar element expression, or a {@link SpreadExpression} over
     *  a named Int list. False when an operand isn't a list (so {@code xs + 1}, an append, is refused). */
    private boolean concatSegments(Expression e, List<Expression> out) {
        if (e instanceof BinaryExpression && ((BinaryExpression) e).operation.type == Types.PLUS) {
            BinaryExpression be = (BinaryExpression) e
            if (!concatSegments(be.leftExpression, out)) return false
            // Phase 457 — `xs + n`, an int or Integer operand, appends it (List.plus(Object)): one element segment. A
            // list's own `+` only — the left side flattened to a list (`1 + xs` isn't one)
            if (isAppendedElement(be.rightExpression)) { out.add(be.rightExpression); return true }
            return concatSegments(be.rightExpression, out)
        }
        // Phase 459 — `xs * k`, k a literal from 0 to MAX_REPEAT, is k copies of xs (List.multiply): its segments k times
        Integer k = repeatCount(e)
        if (k != null) {
            List<Expression> once = new ArrayList<Expression>()
            if (!concatSegments(((BinaryExpression) e).leftExpression, once)) return false
            for (int c = 0; c < k; c++) out.addAll(once)
            return true
        }
        if (e instanceof ListExpression) {
            for (Expression x : ((ListExpression) e).expressions) {
                if (x instanceof SpreadExpression) {
                    if (!isNamedIntList(((SpreadExpression) x).expression)) return false
                    out.add(x)
                } else if (x instanceof SpreadMapExpression || x instanceof RangeExpression) {
                    return false
                } else {
                    out.add(x)
                }
            }
            return true
        }
        if (isNamedIntList(e)) { out.add(new SpreadExpression(e)); return true }
        false
    }

    /** Phase 459 — the most copies {@code xs * k} is unrolled to: each is a segment, a quantifier for a named list */
    private static final int MAX_REPEAT = 16

    /** Phase 459 — {@code k} for {@code e * k} with {@code k} a literal in {@code 0..MAX_REPEAT}; else null. A negative
     *  {@code k} throws (on a non-empty list) and a symbolic one makes the size {@code xs.size() * k}, nonlinear */
    private Integer repeatCount(Expression e) {
        if (!(e instanceof BinaryExpression) || ((BinaryExpression) e).operation.type != Types.MULTIPLY) return null
        Integer k = constIntOrNull(((BinaryExpression) e).rightExpression)
        k != null && k >= 0 && k <= MAX_REPEAT ? k : null
    }

    /** Phase 457 — an operand {@code +} appends to a list as one element: statically an int or an Integer, and no list. */
    private boolean isAppendedElement(Expression e) {
        if (e instanceof ListExpression || isNamedIntList(e)) return false
        ClassNode t = staticTypeOf(e)
        t != null && (t.name == 'int' || t.name == 'java.lang.Integer')
    }

    private boolean isNamedListOperand(Expression e) {
        String n = receiverArrayName(e)
        n != null && isListName(n)
    }

    private boolean isNamedIntList(Expression e) {
        String n = receiverArrayName(e)
        n != null && isListName(stripOld(n)) && intElements(n)
    }

    private static String stripOld(String n) { n.startsWith('old$') ? n.substring('old$'.length()) : n }

    private boolean intElements(String n) { listElementTypes.get(stripOld(n)) == null && arraySortsFor(n)[1] == session.intSort() }

    /**
     * A range-derived collection assignment. A Groovy {@code Range} is immutable — `(4..8)[2] = -1` throws
     * {@code UnsupportedOperationException} — but its copies are mutable: {@code [*4..8]} (spread) and
     * {@code (4..8).toList()}. All three are bound as a sized array whose contents are the range elements
     * (so {@code r[k]} reads {@code lo + k}); the bare range is additionally marked immutable so a later
     * {@code r[k] = v} store is refused. Constant bounds only (the user-facing forms); a symbolic range falls
     * through to a sized-array/honest skip.
     */
    boolean tryRecordRangeAssign(String name, Expression rhs) {
        Expression e = rhs
        if (e instanceof CastExpression) e = ((CastExpression) e).expression
        boolean immutable
        RangeExpression re
        if (e instanceof RangeExpression) {
            re = (RangeExpression) e; immutable = true                                   // bare range — immutable
        } else if (e instanceof MethodCallExpression && ((MethodCallExpression) e).methodAsString == 'toList'
                   && ((MethodCallExpression) e).objectExpression instanceof RangeExpression) {
            re = (RangeExpression) ((MethodCallExpression) e).objectExpression; immutable = false   // (lo..hi).toList()
        } else if (e instanceof ListExpression && ((ListExpression) e).expressions.size() == 1
                   && ((ListExpression) e).expressions.get(0) instanceof SpreadExpression
                   && ((SpreadExpression) ((ListExpression) e).expressions.get(0)).expression instanceof RangeExpression) {
            re = (RangeExpression) ((SpreadExpression) ((ListExpression) e).expressions.get(0)).expression; immutable = false  // [*lo..hi]
        } else {
            return false
        }
        Integer lo = constIntOrNull(re.from), hi = constIntOrNull(re.to)
        if (lo == null || hi == null) return false                                       // symbolic bounds → fall through
        // Phase 380 — in iteration order, either direction, either end excluded: `5..0` was the empty list, `0<..3`
        // [0, 1, 2, 3]
        int size = rangeCount(lo, hi, re.exclusiveLeft, re.exclusiveRight)
        boolean down = lo > hi
        int first = down ? lo - (re.exclusiveLeft ? 1 : 0) : lo + (re.exclusiveLeft ? 1 : 0)
        Object arr = zeroArray()
        for (int i = 0; i < size; i++) {
            arr = session.store(arr, session.intLit((long) i), session.intLit((long) (down ? first - i : first + i)))
        }
        localFactories.remove(name)
        bindArray(name, arr)
        arrEnv.put(name + '$nullElem', zeroArray())   // Phase 487 — a range's elements are numbers, none null
        bindSize(name, session.intLit((long) size))
        session.assertExpr(session.not(nullityOf(name)))
        if (immutable) immutableRangeLocals.add(name) else immutableRangeLocals.remove(name)
        true
    }
    private Integer constIntOrNull(Expression e) {
        // Phase 381 — an integral constant within int range only: `4.5` was truncated to 4, so `4.5..6.5` (Groovy's
        // NumberRange [4.5, 5.5, 6.5]) became the ints 4..6 — an `every { it > 4 }` over it, assumed, was a contradiction
        Object cv = e instanceof ConstantExpression ? ((ConstantExpression) e).value : null
        if (cv instanceof Integer || cv instanceof Short || cv instanceof Byte) return ((Number) cv).intValue()
        if (cv instanceof Long || cv instanceof BigInteger) {
            BigInteger b = cv instanceof Long ? BigInteger.valueOf((Long) cv) : (BigInteger) cv
            return b.bitLength() < 32 ? b.intValue() : null
        }
        if (e instanceof UnaryMinusExpression) {
            Integer v = constIntOrNull(((UnaryMinusExpression) e).expression)
            return v == null ? null : -v
        }
        null
    }

    /** Phase 377 — the list classes whose constructors {@link #tryRecordListConstruction} models. */
    private static final Set<String> LIST_CLASSES = ['java.util.ArrayList', 'java.util.LinkedList'] as Set

    /**
     * Phase 377 — {@code new ArrayList()} (or with an int capacity) is a new empty list; {@code new ArrayList(xs)} of a
     * list is a copy of it: its size and elements, a separate object (value semantics: a later write to either is
     * that one's). Both are non-null. They were unmodelled, so `List<Integer> v = new ArrayList<Integer>()` before a
     * loop left `v.size() == 0` unprovable at its entry.
     */
    boolean tryRecordListConstruction(String name, Expression rhs) {
        Expression r = rhs instanceof CastExpression ? ((CastExpression) rhs).expression : rhs
        if (!(r instanceof ConstructorCallExpression)) return false
        ConstructorCallExpression cce = (ConstructorCallExpression) r
        if (!(cce.type?.name in LIST_CLASSES)) return false
        List<Expression> args = cce.arguments instanceof TupleExpression ? ((TupleExpression) cce.arguments).expressions :
            Collections.<Expression> emptyList()
        Object size, arr
        if (args.isEmpty() || (args.size() == 1 && isIntLikeType(args.get(0).getType()))) {
            size = session.intLit(0L)
            arr = null
        } else if (args.size() == 1 && args.get(0) instanceof VariableExpression &&
                   isListTyped(((VariableExpression) args.get(0)).name)) {
            String src = ((VariableExpression) args.get(0)).name
            size = sizeOf(src)
            arr = arrayFor(src)
            FactoryContainer f = localFactories.get(src)
            if (f != null) localFactories.put(name, f) else localFactories.remove(name)
        } else {
            return false
        }
        if (arr == null) {
            localFactories.remove(name)
            havocArray(name)
        } else {
            arrEnv.put(name, arr)
        }
        bindSize(name, size)
        bindNullity(name, session.boolLit(false))
        registerListName(name)
        true
    }

    /**
     * A *sized* array allocation {@code new int[n]} — an {@link ArrayExpression} with a single
     * dimension size and no initializer (the dual of the fixed-arity {@code new int[]{…}} literal that
     * {@link #factoryContainerFor} records). There is no element list, so this is modelled through the
     * size/array oracles rather than a {@link FactoryContainer}: {@code sizeOf(name) == n}, non-null,
     * and — for an Int-element array — a const-0 content array (Java zero-fills a fresh array), so an
     * unwritten {@code name[i]} reads {@code 0} and a later {@code name[i] = v} store threads from there.
     * Returns true so the caller short-circuits the int-SSA path (the target is an array, not an int).
     *
     * <p>Single dimension only; a non-Int element sort keeps havoced contents (sound, just no zero
     * default). The {@code n < 0} {@code NegativeArraySizeException} is not modelled — a negative size
     * yields an unsatisfiable index range, so no out-of-bounds is mis-verified.
     */
    boolean tryRecordSizedArrayAssign(String name, Expression rhs) {
        Expression target = rhs
        if (target instanceof CastExpression) target = ((CastExpression) target).expression
        if (!(target instanceof ArrayExpression)) return false
        ArrayExpression ae = (ArrayExpression) target
        List<Expression> dims = ae.sizeExpression
        if (dims == null || dims.size() != 1) return false                       // single-dimension `new T[n]` only
        if (ae.expressions != null && !ae.expressions.isEmpty()) return false     // has an initializer → factory path
        try {
            Object sizeH = translate(dims.get(0))
            if (sizeH == null) return false
            localFactories.remove(name)                                          // drop any stale factory record
            bindSize(name, sizeH)
            bindNullity(name, session.boolLit(false))   // Phase 375 — the new array's, not asserted of the old one's
            Object[] sorts = arraySortsFor(name)
            if (sorts[1] == session.intSort()) {
                bindArray(name, zeroArray())
                freshElementNullity(name)   // Phase 445
            } else {
                havocArray(name)   // Phase 375 — fresh contents (a re-assignment's old ones are another array's)
            }
            return true
        } catch (Exception ignored) {
            return false                                                          // unmodelled size/sort → honest skip
        }
    }

    /**
     * Phase 38d — drop a factory record from {@link #localFactories}. Called by
     * {@code applyListMutation} after {@code xs.add(v)} / {@code xs.removeLast()} / {@code
     * xs.clear()} so subsequent {@code factoryContainerFor(xs)} lookups fall through to the
     * threaded {@code sizeOf}/{@code arrayFor} oracles (which Phase 40 keeps current across
     * the mutation) rather than the now-stale literal-arg list. Closes a soundness gap where
     * {@code xs = []; xs.add(v); xs.size()} folded to 0.
     */
    void clearFactoryRecord(String name) {
        localFactories.remove(name)
    }

    /** Disjunction of equalities — {@code x == a_0 ∨ x == a_1 ∨ …}; null if {@code x} or any element fails to translate.
     *  Phase 514 — a null equals only a null (`null in ['ab']` is false, `null in ['ab', null]` true), by the two sides'
     *  null flags where both are known: a null's value is free, so `s in ['ab']` was true for some null `s` */
    private Object foldContainsDisjunction(Expression x, List<Expression> elems) {
        boolean xIsNull = isNullLiteral(x)
        Object xH = xIsNull ? null : translate(x)
        if (xH == null && !xIsNull) return null
        if (elems.isEmpty()) return session.boolLit(false)
        Object xNull = nullityOfExpr(x)
        List<Object> disjuncts = new ArrayList<Object>()
        for (Expression el : elems) {
            if (xIsNull || isNullLiteral(el)) {   // no value to compare: whether the other side's null
                Object other = xIsNull ? nullityOfExpr(el) : xNull
                if (other == null) return null
                disjuncts.add(other)
                continue
            }
            Object elH = translate(el)
            if (elH == null) return null
            Object eq = session.eq(xH, elH)
            Object elNull = nullityOfExpr(el)
            if (xNull != null && elNull != null) eq = session.ite(session.or([xNull, elNull]), session.and([xNull, elNull]), eq)
            disjuncts.add(eq)
        }
        disjuncts.size() == 1 ? disjuncts.get(0) : session.or(disjuncts)
    }

    /**
     * Phase 38 — fold a method call on a recognised factory receiver. Returns null when the op
     * isn't one we recognise on this kind (caller falls through to honest skip).
     */
    private Object foldFactoryMethodCall(FactoryContainer f, String m, List<Expression> args) {
        if (m == 'size' && args.isEmpty()) return session.intLit(f.entryCount().longValue())
        if (m == 'isEmpty' && args.isEmpty()) return session.boolLit(f.entryCount() == 0)
        if (m == 'contains' && args.size() == 1 && (f.kind == 'list' || f.kind == 'set')) {
            return foldContainsDisjunction(args.get(0), f.args)
        }
        if (m == 'containsKey' && args.size() == 1 && f.kind == 'map') {
            return foldContainsDisjunction(args.get(0), f.keys)
        }
        if (m == 'containsValue' && args.size() == 1 && f.kind == 'map') {
            return foldContainsDisjunction(args.get(0), f.values)
        }
        if (m == 'get' && args.size() == 1) {
            if (f.kind == 'list') return foldFactoryListIndex(f.args, args.get(0))
            if (f.kind == 'map')  return foldFactoryMapLookup(f, args.get(0))
        }
        // Phase 39 — first/head/last on a list/set factory fold to the literal at position 0
        // or size-1. Both ops on an empty factory fold to null (the JDK throws at runtime); the
        // fold returns null too so the call surfaces as honest skip rather than picking a wrong
        // element.
        if ((m == 'first' || m == 'head') && args.isEmpty() && (f.kind == 'list' || f.kind == 'set')) {
            return f.args.isEmpty() ? null : translate(f.args.get(0))
        }
        if (m == 'last' && args.isEmpty() && (f.kind == 'list' || f.kind == 'set')) {
            return f.args.isEmpty() ? null : translate(f.args.get(f.args.size() - 1))
        }
        // Phase 79 — TupleN slot accessor methods: getV1()..getV16() and second() (first/head/last/get
        // are handled above). The slot value is the k-th constructed element, in its own sort.
        if (args.isEmpty() && f.kind == 'list' && f.args != null) {
            int si = tupleSlotIndex(m)
            if (si >= 0 && si < f.args.size()) return translate(f.args.get(si))
        }
        null
    }

    /**
     * {@code listFactory.get(i)} / {@code [a, b, c][i]} — direct lookup for a literal {@code i}
     * in range, otherwise an ite-chain {@code ite(i==0, a, ite(i==1, b, …, default))} where
     * {@code default} is a fresh unconstrained Int (Phase 38c).
     *
     * <p>Soundness for the symbolic-i case rests on the user constraining {@code i} to
     * {@code [0, size)} via {@code @Requires} — out-of-range {@code i} resolves to the
     * unconstrained default, so any @Ensures that asserts a specific element must refute
     * unless the constraint rules out the out-of-range case. (The verifier doesn't synthesise
     * a bounds-check obligation for a factory expression because the factory has no named
     * receiver to attach a size oracle to; the @Requires path is the contract.)
     */
    private Object foldFactoryListIndex(List<Expression> elems, Expression idxExpr) {
        Object idxH = translate(idxExpr)
        if (idxH == null) return null
        if (elems.isEmpty()) return null
        // Const-i fast path.
        if (idxExpr instanceof ConstantExpression) {
            Object v = ((ConstantExpression) idxExpr).value
            if (v instanceof Integer || v instanceof Long || v instanceof Short || v instanceof Byte) {
                int idx = ((Number) v).intValue()
                if (idx >= 0 && idx < elems.size()) return translate(elems.get(idx))
                // Out-of-range literal index — fall through to the ite-chain so the default
                // branch fires (and the @Ensures correctly refutes for the wrong literal).
            }
        }
        // Symbolic-i (or out-of-range literal): build the ite-chain from right to left.
        Object defaultV = session.intVar('factory$out$' + (quantCounter++))
        Object current = defaultV
        for (int i = elems.size() - 1; i >= 0; i--) {
            Object elH = translate(elems.get(i))
            if (elH == null) return null   // any element outside fragment → honest skip
            current = session.ite(session.eq(idxH, session.intLit((long) i)), elH, current)
        }
        current
    }

    /** {@code mapFactory.get(k)} / {@code mapFactory[k]} — ite-chain over the literal entries. */
    /** Map property names that are the JDK/Groovy API, not data keys — never folded to a key read. */
    private static final Set<String> MAP_RESERVED_PROPS = ['empty', 'class', 'metaClass'] as Set

    /**
     * Phase 84 — {@code m.key} (property form) on a map <em>parameter</em>: the value at the constant string
     * key, read through the map's value array (the dual of {@link #foldMapPropertyByName} for factories).
     * `m.sum` ≡ `m['sum']`. Null unless {@code obj} is a String-keyed map and {@code prop} isn't reserved.
     */
    private Object foldMapParamProperty(Expression obj, String prop) {
        if (MAP_RESERVED_PROPS.contains(prop)) return null
        String mlog = mapLogicalFor(obj)
        if (mlog == null) return null
        ClassNode[] pair = mapTypes.get(mlog)
        // Only an explicitly String-keyed map (`Map<String, V>`) supports `m.prop` as a named-key access.
        // A raw / non-String-keyed map skips — both because `m.prop` isn't a meaningful string key there and
        // to avoid a value-array key-domain mismatch (the value array is String-keyed). The try/catch is a
        // belt-and-suspenders against any residual sort mismatch — a clean skip, never a crash.
        if (pair == null || pair[0] == null || pair[0].name != 'java.lang.String') return null
        Object keyH = translateInSort(new ConstantExpression(prop), sortFor(pair[0]))
        if (keyH == null) return null
        try {
            return session.select(mapValsFor(mlog), keyH)
        } catch (Exception ignored) {
            return null
        }
    }

    /**
     * Phase 83 — the value at a constant string key {@code propName} in a map factory, by direct
     * compile-time key match (no SMT key equality), or null if {@code f} isn't a map or {@code propName}
     * isn't one of its (constant) keys. Backs the Groovy {@code m.key} map-as-named-tuple property access.
     */
    private Object foldMapPropertyByName(FactoryContainer f, String propName) {
        if (f == null || f.kind != 'map' || f.keys == null) return null
        for (int i = 0; i < f.keys.size(); i++) {
            Expression k = f.keys.get(i)
            if (k instanceof ConstantExpression && propName == String.valueOf(((ConstantExpression) k).value)) {
                return translate(f.values.get(i))
            }
        }
        null
    }

    private Object foldFactoryMapLookup(FactoryContainer f, Expression keyExpr) {
        Object kH = translate(keyExpr)
        if (kH == null) return null
        // If kH matches one of the entry keys symbolically, that's the value. For runtime mismatch
        // the JDK throws; we only fold the in-range case via an ite chain.
        // Build right-to-left: for entries [(k_0,v_0), …, (k_{n-1},v_{n-1})], emit
        //   ite(k == k_{n-1}, v_{n-1}, ite(k == k_{n-2}, v_{n-2}, … default))
        // The default is the last value — semantically wrong for true misses, but folds are only
        // exercised when the user asserts the key matches one of the entries (otherwise the result
        // is unconstrained, which Z3 will treat as a free unknown — sound for our refute discipline).
        if (f.keys.isEmpty()) return null
        Object current = translate(f.values.get(f.keys.size() - 1))
        if (current == null) return null
        for (int i = f.keys.size() - 2; i >= 0; i--) {
            Object kiH = translate(f.keys.get(i))
            Object viH = translate(f.values.get(i))
            if (kiH == null || viH == null) return null
            current = session.ite(session.eq(kH, kiH), viH, current)
        }
        current
    }

    private Object translateSetEquals(String sKey, Expression tExpr) {
        Object forward = translateContainsAll(sKey, tExpr)
        if (forward == null) return null
        String tKey = setKeyFor(tExpr)
        if (tKey == null) return null
        // Reverse direction: build a VariableExpression-shaped wrapper for the receiver's key so
        // translateContainsAll can resolve it back. The receiver name is the setKey itself for a
        // plain receiver; for an old-snapshot key, strip the old$ prefix.
        String sName = sKey.startsWith('old$') ? sKey.substring('old$'.length()) : sKey
        Expression sAsExpr = new VariableExpression(sName)
        Object backward = translateContainsAll(tKey, sAsExpr)
        if (backward == null) return null
        session.and([forward, backward])
    }

    /**
     * Phase 32a — lower {@code m.containsValue(v)} to the finite disjunction
     * {@code (m[c_1] == v) ∨ … ∨ (m[c_N] == v)} over an enum-keyed map's key constants.
     * The existential mirror of {@link #translateContainsAll}: instead of "every key implies
     * membership", "some key matches the value". Returns null for non-enum key sorts (no finite
     * domain to enumerate) — Int/String keys honestly skip.
     */
    private Object translateMapContainsValue(String mapLog, Expression vExpr) {
        ClassNode[] pair = mapTypes.get(mapLog)
        if (pair == null) return null
        ClassNode keyType = pair[0]
        if (keyType == null || !(keyType.isEnum() || isEnumLikeType(keyType))) return null
        Object vSort = sortFor(pair[1])
        Object vH = translateInSort(vExpr, vSort)
        if (vH == null) return null
        Object valsArr = mapValsFor(mapLog)
        Object keySort = session.declareSort(enumSortName(keyType))
        List<Object> disjuncts = new ArrayList<Object>()
        for (String constName : enumConstantNames(keyType)) {
            Object keyLit = session.litOfSort(keySort, constName)
            disjuncts.add(session.eq(session.select(valsArr, keyLit), vH))
        }
        disjuncts.isEmpty() ? session.boolLit(false) : session.or(disjuncts)
    }

    private Object translateContainsAll(String sKey, Expression tExpr) {
        String tKey = setKeyFor(tExpr)
        if (tKey == null) return null
        Object sElemSort = setKeySortForKey(sKey)
        Object tElemSort = setKeySortForKey(tKey)
        if (sElemSort != tElemSort) return null
        Object sH = setFor(sKey)
        Object tH = setFor(tKey)
        // Int case: needs a bound on t from a prior Sets.boundedBy(t, n) in the same session.
        if (sElemSort == session.intSort()) {
            Object nH = intSubsetBounds.get(tKey)
            if (nH == null) return null
            Object iv = session.boundIntVar('subset$i' + (quantCounter++))
            Object inRange = session.and([session.le(session.intLit(0L), iv), session.lt(iv, nH)])
            Object body = session.implies(member(tH, iv), member(sH, iv))
            Object matrix = session.implies(inRange, body)
            return session.forall([iv], matrix, [session.select(tH, iv), session.select(sH, iv)])
        }
        // Enum case: finite conjunction over the enum's constants.
        ClassNode elemType = elementTypeForSetKey(sKey)
        if (elemType != null && (elemType.isEnum() || isEnumLikeType(elemType))) {
            Object enumSort = session.declareSort(enumSortName(elemType))
            List<Object> conjuncts = new ArrayList<Object>()
            for (String constName : enumConstantNames(elemType)) {
                Object constLit = session.litOfSort(enumSort, constName)
                conjuncts.add(session.implies(member(tH, constLit), member(sH, constLit)))
            }
            return conjuncts.isEmpty() ? session.boolLit(true) : session.and(conjuncts)
        }
        null
    }

    /**
     * Phase 29 — finite-domain conjunction {@code c1 ∈ s ∧ c2 ∈ s ∧ ... ∧ cN ∈ s} over the
     * enum's constants. The encoder-side replacement for the Int-domain bounded universal
     * {@code ∀ i. 0<=i<n ⟹ i ∈ s}, used when {@code Sets.boundedBy}/{@code Sets.boundedCount} reach an
     * enum-element set with n matching the enum's domain size.
     */
    private Object finiteEnumCoverage(Object setH, ClassNode enumType) {
        Object sort = session.declareSort(enumSortName(enumType))
        List<Object> conjuncts = new ArrayList<Object>()
        for (String constName : enumConstantNames(enumType)) {
            Object constLit = session.litOfSort(sort, constName)
            conjuncts.add(member(setH, constLit))
        }
        conjuncts.isEmpty() ? session.boolLit(true) : session.and(conjuncts)
    }

    /** Re-bind a set name to a new handle — threads an add/remove as {@code s := (store s x 1|0)}. */
    void bindSet(String key, Object handle) { setEnv.put(key, handle) }

    /** Current set binding, or null — for save/restore around a call's framing. */
    Object peekSet(String key) { setEnv.get(key) }

    /** Phase 342 — a set-typed name (parameter, field or local), modelled by the set env, not the list oracles. */
    boolean isSetName(String n) { n = scoped(n); n != null && setElementTypes.containsKey(n) }   // Phase 496 — scoped

    /** Set analogue of {@link #havocArray}: re-bind a set name's contents to a fresh, unconstrained set. */
    Object havocSet(String key) {
        Object v = freshSetLike(key, key + '$havoc$' + (havocCounter++))   // Phase 447 — a String set's String-sorted
        setEnv.put(key, v)
        v
    }

    /** Map analogue of {@link #havocArray}: re-bind a map name's value array and key-set to fresh ones. */
    void havocMap(String name) {
        // Phase 447 — in the map's own sorts: a String-keyed map's Int-sorted fresh key-set left `m.containsKey('k')`
        // untranslatable after a call, and the assertion over it was dropped
        localFactories.remove(name)   // Phase 478
        havocContents(mapValsKey(name))
        havocContents(mapVnullKey(name))   // Phase 483
        putMapKeys(name, freshSetLike(mapKeysKey(name), mapKeysKey(name) + '$havoc$' + (havocCounter++)))
    }

    /** True iff {@code n} is a known map-typed name (so a subscript store on it is a map put, not an
     *  Int-indexed array store) — the routing test the store/havoc paths share. */
    boolean isMapName(String n) { mapTypes.containsKey(scoped(n)) }   // Phase 496 — scoped

    /**
     * Thread a map put {@code m[k] = v} / {@code m.put(k, v)}: store {@code v} into the value array, add
     * {@code k} to the key-set, and assert the key-set cardinality law — so {@code m.size()} grows by one
     * exactly when {@code k} is a new key. A later {@code m[k]} read sees {@code v}, and {@code m[j]} for
     * {@code j != k} is unchanged, both via Z3's array theory. Shared by the straight-line replay
     * (VerifyChecker) and the loop-body executor (LoopEncoder) so both spellings and positions agree.
     */
    void mapPut(String logical, Object key, Object val, Expression valueExpr = null) {
        localFactories.remove(logical)   // Phase 478 — the literal no longer describes it: reads go through the model
        putMapVals(logical, session.store(mapValsFor(logical), key, val))
        // Phase 483 — the value's nullity at its key (unknown when the value's is)
        Object nul = valueExpr == null ? null : storedNullity(valueExpr)
        Object flag = nul != null ? session.ite(nul, session.intLit(1L), session.intLit(0L)) :
            session.intVar('map$vnull$' + logical + '$st' + (havocCounter++))
        putMapVnull(logical, session.store(mapVnullFor(logical), key, flag))
        Object oldKeys = mapKeysFor(logical)
        Object memOld = member(oldKeys, key)
        Object newKeys = session.store(oldKeys, key, session.intLit(1L))
        session.assertExpr(session.eq(cardOf(newKeys),
            session.plus(cardOf(oldKeys), session.ite(memOld, session.intLit(0L), session.intLit(1L)))))
        putMapKeys(logical, newKeys)
    }

    /** Re-bind a receiver's size oracle to a fresh, unconstrained {@code >= 0} integer. */
    void havocSize(String name) {
        Object v = session.intVar(name + '.size$havoc$' + (havocCounter++))
        session.assertExpr(session.ge(v, session.intLit(0L)))
        sizeEnv.put(name + '.size', v)
    }

    /** Membership {@code x ∈ s}, over a characteristic-array set handle: {@code (select s x) == 1}. */
    Object member(Object setHandle, Object elem) {
        session.eq(session.select(setHandle, elem), session.intLit(1L))
    }

    /** Cardinality {@code |s|} of a set handle, asserting {@code >= 0} the first time each handle is seen. */
    Object cardOf(Object setHandle) {
        Object c = session.setCard(setHandle)
        if (cardConstrained.add(setHandle)) session.assertExpr(session.ge(c, session.intLit(0L)))
        c
    }

    /** Set handles for which a {@code bcount(s,k)} term has had its bound axiom asserted (mint-once). */
    private final Set<Object> countConstrained = new HashSet<Object>()

    /**
     * The bounded-sum cardinality {@code bcount(s, k)} of a set handle, asserting its sound bound axiom
     * the first time each term is seen: {@code 0 <= bcount}, {@code k >= 0 ⟹ bcount <= k}, and
     * {@code k <= 0 ⟹ bcount == 0}. All three are theorems of the intended meaning (count of members in
     * {@code [0,k)}), so asserting them keeps the uninterpreted symbol consistent with — and as strong as —
     * the count it models, without an inductive proof at the use site.
     */
    Object setCountOf(Object setHandle, Object kH) {
        Object c = session.setCount(setHandle, kH)
        if (countConstrained.add(c)) {
            Object zero = session.intLit(0L)
            session.assertExpr(session.ge(c, zero))
            session.assertExpr(session.or([session.lt(kH, zero), session.le(c, kH)]))   // k >= 0 ⟹ c <= k
            session.assertExpr(session.or([session.gt(kH, zero), session.eq(c, zero)])) // k <= 0 ⟹ c == 0
            // Full-characterization (Phase 22): bcount(s,k) == k  ⟺  s covers [0,k). Both directions are
            // theorems of the count's meaning (k members in k slots ⟺ every slot a member), so asserting
            // the iff keeps the primitive as strong as the count — this is the converse of Phase 20's
            // "full ⟹ count = k", and the fact a cardinality-terminating DFS needs to prove coverage.
            session.assertExpr(session.eq(session.eq(c, kH), domainCoverageForall(setHandle, kH)))
        }
        c
    }

    /** Array handles whose sum base/step axioms have been asserted (mint-once, per array). */
    private final Set<Object> sumConstrained = new HashSet<Object>()

    /** Fresh "null" value standing in for the empty fold of a List/sublist {@code .sum()}, mint-once per receiver. */
    private final Map<String, Object> nullableSumCache = new HashMap<String, Object>()

    /**
     * The bounded sum {@code sum(arr, lo, hi) = Σ_{lo<=i<hi} arr[i]}, asserting its two defining axioms
     * the first time each array handle is seen (quantified over all ranges, so once per array suffices):
     * <ul>
     *   <li>base — {@code ∀ l,h. h <= l ⟹ sum(arr,l,h) == 0}</li>
     *   <li>step — {@code ∀ l,h. l < h ⟹ sum(arr,l,h) == sum(arr,l,h-1) + arr[h-1]}</li>
     * </ul>
     * The step axiom is what makes a loop invariant {@code s == sum(arr,0,i)} provable: at {@code i+1}
     * it e-matches to {@code sum(arr,0,i+1) == sum(arr,0,i) + arr[i]}, exactly the body's update.
     */
    Object sumOf(Object arr, Object loH, Object hiH) {
        Object term = sumOfRaw(arr, loH, hiH)
        // Phase 379 — bounded by any element-bounding quantifier. Phase 382 — but only a sum outside any quantifier's
        // body: one inside (`(0..<k).every { flat[off[it]..<off[it] + m].sum(0) == … }`) is over the bound variable,
        // which the lemma, asserted at the top level, would leave free — the call sites around such a quantifier
        // (ClearSplit's `afterExpense(bal, p, amount[e], owed)`, `handOut(shares, joined, left)`) timed out
        if (quantDepth == 0) {
            Object[] st = [arr, loH, hiH, term] as Object[]
            sumTerms.add(st)
            for (Object[] b : new ArrayList<Object[]>(elementBounds)) sumBoundLemma(b, st)
        }
        term
    }

    private Object sumOfRaw(Object arr, Object loH, Object hiH) {
        // Phase 378 — a constant array's sum is ground: c * (hi - lo) over a non-empty range, else 0. From the axioms
        // it takes induction over the length, which the solver can't do: `int[] bal = new int[m]` never established
        // `bal.sum() == 0` (it timed out). The term is kept, so the store law still links it to the next array's sum.
        Object c = constArrayValue.get(arr)
        if (c != null) {
            Object t = session.sum(arr, loH, hiH)
            session.assertExpr(session.eq(t, session.ite(session.lt(loH, hiH),
                session.times(c, session.minus(hiH, loH)), session.intLit(0L))))
            return t
        }
        if (sumConstrained.add(arr)) {
            Object zero = session.intLit(0L)
            Object one = session.intLit(1L)
            // base
            Object bl = session.boundIntVar('sum$bl' + (quantCounter++))
            Object bh = session.boundIntVar('sum$bh' + (quantCounter++))
            Object bterm = session.sum(arr, bl, bh)
            session.assertExpr(session.forall([bl, bh],
                session.implies(session.le(bh, bl), session.eq(bterm, zero)), [bterm]))
            // step
            Object sl = session.boundIntVar('sum$sl' + (quantCounter++))
            Object sh = session.boundIntVar('sum$sh' + (quantCounter++))
            Object sterm = session.sum(arr, sl, sh)
            Object hm1 = session.minus(sh, one)
            Object rhs = session.plus(session.sum(arr, sl, hm1), session.select(arr, hm1))
            session.assertExpr(session.forall([sl, sh],
                session.implies(session.lt(sl, sh), session.eq(sterm, rhs)), [sterm]))
        }
        session.sum(arr, loH, hiH)
    }

    /** Phase 378 — the constant arrays this encoder made, by their element value (a zero-filled allocation). */
    private final Map<Object, Object> constArrayValue = new HashMap<Object, Object>()

    /** Phase 378 — a zero-filled Int array (a fresh `new int[n]`), remembered as constant for {@link #sumOf}. */
    Object zeroArray() {
        Object zero = session.intLit(0L)
        Object a = session.constIntArray(zero)
        constArrayValue.put(a, zero)
        a
    }

    /** Array handles whose range-count base/step axioms have been asserted (mint-once, per array). */
    private final Set<Object> bcountRangeConstrained = new HashSet<Object>()

    /**
     * Phase 208 — the bounded value-count {@code bcount(arr, v, lo, hi) = #{ i ∈ [lo,hi) : arr[i] == v }}
     * as a first-class range oracle (the {@code xs[0..<k].count(v)} spelling), with the {@link #sumOf}
     * axiom scheme, quantified over the value as well as the range (once per array handle):
     * <ul>
     *   <li>base — {@code ∀ v,l,h. h <= l ⟹ bcount(arr,v,l,h) == 0}</li>
     *   <li>step — {@code ∀ v,l,h. l < h ⟹ bcount(arr,v,l,h) == bcount(arr,v,l,h-1) + [arr[h-1]==v]}</li>
     * </ul>
     * The step axiom is what carries a merge/fill loop's permutation invariant
     * {@code r[0..<k].count(v) == …}: at {@code k+1} it e-matches to the freshly-stored slot. The
     * cross-store frame comes from the quantified range-store law in {@link #emitStoreCountLaw}.
     */
    /** True once this encoder (≈ this VC) has minted a range-count term — gates the quantified
     *  range-store law in {@link #emitStoreCountLaw}, so VCs that only use whole-array counts keep
     *  their historic (crisper) quantifier profile. */
    private boolean rangeCountsUsed = false

    Object bcountRangeOf(Object arr, Object vH, Object loH, Object hiH) {
        rangeCountsUsed = true
        flushCountBridges()
        if (bcountRangeConstrained.add(arr)) {
            Object zero = session.intLit(0L)
            Object one = session.intLit(1L)
            Object bv = session.boundIntVar('bcr$bv' + (quantCounter++))
            Object bl = session.boundIntVar('bcr$bl' + (quantCounter++))
            Object bh = session.boundIntVar('bcr$bh' + (quantCounter++))
            Object bterm = session.bcount(arr, bv, bl, bh)
            session.assertExpr(session.forall([bv, bl, bh],
                session.implies(session.le(bh, bl), session.eq(bterm, zero)), [bterm]))
            Object sv = session.boundIntVar('bcr$sv' + (quantCounter++))
            Object sl = session.boundIntVar('bcr$sl' + (quantCounter++))
            Object sh = session.boundIntVar('bcr$sh' + (quantCounter++))
            Object sterm = session.bcount(arr, sv, sl, sh)
            Object hm1 = session.minus(sh, one)
            Object srhs = session.plus(session.bcount(arr, sv, sl, hm1),
                session.ite(session.eq(session.select(arr, hm1), sv), one, zero))
            session.assertExpr(session.forall([sv, sl, sh],
                session.implies(session.lt(sl, sh), session.eq(sterm, srhs)), [sterm]))
        }
        session.bcount(arr, vH, loH, hiH)
    }

    /**
     * Phase 322 — the bridge between an array's two counts. The whole-array {@code a.count(v)} is Phase 12's
     * {@code count} (kept by the per-store count law, unrelated to the length), and {@code a[0..<n].count(v)} is
     * Phase 208's range oracle {@code bcount}; nothing said they agree at {@code n == a.length}, so a loop maintaining
     * the prefix form couldn't conclude the whole form. The bridge is {@code ∀v. count(a, v) == bcount(a, v, 0,
     * a.length)}, once per array handle, triggered on either side, so it serves a {@code v} that is itself bound
     * ({@code arr.every { y -> … arr.count(y) … }}). It is emitted only once both spellings are in play in this
     * encoder: a whole count alone keeps its historic quantifier profile (pulling in the range axioms there is what
     * made Phase 208's refutations time out), so a whole count seen first waits here until a range count appears.
     */
    private final Map<Object, Object> countBridgesPending = new LinkedHashMap<Object, Object>()
    private final Set<Object> countBridged = new HashSet<Object>()

    private void noteWholeCount(Object arr, Object len) {
        if (len == null || countBridged.contains(arr) || countBridgesPending.containsKey(arr)) return
        countBridgesPending.put(arr, len)
        if (rangeCountsUsed) flushCountBridges()
    }

    private void flushCountBridges() {
        if (countBridgesPending.isEmpty()) return
        Map<Object, Object> todo = new LinkedHashMap<Object, Object>(countBridgesPending)
        countBridgesPending.clear()
        todo.each { Object arr, Object len ->
            if (!countBridged.add(arr)) return
            Object bv = session.boundIntVar('cbr$v' + (quantCounter++))
            Object whole = session.count(arr, bv)
            Object prefix = bcountRangeOf(arr, bv, session.intLit(0L), len)
            session.assertExpr(session.forall([bv], session.eq(whole, prefix), [whole, prefix]))
        }
    }

    /** Array handles whose Real-sum base/step axioms have been asserted (mint-once, per array). */
    private final Set<Object> sumRealConstrained = new HashSet<Object>()

    /**
     * Phase 70 — the Real-element analogue of {@link #sumOf}: the bounded sum over an {@code Array Int
     * Real} (a {@code List<BigDecimal>}'s contents), with base ({@code h <= l ⟹ sumReal == 0.0}) and
     * step ({@code l < h ⟹ sumReal(l,h) == sumReal(l,h-1) + arr[h-1]}) axioms over Z3's Real sort.
     */
    Object sumRealOf(Object arr, Object loH, Object hiH) {
        if (sumRealConstrained.add(arr)) {
            Object zero = session.realLit('0')
            Object one = session.intLit(1L)
            Object bl = session.boundIntVar('sumR$bl' + (quantCounter++))
            Object bh = session.boundIntVar('sumR$bh' + (quantCounter++))
            Object bterm = session.sumReal(arr, bl, bh)
            session.assertExpr(session.forall([bl, bh],
                session.implies(session.le(bh, bl), session.eq(bterm, zero)), [bterm]))
            Object sl = session.boundIntVar('sumR$sl' + (quantCounter++))
            Object sh = session.boundIntVar('sumR$sh' + (quantCounter++))
            Object sterm = session.sumReal(arr, sl, sh)
            Object hm1 = session.minus(sh, one)
            Object rhs = session.plus(session.sumReal(arr, sl, hm1), session.select(arr, hm1))
            session.assertExpr(session.forall([sl, sh],
                session.implies(session.lt(sl, sh), session.eq(sterm, rhs)), [sterm]))
        }
        session.sumReal(arr, loH, hiH)
    }

    /** Array handles whose product base/step axioms have been asserted (mint-once, per array). */
    private final Set<Object> prodConstrained = new HashSet<Object>()

    /**
     * The bounded product {@code prod(arr, lo, hi) = Π_{lo<=i<hi} arr[i]}, the multiplicative sibling
     * of {@link #sumOf}. Axioms asserted mint-once per array: base {@code ∀ l,h. h <= l ⟹ prod == 1}
     * (the empty product), step {@code ∀ l,h. l < h ⟹ prod(arr,l,h) == prod(arr,l,h-1) * arr[h-1]}.
     * A loop invariant {@code p == prod(arr,0,i)} is preserved by {@code p = p * arr[i]} (the step at
     * {@code i+1} gives {@code prod(arr,0,i+1) == prod(arr,0,i) * arr[i]} — a congruence, not NIA).
     */
    Object prodOf(Object arr, Object loH, Object hiH) {
        if (prodConstrained.add(arr)) {
            Object one = session.intLit(1L)
            // base — empty product is 1
            Object bl = session.boundIntVar('prod$bl' + (quantCounter++))
            Object bh = session.boundIntVar('prod$bh' + (quantCounter++))
            Object bterm = session.prod(arr, bl, bh)
            session.assertExpr(session.forall([bl, bh],
                session.implies(session.le(bh, bl), session.eq(bterm, one)), [bterm]))
            // step
            Object sl = session.boundIntVar('prod$sl' + (quantCounter++))
            Object sh = session.boundIntVar('prod$sh' + (quantCounter++))
            Object sterm = session.prod(arr, sl, sh)
            Object hm1 = session.minus(sh, one)
            Object rhs = session.times(session.prod(arr, sl, hm1), session.select(arr, hm1))
            session.assertExpr(session.forall([sl, sh],
                session.implies(session.lt(sl, sh), session.eq(sterm, rhs)), [sterm]))
        }
        session.prod(arr, loH, hiH)
    }

    /**
     * Resolve a list-aggregation receiver to {@code [listName, arrayHandle, loH, hiH]}, or null.
     * Handles the whole-list {@code xs} (range {@code [0, size)}) and the sublist {@code xs[lo..<hi]};
     * an inclusive {@code ..} range normalises to half-open. The element type is *not* gated here — the
     * caller decides (Int → `sum$`/`prod$`, String → `strConcat$`, other → skip) from {@code listName}.
     */
    private Object[] listAggHandles(Expression recv) {
        if (recv instanceof BinaryExpression &&
            ((BinaryExpression) recv).operation.type == Types.LEFT_SQUARE_BRACKET &&
            ((BinaryExpression) recv).leftExpression instanceof VariableExpression &&
            ((BinaryExpression) recv).rightExpression instanceof RangeExpression) {
            BinaryExpression sub = (BinaryExpression) recv
            String xs = ((VariableExpression) sub.leftExpression).name
            // Phase 380 — the indices it takes, either direction (`xs[3..1]` is xs[1..3] reversed: the same sum), either
            // end excluded (`xs[0<..2]` is xs[1], xs[2])
            Object[] lh = rangeHalfOpen((RangeExpression) sub.rightExpression)
            if (lh == null) return null
            return [xs, arrayFor(xs), lh[0], lh[1]] as Object[]
        }
        if (recv instanceof VariableExpression) {
            String xs = ((VariableExpression) recv).name
            return [xs, arrayFor(xs), session.intLit(0L), sizeOf(xs)] as Object[]
        }
        // Phase 69 — old.xs.sum(): the entry-snapshot array over the same [0, size) range, so a
        // postcondition can compare the final total to the entry total (`xs.sum() == old.xs.sum()`).
        if (recv instanceof PropertyExpression && isOldReceiver(((PropertyExpression) recv).objectExpression)) {
            String prop = ((PropertyExpression) recv).propertyAsString
            return ['old$' + prop, arrayFor('old$' + prop), session.intLit(0L), sizeOf(prop)] as Object[]
        }
        // Arrays.copyOf(a, len) — a fresh int[] (so its `.sum()` keeps *array* semantics: empty is 0, not null,
        // unlike a `a[0..<len]` sublist), summed over `[0, len)`. When `len <= a.length` (the slicing use) this is
        // exact; a `len > a.length` *growth* copy pads with 0, which we don't model — so such a call fails to prove
        // (conservative) rather than mis-proving, since the out-of-bounds reads stay unconstrained.
        Object[] cof = copyOfArrayLen(recv)
        if (cof != null) {
            String xs = (String) cof[0]
            Object len = translate((Expression) cof[1])
            if (len == null) return null
            return [xs, arrayFor(xs), session.intLit(0L), len] as Object[]
        }
        null
    }

    /** {@code Arrays.copyOf(a, len)} (static or re-parsed instance form) → {@code [arrayVarName, lenExpr]}, else null. */
    private Object[] copyOfArrayLen(Expression recv) {
        if (callName(recv) != 'copyOf') return null
        List<Expression> ca = callArgs(recv)
        if (ca.size() != 2 || !(ca.get(0) instanceof VariableExpression)) return null
        boolean isArrays
        if (recv instanceof StaticMethodCallExpression) {
            ClassNode owner = ((StaticMethodCallExpression) recv).ownerType
            isArrays = owner != null && owner.name == 'java.util.Arrays'
        } else if (recv instanceof MethodCallExpression) {
            String objText = ((MethodCallExpression) recv).objectExpression.text
            isArrays = objText == 'Arrays' || objText == 'java.util.Arrays' || objText.endsWith('.Arrays')
        } else {
            isArrays = false
        }
        isArrays ? [((VariableExpression) ca.get(0)).name, ca.get(1)] as Object[] : null
    }

    /** A range subscript {@code a[from..&lt;to]} whose bounds are constant, non-negative, and empty — so its
     *  List {@code .sum()} is provably {@code null} and needs no {@code sum$} axioms (a crisp refutation). */
    private boolean isStaticEmptyRangeSubscript(Expression recv) {
        if (!(recv instanceof BinaryExpression)) return false
        BinaryExpression be = (BinaryExpression) recv
        if (be.operation.type != Types.LEFT_SQUARE_BRACKET || !(be.rightExpression instanceof RangeExpression)) return false
        RangeExpression re = (RangeExpression) be.rightExpression
        Integer from = constNonNegInt(re.from), to = constNonNegInt(re.to)
        if (from == null || to == null) return false        // a negative bound wraps in Groovy — not statically empty
        rangeCount(from, to, re.exclusiveLeft, re.exclusiveRight) == 0   // Phase 380 — `xs[3..1]` is not empty
    }
    private Integer constNonNegInt(Expression e) {
        if (e instanceof ConstantExpression && ((ConstantExpression) e).value instanceof Number) {
            int v = ((Number) ((ConstantExpression) e).value).intValue()
            return v >= 0 ? v : null
        }
        null
    }

    /**
     * True when {@code recv.sum()} yields a Groovy <em>List</em> (so an empty fold is {@code null}, not 0) rather
     * than a primitive numeric array (empty {@code int[].sum()} <em>is</em> 0). A range subscript
     * {@code a[lo..&lt;hi]} is always a sublist List; a bare variable is a List unless its static type is an array.
     * Conservatively, an unresolved type is treated as an array — keeping the {@code empty == 0} model — so this
     * never newly rejects an already-passing case.
     */
    private boolean isListSemanticsSum(Expression recv) {
        if (recv instanceof BinaryExpression &&
            ((BinaryExpression) recv).operation.type == Types.LEFT_SQUARE_BRACKET &&
            ((BinaryExpression) recv).rightExpression instanceof RangeExpression) return true
        if (recv instanceof VariableExpression) {
            ClassNode t = recv.getType()
            return t != null && !t.isArray() && t.name != 'java.lang.Object'
        }
        false
    }

    /** Cache of minted {@code max()}/{@code min()} extremum constants, keyed by receiver-text + op. */
    private final Map<String, Object> extremumCache = new HashMap<String, Object>()

    /**
     * Model {@code xs.max()} / {@code xs.min()} over the {@code elemSort}-typed contents of {@code arr} on
     * the half-open range {@code [loH, hiH)} as a fresh constant {@code r} carrying the two facts that
     * define an extremum (Phase 60; sort-generic since Phase 76): {@code r} bounds every element
     * ({@code ∀i. lo<=i<hi ⟹ a[i] <= r}, or {@code >=} for min, triggered on {@code a[i]}) and {@code r}
     * is *achieved* by some element ({@code ∃j. lo<=j<hi ∧ a[j] == r}). Only the extremum constant is
     * sort-specific; the order comparisons ({@code le}/{@code ge}) and {@code eq} are arithmetic-polymorphic
     * over Int and Real in Z3, so they're unchanged. The achieved-fact is guarded by non-emptiness
     * ({@code lo < hi ⟹ …}) so an empty range — Groovy's {@code [].max()} is undefined — cannot make
     * the context vacuously unsatisfiable and "prove" anything. Mint-once per receiver so repeated
     * {@code xs.max()} occurrences are the same term.
     */
    Object maxMinOf(String key, Object arr, Object loH, Object hiH, boolean isMax, Object elemSort, boolean fpElem,
                    Object nulls = null) {
        Object cached = extremumCache.get(key)
        if (cached != null) return cached
        Object r = varOfSort('extremum$' + (quantCounter++), elemSort)
        extremumCache.put(key, r)
        Object iv = session.boundIntVar('ext$b' + (quantCounter++))
        Object seli = session.select(arr, iv)
        Object rangei = session.and([session.le(loH, iv), session.lt(iv, hiH)])
        Object jv = session.boundIntVar('ext$a' + (quantCounter++))
        Object selj = session.select(arr, jv)
        Object rangej = session.and([session.le(loH, jv), session.lt(jv, hiH)])
        Object nonEmpty = session.lt(loH, hiH)
        // Phase 492 — a list's or a reference array's null element is skipped (measured: `[null, 3].min()` is 3), and
        // the extremum is achieved only when some element isn't null (`[null].max()` is null: Phase 489's nullity)
        if (nulls != null) {
            Object one = session.intLit(1L)
            rangei = session.and([rangei, session.not(session.eq(session.select(nulls, iv), one))])
            rangej = session.and([rangej, session.not(session.eq(session.select(nulls, jv), one))])
            Object nv = session.boundIntVar('ext$n' + (quantCounter++))
            Object seln = session.select(nulls, nv)
            nonEmpty = session.exists([nv], session.and([session.le(loH, nv), session.lt(nv, hiH),
                session.not(session.eq(seln, one))]), [seln])
        }
        if (fpElem) {
            // FP is *not* totally ordered: Groovy's max/min returns NaN when any element is NaN, and NaN is
            // not fpLeq-comparable nor fpEq to anything. So the bound/achieved facts hold only under
            // all-non-NaN — asserted conditionally on that guard so an array that *might* contain NaN can't
            // make the context vacuous (the guard is just false then). A developer proves an FP-extremum
            // property under a `!Double.isNaN` precondition, which discharges the guard.
            Object nv = session.boundIntVar('ext$n' + (quantCounter++))
            Object seln = session.select(arr, nv)
            Object rangen = session.and([session.le(loH, nv), session.lt(nv, hiH)])
            Object allNonNaN = session.forall([nv],
                session.implies(rangen, session.not(session.fpIsNaN(seln))), [seln])
            Object bound = isMax ? session.fpLeq(seli, r) : session.fpGeq(seli, r)
            session.assertExpr(session.implies(allNonNaN,
                session.forall([iv], session.implies(rangei, bound), [seli])))
            Object ach = session.exists([jv], session.and([rangej, session.fpEq(selj, r)]), [selj])
            session.assertExpr(session.implies(allNonNaN, session.implies(nonEmpty, ach)))
            return r
        }
        // Int / Real — totally ordered, so le/ge/eq (arithmetic-polymorphic in Z3) and no NaN guard.
        // bound: ∀i. lo <= i < hi ⟹ (isMax ? a[i] <= r : a[i] >= r)
        Object bound = isMax ? session.le(seli, r) : session.ge(seli, r)
        session.assertExpr(session.forall([iv], session.implies(rangei, bound), [seli]))
        // achieved (guarded non-empty): lo < hi ⟹ ∃j. lo <= j < hi ∧ a[j] == r
        Object ach = session.exists([jv], session.and([rangej, session.eq(selj, r)]), [selj])
        session.assertExpr(session.implies(nonEmpty, ach))
        return r
    }

    /** A fresh scalar variable in {@code sort} — Int, Real, or IEEE-754 (double/float). */
    private Object varOfSort(String name, Object sort) {
        if (sort == session.realSort()) return session.realVar(name)
        if (sort == session.fpSort(true)) return session.fpVar(name, true)
        if (sort == session.fpSort(false)) return session.fpVar(name, false)
        return session.intVar(name)
    }

    /** Array handles whose String-concat base/step axioms have been asserted (mint-once, per array). */
    private final Set<Object> strConcatConstrained = new HashSet<Object>()

    /**
     * The bounded string concatenation {@code concat(arr, lo, hi)} over a {@code (Int -> String)} array
     * — the String-monoid analogue of {@link #sumOf}, for Groovy's {@code ['a','b'].sum() == 'ab'}.
     * Axioms asserted mint-once per array: base {@code ∀ l,h. h <= l ⟹ concat == ""}, step
     * {@code ∀ l,h. l < h ⟹ concat(arr,l,h) == concat(arr,l,h-1) ++ arr[h-1]} (via Z3 seq {@code str.++}).
     */
    Object strConcatOf(Object arr, Object loH, Object hiH) {
        if (strConcatConstrained.add(arr)) {
            Object strSort = session.declareSort('String')
            Object empty = session.litOfSort(strSort, '')
            Object one = session.intLit(1L)
            // base — empty concatenation is ""
            Object bl = session.boundIntVar('cat$bl' + (quantCounter++))
            Object bh = session.boundIntVar('cat$bh' + (quantCounter++))
            Object bterm = session.strConcatRange(arr, bl, bh)
            session.assertExpr(session.forall([bl, bh],
                session.implies(session.le(bh, bl), session.eq(bterm, empty)), [bterm]))
            // step
            Object sl = session.boundIntVar('cat$sl' + (quantCounter++))
            Object sh = session.boundIntVar('cat$sh' + (quantCounter++))
            Object sterm = session.strConcatRange(arr, sl, sh)
            Object hm1 = session.minus(sh, one)
            Object rhs = session.stringConcat(session.strConcatRange(arr, sl, hm1), session.select(arr, hm1))
            session.assertExpr(session.forall([sl, sh],
                session.implies(session.lt(sl, sh), session.eq(sterm, rhs)), [sterm]))
        }
        session.strConcatRange(arr, loH, hiH)
    }

    /** True if {@code t} is the {@code String} element type. */
    private static boolean isStringElementType(ClassNode t) { t != null && t.name == 'java.lang.String' }

    /** Phase 70 — true if {@code t} is a decimal element type (BigDecimal/Double/Float), modelled as Real. */
    private static boolean isDecimalElementType(ClassNode t) {
        if (t == null) return false
        String n = t.name
        n == 'java.math.BigDecimal'   // Phase 72 — only BigDecimal is exact; double/float are IEEE-754
    }

    /** Whether {@code t} is an IEEE-754 element type — {@code double}/{@code float} (Phase 77 FP arrays). */
    private static boolean isFpElementType(ClassNode t) {
        String n = t?.name
        n == 'double' || n == 'java.lang.Double' || n == 'float' || n == 'java.lang.Float'
    }

    /** Double precision (Float64) vs single (Float32) for an FP element type. */
    private static boolean isFpDoubleType(ClassNode t) {
        String n = t?.name
        n == 'double' || n == 'java.lang.Double'
    }

    /** Whether pow's defining axioms have been asserted (mint-once — {@code pow$} is one global function). */
    private boolean powConstrained = false

    /**
     * The exponentiation function {@code pow(b, k)} backing {@code **}, asserting its defining axioms the
     * first time it is seen: base {@code ∀b. pow(b, 0) == 1}, step {@code ∀b,k. k >= 1 ⟹ pow(b, k) == b *
     * pow(b, k-1)}. The step (triggered on {@code pow(b, k)}) unfolds a literal exponent to a value
     * ({@code 2 ** 3} e-matches down to {@code 2*2*2*1 == 8}) and proves the doubling recurrence
     * {@code 2 ** (n + 1) == 2 * (2 ** n)} by e-matching on {@code pow(2, n+1)} — exactly the {@code << }
     * idiom's essence, expressed in {@code **}. The two-argument sibling of the recurrence primitives (now {@code NumberTheoryPack}): symbolic-exponent
     * <em>value</em> facts (e.g. {@code 2 ** n >= 1}) need induction the finite e-matching can't reach, so
     * they stay "could not decide" — honest. Negative exponents are left unconstrained (the axioms guard
     * {@code k >= 0}); a fractional {@code b ** -k} isn't an int anyway. For a symbolic base the step's
     * {@code b * pow(...)} is nonlinear (NIA, timeout-gated); for the common literal base it stays linear.
     */
    Object powOf(Object baseH, Object expH) {
        if (!powConstrained) {
            powConstrained = true
            Object zero = session.intLit(0L), one = session.intLit(1L)
            // base: ∀b. pow(b, 0) == 1
            Object b0 = session.boundIntVar('pow$b' + (quantCounter++))
            Object baseTerm = session.pow(b0, zero)
            session.assertExpr(session.forall([b0], session.eq(baseTerm, one), [baseTerm]))
            // step: ∀b,k. k >= 1 ⟹ pow(b, k) == b * pow(b, k-1)
            Object sb = session.boundIntVar('pow$b' + (quantCounter++))
            Object sk = session.boundIntVar('pow$k' + (quantCounter++))
            Object stepTerm = session.pow(sb, sk)
            Object rhs = session.times(sb, session.pow(sb, session.minus(sk, one)))
            session.assertExpr(session.forall([sb, sk],
                session.implies(session.ge(sk, one), session.eq(stepTerm, rhs)), [stepTerm]))
        }
        session.pow(baseH, expH)
    }

    /**
     * For a two-parameter fold closure {@code { a, x -> a OP x }} whose operands are exactly the two
     * parameters (either order), return the operator text when {@code OP} is {@code *} (product) or
     * {@code +} (sum); null otherwise. Recognises {@code inject(init){ a, x -> a * x }} as a product.
     */
    private String foldClosureOp(ClosureExpression clo) {
        Parameter[] ps = clo.parameters
        if (ps == null || ps.length != 2) return null
        Expression body = singleExprOf(clo.code)
        if (!(body instanceof BinaryExpression)) return null
        BinaryExpression be = (BinaryExpression) body
        String op = be.operation.text
        if (op != '*' && op != '+') return null
        if (!(be.leftExpression instanceof VariableExpression) ||
            !(be.rightExpression instanceof VariableExpression)) return null
        Set<String> got = [((VariableExpression) be.leftExpression).name,
                           ((VariableExpression) be.rightExpression).name] as Set
        Set<String> want = [ps[0].name, ps[1].name] as Set
        got == want ? op : null
    }

    /** The bounded universal {@code ∀ i. 0 <= i < k ⟹ i ∈ s}, with {@code (select s i)} as its trigger. */
    private Object domainCoverageForall(Object setHandle, Object kH) {
        Object iv = session.boundIntVar('cov$q' + (quantCounter++))
        Object sel = session.select(setHandle, iv)
        Object mem = session.eq(sel, session.intLit(1L))
        Object range = session.and([session.le(session.intLit(0L), iv), session.lt(iv, kH)])
        session.forall([iv], session.implies(range, mem), [sel])
    }

    /**
     * The set-env key for a receiver that names a set: a plain set-typed variable {@code s}, or the
     * entry snapshot {@code old.s} (keyed {@code old$s}). Null when the receiver is not a known set.
     */
    private String setKeyFor(Expression recv) {
        if (recv instanceof VariableExpression) {
            String n = ((VariableExpression) recv).name
            return setElementTypes.containsKey(n) ? n : null
        }
        if (recv instanceof PropertyExpression && isOldReceiver(((PropertyExpression) recv).objectExpression)) {
            String n = ((PropertyExpression) recv).propertyAsString
            return setElementTypes.containsKey(n) ? ('old$' + n) : null
        }
        null
    }

    // ---- Maps: a value array (contents) + a key-set (a characteristic array), keyed by a logical
    // name ({@code m} or {@code old$m}). The key-set reuses the set machinery, so map size and the
    // cardinality law come straight from {@link #cardOf}/{@link #member}.
    private static String mapValsKey(String logical) { 'map$vals$' + logical }
    private static String mapKeysKey(String logical) { 'map$keys$' + logical }
    private static String mapVnullKey(String logical) { 'map$vnull$' + logical }

    /** The value-array handle ({@code m[k]} reads) for a map's logical name. */
    Object mapValsFor(String logical) { arrayFor(mapValsKey(scoped(logical))) }
    /** The key-set handle ({@code containsKey}/{@code size}) for a map's logical name. */
    Object mapKeysFor(String logical) { setFor(mapKeysKey(scoped(logical))) }
    /** Phase 483 — a map's value-null flags (key → 1 when the value stored there is null), and their re-binding */
    Object mapVnullFor(String logical) { arrayFor(mapVnullKey(scoped(logical))) }
    void putMapVnull(String logical, Object handle) { bindArray(mapVnullKey(logical), handle) }

    /**
     * Phase 483 — {@code m.get(k)} / {@code m[k]} is null when {@code k} isn't a key, or the value put there is null.
     */
    Object mapValueNullity(String logical, Object key) {
        mapValsFor(logical)   // Phase 485 — declared, so a model that shows the map has its values
        session.or([session.not(member(mapKeysFor(logical), key)),
                    session.eq(session.select(mapVnullFor(logical), key), session.intLit(1L))])
    }

    /** Phase 486 — does {@code e} read the pre-state ({@code old.m[k]})? */
    static boolean mentionsOld(Expression e) {
        boolean[] found = [false]
        e.visit(new CodeVisitorSupport() {
            @Override void visitPropertyExpression(PropertyExpression pe) {
                if (isOldReceiver(pe.objectExpression)) found[0] = true
                super.visitPropertyExpression(pe)
            }
        })
        found[0]
    }

    /** Phase 487 — a number type, primitive or boxed */
    private static boolean isNumber(ClassNode t) {
        t != null && (ClassHelper.isNumberType(t) || t.name in ['java.math.BigInteger', 'java.math.BigDecimal'])
    }

    /** Phase 486 — the nullity of a read of a map whose values are numbers ({@code m.get(k)}, {@code m[k]}, {@code m.x}),
     *  or null for any other expression */
    Object numberMapReadNullity(Expression e) {
        IndexedNullTarget mt = indexedAccessTarget(mapPropertySubscript(e))
        if (mt == null || !isMapName(mt.containerName)) return null
        ClassNode v = mapTypes.get(mt.containerName)[1]
        boolean number = v != null && (ClassHelper.isNumberType(v) || v.name in ['java.math.BigInteger', 'java.math.BigDecimal'])
        number ? nullityOfExpr(e) : null
    }

    /** Phase 483 — a value put into map {@code logical}: a null literal is a fresh value (its flag says null), else its
     *  translation in the map's value sort (null when it doesn't translate) */
    Object mapValueOf(String logical, Expression v) {
        isNullLiteral(v) ? session.varOfSort('map$null$' + logical + '$' + (havocCounter++), mapValueSort(logical)) :
            translateInSort(v, mapValueSort(logical))
    }

    /** Phase 483 — a stored value's nullity: a primitive's is never null (an {@code int n} has a nullity flag of its own) */
    Object storedNullity(Expression v) {
        if (v instanceof VariableExpression) {
            ClassNode t = scalarTypes?.get(((VariableExpression) v).name)
            if (t != null && ClassHelper.isPrimitiveType(t)) return session.boolLit(false)
        }
        Object inferred = v.getNodeMetaData(org.codehaus.groovy.transform.stc.StaticTypesMarker.INFERRED_TYPE)
        if (inferred instanceof ClassNode && ClassHelper.isPrimitiveType((ClassNode) inferred)) return session.boolLit(false)
        nullityOfExpr(v)
    }

    /** Re-bind a map's value array — threads {@code m[k] = v} / {@code m.put(k,v)} on the value side. */
    void putMapVals(String logical, Object handle) { bindArray(mapValsKey(logical), handle) }
    /** Re-bind a map's key-set — threads the key added by a put (with the cardinality law). */
    void putMapKeys(String logical, Object handle) { bindSet(mapKeysKey(logical), handle) }
    /** Current value-array / key-set bindings, or null — for save/restore around a call's framing. */
    Object peekMapVals(String logical) { peekArray(mapValsKey(logical)) }
    Object peekMapKeys(String logical) { peekSet(mapKeysKey(logical)) }

    /** The logical map name for a receiver that names a map ({@code m} or the snapshot {@code old.m}); null otherwise. */
    /**
     * Phase 478 — {@code m.x = v} on a String-keyed map is {@code m['x'] = v}, a put (its read is Phase 83/84's): as a
     * property store it was lost, and a literal-bound map's {@code m.x} still read the literal's value. Any other target
     * is returned as is.
     */
    static Expression mapPropertySubscript(Expression e, Map<String, ClassNode[]> mapTypes) {
        if (!(e instanceof PropertyExpression)) return e
        PropertyExpression pe = (PropertyExpression) e
        if (pe.safe || pe.spreadSafe || !(pe.objectExpression instanceof VariableExpression) || pe.propertyAsString == null) return e
        ClassNode[] kv = mapTypes.get(((VariableExpression) pe.objectExpression).name)
        if (kv == null || kv[0].name != 'java.lang.String') return e
        BinaryExpression sub = new BinaryExpression(pe.objectExpression, Token.newSymbol(Types.LEFT_SQUARE_BRACKET, -1, -1),
            new ConstantExpression(pe.propertyAsString))
        sub.setSourcePosition(pe)
        sub
    }

    Expression mapPropertySubscript(Expression e) { mapPropertySubscript(e, mapTypes) }

    String mapLogicalFor(Expression recv) {
        if (recv instanceof VariableExpression) {
            String n = ((VariableExpression) recv).name
            return mapTypes.containsKey(n) ? n : null
        }
        if (recv instanceof PropertyExpression && isOldReceiver(((PropertyExpression) recv).objectExpression)) {
            String n = ((PropertyExpression) recv).propertyAsString
            return mapTypes.containsKey(n) ? ('old$' + n) : null
        }
        null
    }

    /** The nullity oracle: a boolean that is true exactly when {@code recv} is null. */
    Object nullityOf(String recv) {
        recv = scoped(recv)   // Phase 496
        Object cached = nullEnv.get(recv)
        if (cached != null) return cached
        // Phase 517 — a local channel the channel rewrite dropped the declaration of (`c = AsyncChannel.create(n)`): a
        // factory's, never null, so an offer of it (`ChannelSelect.send(c, v)`) owes nothing for its channel. A later
        // write of the name binds its own flag
        if (droppedChannelCreate(recv)) { Object f = session.boolLit(false); nullEnv.put(recv, f); return f }
        Object v = session.boolVar(symFor(recv) + '?null')
        nullEnv.put(recv, v)
        v
    }

    /** Phase 131 — bind {@code name}'s nullity flag to {@code handle} (a Bool: true ⇒ null), so a later
     *  {@code name == null}/{@code name != null} reads it. The value-flow analogue of {@link #bind} for nullity. */
    void bindNullity(String name, Object handle) { if (handle != null) nullEnv.put(name, handle) }

    /**
     * Phase 131 — the nullity flag implied by the *value* of {@code e}, or null when its nullity is unknown
     * (the caller then leaves the oracle free, the pre-Phase-131 behaviour). This is what lets a method *prove*
     * it returns/holds a non-null value — `null`/non-null literals, a freshly constructed object, a collection or
     * GString literal, and string concatenation all have statically-known nullity; a bare variable ties to its
     * own oracle (so a `@Requires`-known-non-null param flows through `return x`).
     */
    Object nullityOfExpr(Expression e) {
        if (e == null) return null
        String rl = receiverFieldList(e)   // Phase 500 — `b.xs` is the list `b$xs`, and its element reads read that
        if (rl != null) return nullityOf(rl)
        String ef = receiverRefFieldKey(e)   // Phase 525 — `b.level`'s flag, `b$level` (Phase 522's, as `b.level == null` reads it); Phase 526 — any reference field's
        if (ef != null) return nullityOf(ef)
        Expression named = asNamedLists(e)
        if (!named.is(e)) return nullityOfExpr(named)
        // Phase 422 — `x?.m()` is null when x is, else the call's own (a primitive's is never null)
        if (isSafeCall(e)) {
            MethodCallExpression mce = (MethodCallExpression) e
            Object recvNull = nullityOfExpr(mce.objectExpression)
            if (recvNull == null) return null
            Object t = mce.getNodeMetaData(org.codehaus.groovy.transform.stc.StaticTypesMarker.DIRECT_METHOD_CALL_TARGET)
            Object own = t instanceof MethodNode && ClassHelper.isPrimitiveType(((MethodNode) t).returnType) ?
                session.boolLit(false) : nullityOfExpr(unsafeCopy(mce))
            return own == null ? null : session.or([recvNull, own])
        }
        if (e instanceof CastExpression) return nullityOfExpr(((CastExpression) e).expression)   // Phase 393 — a coercion keeps null
        // Phase 487 — a primitive's value isn't null (`a[0] = h(n)` with an int `h`, `xs.add(v)` with an int `v`)
        // — by its declaration, not a flow-typed `Integer x = 5`'s inferred int
        Object tgt = e.getNodeMetaData(org.codehaus.groovy.transform.stc.StaticTypesMarker.DIRECT_METHOD_CALL_TARGET)
        org.codehaus.groovy.ast.Variable dv = e instanceof VariableExpression ? ((VariableExpression) e).accessedVariable : null
        ClassNode pt = dv != null ? (dv.originType ?: dv.type) : tgt instanceof MethodNode ? ((MethodNode) tgt).returnType :
            e instanceof VariableExpression ? ((VariableExpression) e).originType : null   // Phase 491 — a rewrite's (`i$a1`)
        // Phase 492 — a contract's name carries no declaration (`@Requires({ xs[0] != n })`): the method's (an `int n`)
        if ((pt == null || pt.name == 'java.lang.Object') && e instanceof VariableExpression && dv == null &&
            !quantElementOf.containsKey(((VariableExpression) e).name)) pt = declaredTypeOf(((VariableExpression) e).name) ?: pt
        if (pt != null && ClassHelper.isPrimitiveType(pt) && !ClassHelper.isPrimitiveVoid(pt)) return session.boolLit(false)
        if (e instanceof ConstantExpression) return session.boolLit(((ConstantExpression) e).value == null)
        if (e instanceof VariableExpression) {
            String n = ((VariableExpression) e).name
            if (n == 'null') return session.boolLit(true)
            if (indexQuantNames.contains(n)) return session.boolLit(false)   // Phase 492
            return nullityOf(n)
        }
        if (e instanceof ConstructorCallExpression || e instanceof ListExpression ||
            e instanceof MapExpression || e instanceof GStringExpression ||
            e instanceof ClosureExpression) return session.boolLit(false)   // Phase 390 — a closure literal too
        // Phase 414 — nor is an array creation, or an array's clone (on a null one it throws)
        if (e instanceof ArrayExpression || isArrayClone(e)) return session.boolLit(false)
        // Phase 445 — an element read is null when the element is: a for-in's `x = xs[i]` and a `String y = xs[0]`
        // carry the flag a `@Requires({ xs[0] != null })` (or a non-null element type) fixes, not a fresh one
        // Phase 483 — a map's read (`m.get(k)`, `m[k]`, a String-keyed `m.x`): null for a missing key or a null value
        IndexedNullTarget mt = indexedAccessTarget(mapPropertySubscript(e))
        if (mt != null && isMapName(mt.containerName)) {
            Object kH = translateInSort(mt.indexExpr, mapKeySort(mt.containerName))
            return kH == null ? null : mapValueNullity(mt.containerName, kH)
        }
        if (literalElementRead(e) != null) return literalElementNullity(e)   // Phase 509
        IndexedNullTarget ind = indexedAccessTarget(e)
        if (ind != null && hasElementNullity(ind.containerName)) {
            if (nonNullElementContainers.contains(ind.containerName)) return session.boolLit(false)
            Object idxH = indexTerm(ind.containerName, ind.indexExpr)   // Phase 488 — `xs[-1]`'s is the last element's (Phase 369)
            return idxH == null ? null : session.eq(session.select(elementNullityFor(ind.containerName), idxH), session.intLit(1L))
        }
        // Phase 489 — `xs.first()` / `xs.last()` is that element; `xs.max()` / `xs.min()` is null when every element is.
        // Phase 493 — `xs.pop()`, `xs.removeLast()`, `xs.removeAt(i)` the one it removes
        IndexedNullTarget ec = elementCallTargetHere(e) ?: removedElementTarget(e)
        if (ec != null && hasElementNullity(ec.containerName)) {
            if (nonNullElementContainers.contains(ec.containerName)) return session.boolLit(false)
            Object nulls = elementNullityFor(ec.containerName)
            if (ec.indexExpr != null) {
                return session.eq(session.select(nulls, indexTerm(ec.containerName, ec.indexExpr)), session.intLit(1L))
            }
            Object k = session.boundIntVar('allNull$k' + (quantCounter++))
            Object sel = session.select(nulls, k)
            return session.forall([k], session.implies(session.and([session.le(session.intLit(0L), k), session.lt(k, sizeOf(ec.containerName))]),
                session.eq(sel, session.intLit(1L))), [sel])
        }
        if (e instanceof BinaryExpression && ((BinaryExpression) e).operation.type == Types.PLUS &&
            isStringReceiver(e)) return session.boolLit(false)   // String concatenation is never null
        // Phase 487 — nor is a number's arithmetic: a null operand throws instead (`out.add(2 * xs[i])`); another
        // type's `plus` may return anything
        if ((e instanceof BinaryExpression && ((BinaryExpression) e).operation.type in
                [Types.PLUS, Types.MINUS, Types.MULTIPLY, Types.DIVIDE, Types.MOD] || e instanceof UnaryMinusExpression) &&
            isNumber(staticTypeOf(e))) return session.boolLit(false)
        // Phase 492 — nor an untyped number's (`k - 1 + 0` in a generated invariant, `seen.contains(-l[i])`). Phase 496 —
        // arithmetic's only: a subscript is a binary expression too, and `b.xs[0]` (an Integer) read as never null
        if ((e instanceof BinaryExpression && ((BinaryExpression) e).operation.type in
                [Types.PLUS, Types.MINUS, Types.MULTIPLY, Types.DIVIDE, Types.MOD] || e instanceof UnaryMinusExpression) &&
            isNumberValued(e)) return session.boolLit(false)
        // Phase 420 — nor is a String's own method's String (`s.substring(2)`, `s.trim()`; a GDK one, `s.find(re)`, may be)
        if (e instanceof MethodCallExpression) {
            Object t = e.getNodeMetaData(org.codehaus.groovy.transform.stc.StaticTypesMarker.DIRECT_METHOD_CALL_TARGET)
            if (t instanceof MethodNode && ((MethodNode) t).declaringClass?.name == 'java.lang.String' &&
                ((MethodNode) t).returnType?.name == 'java.lang.String') return session.boolLit(false)
        }
        // Phase 492 — nor is `String.valueOf(x)` (a null `x` gives 'null'), nor a number's or a String's `toString()`
        String called = e instanceof MethodCallExpression ? ((MethodCallExpression) e).methodAsString :
            e instanceof StaticMethodCallExpression ? ((StaticMethodCallExpression) e).method : null
        Expression on = e instanceof MethodCallExpression ? ((MethodCallExpression) e).objectExpression : null
        if (called == 'valueOf' && on instanceof ClassExpression && on.type?.name == 'java.lang.String') return session.boolLit(false)
        if (called == 'toString' && on != null && argList((MethodCallExpression) e).isEmpty()) {
            ClassNode rt = staticTypeOf(on)
            if ((rt == null || rt.name == 'java.lang.Object') && on instanceof VariableExpression) rt = declaredTypeOf(((VariableExpression) on).name) ?: rt
            if (rt != null && (ClassHelper.isPrimitiveType(rt) || isNumber(rt) || rt.name == 'java.lang.String') || isNumberValued(on)) return session.boolLit(false)
        }
        // nor an enum's constant (`Color.RED`; in a contract, `Color` is a name)
        if (e instanceof PropertyExpression) {
            Expression o = ((PropertyExpression) e).objectExpression
            ClassNode ct = o instanceof ClassExpression ? o.type : o instanceof VariableExpression ?
                knownEnumType(((VariableExpression) o).name) : null
            if (ct != null && ct.isEnum() && enumConstantNames(ct).contains(((PropertyExpression) e).propertyAsString)) return session.boolLit(false)
        }
        // a choice's is its branch's (`n % 3 == 0 ? 'Fizz' : n.toString()`)
        if (e instanceof TernaryExpression && !(e instanceof ElvisOperatorExpression)) {
            TernaryExpression te = (TernaryExpression) e
            Object a = nullityOfExpr(te.trueExpression)
            Object b = a == null ? null : nullityOfExpr(te.falseExpression)
            if (b == null) return null
            if (a.equals(b)) return a
            Object c = translateBool(te.booleanExpression.expression)
            return c == null ? null : session.ite(c, a, b)
        }
        // a pure helper's call is its body's, unfolded (`r[i] = clip(n)`), to the unfolding's depth
        PureEvaluator.Call pc = pureEvaluator != null && nullUnfoldDepth > 0 &&
            (e instanceof MethodCallExpression || e instanceof StaticMethodCallExpression) ? pureEvaluator.callInfo(e) : null
        Expression pb = pc != null ? pureEvaluator.unfoldBody(pc) : null
        if (pb != null) {
            nullUnfoldDepth--
            try { return nullityOfExpr(pb) } finally { nullUnfoldDepth++ }
        }
        null
    }
    private int nullUnfoldDepth = 3

    /** Phase 509 — the literal list {@code e} reads an element of ({@code ['ab', null][1]}, {@code [a, b].get(i)}, not a
     *  safe call's); else null */
    static ListExpression literalElementRead(Expression e) {
        Expression list = e instanceof BinaryExpression && ((BinaryExpression) e).operation.type == Types.LEFT_SQUARE_BRACKET ?
            ((BinaryExpression) e).leftExpression :
            e instanceof MethodCallExpression && ((MethodCallExpression) e).methodAsString == 'get' &&
                !((MethodCallExpression) e).safe && !((MethodCallExpression) e).spreadSafe &&
                argList((MethodCallExpression) e).size() == 1 ? ((MethodCallExpression) e).objectExpression : null
        list instanceof ListExpression ? (ListExpression) list : null
    }

    /**
     * Phase 509 — a literal list's element is null when the element it picks is: {@code ['ab', s][i]} is {@code s}'s
     * nullity at {@code i == 1}. A subscript counts from the end too ({@code [a, b][-1]} is {@code b}) and is null past
     * either end (Groovy's {@code getAt}, measured); a {@code get} past them throws instead (Phase 502 says so), so its
     * value there is taken as non-null. Null (not modelled) for a spread element, an index that isn't a primitive
     * integer, or an element whose nullity isn't.
     */
    private Object literalElementNullity(Expression e) {
        ListExpression list = literalElementRead(e)
        boolean sub = e instanceof BinaryExpression
        Expression ix = sub ? ((BinaryExpression) e).rightExpression : argList((MethodCallExpression) e).get(0)
        ClassNode t = staticTypeOf(ix)
        if (!(ix instanceof ConstantExpression && ((ConstantExpression) ix).value instanceof Integer) &&
            !(t != null && ClassHelper.isPrimitiveType(t) && isIntLikeType(t) && t.name != 'char')) return null
        List<Expression> elems = list.expressions
        if (elems.any { it instanceof SpreadExpression }) return null
        Object i = translate(ix)
        if (i == null) return null
        int n = elems.size()
        Object out = session.boolLit(sub)
        for (int k = n - 1; k >= 0; k--) {
            Object nk = nullityOfExpr(elems.get(k))
            if (nk == null) return null
            Object at = sub ? session.or([session.eq(i, session.intLit((long) k)), session.eq(i, session.intLit((long) (k - n)))]) :
                session.eq(i, session.intLit((long) k))
            out = session.ite(at, nk, out)
        }
        out
    }

    /**
     * Phase 37 — get-or-mint the per-element nullity array for a list/array container. The handle
     * is an {@code Array<Int, Int>} where {@code select(arr, i) == 1} means element {@code i} is
     * null, {@code 0} means non-null. The shape matches the existing set machinery (also 1/0 over
     * an Int-Int characteristic array), so Z3's array theory carries through cleanly: a contract
     * {@code @Requires({ xs[i] != null })} adds a path fact that {@code select(xs$nullElem, i) == 0},
     * which discharges the implicit per-element NPE obligation at a later {@code xs[i].method()}.
     */
    Object elementNullityFor(String name) { arrayFor(name + '$nullElem') }

    /** Phase 482 — {@code name} is a list or an array, whose elements' nullity {@link #elementNullityFor} models; a map's
     *  {@code m.get(k)} / {@code m[k]} isn't one (its key needn't be an Int, and a put never updated the flags) */
    boolean hasElementNullity(String name) { isListTyped(name) || isArrayTyped(name) || isSequenceType(calleeFormalTypes.get(name)) }

    /** Phase 492 — while a callee's precondition is translated at a call site, its formals' declared types (a raw
     *  {@code List list} formal is a list whose elements compare as a null does, as the caller's actual's do) */
    Map<String, ClassNode> calleeFormalTypes = Collections.<String, ClassNode>emptyMap()

    private final Set<BinaryExpression> literalEqInProgress =
        Collections.newSetFromMap(new IdentityHashMap<BinaryExpression, Boolean>())

    /** Phase 487 — {@code name} is a parameter or a field of the method's class, a list or an array of a boxed type */
    private boolean boxedElementFormal(String name) {
        MethodNode m = vcMethod
        if (m == null) return false
        ClassNode t = m.parameters.find { it.name == name }?.type
        for (ClassNode c = m.declaringClass; t == null && c != null && c.name != 'java.lang.Object'; c = c.superClass) {
            t = c.getDeclaredField(name)?.type
        }
        t != null && !(t.isArray() && ClassHelper.isPrimitiveType(t.componentType))
    }

    /** Phase 488 — the nullity of a list's or a boxed array's element ({@code xs[i]}, {@code xs.get(i)}, an element
     *  quantifier's parameter), or null for any other expression. Phase 492 — any list's or reference array's, a local's
     *  and {@code result}'s too (their flags are kept since Phases 489-491), of any element type; and {@code xs.first()},
     *  {@code xs.last()}, {@code xs.max()} or {@code xs.min()}, which is an element (or null) */
    Object elementReadNullity(Expression e) {
        String name = e instanceof VariableExpression ? quantElementOf.get(((VariableExpression) e).name) : null
        Expression named = asNamedLists(e)   // Phase 508 — a receiver's list's (`b.xs[1] > 3`, the list `b$xs`)
        IndexedNullTarget t = name == null ? indexedAccessTarget(named) ?: elementCallTargetHere(named) : null
        if (t != null) name = t.containerName
        if (name == null || isMapName(name) || !hasElementNullity(name) || !boxedElements(name)) return null
        t != null ? nullityOfExpr(e) : nullEnv.get(((VariableExpression) e).name)
    }

    /** Phase 517 — {@code n} is a local channel whose factory declaration the channel rewrite dropped */
    private boolean droppedChannelCreate(String n) {
        Object names = vcMethod?.getNodeMetaData(ChannelDesugar.DROPPED_CREATES_KEY)
        names instanceof Set && ((Set) names).contains(n)
    }

    /** Phase 515 — a parameter, by name, of a {@code String} or a boxed primitive: the types whose comparisons with a
     *  literal are null-aware (Phase 445). Phase 516 — an enum's too, now that its comparison with its constant is. An
     *  {@code Object}'s use as a value (a function's argument, a map's key) still reads its value alone, and a null-aware
     *  {@code ==} beside it would disagree */
    private boolean isReferenceParam(Expression e) {
        if (!(e instanceof VariableExpression)) return false
        String n = ((VariableExpression) e).name
        ClassNode t = vcMethod?.parameters?.find { it.name == n }?.type
        t != null && (t == ClassHelper.STRING_TYPE || t.isEnum() || isEnumLikeType(t) ||   // Phase 516 — an enum's too
            !ClassHelper.isPrimitiveType(t) && ClassHelper.isPrimitiveType(ClassHelper.getUnwrapper(t)))
    }

    /** Phase 525 — {@code b.f}'s key {@code b$f} when {@code b} is an object parameter whose field {@code f} is an
     *  enum (Phase 522's receiver enum field), else null */
    private String receiverEnumFieldKey(Expression e) {
        String key = receiverRefFieldKey(e)
        ClassNode ft = key == null ? null : receiverFieldType(key)
        ft != null && (ft.isEnum() || isEnumLikeType(ft)) ? key : null
    }

    /** Phase 526 — {@code b.f}'s key {@code b$f} when {@code b} is an object parameter whose field {@code f} is a
     *  reference scalar (an enum, a String, a boxed primitive, an object): the fields whose null flag is {@code b$f}'s
     *  own. Not a primitive, nor a list, array or map (Phases 500 and 413 model those as containers), else null */
    private String receiverRefFieldKey(Expression e) {
        if (!(e instanceof PropertyExpression) || !(((PropertyExpression) e).objectExpression instanceof VariableExpression)) return null
        PropertyExpression pe = (PropertyExpression) e
        if (pe.isSafe() || pe.isSpreadSafe() || pe.propertyAsString == null) return null
        String key = ((VariableExpression) pe.objectExpression).name + '$' + pe.propertyAsString
        ClassNode ft = receiverFieldType(key)
        if (ft == null || ClassHelper.isPrimitiveType(ft) || ft.isArray() || isCollectionOrMapType(ft)) return null
        key
    }

    /** Phase 524 — the enum type of an enum parameter, an enum constant or (Phase 525) a receiver's enum field, else null */
    private ClassNode enumTypeOfExpr(Expression e) {
        if (isEnumParam(e)) return vcMethod.parameters.find { it.name == ((VariableExpression) e).name }.type
        String rf = receiverEnumFieldKey(e)
        if (rf != null) return receiverFieldType(rf)
        if (!isEnumConstant(e)) return null
        Expression obj = ((PropertyExpression) e).objectExpression
        if (obj instanceof ClassExpression) return ((ClassExpression) obj).type
        knownEnumType(canonicalEnumName(((VariableExpression) obj).name))
    }

    /** Phase 516 — a parameter, by name, of an enum type */
    private boolean isEnumParam(Expression e) {
        if (!(e instanceof VariableExpression)) return false
        String n = ((VariableExpression) e).name
        ClassNode t = vcMethod?.parameters?.find { it.name == n }?.type
        t != null && (t.isEnum() || isEnumLikeType(t))
    }

    /** Phase 516 — an enum constant, {@code L.Low}: a property of an enum class, in either AST shape (a body's
     *  {@code ClassExpression}, a re-parsed contract's {@code VariableExpression} naming the class) */
    private boolean isEnumConstant(Expression e) {
        if (!(e instanceof PropertyExpression)) return false
        Expression obj = ((PropertyExpression) e).objectExpression
        if (obj instanceof ClassExpression) return obj.type.isEnum() || isEnumLikeType(obj.type)
        obj instanceof VariableExpression && isKnownEnumName(((VariableExpression) obj).name)
    }

    /** Phase 492 — a compared value's nullity, when the other side is an element's or a map's read: its own, or a fresh
     *  flag's when that isn't known. Null in a quantifier: one flag would be every element's (`xs.every { it == h(it) }`),
     *  so the comparison is the values' only, as before */
    private Object otherSideNullity(Expression e) {
        nullityOfExpr(e) ?: (quantDepth == 0 ? session.boolVar('cmp$null' + (havocCounter++)) : null)
    }

    /** Phase 492 — {@link #elementCallTarget}, or in a contract, whose receiver carries no declared type (`xs.max()` in
     *  an @Ensures), the method's declaration of the name */
    IndexedNullTarget elementCallTargetHere(Expression e) {
        IndexedNullTarget t = elementCallTarget(e)
        if (t != null || !(e instanceof MethodCallExpression)) return t
        MethodCallExpression mce = (MethodCallExpression) e
        if (mce.safe || mce.spreadSafe || !(mce.objectExpression instanceof VariableExpression) || !argList(mce).isEmpty() ||
            !(mce.methodAsString in ['first', 'head', 'last', 'max', 'min'])) return null
        org.codehaus.groovy.ast.Variable v = ((VariableExpression) mce.objectExpression).accessedVariable
        ClassNode rt = v == null ? null : (v.originType ?: v.type)
        if (rt != null && rt.name != 'java.lang.Object') return null
        isSequenceType(declaredTypeOf(((VariableExpression) mce.objectExpression).name)) ? elementCallOf(mce) : null
    }

    /** Phase 492 — the enum whose sort is named {@code name} (`Color` in a contract's `Color.RED`), or null */
    private ClassNode knownEnumType(String name) {
        List<ClassNode> ts = new ArrayList<ClassNode>()
        ts.addAll(setElementTypes.values()); ts.addAll(listElementTypes.values()); ts.addAll(scalarTypes.values())
        mapTypes.values().each { ClassNode[] pair -> ts.add(pair[0]); ts.add(pair[1]) }
        ts.find { ClassNode t -> t != null && t.isEnum() && enumSortName(t) == name } ?:
            vcMethod?.declaringClass?.module?.classes?.find { ClassNode t -> t.isEnum() && enumSortName(t) == name }   // Phase 524 — the module's
    }

    /** Phase 492 — {@code name}'s element nullity flags when its elements are references that may be null, else null */
    Object elementNullsOf(String name) {
        name != null && !isMapName(name) && hasElementNullity(name) && boxedElements(name) &&
            !nonNullElementContainers.contains(name) ? elementNullityFor(name) : null
    }

    /** Phase 492 — {@code name}'s elements are references: a list's (not a tuple's: its {@code t[0]} isn't tied to its
     *  {@code t.v1}), or an array's whose component isn't primitive, by its parameter's, field's, local's or result's
     *  declared type */
    boolean boxedElements(String name) {
        ClassNode t = declaredTypeOf(name)
        if (t != null && t.isArray()) return !ClassHelper.isPrimitiveType(t.componentType)
        if (t != null && t.name.startsWith('groovy.lang.Tuple')) return false
        isListTyped(name) || isSequenceType(t)
    }

    /** Phase 492 — {@code e} is a number by its type, or its operands': a literal, an index quantifier's variable, a
     *  number element's read, or arithmetic (a negation) whose left operand is one (a null one throws) */
    private boolean isNumberValued(Expression e) {
        if (isNumberLiteral(e) || isNumber(staticTypeOf(e))) return true
        if (e instanceof VariableExpression) return indexQuantNames.contains(((VariableExpression) e).name)
        if (e instanceof UnaryMinusExpression) return isNumberValued(((UnaryMinusExpression) e).expression)
        if (e instanceof BinaryExpression && ((BinaryExpression) e).operation.type in
                [Types.PLUS, Types.MINUS, Types.MULTIPLY, Types.DIVIDE, Types.MOD]) return isNumberValued(((BinaryExpression) e).leftExpression)
        IndexedNullTarget t = indexedAccessTarget(e)
        t != null && isNumber(declaredElementType(t.containerName))
    }

    /** Phase 492 — a list's or an array's declared element type, or null */
    private ClassNode declaredElementType(String name) {
        ClassNode t = declaredTypeOf(name)
        if (t == null) return null
        if (t.isArray()) return t.componentType
        org.codehaus.groovy.ast.GenericsType[] gs = t.genericsTypes
        gs != null && gs.length == 1 ? gs[0].type : null
    }

    private ClassNode declaredTypeOf(String name) {
        if (scoped(name) != name) return null   // Phase 496 — a receiver's field isn't the method's name
        ClassNode ft = calleeFormalTypes.get(name)
        if (ft != null) return ft
        MethodNode m = vcMethod
        if (m == null) return null
        if (name == 'result') return m.returnType
        ClassNode t = m.parameters.find { it.name == name }?.type
        for (ClassNode c = m.declaringClass; t == null && c != null && c.name != 'java.lang.Object'; c = c.superClass) {
            t = c.getDeclaredField(name)?.type
        }
        if (t != null) return t
        if (localTypes == null) {
            localTypes = new HashMap<String, ClassNode>()
            Statement body = (Statement) m.getNodeMetaData(ContractExpansionTransform.ORIGINAL_BODY_KEY) ?: m.code
            body?.visit(new CodeVisitorSupport() {
                @Override void visitClosureExpression(ClosureExpression ce) { }
                @Override void visitDeclarationExpression(DeclarationExpression de) {
                    if (de.leftExpression instanceof VariableExpression) {
                        VariableExpression v = (VariableExpression) de.leftExpression
                        localTypes.putIfAbsent(v.name, v.originType ?: v.type)
                    }
                    super.visitDeclarationExpression(de)
                }
            })
        }
        localTypes.get(name)
    }
    private Map<String, ClassNode> localTypes

    private static boolean isNumberLiteral(Expression e) {
        e instanceof ConstantExpression && ((ConstantExpression) e).value instanceof Number
    }

    private static boolean isNonNullStringLiteral(Expression e) {
        e instanceof ConstantExpression && ((ConstantExpression) e).value instanceof String
    }

    /** Phase 445 — the containers whose elements are declared non-null ({@code List<@NonNull String>}) */
    Set<String> nonNullElementContainers = Collections.<String>emptySet()

    /** Phase 445 — {@code arr[idx] = value}: the element's nullity is the value's (unknown when that is), so a
     *  {@code @Requires({ xs[0] != null })} no longer outlives {@code xs[0] = null} */
    void storeElementNullity(String arr, Object idx, Expression value) {
        if (idx == null) { freshElementNullity(arr); return }
        Object nul = value == null ? null : nullityOfExpr(value)
        Object flag = nul != null ? session.ite(nul, session.intLit(1L), session.intLit(0L)) :
            session.intVar(arr + '$nullElem$st' + (havocCounter++))
        arrEnv.put(arr + '$nullElem', session.store(elementNullityFor(arr), idx, flag))
    }

    /** Phase 445 — {@code arr}'s elements are another array's or unknown: their nullity too */
    void freshElementNullity(String arr) {
        if (arr.endsWith('$nullElem')) return
        arrEnv.put(arr + '$nullElem', session.arrayVar(arr + '$nullElem$fresh' + (havocCounter++)))
    }

    /** Phase 445 — {@code to} holds {@code from}'s array: its elements' nullity too */
    void copyElementNullity(String to, String from) {
        arrEnv.put(to + '$nullElem', elementNullityFor(from))
    }

    /**
     * Phase 493 — {@code xs.pop()} takes the FIRST element (measured on Groovy 6: {@code [1, 2, 3].pop()} is 1, leaving
     * {@code [2, 3]}; {@code removeLast()} takes the last): the rest shift down one, with their nullity, and the size
     * shrinks by one. It was modelled as {@code removeLast()}, so {@code xs[0] == old.xs[0]} proved. Shared by the
     * method-body and loop-body executors.
     */
    void popFront(String name, List<Object> countVals) {
        removeAt(name, session.intLit(0L), countVals)
    }

    /**
     * Phase 494 — {@code xs.removeAt(i)} / {@code xs.remove(int i)} (Phase 493's {@link #popFront} at index 0): the
     * elements before {@code i} stay, those after shift down one, with their nullity, and the size shrinks by one. The
     * bcount law per tracked value, as {@code removeLast}'s: the new count is the old less the removed element's
     * contribution. {@code i}'s bounds are the call's obligation (an IndexSite).
     */
    void removeAt(String name, Object idx, List<Object> countVals) {
        Object one = session.intLit(1L), zero = session.intLit(0L)
        Object oldArr = arrayFor(name), oldNulls = elementNullityFor(name), oldSize = sizeOf(name)
        Object newSize = session.minus(oldSize, one)
        Object arr = havocArray(name)
        Object nulls = elementNullityFor(name)
        int n = quantCounter++
        Object k = session.boundIntVar('removeAt$k' + n)
        Object ak = session.select(arr, k), nk = session.select(nulls, k)
        Object inR = session.and([session.le(zero, k), session.lt(k, newSize)])
        Object from = session.ite(session.lt(k, idx), k, session.plus(k, one))
        session.assertExpr(session.forall([k], session.implies(inR, session.eq(ak, session.select(oldArr, from))), [ak]))
        session.assertExpr(session.forall([k], session.implies(inR, session.eq(nk, session.select(oldNulls, from))), [nk]))
        bindSize(name, newSize)
        clearFactoryRecord(name)
        for (Object w : (countVals ?: Collections.emptyList())) {
            Object dropped = session.ite(session.eq(session.select(oldArr, idx), w), one, zero)
            session.assertExpr(session.eq(session.bcount(arr, w, zero, newSize),
                session.minus(session.bcount(oldArr, w, zero, oldSize), dropped)))
        }
    }

    /**
     * Phase 499 — {@code xs.add(i, v)}, {@link #removeAt}'s mirror: the elements before {@code i} stay, {@code v} is at
     * {@code i} with its own nullity, those from {@code i} on shift up one, and the size grows by one (measured on
     * Groovy 6: {@code [1, 2, 3].add(1, 9)} leaves {@code [1, 9, 2, 3]}). The bcount law per tracked value, as
     * {@code add(v)}'s: the new count is the old plus {@code v}'s contribution. {@code i}'s bounds,
     * {@code 0 <= i <= size}, are the call's obligation (an inserting IndexSite).
     */
    /** Phase 499 — the value an insertion stores: a literal null's is any element (its nullity says it's null), so an
     *  inserted null keeps the list modelled; otherwise the value's term, or null outside the fragment. */
    Object insertedValue(String name, Expression value) {
        if (value instanceof ConstantExpression && ((ConstantExpression) value).value == null) {
            Object sort = listElementSort(name)
            String fresh = name + '$ins$null' + (havocCounter++)
            return sort == session.intSort() ? session.intVar(fresh) : session.varOfSort(fresh, sort)
        }
        translate(value)
    }

    void insertAt(String name, Object idx, Object x, Expression value, List<Object> countVals) {
        Object one = session.intLit(1L), zero = session.intLit(0L)
        Object oldArr = arrayFor(name), oldNulls = elementNullityFor(name), oldSize = sizeOf(name)
        Object newSize = session.plus(oldSize, one)
        Object nul = value == null ? null : nullityOfExpr(value)
        Object flag = nul != null ? session.ite(nul, one, zero) : session.intVar(name + '$nullElem$ins' + (havocCounter++))
        Object arr = havocArray(name)
        Object nulls = elementNullityFor(name)
        int n = quantCounter++
        Object k = session.boundIntVar('insertAt$k' + n)
        Object ak = session.select(arr, k), nk = session.select(nulls, k)
        Object before = session.and([session.le(zero, k), session.lt(k, idx)])
        Object after = session.and([session.lt(idx, k), session.lt(k, newSize)])
        Object km1 = session.minus(k, one)
        session.assertExpr(session.forall([k], session.implies(before, session.eq(ak, session.select(oldArr, k))), [ak]))
        session.assertExpr(session.forall([k], session.implies(after, session.eq(ak, session.select(oldArr, km1))), [ak]))
        session.assertExpr(session.forall([k], session.implies(before, session.eq(nk, session.select(oldNulls, k))), [nk]))
        session.assertExpr(session.forall([k], session.implies(after, session.eq(nk, session.select(oldNulls, km1))), [nk]))
        session.assertExpr(session.eq(session.select(arr, idx), x))
        session.assertExpr(session.eq(session.select(nulls, idx), flag))
        bindSize(name, newSize)
        clearFactoryRecord(name)
        for (Object w : (countVals ?: Collections.emptyList())) {
            Object added = session.ite(session.eq(x, w), one, zero)
            session.assertExpr(session.eq(session.bcount(arr, w, zero, newSize),
                session.plus(session.bcount(oldArr, w, zero, oldSize), added)))
        }
    }

    /**
     * Translate a Groovy expression to an SMT handle. Returns null
     * if anything in the subtree is outside the fragment.
     */
    /** The released value of an explicit declassification {@code Declassify.to('Level', value)} → {@code value};
     *  otherwise null. Value-level identity (§III-E only releases the label, never alters the value). */
    private static Expression declassifyValue(Expression e) {
        String m = null
        Expression recv = null, args = null
        if (e instanceof MethodCallExpression) {
            m = ((MethodCallExpression) e).methodAsString; recv = ((MethodCallExpression) e).objectExpression
            args = ((MethodCallExpression) e).arguments
        } else if (e instanceof StaticMethodCallExpression) {
            m = ((StaticMethodCallExpression) e).method; recv = null
            args = ((StaticMethodCallExpression) e).arguments
            if (((StaticMethodCallExpression) e).ownerType?.nameWithoutPackage != 'Declassify') return null
        } else {
            return null
        }
        if (m != 'to') return null
        if (e instanceof MethodCallExpression) {
            String rn = (recv instanceof VariableExpression) ? ((VariableExpression) recv).name :
                        (recv instanceof ClassExpression) ? recv.type?.nameWithoutPackage : null
            if (rn != 'Declassify') return null
        }
        if (args instanceof ArgumentListExpression) {
            List<Expression> actuals = ((ArgumentListExpression) args).expressions
            if (actuals.size() == 2) return actuals.get(1)
        }
        null
    }

    Object translate(Expression expr) {
        if (expr == null) return null
        Expression named = asNamedLists(expr)   // Phase 500 — `b.xs` as the list `b$xs`
        if (!named.is(expr)) return translate(named)
        if (isSafeCall(expr)) return translateSafeCall((MethodCallExpression) expr)   // Phase 422

        // §III-E declassification is a value-level identity: `Declassify.to('Low', e)` carries the value of `e`
        // unchanged (only its security label is released). Unwrap so the value-flow fragment sees through it.
        Expression declassified = declassifyValue(expr)
        if (declassified != null) return translate(declassified)

        if (expr instanceof SwitchExpression) return translateSwitchExpr((SwitchExpression) expr)   // beta-3: first-class node

        if (expr instanceof ConstantExpression) {
            Object v = ((ConstantExpression) expr).value
            if (v instanceof Integer || v instanceof Long || v instanceof Short || v instanceof Byte) {
                return session.intLit(((Number) v).longValue())
            }
            // BigInteger is Z3's unbounded Int sort exactly (Groovy's arbitrary-precision integer), so a literal
            // folds straight to an Int constant — within long range. A wider literal is left to skip loudly; the
            // unbounded *arithmetic* on BigInteger values is modelled regardless (they default to the Int sort).
            if (v instanceof BigInteger) {
                BigInteger bi = (BigInteger) v
                return bi.bitLength() < 63 ? session.intLit(bi.longValue()) : null
            }
            if (v instanceof Boolean) {
                return session.boolLit((Boolean) v)
            }
            if (v instanceof String) {
                // Phase 27 — a bare String literal in expression position translates to a
                // constant of the default String!Sort. Cross-comparisons like
                // {@code m["k"] == "v"} (where m is Map<String,String>) and
                // {@code xs[i] == "abc"} (where xs is List<String>) then connect through this
                // same sort. Interning by the literal text means two references to "v" in the
                // same session resolve to the same Z3 constant; the lazy pairwise-distinct
                // cascade keeps distinct literals distinct.
                return session.litOfSort(session.declareSort('String'), (String) v)
            }
            return null  // floats, null — outside fragment (null handled at comparison level)
        }

        if (expr instanceof VariableExpression) {
            String name = ((VariableExpression) expr).name
            // Boolean literal as variable name shouldn't really happen at this
            // point post-parse, but defensive:
            if (name == "true")  return session.boolLit(true)
            if (name == "false") return session.boolLit(false)
            if (fpNames.containsKey(name)) return session.fpVar(name, fpNames.get(name))   // Phase 73 — IEEE-754
            return varFor(name)
        }

        if (expr instanceof UnaryMinusExpression) {
            if (isDecimalExpr(expr)) return asReal(expr)   // Phase 67 — decimal negation in the Real sort
            Object inner = translate(((UnaryMinusExpression) expr).expression)
            return inner == null ? null : session.neg(inner)
        }

        if (expr instanceof UnaryPlusExpression) {
            return translate(((UnaryPlusExpression) expr).expression)
        }

        if (expr instanceof BitwiseNegationExpression) {
            // `~x` is the two's-complement complement = -x - 1, an exact Int identity (no bit-vector needed, and
            // not refute-hostile). (`~"regex"` is `Pattern.compile`, not bitwise — its non-Int operand makes the
            // arithmetic throw, so it skips loudly rather than mis-modelling.)
            Object inner = translate(((BitwiseNegationExpression) expr).expression)
            if (inner == null) return null
            try { return session.minus(session.neg(inner), session.intLit(1L)) }
            catch (Exception ignored) { return null }
        }

        if (expr instanceof NotExpression) {
            Expression ie = ((NotExpression) expr).expression
            Object inner = truthy(ie, translate(ie))   // the negated operand may be non-Boolean (Groovy truth)
            return inner == null ? null : session.not(inner)
        }

        if (expr instanceof BooleanExpression) {
            // Groovy wraps if/while conditions in BooleanExpression
            Expression cond = ((BooleanExpression) expr).expression
            if (isSafeCall(cond)) return truthy(cond, null)   // Phase 422 — a null is false here
            return translate(cond)
        }

        // Phase 46e — {@code (int) "hello".charAt(0)} bridges Groovy's char-vs-int distinction
        // at the return path: charAt returns char, the method may return int, so the user adds
        // a numeric cast. The verifier treats the cast as transparent — the inner term's sort
        // is already Int — and translates through.
        if (expr instanceof CastExpression) {
            CastExpression ce = (CastExpression) expr
            // {@code (int)(a / b)} (and {@code (a / b) as int}) is Groovy's other truncate-toward-zero
            // integer-division idiom: BigDecimal division then narrow-to-int. Model it as the same
            // truncating division as {@code a.intdiv(b)}, rather than skipping the inner `/`.
            if (isIntegralCastType(ce.type) && ce.expression instanceof BinaryExpression) {
                BinaryExpression inner = (BinaryExpression) ce.expression
                if (inner.operation.text == '/' || inner.operation.text == '\\') {
                    Object a = translate(inner.leftExpression)
                    Object b = translate(inner.rightExpression)
                    return (a == null || b == null) ? null : truncDiv(a, b)
                }
            }
            // Phase 105 — Groovy has no primitive char literal, so `('a' as char)` / `(char)'a'` (and the
            // numeric `(int)'a'`) is the idiomatic way to write a code point. Fold a char/integral cast of a
            // single-char String (or Character) literal to its int code, so `s.charAt(i) >= ('a' as char)`
            // compares code points rather than mixing an int term with the Seq term `'a'` translates to.
            if (isCharCastType(ce.type) || isIntegralCastType(ce.type)) {
                Integer code = singleCharCode(ce.expression)
                if (code != null) return session.intLit((long) code.intValue())
            }
            // Phase 368 — a cast is transparent only where it keeps the value: `x as boolean` is Groovy TRUTH (non-zero,
            // non-empty, non-null), not the int itself — translated through, it stood for `x` (the encoder audit found
            // `(7 as boolean) != true` proved). An unmodelled truth is a loud skip.
            String cn = ce.type?.nameWithoutPackage
            if (cn == 'boolean' || cn == 'Boolean') {
                Object inner = translate(ce.expression)
                if (inner == null) return null
                return ce.expression.getType() == ClassHelper.boolean_TYPE ? inner : groovyTruth(ce.expression, inner)
            }
            // and `n as String` of an integer is its decimal text, not the number (the GString conversion)
            if (cn == 'String' && isIntLikeType(ce.expression.getType())) return translateValueAsString(ce.expression)
            // Phase 533 — the EncodingPack cast hook (a JSR 385 value read out `as BigDecimal`)
            for (EncodingPack p : PackRegistry.packs()) {
                explainPackName = p.name()
                try {
                    Object pc = p.translateCast(this, ce)
                    if (!NO_MATCH.is(pc)) return pc
                } finally { explainPackName = null }
            }
            return translate(ce.expression)
        }

        // Phase 47h — GString interpolation. {@code "hello $name"} parses as a
        // {@link GStringExpression} with parallel lists of static strings and interpolated
        // values; translate to chained {@code stringConcat} via Z3's seq theory. Each value
        // is converted to its String representation via {@link #translateValueAsString} —
        // String values flow directly, integers go through {@code intToString}, others skip.
        if (expr instanceof GStringExpression) {
            return translateGString((GStringExpression) expr)
        }

        // Phase 98 — Elvis `a ?: b` is `groovyTruth(a) ? a : b`. Its condition is *Groovy truth on the first
        // operand* (re-used as the then-branch), NOT a boolean — so it must be handled before the general
        // TernaryExpression case below, which would feed `a` straight in as the `ite` condition and crash
        // (an Int term cast to Bool). {@link #groovyTruth} models the truth per operand type; an unmodelled
        // type returns null → a loud "outside fragment" skip, never a crash.
        if (expr instanceof ElvisOperatorExpression) {
            ElvisOperatorExpression el = (ElvisOperatorExpression) expr
            Expression operand = el.trueExpression        // the `a` in `a ?: b`
            Object aTerm = translate(operand)
            Object bTerm = translate(el.falseExpression)
            if (aTerm == null || bTerm == null) return null
            Object cond = groovyTruth(operand, aTerm)
            if (cond == null) return null
            return session.ite(cond, aTerm, bTerm)
        }

        if (expr instanceof TernaryExpression) {
            // cond ? a : b  ->  (ite cond a b). Also the shape an unfolded pure
            // function takes (e.g. pow2's `n == 0 ? 1 : ...`), see translateCall.
            TernaryExpression te = (TernaryExpression) expr
            Object c = translateCondition(te.booleanExpression)
            Object t = translate(te.trueExpression)
            Object f = translate(te.falseExpression)
            if (c == null || t == null || f == null) return null
            return session.ite(c, t, f)
        }

        // Phase B — `new Res(a)` on a recognised wrapper carrier: the datatype constructor (unit/of). The
        // contract-side type is unresolved (re-parsed), so the resolved carrier is recovered by simple name.
        if (expr instanceof ConstructorCallExpression) {
            ConstructorCallExpression cce = (ConstructorCallExpression) expr
            ClassNode carrier = cce.type != null ? carrierByName(cce.type.nameWithoutPackage) : null
            if (carrier != null) {
                FieldNode cf = wrapperContentField(carrier)
                List<Expression> cargs = (cce.arguments instanceof ArgumentListExpression) ?
                    ((ArgumentListExpression) cce.arguments).expressions : Collections.<Expression>emptyList()
                if (cf != null && cargs.size() == 1) {
                    Object cSort = contentSortFor(cf)
                    Object val = translateInSort(cargs.get(0), cSort)
                    if (val != null) return session.wrapperUnit(carrier.nameWithoutPackage, cSort, val)
                }
                List<FieldNode> rc = recordComponents(carrier)   // Phase 142 — `new R(a, b, …)` → N-field datatype ctor
                if (rc != null && cargs.size() == rc.size()) {
                    sortFor(carrier)                              // ensure the datatype is declared
                    List<Object> vals = new ArrayList<Object>()
                    for (int i = 0; i < rc.size(); i++) {
                        Object v = translateInSort(cargs.get(i), sortFor(rc.get(i).type))
                        if (v == null) { vals = null; break }
                        vals.add(v)
                    }
                    if (vals != null) return session.datatypeConstruct(carrier.nameWithoutPackage, carrier.nameWithoutPackage, vals)
                }
            }
        }

        if (expr instanceof PropertyExpression) {
            PropertyExpression pe = (PropertyExpression) expr
            String prop = pe.propertyAsString
            Expression obj = pe.objectExpression
            // Phase B/M-C — `<carrier>.content`: the datatype selector. The receiver may be a carrier-typed
            // variable, a freshly-constructed carrier (`new Res(x).v`), or a factory call (`some(x).value`).
            ClassNode mt = carrierTypeOf(obj)
            if (mt != null) {
                FieldNode cf = wrapperContentField(mt)
                if (cf != null && cf.name == prop) {
                    Object carrier = translate(obj)
                    if (carrier != null) return session.wrapperContent(mt.nameWithoutPackage, contentSortFor(cf), carrier)
                }
                Object[] mc = multiCaseInfo(mt)
                if (mc != null && ((FieldNode) mc[2]).name == prop) {
                    sortFor(mt)
                    Object carrier = translate(obj)
                    if (carrier != null) return session.datatypeSelect(mt.nameWithoutPackage, 'Some', prop, carrier)
                }
                List<FieldNode> rc = recordComponents(mt)   // Phase 142 — `r.field` → N-field datatype selector
                if (rc != null && rc.any { it.name == prop }) {
                    sortFor(mt)
                    Object carrier = translate(obj)
                    if (carrier != null) {
                        Object sel = session.datatypeSelect(mt.nameWithoutPackage, mt.nameWithoutPackage, prop, carrier)
                        showRecordComponent(obj, rc.find { it.name == prop }, sel)
                        return sel
                    }
                }
            }
            // EncodingPack property hook (Phase 188) — after the carrier branches (a bespoke record's own
            // field still wins), before the JDK-constant folds. E.g. UnitsPack models `X.value` (the
            // property form of getValue()) on a JSR 385 quantity here.
            for (EncodingPack p : PackRegistry.packs()) {
                explainPackName = p.name()
                try {
                    Object pv = p.translateProperty(this, pe, obj, prop)
                    if (!NO_MATCH.is(pv)) return pv
                } finally { explainPackName = null }
            }
            // Phase 44 polish — JDK boxed-numeric range constants fold to their literal values, so a
            // user can write {@code @Requires({ n < Integer.MAX_VALUE })} (or the {@code Long}
            // equivalents) and the verifier sees the same literal a tighter explicit bound would
            // give. Matched by simple-name on the receiver and property string; Long values exceed
            // 32-bit range but our int model is mathematical so a 64-bit literal is fine to assert.
            Object jdkConst = tryFoldJdkRangeConstant(obj, prop)
            if (jdkConst != null) return jdkConst
            // old.field -> the field's *entry* snapshot variable (groovy-contracts' `old` map). The
            // snapshot is pinned to the entry value before the body's writes (see VerifyChecker).
            if (isOldReceiver(obj)) {
                return varFor('old$' + prop)
            }
            // this.field -> the field's state variable (instance-field support). The bare-name form
            // `field` is already a VariableExpression -> varFor(field), so both spellings unify.
            if (isThisReceiver(obj)) {
                return varFor(prop)
            }
            // Phase 45 — b.field for a class-typed parameter b: resolves to {@code b$field}, a
            // receiver-qualified SMT entity distinct from any same-named field on the declaring
            // class. The field must exist on b's declared type; otherwise fall through (avoids
            // misinterpreting a property name as a field).
            if (obj instanceof VariableExpression) {
                String recvName = ((VariableExpression) obj).name
                // Phase 351 — a local alias of a modelled receiver reads the receiver's fields
                if (!objectParams.containsKey(recvName) && objectAliases.containsKey(recvName)) recvName = objectAliases.get(recvName)
                if (objectParams.containsKey(recvName)) {
                    Set<String> fields = fieldsOfObjectParam(recvName)
                    // Phase 361 — `b.n` runs b's getter (its class's own, or a subclass's): the field `b$n` models it
                    // only when that is the field; otherwise the read is no term at all (outside the fragment — and
                    // nothing below may take it up as one, since two reads of a getter needn't agree)
                    String accessorWhy = fields.contains(prop) ? VerifyChecker.propertyAccessorReason(objectParams.get(recvName), prop, false) : null
                    if (accessorWhy != null) {
                        Reporter.READ_NOTES.get().putIfAbsent(obj.text + '.' + prop, accessorWhy)
                        return null
                    }
                    if (fields.contains(prop)) {
                        // Phase 89 — an alias-modelled receiver reads its Int field through the
                        // identity-keyed heap map, so `a.f` / `b.f` coincide iff `id(a) == id(b)`.
                        Object cell = mapFieldRead(recvName, prop)
                        if (cell != null) return cell
                        return fieldVar(recvName + '$' + prop)
                    }
                }
            }
            // Native idiom: `a.sorted` — the boolean-getter property form of `a.isSorted()` (Groovy 6
            // GDK on List/object-arrays and the native int[]/long[] overloads). Ascending with ties,
            // the same axiom as `Sorted.ascending(a)`. Only fires for a recognised array/list receiver
            // (translateSorted returns null otherwise), so a genuine field/property named `sorted` is
            // unaffected; placed after the field/object-param handling so those keep precedence.
            if (prop == 'sorted' && obj instanceof VariableExpression) {
                Object q = translateSorted('ascending', obj, true)
                if (q != null) return q
            }
            // Phase 79 — a tuple/list factory's named slot accessor (property form): t.v1 / t.vN /
            // t.first / t.second fold to the k-th constructed element. Covers `result.v1` on a returned
            // tuple (result is recorded as a factory by Phase 78) and `Tuple.tuple(a, b).first`.
            int slot = tupleSlotIndex(prop)
            if (slot >= 0) {
                FactoryContainer tf = factoryContainerFor(obj)
                if (tf != null && tf.kind == 'list' && tf.args != null && slot < tf.args.size()) {
                    Object h = translate(tf.args.get(slot))
                    if (h != null) return h   // leaf scalar; a nested-tuple slot is null here, resolved via the chain
                }
                // Phase 80/82 — slot of a (possibly nested) tuple *parameter* → typed entity t$vN / t$v1$v2.
                Object te = tupleParamSlot(obj, slot)
                if (te != null) return te
            }
            // Phase 83 — Groovy map-as-named-tuple: `m.key` (property form) on a map factory folds to the
            // value at that key — only when `prop` actually names an entry, so `m.size` etc. still reach
            // their own handling below. Covers `result.sum` on a returned `[sum: s, product: p]`.
            Object mapVal = foldMapPropertyByName(factoryContainerFor(obj), prop)
            if (mapVal != null) return mapVal
            // Phase 80 — t.size on a tuple parameter folds to its arity (a literal).
            if (prop == 'size' && obj instanceof VariableExpression) {
                int ar = tupleArity(tupleParams.get(((VariableExpression) obj).name))
                if (ar >= 0) return session.intLit((long) ar)
            }
            // s.size / m.size (property form) on a known set/map -> cardinality, ahead of the size oracle.
            if (prop == 'size') {
                String setKey = setKeyFor(obj)
                if (setKey != null) return cardOf(setFor(setKey))
                String mapLog = mapLogicalFor(obj)
                if (mapLog != null) return cardOf(mapKeysFor(mapLog))
            }
            // xs.length / xs.size  ->  size oracle
            if ((prop == 'length' || prop == 'size') && obj instanceof VariableExpression) {
                return sizeOf(((VariableExpression) obj).name)
            }
            if (prop == 'length' && receiverFieldArray(obj) != null) return sizeOf(receiverFieldArray(obj))   // Phase 413
            // Phase 84 — `m.key` on a map *parameter* (after .size etc.): the value at key `prop`,
            // routed to the map's value array — `m.sum` ≡ `m['sum']`. The dual of Phase 83's map factories.
            Object mapParamVal = foldMapParamProperty(obj, prop)
            if (mapParamVal != null) return mapParamVal
            // Phase 28 — `Color.values().length` folds to the literal enum-constant count, so a
            // contract like `Sets.boundedBy(s, Color.values().length)` or a body returning the count
            // becomes ground.
            if (prop == 'length') {
                Integer cnt = enumValuesCountFor(obj)
                if (cnt != null) return session.intLit(cnt.longValue())
            }
            // Phase 27 — enum literal in a non-expected-sort position (e.g. the RHS of
            // `xs[k] == Color.RED` where the encoder doesn't push down an expected sort). Two
            // shapes: PropertyExpression(ClassExpression(Color), RED) when the type has been
            // resolved (typed method body), and PropertyExpression(VariableExpression(Color), RED)
            // when the contract closure has been re-parsed from text. Both mint a literal of the
            // enum's sort, keyed by the property name — the same key shape translateInSort uses,
            // so a body's `xs[k] = Color.RED` and a contract's `xs[k] == Color.RED` agree.
            if (obj instanceof ClassExpression) {
                ClassNode t = ((ClassExpression) obj).type
                if (t != null && (t.isEnum() || isEnumLikeType(t))) {
                    return session.litOfSort(session.declareSort(enumSortName(t)), prop)
                }
            }
            if (obj instanceof VariableExpression) {
                String recvName = canonicalEnumName(((VariableExpression) obj).name)   // Phase 524 — the sort's name
                if (isKnownEnumName(recvName)) {
                    return session.litOfSort(session.declareSort(recvName), prop)
                }
            }
            return null
        }

        if (expr instanceof MethodCallExpression) {
            Object aw = tryTranslateAwait(expr)             // Phase 153 — await x → the safe async body's value
            if (aw != null) return aw
            Object r = translateMethodCall((MethodCallExpression) expr)
            return r != null ? r : translateCall(expr)
        }

        // Phase 8a — a resolved static call (e.g. `C.pow2(n)`) only reaches the verifier
        // already in this form; try the pure-function paths (closed eval / unfolding).
        if (expr instanceof StaticMethodCallExpression) {
            Object aw = tryTranslateAwait(expr)             // Phase 153 — STC-resolved AsyncSupport.await(x)
            if (aw != null) return aw
            return translateCall(expr)
        }

        if (expr instanceof BinaryExpression) {
            return translateBinary((BinaryExpression) expr)
        }

        // Anything else: outside fragment.
        return null
    }

    /**
     * Attempt to reduce a closed (constant) expression to an SMT literal via Groovy's own
     * constant folder ({@link ExpressionUtils#transformInlineConstants}), so the integer
     * arithmetic matches Groovy's semantics. Returns null if it doesn't fold to an integral
     * or boolean constant (the same value shapes {@link #translate} accepts as literals).
     */
    /**
     * Phase 44 polish — recognise the JDK boxed-numeric range constants
     * ({@code Integer.MAX_VALUE}/{@code MIN_VALUE}, {@code Long.MAX_VALUE}/{@code MIN_VALUE},
     * {@code Short}/{@code Byte}/{@code Character} variants) and fold each to its literal value.
     * Returns null when the property doesn't match — the caller falls through to the existing
     * PropertyExpression dispatch. The receiver match is by simple class-name on a
     * {@link ClassExpression} so the contract can be written {@code Integer.MAX_VALUE}
     * unqualified (the imported boxed-name) or fully qualified.
     */
    private Object tryFoldJdkRangeConstant(Expression obj, String prop) {
        if (obj == null || prop == null) return null
        String typeName = null
        if (obj instanceof ClassExpression) {
            typeName = ((ClassExpression) obj).type?.nameWithoutPackage
        } else if (obj instanceof VariableExpression) {
            // {@code Integer.MAX_VALUE} sometimes parses as VariableExpression('Integer') before
            // type resolution; accept the bare class-name spelling too.
            typeName = ((VariableExpression) obj).name
        }
        if (typeName == null) return null
        if (typeName == 'Integer') {
            if (prop == 'MAX_VALUE') return session.intLit(2147483647L)
            if (prop == 'MIN_VALUE') return session.intLit(-2147483648L)
        } else if (typeName == 'Long') {
            if (prop == 'MAX_VALUE') return session.intLit(Long.MAX_VALUE)
            if (prop == 'MIN_VALUE') return session.intLit(Long.MIN_VALUE)
        } else if (typeName == 'Short') {
            if (prop == 'MAX_VALUE') return session.intLit(32767L)
            if (prop == 'MIN_VALUE') return session.intLit(-32768L)
        } else if (typeName == 'Byte') {
            if (prop == 'MAX_VALUE') return session.intLit(127L)
            if (prop == 'MIN_VALUE') return session.intLit(-128L)
        } else if (typeName == 'Character') {
            if (prop == 'MAX_VALUE') return session.intLit(65535L)
            if (prop == 'MIN_VALUE') return session.intLit(0L)
        }
        null
    }

    private Object tryFoldConstant(Expression e) {
        Expression folded = ExpressionUtils.transformInlineConstants(e, ClassHelper.int_TYPE)
        if (folded instanceof ConstantExpression) {
            Object v = ((ConstantExpression) folded).value
            if (v instanceof Integer || v instanceof Long || v instanceof Short || v instanceof Byte) {
                return session.intLit(((Number) v).longValue())
            }
            if (v instanceof Boolean) {
                return session.boolLit((Boolean) v)
            }
        }
        return null
    }

    /** Phase 61 — cache of minted Real constants for decimal-typed names (one per source name). */
    private final Map<String, Object> realVars = new HashMap<String, Object>()

    private Object realVarFor(String name) {
        Object v = realVars.get(name)
        if (v == null) { v = session.realVar(name); realVars.put(name, v) }
        v
    }

    /** Phase 61 — true if {@code name} is a decimal-typed (BigDecimal/Double/Float) name. */
    boolean isDecimalName(String name) { decimalNames.contains(name) }

    /** Phase 61 — true if {@code e} produces a decimal value (a `/`, a decimal literal/name, or
     *  decimal arithmetic). Exposed so binding sites can refuse to put a Real handle into an
     *  Int-typed slot (which would crash Z3 on a sort mismatch) and skip loudly instead. */
    boolean isDecimalValued(Expression e) { isDecimalExpr(e) }

    /** Phase 67 — translate {@code e} into the Real sort (for a decimal-valued binding); null = skip. */
    Object asRealValue(Expression e) { asReal(e) }

    /** Phase 422 — a safe-navigation call on an explicit receiver ({@code x?.m()}). */
    static boolean isSafeCall(Expression e) {
        e instanceof MethodCallExpression && ((MethodCallExpression) e).safe && !((MethodCallExpression) e).implicitThis
    }

    /** Phase 422 — {@code x?.m(args)} as the plain call: what it computes when x isn't null. */
    static MethodCallExpression unsafeCopy(MethodCallExpression mce) {
        MethodCallExpression c = new MethodCallExpression(mce.objectExpression, mce.method, mce.arguments)
        c.safe = false
        c.implicitThis = false
        c.spreadSafe = mce.spreadSafe
        c.methodTarget = mce.methodTarget
        c.copyNodeMetaData(mce)
        c.setSourcePosition(mce)
        c
    }

    /**
     * Phase 422 — {@code x?.m(args)} is null, with no call and no argument evaluated, when x is (measured, Groovy 6); it
     * was translated as {@code x.m(args)}, so `@Ensures({ result >= 0 }) Integer f(List xs) { xs?.size() }` proved and
     * f(null) returns null. Its value is the call's when x isn't null; when it is (its nullity, which
     * {@link #nullityOfExpr} gives, is then true) an integer's is one below every long, as Groovy orders null below
     * every number (`null < 0`, `!(null >= -5)`, `null != 0`, measured), and any other's is unconstrained, a value no
     * run is known to give (so a call resting on it is withheld). A sort that can't be minted leaves it untranslated.
     */
    private Object translateSafeCall(MethodCallExpression mce) {
        Object recvNull = nullityOfExpr(mce.objectExpression)
        if (recvNull == null) return null
        Object h = translate(unsafeCopy(mce))
        if (h == null) return null
        if (session.isInt(h)) return session.ite(recvNull, session.minus(session.intLit(Long.MIN_VALUE), session.intLit(1L)), h)
        String nm = mce.objectExpression.text + '?.' + mce.methodAsString + '$unmodelled$' + (safeCallCounter++)
        Object fresh = session.isBool(h) ? session.boolVar(nm) : session.isReal(h) ? session.realVar(nm) :
            session.isSeq(h) ? session.varOfSort(nm, session.declareSort('String')) : null
        fresh == null ? null : session.ite(recvNull, fresh, h)
    }
    private int safeCallCounter = 0

    /** Phase 423 — names a safe call's value was assigned to (only added: each assignment binds the name's nullity on
     *  its path, so one that holds a non-null there reads as such). */
    private final Set<String> nullableValueNames = new HashSet<String>()

    /** Phase 423 — the nullity of a value whose null case the model carries apart from its value: a safe call's, or a
     *  name's that one was assigned to; null for any other (its comparisons read the value alone, as before). */
    Object valueNullity(Expression e) {
        if (e instanceof CastExpression) return valueNullity(((CastExpression) e).expression)
        if (isSafeCall(e)) return nullityOfExpr(e)
        if (e instanceof VariableExpression && nullableValueNames.contains(((VariableExpression) e).name)) {
            return nullityOf(((VariableExpression) e).name)
        }
        null
    }

    /** Phase 423 — {@code name} is assigned {@code rhs}: true, and the name noted, when its null case is carried apart. */
    boolean noteNullableValue(String name, Expression rhs) {
        if (valueNullity(rhs) == null) return false
        nullableValueNames.add(name)
        true
    }

    // ── Phase 73 — IEEE-754 floating point (double/float via Z3's FP theory) ──────────────────────
    /** True if {@code e} produces a {@code double}/{@code float} value (an FP name, literal, or +,-,*,/). */
    boolean isFpValued(Expression e) {
        if (e instanceof ConstantExpression) {
            Object v = ((ConstantExpression) e).value
            return v instanceof Double || v instanceof Float
        }
        if (e instanceof VariableExpression) return fpNames.containsKey(((VariableExpression) e).name)
        if (e instanceof UnaryMinusExpression) return isFpValued(((UnaryMinusExpression) e).expression)
        if (e instanceof BinaryExpression) {
            BinaryExpression be = (BinaryExpression) e
            // Phase 77 — an FP-element list/array read `xs[i]` is FP-valued (the select inherits the
            // array's element sort), so a comparison/arithmetic on it routes to the FP theory.
            if (be.operation.type == Types.LEFT_SQUARE_BRACKET && be.leftExpression instanceof VariableExpression) {
                return isFpElementType(listElementTypes.get(((VariableExpression) be.leftExpression).name))
            }
            String t = be.operation.text
            if (t == '+' || t == '-' || t == '*' || t == '/') {
                return isFpValued(be.leftExpression) || isFpValued(be.rightExpression)
            }
        }
        // Phase 77 — `xs.max()` / `xs.min()` over an FP-element list is FP-valued (the witnessed extremum r).
        if (e instanceof MethodCallExpression) {
            MethodCallExpression mc = (MethodCallExpression) e
            String m = mc.methodAsString
            if ((m == 'max' || m == 'min') && argList(mc).isEmpty() &&
                mc.objectExpression instanceof VariableExpression) {
                return isFpElementType(listElementTypes.get(((VariableExpression) mc.objectExpression).name))
            }
        }
        if (isFpMathCall(e) != null) return true   // Math.sqrt(fp) / Math.abs(fp)
        false
    }

    /** {@code Math.sqrt}/{@code Math.abs} over an FP argument → ['sqrt'|'abs', argExpr]; null otherwise. */
    private Object[] isFpMathCall(Expression e) {
        if (!(e instanceof MethodCallExpression)) return null
        MethodCallExpression mce = (MethodCallExpression) e
        String mm = mce.methodAsString
        if ((mm != 'sqrt' && mm != 'abs') || !isMathReceiver(mce.objectExpression)) return null
        List<Expression> a = argList(mce)
        if (a.size() != 1 || !isFpValued(a.get(0))) return null
        [mm, a.get(0)] as Object[]
    }

    /** Precision of an FP expression — {@code true} = double/Float64, from its first FP leaf; null if none. */
    private Boolean fpDoubleOf(Expression e) {
        Object[] math = isFpMathCall(e)
        if (math != null) return math[0] == 'sqrt' ? Boolean.TRUE : fpDoubleOf((Expression) math[1])
        if (e instanceof ConstantExpression) {
            Object v = ((ConstantExpression) e).value
            if (v instanceof Double) return Boolean.TRUE
            if (v instanceof Float) return Boolean.FALSE
            return null
        }
        if (e instanceof VariableExpression) return fpNames.get(((VariableExpression) e).name)
        if (e instanceof UnaryMinusExpression) return fpDoubleOf(((UnaryMinusExpression) e).expression)
        if (e instanceof BinaryExpression) {
            Boolean l = fpDoubleOf(((BinaryExpression) e).leftExpression)
            return l != null ? l : fpDoubleOf(((BinaryExpression) e).rightExpression)
        }
        null
    }

    /** Phase 439 — an FP name's precision ({@code true} = double), or null when {@code name} isn't one. */
    Boolean fpPrecisionOf(String name) { fpNames.get(name) }

    /** Translate {@code e} into the FP sort. Pure FP only (FP names/literals + `+ - * /`, unary minus);
     *  an int operand or anything else returns null → loud skip (no silent int↔fp coercion). */
    Object asFp(Expression e) {
        if (isSafeCall(e)) return null   // Phase 422 — its null case isn't modelled here
        if (e instanceof ConstantExpression) {
            Object v = ((ConstantExpression) e).value
            if (v instanceof Double) return session.fpLit(((Double) v).doubleValue(), true)
            if (v instanceof Float)  return session.fpLit(((Float) v).doubleValue(), false)
            return null
        }
        if (e instanceof VariableExpression && fpNames.containsKey(((VariableExpression) e).name)) {
            String n = ((VariableExpression) e).name
            Object bound = env.get(n)            // e.g. result bound to its FP return handle
            return bound != null ? bound : session.fpVar(n, fpNames.get(n))
        }
        if (e instanceof UnaryMinusExpression) {
            Object o = asFp(((UnaryMinusExpression) e).expression)
            return o == null ? null : session.fpNeg(o)
        }
        if (e instanceof BinaryExpression) {
            String t = ((BinaryExpression) e).operation.text
            if (t == '+' || t == '-' || t == '*' || t == '/') {
                Object L = asFp(((BinaryExpression) e).leftExpression)
                Object R = asFp(((BinaryExpression) e).rightExpression)
                if (L == null || R == null) return null
                if (t == '+') return session.fpAdd(L, R)
                if (t == '-') return session.fpSub(L, R)
                if (t == '*') return session.fpMul(L, R)
                return session.fpDiv(L, R)
            }
        }
        Object[] math = isFpMathCall(e)
        if (math != null) {
            // Math.sqrt always returns double; a float arg widens in Java, which fp.sqrt over Float32
            // wouldn't model — so only model double-precision sqrt. abs preserves precision (sound for both).
            if (math[0] == 'sqrt' && fpDoubleOf((Expression) math[1]) != Boolean.TRUE) return null
            Object x = asFp((Expression) math[1])
            if (x == null) return null
            return math[0] == 'sqrt' ? session.fpSqrt(x) : session.fpAbs(x)
        }
        // Phase 77 — fallback for any expression that already translates to an FP-sorted term: an
        // FP-element array read `xs[i]` (the select inherits the element sort), a quantifier element
        // bound to such a select, or `xs.max()`/`xs.min()` over an FP list. Accept it iff it's FP-sorted.
        Object h = translate(e)
        return (h != null && session.isFp(h)) ? h : null
    }

    /** True if {@code recv} is the {@code Math} class (for {@code Math.sqrt(x)} / {@code Math.abs(x)}). */
    private static boolean isMathReceiver(Expression recv) {
        String n = null
        if (recv instanceof VariableExpression) n = ((VariableExpression) recv).name
        else if (recv instanceof PropertyExpression) n = ((PropertyExpression) recv).propertyAsString
        else if (recv instanceof ClassExpression) n = ((ClassExpression) recv).type?.nameWithoutPackage
        n == 'Math'
    }

    /** True if {@code recv} is the {@code Double}/{@code Float} class (for {@code Double.isNaN(x)} etc.). */
    private static boolean isFpClassReceiver(Expression recv) {
        String n = null
        if (recv instanceof VariableExpression) n = ((VariableExpression) recv).name
        else if (recv instanceof PropertyExpression) n = ((PropertyExpression) recv).propertyAsString
        else if (recv instanceof ClassExpression) n = ((ClassExpression) recv).type?.nameWithoutPackage
        n == 'Double' || n == 'Float'
    }

    /** True if {@code e} denotes a decimal (BigDecimal/Double/Float) value in Groovy's semantics. */
    /**
     * Phase 143 — true if dividing ANY finite-decimal value by {@code e} terminates *exactly* in Groovy (so
     * `BigDecimal /` returns the exact quotient rather than rounding) — i.e. {@code e} is a non-zero literal whose
     * unscaled integer has only the prime factors 2 and 5 (a power of ten, or any product of 2s and 5s: `/1000`,
     * `/8`, `/0.25`, …). Division by such a constant is sound to model as exact Real division; any other divisor
     * (a 3, a 7, a symbolic value) makes Groovy round to its `MathContext`, so the Real model would be unsound
     * and the division must skip.
     */
    /** Phase 529 — the rounded quotients minted in this encoder, by their operands' terms (mint-once: one division of
     *  the same values is one value, as Groovy's is deterministic). */
    private final Map<String, Object> roundedQuotients = new HashMap<String, Object>()

    /**
     * Phase 529 — Groovy's {@code a / b} where the exact quotient {@code q} may not terminate (a symbolic or
     * non-terminating divisor). {@code BigDecimalMath.divideImpl} (Groovy 6.0.0): exact when {@code q} terminates, else
     * rounded HALF_UP to {@code max(precision(a), precision(b)) + 10} significant digits, then HALF_UP to a scale of
     * {@code max(scale(a), scale(b), 10)} where finer — so {@code |r - q| <= 0.5e-10 * |q|} after the first and another
     * {@code 0.5e-10} after the second (both knobs at their defaults). The result is a fresh Real {@code r} with
     * {@code b != 0 ⟹ |r*b - a| <= 0.5e-10 * (|a| + |b|)} (the bound times {@code |b|}, division-free) and the sign of
     * {@code q} or zero (rounding never crosses zero). Sound as an assumption and as a goal: the runtime's value is in
     * the band, so a proof over every value in it covers the run. Exact facts about a terminating {@code q}
     * Two exact refinements, both sound: a quotient of at most 10 decimal places terminates, so the exact divide succeeds
     * and {@code r == q} ({@code x / 3} at {@code x == 6} is 2) — asserted for a numeral divisor only, where it stays
     * linear (for a symbolic one it cost the solver its decision: measured, an average `s / n` timed out with it and
     * proved in 6 ms without); and for integral operands the rounding grid holds every
     * integer (the precision is at least the quotient's integer digits plus 10, the scale 10), so {@code r} never
     * crosses one: {@code floor(q) <= r <= ceil(q)}. Phase 530 — for integral operands, the symbolic divisor's
     * exactness too, linearly: {@code |r*b - a| <= 0.55e-10 * |b|} and {@code r} on the {@code 1e-10} grid unless the
     * exact divide succeeded (off the grid only for {@code |b| >= 2048}), so a grid quotient is exact and a
     * non-terminating one has Groovy's double-rounded HALF_UP digits. A terminating quotient of more than 10 places
     * over a symbolic divisor isn't derivable: over-strict, never unsound. A zero divisor is the division's own obligation (a body's DivideSite, a
     * contract's Phase 528 site).
     */
    private Object roundedQuotient(Object a, Object b, boolean integral, boolean numeralDivisor) {
        String key = a.toString() + ' / ' + b.toString()
        Object cached = roundedQuotients.get(key)
        if (cached != null) return cached
        Object r = session.realVar(symFor('div$' + roundedQuotients.size()))
        Object zero = session.realLit('0')
        Object eps = session.realLit('1/20000000000')   // 0.5e-10
        Object absA = session.ite(session.ge(a, zero), a, session.neg(a))
        Object absB = session.ite(session.ge(b, zero), b, session.neg(b))
        Object err = session.minus(session.times(r, b), a)
        Object absErr = session.ite(session.ge(err, zero), err, session.neg(err))
        Object band = session.le(absErr, session.times(eps, session.plus(absA, absB)))
        Object sameSign = session.and([
            session.implies(session.and([session.ge(a, zero), session.gt(b, zero)]), session.ge(r, zero)),
            session.implies(session.and([session.le(a, zero), session.gt(b, zero)]), session.le(r, zero)),
            session.implies(session.and([session.ge(a, zero), session.lt(b, zero)]), session.le(r, zero)),
            session.implies(session.and([session.le(a, zero), session.lt(b, zero)]), session.ge(r, zero))])
        Object q = session.realDiv(a, b)
        List<Object> facts = [band, sameSign]
        if (numeralDivisor) {
            Object scaled = session.times(q, session.realLit('10000000000'))
            facts.add(session.implies(session.eq(session.intToReal(session.realToInt(scaled)), scaled), session.eq(r, q)))
        }
        if (integral) {
            // Phase 530 — the short-quotient exactness, linear: an integer's precision is at least the quotient's
            // integer digits, so the first rounding keeps >= 10 places and the two together err by at most
            // 0.5e-10 + 0.05e-10; the rounded value sits on the 1e-10 grid unless the exact divide succeeded.
            // A quotient on the grid is then the only grid point within the band: r == q, no division in the fact.
            // Off the grid the exact quotient terminates in more than 10 places, so its reduced denominator 2^i 5^j
            // has max(i, j) >= 11 and |b| >= 2^11: below that, a non-terminating q is pinned to its HALF_UP digits.
            Object rb = session.times(r, b)
            Object gap = session.minus(rb, a)
            Object absGap = session.ite(session.ge(gap, zero), gap, session.neg(gap))
            Object scaledR = session.times(r, session.realLit('10000000000'))
            facts.add(session.le(absGap, session.times(session.realLit('11/200000000000'), absB)))
            facts.add(session.or([session.and([session.eq(rb, a), session.ge(absB, session.realLit('2048'))]),
                                   session.eq(session.intToReal(session.realToInt(scaledR)), scaledR)]))
            Object fl = session.intToReal(session.realToInt(q))
            facts.addAll([session.le(fl, r), session.le(r, session.plus(fl, session.realLit('1'))),
                          session.implies(session.eq(fl, q), session.eq(r, q))])
        }
        session.assertExpr(session.implies(session.not(session.eq(b, zero)), session.and(facts)))
        roundedQuotients.put(key, r)
        r
    }

    /** Phase 529 — a numeric literal (or its negation). */
    private static boolean numeralOperand(Expression e) {
        Expression c = e instanceof UnaryMinusExpression ? ((UnaryMinusExpression) e).expression : e
        c instanceof ConstantExpression && ((ConstantExpression) c).value instanceof Number
    }

    /** Phase 529 — an operand Groovy's division reads as an integer: neither decimal nor IEEE-754, and Int-valued. */
    private boolean integralOperand(Expression e) {
        if (isDecimalExpr(e) || isFpValued(e)) return false
        if (e instanceof BinaryExpression && ((BinaryExpression) e).operation.text == '/') return false
        Object t = translate(e)
        t != null && session.isInt(t)
    }

    static boolean isTerminatingDivisor(Expression e) {
        Expression c = (e instanceof UnaryMinusExpression) ? ((UnaryMinusExpression) e).expression : e
        if (!(c instanceof ConstantExpression)) return false
        Object v = ((ConstantExpression) c).value
        if (!(v instanceof Number) || v instanceof Double || v instanceof Float) return false
        BigDecimal bd
        try { bd = new BigDecimal(v.toString()) } catch (Exception ignored) { return false }
        if (bd.signum() == 0) return false
        BigInteger u = bd.unscaledValue().abs()
        BigInteger two = BigInteger.valueOf(2), five = BigInteger.valueOf(5)
        while (u.mod(two).signum() == 0) u = u.divide(two)
        while (u.mod(five).signum() == 0) u = u.divide(five)
        u.equals(BigInteger.ONE)
    }

    private boolean isDecimalExpr(Expression e) {
        if (e instanceof ConstantExpression) {
            return ((ConstantExpression) e).value instanceof BigDecimal   // not Double/Float (IEEE-754)
        }
        if (e instanceof VariableExpression) {
            return decimalNames.contains(((VariableExpression) e).name)
        }
        if (e instanceof UnaryMinusExpression) return isDecimalExpr(((UnaryMinusExpression) e).expression)
        if (e instanceof BinaryExpression) {
            BinaryExpression be = (BinaryExpression) e
            String t = be.operation.text
            // EncodingPack claim (Phase 188) — a pack-domain binary (e.g. JSR 385 `quantity * quantity`,
            // which dispatches to Quantity.multiply, not BigDecimal arithmetic) is NOT a decimal scalar.
            // Without this a `1.m / 1.s` return is mis-flagged "BigDecimal but return type is not decimal".
            if (packsClaimExpression(be)) return false
            if (t == '/') {
                // Groovy `/` on int/BigDecimal operands is BigDecimal (Real) division. But `double`/`float`
                // operands make it IEEE-754 FP division — defer to the FP branch, not the Real path.
                return !(isFpValued(be.leftExpression) || isFpValued(be.rightExpression))
            }
            if (t == '+' || t == '-' || t == '*') {
                return isDecimalExpr(be.leftExpression) || isDecimalExpr(be.rightExpression)
            }
        }
        false
    }

    /** Translate {@code e} into the Real sort, coercing Int subexpressions via int→real. Null = skip. */
    private Object asReal(Expression e) {
        if (isSafeCall(e)) return null   // Phase 422 — its null case isn't modelled here
        if (e instanceof ConstantExpression) {
            Object v = ((ConstantExpression) e).value
            if (v instanceof BigDecimal) return session.realLit(TheoryApi.rationalOf(v))
            if (v instanceof Integer || v instanceof Long || v instanceof Short || v instanceof Byte) {
                return session.intToReal(session.intLit(((Number) v).longValue()))
            }
            return null   // Double/Float etc. are IEEE-754, not exact Real — skip
        }
        if (e instanceof VariableExpression && decimalNames.contains(((VariableExpression) e).name)) {
            // A threaded binding (e.g. `result` bound to its Real return handle, or a decimal local
            // assigned in the body) is already Real — reuse it; otherwise mint the param's constant.
            String n = ((VariableExpression) e).name
            Object bound = env.get(n)
            return bound != null ? bound : realVarFor(n)
        }
        if (e instanceof UnaryMinusExpression) {
            Object o = asReal(((UnaryMinusExpression) e).expression)
            return o == null ? null : session.neg(o)
        }
        if (e instanceof BinaryExpression) {
            String t = ((BinaryExpression) e).operation.text
            if (t == '/' || t == '+' || t == '-' || t == '*') {
                Object L = asReal(((BinaryExpression) e).leftExpression)
                Object R = asReal(((BinaryExpression) e).rightExpression)
                if (L == null || R == null) return null
                if (t == '/') {
                    // Phase 143 — exact only for a terminating divisor; Phase 529 — else the rounded quotient
                    if (!isTerminatingDivisor(((BinaryExpression) e).rightExpression)) {
                        BinaryExpression dv = (BinaryExpression) e
                        return roundedQuotient(L, R, integralOperand(dv.leftExpression) && integralOperand(dv.rightExpression),
                            numeralOperand(dv.rightExpression))
                    }
                    return session.realDiv(L, R)
                }
                if (t == '+') return session.plus(L, R)
                if (t == '-') return session.minus(L, R)
                return session.times(L, R)
            }
        }
        // Any other expression (a named int var, a[i], a method call). Translate it; coerce to Real
        // only if it isn't already Real — a decimal-element read `xs[i]` (Phase 70) is Real already, and
        // intToReal would be a sort error.
        Object h = translate(e)
        if (h == null) return null
        return session.isReal(h) ? h : session.intToReal(h)
    }

    // ==================== JSR 385 units domain — migrated to UnitsPack (Phase 188) ====================

    /** Alias a (result/local) name to the pack-domain expression it holds — gated by the checker on a
     *  pack's {@code claimsValueSource}. See {@link #sourceAliases}. */
    void registerSourceAlias(String name, Expression e) { if (name != null && e != null) sourceAliases.put(name, e) }

    /** {@link TheoryApi#sourceAlias} — the pack-facing read of the alias map. */
    @Override
    Expression sourceAlias(String name) { sourceAliases.get(name) }

    /** True iff any pack claims {@code e} as a modellable value source ({@link EncodingPack#claimsValueSource}). */
    boolean packsClaimSource(Expression e) {
        for (EncodingPack p : PackRegistry.packs()) if (p.claimsValueSource(this, e)) return true
        false
    }

    /** True iff any pack claims {@code e} as a domain value scalar classifiers must not touch
     *  ({@link EncodingPack#claimsExpression}) — static, usable from the checker's obligation collectors. */
    static boolean packsClaimExpression(Expression e) {
        for (EncodingPack p : PackRegistry.packs()) if (p.claimsExpression(e)) return true
        false
    }

    /** Phase 538 — true iff a pack knows the statement {@code e} changes nothing ({@link EncodingPack#claimsNoEffect}). */
    static boolean packsClaimNoEffect(Expression e) {
        for (EncodingPack p : PackRegistry.packs()) if (p.claimsNoEffect(e)) return true
        false
    }

    // ──────────────────────────── Phase 153 — Groovy 6 async/await ────────────────────────────
    // `async`/`await` lower (at parse time) to AsyncSupport.async(closure) / AsyncSupport.await(arg). By the time
    // the verifier runs, STC has resolved those static calls to StaticMethodCallExpression (the Phase 8a form), so
    // the recognisers below accept *either* a MethodCallExpression (class-receiver) or a StaticMethodCallExpression.

    private static final String ASYNC_SUPPORT_FQN = 'org.apache.groovy.runtime.async.AsyncSupport'

    /** The args of an AsyncSupport call, whichever AST form it took. */
    private static List<Expression> asyncCallArgs(Expression e) {
        if (e instanceof MethodCallExpression) return argList((MethodCallExpression) e)
        if (e instanceof StaticMethodCallExpression) {
            Expression a = ((StaticMethodCallExpression) e).arguments
            if (a instanceof org.codehaus.groovy.ast.expr.TupleExpression) return ((org.codehaus.groovy.ast.expr.TupleExpression) a).expressions
        }
        Collections.emptyList()
    }

    /** True when {@code e} is {@code AsyncSupport.<method>(…)} (either the class-receiver method call or the
     *  STC-resolved static-call form). */
    private static boolean isAsyncSupportCall(Expression e, String method) {
        if (e instanceof StaticMethodCallExpression) {
            StaticMethodCallExpression mc = (StaticMethodCallExpression) e
            return mc.method == method && mc.ownerType?.name == ASYNC_SUPPORT_FQN
        }
        if (e instanceof MethodCallExpression) {
            MethodCallExpression mc = (MethodCallExpression) e
            if (mc.methodAsString != method) return false
            Expression obj = mc.objectExpression
            if (obj instanceof ClassExpression) return ((ClassExpression) obj).type?.name == ASYNC_SUPPORT_FQN
            return obj != null && String.valueOf(obj.text).endsWith('AsyncSupport')
        }
        false
    }

    /** True when {@code e} is the lowered form of `async { … }` — {@code AsyncSupport.async(closure)}. */
    static boolean isAsyncCall(Expression e) {
        List<Expression> a = asyncCallArgs(e)
        return isAsyncSupportCall(e, 'async') && a.size() == 1 && a.get(0) instanceof ClosureExpression
    }

    /** The single value-expression of an `async { e }` closure (its sole expression / return), else null. A
     *  multi-statement or side-effecting body falls outside this slice and skips. */
    static Expression asyncBodyExpr(Expression e) {
        if (!isAsyncCall(e)) return null
        Statement code = ((ClosureExpression) asyncCallArgs(e).get(0)).code
        if (code instanceof BlockStatement) {
            List<Statement> ss = ((BlockStatement) code).statements
            if (ss.size() != 1) return null
            code = ss.get(0)
        }
        if (code instanceof ExpressionStatement) return ((ExpressionStatement) code).expression
        if (code instanceof ReturnStatement) return ((ReturnStatement) code).expression
        null
    }

    /** The value-expression an `await(arg)` reads out: the body of a direct `async { e }`, or the registered body
     *  of a local bound to one (`def fa = async { e }; await fa`). Null when the awaited source isn't a modellable
     *  safe async closure (a parameter Awaitable, a CompletableFuture from elsewhere, a racing combinator). */
    private Expression awaitedBody(Expression arg) {
        Expression a = arg
        while (a instanceof CastExpression) a = ((CastExpression) a).expression    // STC inserts (Object) casts
        // Phase 153 — a timeout wrapper is transparent under the *completion* assumption (the deadline is the
        // structural half we assume away, like mutual exclusion for locks): `await(task.orTimeoutMillis(ms))` /
        // `await(Awaitable.orTimeoutMillis(task, ms))` reads out the same value as `await(task)`. (The fallback
        // form `completeOnTimeoutMillis` is *not* unwrapped — value-or-fallback is genuinely nondeterministic.)
        Expression untimed = unwrapTimeout(a)
        if (untimed != null) return awaitedBody(untimed)
        if (isAsyncCall(a)) return asyncBodyExpr(a)
        if (a instanceof VariableExpression) return asyncSource.get(((VariableExpression) a).name)
        null
    }

    /** Peel a `…orTimeoutMillis(ms)` / `…orTimeout(ms, unit)` deadline wrapper to the task it guards (instance or
     *  static {@code Awaitable.orTimeout*} form), else null. */
    private static Expression unwrapTimeout(Expression e) {
        // static: Awaitable.orTimeoutMillis(task, ms) / Awaitable.orTimeout(task, ms, unit) — the task is the FIRST ARG.
        if (isAwaitableCall(e, 'orTimeoutMillis') || isAwaitableCall(e, 'orTimeout')) {
            List<Expression> a = asyncCallArgs(e)
            if (!a.isEmpty()) return a.get(0)
        }
        // instance: task.orTimeoutMillis(ms) / task.orTimeout(ms, unit) — the task is the RECEIVER (not the class,
        // which the static branch above already handled).
        if (e instanceof MethodCallExpression) {
            MethodCallExpression mc = (MethodCallExpression) e
            if ((mc.methodAsString == 'orTimeoutMillis' || mc.methodAsString == 'orTimeout') &&
                !(mc.objectExpression instanceof ClassExpression)) {
                return mc.objectExpression
            }
        }
        null
    }

    /** True when {@code e} is `await Awaitable.delay(ms)` — a non-blocking pause with no value and no state effect,
     *  a no-op for a logic proof (timing isn't modelled). */
    static boolean isAwaitDelayCall(Expression e) {
        if (!isAsyncSupportCall(e, 'await')) return false
        List<Expression> aw = asyncCallArgs(e)
        if (aw.size() != 1) return false
        Expression arg = aw.get(0)
        while (arg instanceof CastExpression) arg = ((CastExpression) arg).expression
        return isAwaitableCall(arg, 'delay')
    }

    /**
     * True when {@code e} is a {@link java.lang.invoke.VarHandle} memory fence —
     * {@code acquireFence} / {@code releaseFence} / {@code loadLoadFence} / {@code storeStoreFence} /
     * {@code fullFence} — taken as a no-op for a logic proof, the same posture as {@link #isAwaitDelayCall}.
     *
     * <p>This is not an approximation. A fence has <em>no sequential semantics whatsoever</em>: it takes no
     * arguments, returns nothing, reads and writes no state, and constrains only the <em>reordering</em> a
     * concurrent execution may exhibit — which this engine deliberately does not model (it proves the
     * thread-local half; interleavings and publication are the rungs in {@code CONCURRENCY.md}). So ignoring
     * the statement is exactly faithful to the fragment, and a body that fences reads identically with and
     * without it — which is the point: {@code SeqLock}'s fences are invisible to rung 1 and load-bearing at
     * rung 3, and that split is what makes the three-rung story real rather than decorative.
     *
     * <p>Matched by receiver simple name plus method name, like the rest of the by-name recognisers; the
     * engine never compiles against {@code java.lang.invoke}.
     */
    static boolean isMemoryFenceCall(Expression e) {
        String recv = null, m = null
        if (e instanceof StaticMethodCallExpression) {
            StaticMethodCallExpression sm = (StaticMethodCallExpression) e
            recv = sm.ownerType?.nameWithoutPackage; m = sm.method
            if (!(sm.arguments instanceof TupleExpression) ||
                !((TupleExpression) sm.arguments).expressions.isEmpty()) return false
        } else if (e instanceof MethodCallExpression) {
            MethodCallExpression mc = (MethodCallExpression) e
            if (!(mc.objectExpression instanceof ClassExpression)) return false
            recv = ((ClassExpression) mc.objectExpression).type?.nameWithoutPackage
            m = mc.methodAsString
            if (!(mc.arguments instanceof TupleExpression) ||
                !((TupleExpression) mc.arguments).expressions.isEmpty()) return false
        } else {
            return false
        }
        return recv == 'VarHandle' &&
            m in ['acquireFence', 'releaseFence', 'loadLoadFence', 'storeStoreFence', 'fullFence']
    }

    // ==================== Phase 535 — logging calls ====================
    // A call on a logger records a message and changes nothing the program can read, so it is a no-op for a logic
    // proof, like a memory fence. Unlike a fence that is a trusted fact, not a semantic one: the call runs the
    // logging implementation on the classpath, and it calls toString() on what it is handed. So the recogniser takes
    // only what can't reach the program's state that way: a logger type's own method (never one declared in this
    // compilation unit, and no class of the unit may implement a logger type), a receiver whose evaluation has no
    // effect, and arguments whose toString() is the JDK's: constants, immutable values (String, numbers, Boolean,
    // Character), a GString of those, and a logging Level constant. Anything else (an object, a Throwable, an array,
    // a Marker, a Supplier) leaves the call to the general rules, which skip it loudly. Each use is recorded in the
    // trusted ledger as an external spec.

    /** The logging APIs, by the interface or class that declares their methods. */
    static final Set<String> LOGGER_TYPES = ['org.slf4j.Logger', 'java.util.logging.Logger', 'java.lang.System$Logger',
        'org.apache.logging.log4j.Logger', 'org.apache.commons.logging.Log'] as Set<String>

    /** The methods that record a message (void on every API above). */
    static final Set<String> LOG_METHODS = ['trace', 'debug', 'info', 'warn', 'error', 'fatal',
        'severe', 'warning', 'config', 'fine', 'finer', 'finest', 'log'] as Set<String>

    /** The level checks: a boolean the configuration decides, so unknown to the proof. */
    static final Set<String> LOG_ENABLED = ['isTraceEnabled', 'isDebugEnabled', 'isInfoEnabled', 'isWarnEnabled',
        'isErrorEnabled', 'isFatalEnabled', 'isEnabled', 'isLoggable'] as Set<String>

    /** The level classes whose static constants may be passed ({@code Level.INFO}). */
    private static final Set<String> LOG_LEVEL_TYPES = ['java.util.logging.Level', 'java.lang.System$Logger$Level',
        'org.apache.logging.log4j.Level'] as Set<String>

    /** {@code 'log'} for a message call, {@code 'enabled'} for a level check, null when {@code e} isn't a logging call
     *  this recogniser takes (see above). {@code unit} is the compilation unit's module, null when unknown. */
    static String loggingCallKind(Expression e, ModuleNode unit) {
        if (!(e instanceof MethodCallExpression)) return null
        MethodCallExpression mce = (MethodCallExpression) e
        if (mce.implicitThis || mce.spreadSafe) return null
        String m = mce.methodAsString
        boolean enabled = m in LOG_ENABLED
        if (!enabled && !(m in LOG_METHODS)) return null
        String api = loggerApiOf(mce)
        if (api == null || unitImplementsLogger(unit)) return null
        if (!effectFreeReceiver(mce.objectExpression)) return null
        Expression a = mce.arguments
        List<Expression> args = a instanceof TupleExpression ? ((TupleExpression) a).expressions : [a]
        for (Expression arg : args) if (!loggableArgument(arg)) return null
        enabled ? 'enabled' : 'log'
    }

    /** Phase 535 — a statement that only logs: a logging call, or the guarded form Groovy's logging transforms write,
     *  {@code log.isInfoEnabled() ? log.info("…") : null}, whose condition is a level check (or a constant) and whose
     *  arms each log or do nothing. Taken whole it changes nothing, so no guard value is needed. */
    static boolean isLoggingStatement(Expression e, ModuleNode unit) {
        if (loggingCallKind(e, unit) != null) return true
        if (!(e instanceof TernaryExpression) || e instanceof ElvisOperatorExpression) return false
        TernaryExpression te = (TernaryExpression) e
        Expression c = te.booleanExpression.expression
        if (!(c instanceof ConstantExpression) && loggingCallKind(c, unit) != 'enabled') return false
        [te.trueExpression, te.falseExpression].every { Expression arm ->
            arm == null || arm instanceof EmptyExpression || arm instanceof ConstantExpression || loggingCallKind(arm, unit) == 'log'
        }
    }

    /** Phase 535 — {@code e} as the type checker typed it is a primitive {@code boolean}: its static type, or the
     *  return type of the method a call resolved to (a call's own {@code type} is Object). No null to coerce. */
    static boolean isPrimitiveBooleanValued(Expression e) {
        if (staticTypeOf(e)?.name == 'boolean') return true
        Object t = e instanceof MethodCallExpression ? ((MethodCallExpression) e).getNodeMetaData(
            org.codehaus.groovy.transform.stc.StaticTypesMarker.DIRECT_METHOD_CALL_TARGET) : null
        t instanceof MethodNode && ((MethodNode) t).returnType?.name == 'boolean'
    }

    /** Phase 535 — {@link #recordLoggingTrust} for each logging call in a logging statement. */
    static void recordLoggingStatementTrust(Expression e) {
        if (e instanceof MethodCallExpression) { recordLoggingTrust((MethodCallExpression) e); return }
        if (e instanceof TernaryExpression) {
            TernaryExpression te = (TernaryExpression) e
            for (Expression x : [te.booleanExpression.expression, te.trueExpression, te.falseExpression]) {
                if (x instanceof MethodCallExpression) recordLoggingTrust((MethodCallExpression) x)
            }
        }
    }

    /** The logging API a call's resolved target belongs to (else its receiver's static type's), or null. */
    static String loggerApiOf(MethodCallExpression mce) {
        Object t = mce.getNodeMetaData(org.codehaus.groovy.transform.stc.StaticTypesMarker.DIRECT_METHOD_CALL_TARGET)
        if (t instanceof MethodNode) {
            ClassNode dc = ((MethodNode) t).declaringClass
            if (dc == null || dc.isPrimaryClassNode()) return null    // a body in this unit: not a library logger
            return loggerTypeOf(dc)
        }
        loggerTypeOf(staticTypeOf(mce.objectExpression))
    }

    /** The logger type {@code t} is or implements, or null. */
    private static String loggerTypeOf(ClassNode t) {
        if (t == null) return null
        if (t.name in LOGGER_TYPES) return t.name
        for (ClassNode i : t.interfaces ?: new ClassNode[0]) { String r = loggerTypeOf(i); if (r != null) return r }
        ClassNode sup = t.superClass
        sup != null && sup.name != 'java.lang.Object' ? loggerTypeOf(sup) : null
    }

    /** True when a class of the unit is a logger: then a logger-typed receiver may dispatch to its body. */
    private static boolean unitImplementsLogger(ModuleNode unit) {
        if (unit == null) return false
        unit.classes.any { ClassNode cn -> loggerTypeOf(cn) != null }
    }

    /** A receiver whose evaluation has no effect: a name, a property chain, or no-argument calls on library classes
     *  ({@code getContext().getLog()}); a call on a class compiled here could run anything. */
    private static boolean effectFreeReceiver(Expression e) {
        if (e instanceof VariableExpression || e instanceof ClassExpression) return true
        if (e instanceof PropertyExpression) return effectFreeReceiver(((PropertyExpression) e).objectExpression)
        if (e instanceof MethodCallExpression) {
            MethodCallExpression c = (MethodCallExpression) e
            Expression a = c.arguments
            if (!(a instanceof TupleExpression) || !((TupleExpression) a).expressions.isEmpty()) return false
            Object t = c.getNodeMetaData(org.codehaus.groovy.transform.stc.StaticTypesMarker.DIRECT_METHOD_CALL_TARGET)
            if (!(t instanceof MethodNode)) return false
            ClassNode dc = ((MethodNode) t).declaringClass
            if (dc == null || dc.isPrimaryClassNode()) return false
            return c.implicitThis || effectFreeReceiver(c.objectExpression)
        }
        false
    }

    /** An argument a logger can format without running the program's code: see the section comment. */
    private static boolean loggableArgument(Expression a) {
        while (a instanceof CastExpression) a = ((CastExpression) a).expression
        if (a instanceof ConstantExpression) return true
        if (a instanceof GStringExpression) {
            GStringExpression g = (GStringExpression) a
            return g.values.every { Expression v -> loggableValue(v) }
        }
        if (a instanceof PropertyExpression && ((PropertyExpression) a).objectExpression instanceof ClassExpression &&
                ((ClassExpression) ((PropertyExpression) a).objectExpression).type?.name in LOG_LEVEL_TYPES) {
            return true                                                        // Level.INFO
        }
        loggableValue(a)
    }

    /** A value whose toString() is the JDK's own and whose evaluation has no effect: a constant, or a name or field
     *  of an immutable type. */
    private static boolean loggableValue(Expression v) {
        if (v instanceof ConstantExpression) return true
        if (!(v instanceof VariableExpression || v instanceof PropertyExpression)) return false
        if (v instanceof PropertyExpression && !effectFreeReceiver(((PropertyExpression) v).objectExpression)) return false
        ClassNode t = staticTypeOf(v)
        if (t == null) return false
        if (ClassHelper.isPrimitiveType(t)) return true
        t.name in ['java.lang.String', 'java.lang.Integer', 'java.lang.Long', 'java.lang.Short', 'java.lang.Byte',
                   'java.lang.Double', 'java.lang.Float', 'java.lang.Boolean', 'java.lang.Character',
                   'java.math.BigDecimal', 'java.math.BigInteger']
    }

    /** If {@code e} is {@code AsyncSupport.await(arg)} over a safe async source, the read-out value (its body,
     *  translated); else null (skip). Called from both the method-call and static-call dispatch paths. */
    private Object tryTranslateAwait(Expression e) {
        if (!isAsyncSupportCall(e, 'await')) return null
        List<Expression> a = asyncCallArgs(e)
        if (a.size() != 1) return null
        Expression body = awaitedBody(a.get(0))
        return body != null ? translate(body) : null
    }

    /** Alias a local to the value-expression of the `async { e }` it holds (called from the body replay when an
     *  assignment's RHS {@link #isAsyncCall}). A later `await` on the local resolves through {@link #awaitedBody}. */
    void registerAsyncSource(String name, Expression e) { if (name != null && e != null) asyncSource.put(name, e) }

    /** True when {@code e} is {@code Awaitable.all(...)} — the gather-all combinator (multi-arg `await(a,b,c)`
     *  lowers to {@code AsyncSupport.await(Awaitable.all(a,b,c))}). The racing {@code any}/{@code first}
     *  combinators are deliberately NOT recognised — their result is scheduler-dependent, not a determinate value. */
    private static boolean isAwaitableCall(Expression e, String method) {
        if (e instanceof StaticMethodCallExpression) {
            StaticMethodCallExpression mc = (StaticMethodCallExpression) e
            return mc.method == method && mc.ownerType?.name == 'groovy.concurrent.Awaitable'
        }
        if (e instanceof MethodCallExpression) {
            MethodCallExpression mc = (MethodCallExpression) e
            if (mc.methodAsString != method) return false
            Expression obj = mc.objectExpression
            if (obj instanceof ClassExpression) return ((ClassExpression) obj).type?.name == 'groovy.concurrent.Awaitable'
            return obj != null && String.valueOf(obj.text).endsWith('Awaitable')
        }
        false
    }
    private static boolean isAwaitableAllCall(Expression e) { isAwaitableCall(e, 'all') }

    /** For {@code await(Awaitable.all(t1, t2, …))} over *safe* async tasks, the value LIST {@code [body1, …]} as a
     *  synthesised {@link ListExpression} — sound because {@code all} waits for every task, so the gathered list is
     *  order-independent. Null when the await arg isn't {@code Awaitable.all} over resolvable safe async sources
     *  (a racing {@code any}/{@code first}, or a task whose body the verifier can't see) → the caller skips loudly. */
    private Expression awaitAllList(Expression rhs) {
        if (!isAsyncSupportCall(rhs, 'await')) return null
        List<Expression> aw = asyncCallArgs(rhs)
        if (aw.size() != 1) return null
        Expression arg = aw.get(0)
        while (arg instanceof CastExpression) arg = ((CastExpression) arg).expression
        if (!isAwaitableAllCall(arg)) return null
        List<Expression> bodies = new ArrayList<Expression>()
        for (Expression el : asyncCallArgs(arg)) {
            Expression b = awaitedBody(el)
            if (b == null) return null      // a non-safe element → the whole gather is out of fragment
            bodies.add(b)
        }
        return new ListExpression(bodies)
    }

    /** `r = await(t1, t2, …)`: register {@code r} as the value-list factory {@code [body1, body2, …]} so
     *  {@code r[i]} / {@code r.size()} fold (riding the Phase 38 list-factory machinery). False → loud skip. */
    boolean tryRecordAwaitAll(String name, Expression rhs) {
        Expression list = awaitAllList(rhs)
        return list != null && tryRecordFactoryAssign(name, list)
    }

    /** For {@code await(Awaitable.any(t1, …))} / {@code first(...)} over safe tasks, the Z3 terms of the task values
     *  (the possible winners), else null. The awaited result is nondeterministically ONE of these — which the
     *  scheduler picks — so it's an if/else over an unknown selector, not a skip. */
    private List<Object> awaitAnyValues(Expression e) {
        if (!isAsyncSupportCall(e, 'await')) return null
        List<Expression> aw = asyncCallArgs(e)
        if (aw.size() != 1) return null
        Expression arg = aw.get(0)
        while (arg instanceof CastExpression) arg = ((CastExpression) arg).expression
        if (!isAwaitableCall(arg, 'any') && !isAwaitableCall(arg, 'first')) return null
        List<Object> vals = new ArrayList<Object>()
        for (Expression el : asyncCallArgs(arg)) {
            Expression b = awaitedBody(el)
            if (b == null) return null
            Object t = translate(b)
            if (t == null) return null
            vals.add(t)
        }
        return vals.isEmpty() ? null : vals
    }

    private int asyncAnyCounter = 0
    /** `name = await Awaitable.any(t1, …)` (or {@code first}): bind {@code name} to a fresh value constrained to be
     *  ONE of the task values ({@code fresh == v1 ∨ fresh == v2 ∨ …}). A postcondition over {@code name} is then
     *  provable only if it holds for *every* possible winner — the racing combinator modelled as a nondeterministic
     *  choice, exactly like an if/else proving all its branches (no scheduler assumption needed). False → not an
     *  await-any/first (caller falls through). */
    boolean tryBindAwaitAny(String name, Expression rhs) {
        List<Object> vals = awaitAnyValues(rhs)
        if (vals == null) return false
        Object fresh = session.intVar(name + '#any#' + (++asyncAnyCounter))
        List<Object> disj = new ArrayList<Object>()
        for (Object v : vals) disj.add(session.eq(fresh, v))
        session.assertExpr(disj.size() == 1 ? disj.get(0) : session.or(disj))
        bind(name, fresh)
        return true
    }

    /** Phase 249 — the synthetic receiver the channel rewrite spells an ALT with:
     *  {@code $channelSelect.index(i0, i1, …)} / {@code $channelSelect.value(idx, i0, h0, i1, h1, …)}. */
    static final String CHANNEL_SELECT_MARKER = '$channelSelect'

    private int selectCounter = 0
    /**
     * Phase 249 — an ALT (`await ChannelSelect.from(a, b).select()`), desugared by the checker into the
     * choice of a READY branch and the value that branch carries: {@code r$index} binds a fresh value
     * constrained to be one of the ready branch indices (a nondeterministic choice, exactly like
     * {@link #tryBindAwaitAny}'s racing winner — the spec must hold for every branch), and
     * {@code r$value} binds the if-then-else chain over the index selecting each branch's head element.
     * The index/value correlation is exact, so a branch-wise spec (`r.index == 0 ? … : …`) proves.
     * False → not the marker shape (caller falls through).
     */
    boolean tryBindChannelSelect(String name, Expression rhs) {
        Expression r = rhs
        while (r instanceof CastExpression) r = ((CastExpression) r).expression
        if (!isChannelSelectMarker(r)) return false
        Object t = translateChannelSelect((MethodCallExpression) r)
        if (t == null) return false
        bind(name, t)
        true
    }

    static boolean isChannelSelectMarker(Expression e) {
        e instanceof MethodCallExpression && ((MethodCallExpression) e).objectExpression instanceof VariableExpression &&
            ((VariableExpression) ((MethodCallExpression) e).objectExpression).name == CHANNEL_SELECT_MARKER
    }

    /**
     * The marker calls as TERMS — reachable from {@link #translate} too, so a looping ALT's per-iteration
     * choice is modelled inside a loop body (Phase 253). {@code index(i…)}: a fresh value disjoined over the
     * branch indices. {@code ready(i, list, cursor, …)}: a fresh value disjoined over the branches whose
     * cursor is below their list's size — the branches with an element left. {@code value(idx, i, h, …)}: the
     * ite chain over the indices. {@code valueAt(idx, i, list, cursor, …)}: the ite chain over the element at
     * each branch's cursor (read as an array select, so no bounds obligation on the branches not taken).
     */
    private Object translateChannelSelect(MethodCallExpression m) {
        List<Expression> args = argList(m)
        String mm = m.methodAsString
        if (mm == 'index' || mm == 'ready') {
            Object fresh = session.intVar('select#' + (++selectCounter))
            List<Object> disj = new ArrayList<Object>()
            if (mm == 'index') {
                for (Expression a : args) {
                    Object t = translate(a)
                    if (t == null) return null
                    disj.add(session.eq(fresh, t))
                }
            } else {
                if (args.size() % 3 != 0) return null
                for (int i = 0; i < args.size(); i += 3) {
                    Object c = translate(args.get(i))
                    String list = listName(args.get(i + 1))
                    Object cur = translate(args.get(i + 2))
                    if (c == null || list == null || cur == null) return null
                    disj.add(session.and([session.eq(fresh, c), session.lt(cur, sizeOf(list))]))
                }
            }
            if (!disj.isEmpty()) session.assertExpr(disj.size() == 1 ? disj.get(0) : session.or(disj))
            return fresh
        }
        // Phase 275 — GROOVY-12324's precondition mask: guarded(i0, m0, i1, m1, …). The committed index is
        // one whose flag holds, which is the whole meaning of `select(boolean... enabled)`. Asserted as an
        // assumption because the runtime cannot return a disabled branch: with EVERY flag false it throws
        // (IllegalStateException) rather than choosing, so the continuation this models is not reached —
        // sound for the partial-correctness reading the rest of the checker takes on a throwing operation.
        if (mm == 'guarded') {
            if (args.isEmpty() || args.size() % 2 != 0) return null
            Object fresh = session.intVar('select#' + (++selectCounter))
            List<Object> disj = new ArrayList<Object>()
            for (int i = 0; i < args.size(); i += 2) {
                Object c = translate(args.get(i))
                Object flag = translateGoal(args.get(i + 1))
                if (c == null || flag == null) return null
                disj.add(session.and([session.eq(fresh, c), flag]))
            }
            session.assertExpr(disj.size() == 1 ? disj.get(0) : session.or(disj))
            return fresh
        }
        // Phase 275 — readiness AND the mask: readyGuarded(i, list, cursor, flag, …). A branch can be
        // committed only if it still has an element to give AND its precondition holds, which is what
        // `select(boolean... enabled)` means inside a loop that recomputes its flags each round.
        if (mm == 'readyGuarded') {
            if (args.isEmpty() || args.size() % 4 != 0) return null
            Object fresh = session.intVar('select#' + (++selectCounter))
            List<Object> disj = new ArrayList<Object>()
            for (int i = 0; i < args.size(); i += 4) {
                Object c = translate(args.get(i))
                String list = listName(args.get(i + 1))
                Object cur = translate(args.get(i + 2))
                Object flag = translateGoal(args.get(i + 3))
                if (c == null || list == null || cur == null || flag == null) return null
                disj.add(session.and([session.eq(fresh, c), session.lt(cur, sizeOf(list)), flag]))
            }
            session.assertExpr(disj.size() == 1 ? disj.get(0) : session.or(disj))
            return fresh
        }
        if (mm == 'value') {                 // value(idx, i0, h0, i1, h1, …)
            if (args.size() < 3 || (args.size() - 1) % 2 != 0) return null
            Object idx = translate(args.get(0))
            if (idx == null) return null
            Object v = null
            for (int i = args.size() - 2; i >= 1; i -= 2) {
                Object c = translate(args.get(i))
                Object h = translate(args.get(i + 1))
                if (c == null || h == null) return null
                v = (v == null) ? h : session.ite(session.eq(idx, c), h, v)
            }
            return v
        }
        if (mm == 'valueAny') {              // Phase 256 — valueAny(idx, i0, list0, cursor0, …): SOME remaining element of the chosen branch
            // ChannelSelect re-sends a losing branch's consumed element to the BACK of its queue, so within a
            // contended branch the order of taking is not FIFO: the value taken is an element at an index
            // ≥ the cursor (a fresh, bounded index per branch) — element-wise facts flow, positional ones do not.
            if (args.size() < 4 || (args.size() - 1) % 3 != 0) return null
            Object idx = translate(args.get(0))
            if (idx == null) return null
            Object v = null
            for (int i = args.size() - 3; i >= 1; i -= 3) {
                Object c = translate(args.get(i))
                String list = listName(args.get(i + 1))
                Object cur = translate(args.get(i + 2))
                if (c == null || list == null || cur == null) return null
                Object at = session.intVar('select#at#' + (++selectCounter))
                // The bound holds for the CHOSEN branch only: asserted unconditionally it is unsatisfiable for a
                // branch with nothing left (cursor == size) and would make the whole VC vacuous (Phase 257 find).
                session.assertExpr(session.or([session.not(session.eq(idx, c)),
                    session.and([session.ge(at, cur), session.lt(at, sizeOf(list))])]))
                Object h = session.select(arrayFor(list), at)
                v = (v == null) ? h : session.ite(session.eq(idx, c), h, v)
            }
            return v
        }
        if (mm == 'valueAt') {               // valueAt(idx, i0, list0, cursor0, i1, list1, cursor1, …)
            if (args.size() < 4 || (args.size() - 1) % 3 != 0) return null
            Object idx = translate(args.get(0))
            if (idx == null) return null
            Object v = null
            for (int i = args.size() - 3; i >= 1; i -= 3) {
                Object c = translate(args.get(i))
                String list = listName(args.get(i + 1))
                Object cur = translate(args.get(i + 2))
                if (c == null || list == null || cur == null) return null
                Object h = session.select(arrayFor(list), cur)
                v = (v == null) ? h : session.ite(session.eq(idx, c), h, v)
            }
            return v
        }
        null
    }

    private static String listName(Expression e) {
        Expression x = e
        while (x instanceof CastExpression) x = ((CastExpression) x).expression
        x instanceof VariableExpression ? ((VariableExpression) x).name : null
    }

    private int chanRecvCounter = 0
    /**
     * Phase 242 — the modular channel receive: {@code v = ch.first()} / {@code v = await ch.receive()}
     * on a channel-typed PARAMETER binds {@code v} to a fresh value carrying the channel's declared
     * element bounds — assumed here exactly as a callee's {@code @Ensures} is assumed at a call site,
     * because the producer lives in another method and its sends are checked by ITS compilation.
     * An unconstrained channel binds an unconstrained fresh value, so a postcondition stronger than
     * the contract honestly refutes instead of skipping. Bound ops (by value, shared with the
     * checker's harvest): 0 = ge, 1 = gt, 2 = le, 3 = lt, each against a long literal.
     * A bare {@code ch.receive()} without an await is an {@code Awaitable}, not a value — no bind.
     */
    boolean tryBindChannelReceive(String name, Expression rhs, Map<String, List<long[]>> recvParams) {
        if (recvParams == null || recvParams.isEmpty()) return false
        Expression r = rhs
        while (r instanceof CastExpression) r = ((CastExpression) r).expression
        boolean awaited = false
        if (isAsyncSupportCall(r, 'await')) {
            List<Expression> aw = asyncCallArgs(r)
            if (aw.size() != 1) return false
            r = aw.get(0)
            while (r instanceof CastExpression) r = ((CastExpression) r).expression
            awaited = true
        }
        if (!(r instanceof MethodCallExpression)) return false
        MethodCallExpression m = (MethodCallExpression) r
        String mm = m.methodAsString
        if (mm != 'first' && mm != 'receive') return false
        if (mm == 'receive' && !awaited) return false
        if (m.arguments instanceof ArgumentListExpression &&
            !((ArgumentListExpression) m.arguments).expressions.isEmpty()) return false
        Expression recv = m.objectExpression
        while (recv instanceof CastExpression) recv = ((CastExpression) recv).expression
        if (!(recv instanceof VariableExpression)) return false
        List<long[]> boundsList = recvParams.get(((VariableExpression) recv).name)
        if (boundsList == null) return false
        Object fresh = session.intVar(name + '#recv#' + (++chanRecvCounter))
        for (long[] b : boundsList) {
            Object lit = session.intLit(b[1])
            if (b[0] == 0L) session.assertExpr(session.ge(fresh, lit))
            else if (b[0] == 1L) session.assertExpr(session.gt(fresh, lit))
            else if (b[0] == 2L) session.assertExpr(session.le(fresh, lit))
            else session.assertExpr(session.lt(fresh, lit))
        }
        bind(name, fresh)
        return true
    }


    private Object translateBinary(BinaryExpression be) {
        // Phase 8a — normalise-then-SMT: fold a closed numeric subexpression to a
        // literal before encoding. This dissolves the NIA opt-out for *constant*
        // products (e.g. `(2 + 2) * (2 + 2)`), which would otherwise be skipped.
        // Reuses Groovy's own constant folder, so the arithmetic semantics match.
        Object folded = tryFoldConstant(be)
        if (folded != null) return folded

        int op = be.operation.type

        // Phase 89 — reference identity `a === b` / `a !== b` between object references → identity
        // equality on their object ids (not a value comparison). Falls through if either side isn't
        // an object parameter (so `===` outside this fragment still skips loudly).
        if (be.operation.text == '===' || be.operation.text == '!==') {
            Object idEq = refIdentityEq(be.leftExpression, be.rightExpression)
            if (idEq != null) return be.operation.text == '===' ? idEq : session.not(idEq)
            // Phase 404 — two array names: one name is one array; two are two only where the method takes them so
            if (be.leftExpression instanceof VariableExpression && be.rightExpression instanceof VariableExpression) {
                String ln = ((VariableExpression) be.leftExpression).name, rn = ((VariableExpression) be.rightExpression).name
                if (isArrayTyped(ln) && isArrayTyped(rn)) {
                    Boolean same = ln == rn ? Boolean.TRUE : arraysApart.call(ln, rn) ? Boolean.FALSE : null
                    if (same == null) return null
                    return session.boolLit(be.operation.text == '===' ? same : !same)
                }
            }
        }

        // Phase 238 — `x instanceof T` (and `x !instanceof T`). The type test itself stays outside
        // the fragment (no heap typing), but it is never true of null — a JVM guarantee, not a
        // heuristic. Encode the test as a FRESH unconstrained boolean plus the one-directional axiom
        // `b ⟹ x != null`: sound in every polarity with no polarity analysis — a negative occurrence
        // asserts ¬b, which says nothing about x (right: a failed type test doesn't imply null),
        // while a positive occurrence (an if-guard, a Phase 233 early-exit continuation, the left
        // conjunct of a short-circuit) yields exactly the null fact, tied to the same nullity oracle
        // the deref obligation asserts against. Side benefit: a compound condition containing
        // instanceof no longer fails translation wholesale — the other conjuncts keep contributing.
        // A non-variable LHS gets the free boolean with no axiom (nothing learned, nothing wrong).
        if (op == Types.KEYWORD_INSTANCEOF || op == Types.COMPARE_NOT_INSTANCEOF) {
            Object b = session.boolVar('instanceof$' + (instanceofCounter++))
            if (be.leftExpression instanceof VariableExpression) {
                Object isNull = nullityOf(((VariableExpression) be.leftExpression).name)
                session.assertExpr(session.implies(b, session.not(isNull)))
            }
            return op == Types.KEYWORD_INSTANCEOF ? b : session.not(b)
        }

        // Phase 81 — component-wise tuple/list equality: `t1 == t2` (or `==` a tuple/list literal) folds to
        // the conjunction of pairwise component equalities (same arity); `!=` is its negation. Preempts the
        // scalar paths below, which would skip on a tuple operand. Only fires when both sides are products.
        if (op == Types.COMPARE_EQUAL || op == Types.COMPARE_NOT_EQUAL) {
            Object te = translateTupleEquality(be, op == Types.COMPARE_EQUAL)
            if (te != null) return te
            // … and a whole-list `xs == [a, b, c]` where xs is a sized list-local (size oracle + contents
            // array) and the other side is a list literal: size-equality ∧ element-wise equality.
            Object le = translateListLiteralEquality(be, op == Types.COMPARE_EQUAL)
            if (le != null) return le
        }

        // Phase 133 — an arithmetic operator on a carrier (record / wrapper) operand has no numeric meaning
        // in the encoder (Groovy dispatches `a + b` to `a.plus(b)`, etc.). Skip gracefully rather than feed a
        // datatype term into the numeric path below, which would cast it to an arithmetic term and crash.
        // (Routing the operator to its carrier method — so `a + b` verifies via the method's contract — is a
        // future slice; for now an operator-on-carrier is an honest out-of-fragment skip.)
        if ((op == Types.PLUS || op == Types.MINUS || op == Types.MULTIPLY || op == Types.DIVIDE) &&
            (carrierTypeOf(be.leftExpression) != null || carrierTypeOf(be.rightExpression) != null)) {
            return null
        }

        // Array subscript a[i] -> (select a i). The element value, modelled under
        // Z3's array theory (Phase 6). Recorded as a trigger when inside a quantifier.
        // The base is a named array a, or old.a (the entry-snapshot array, keyed old$a).
        if (op == Types.LEFT_SQUARE_BRACKET) {
            // Phase 529 — a String's subscript is the one-character String at i, counting from the end for a negative i
            // (`'ab'[-1]` is 'b', measured); it was read as an unrelated Int array's element of the same name
            Object strAt = stringSubscript(be)
            if (strAt != null) return strAt
            // Phase 38 — `[a, b, c][i]` / `Map.of(k, v)[k']` / `[k:v][k']`: factory receiver
            // peephole-folds to the i-th element (for constant i) or an ite-chain over entries.
            // For an EMPTY list factory ({@code positive = []}) with a symbolic index — common
            // in invariants over a list local that's being filled — the fold returns null and we
            // fall through to the regular array-handle path below, which gets the right element
            // sort from {@code listElementTypes} (so {@code result[k].startsWith(p)} works for
            // a {@code List<String> result = []}).
            FactoryContainer factoryL = factoryContainerFor(be.leftExpression)
            if (factoryL != null) {
                if (factoryL.kind == 'list') {
                    Object foldedList = foldFactoryListIndex(factoryL.args, be.rightExpression)
                    if (foldedList != null) return foldedList
                    // fall through to arrayHandleFor for the empty-factory case.
                } else if (factoryL.kind == 'map') {
                    return foldFactoryMapLookup(factoryL, be.rightExpression)
                }
            }
            // Phase 80/82 — t[k] (constant k) on a (possibly nested) tuple parameter → the slot's typed entity.
            if (be.rightExpression instanceof ConstantExpression &&
                ((ConstantExpression) be.rightExpression).value instanceof Integer) {
                Object te = tupleParamSlot(be.leftExpression,
                                           (Integer) ((ConstantExpression) be.rightExpression).value)
                if (te != null) return te
            }
            // m[k] over a map reads its value array (key in map's key sort); a[i] over an array
            // or list reads its contents (index in Int). Phase 27: route map keys through the
            // declared key sort so a Map<String, Integer> can do m["admin"] cleanly.
            // Phase 38c — unwrap a transparent immutability wrapper on the receiver so
            // {@code Collections.unmodifiableList(xs)[i]} resolves to {@code xs[i]}.
            Expression bracketRecv = unwrapImmutableWrap(be.leftExpression)
            String mlog = mapLogicalFor(bracketRecv)
            Object arr = mlog != null ? mapValsFor(mlog) : arrayHandleFor(bracketRecv)
            if (arr == null) return null
            Object idx
            if (mlog != null) {
                ClassNode[] pair = mapTypes.get(mlog)
                Object kSort = sortFor(pair != null ? pair[0] : null)
                idx = translateInSort(be.rightExpression, kSort)
            } else {
                // Phase 369 — `xs[-1]` is the last element
                String ra = receiverFieldArray(bracketRecv)   // Phase 413 — `h.arr[-1]` counts from the end too
                idx = bracketRecv instanceof VariableExpression ?
                    indexTerm(((VariableExpression) bracketRecv).name, be.rightExpression) :
                    ra != null ? indexTerm(ra, be.rightExpression) : translate(be.rightExpression)
            }
            if (idx == null) return null
            Object sel = session.select(arr, idx)
            if (triggerSink != null) triggerSink.add(sel)
            return sel
        }

        // Set membership: `x in s` / `x !in s` over a known set-typed receiver. Lowers to the
        // characteristic-array query (select s x) == 1, riding Z3's array theory — so an add
        // (a store) is related to a later membership read for free. The element is translated in
        // the receiver's element sort (Phase 27 — Int by default, String/Enum when typed).
        String sym = be.operation.text
        if (sym == 'in' || sym == '!in') {
            // `x in s` (set membership) or `k in m` (map key membership — same as m.containsKey(k)).
            // Phase 38c — unwrap a transparent immutability wrapper on the receiver so
            // {@code x in Collections.unmodifiableList(xs)} resolves to {@code x in xs}.
            Expression inRecv = unwrapImmutableWrap(be.rightExpression)
            String setKey = setKeyFor(inRecv)
            String mapLog = setKey == null ? mapLogicalFor(inRecv) : null
            if (setKey != null || mapLog != null) {
                Object elemSort = setKey != null ? setKeySortForKey(setKey) :
                                  sortFor(mapTypes.get(mapLog) != null ? mapTypes.get(mapLog)[0] : null)
                Object elem = translateInSort(be.leftExpression, elemSort)
                if (elem == null) return null
                Object setH = setKey != null ? setFor(setKey) : mapKeysFor(mapLog)
                Object mem = member(setH, elem)
                return sym == 'in' ? mem : session.not(mem)
            }
            // Phase 33 — `x in (a + b)` / `x !in (a + b)` / `x in a.intersect(b)`: the lazy
            // union/intersection lowering applied to the membership operator. Mirror of the
            // (s + t).contains(x) path in translateMethodCall.
            SetBinop binop = setBinopFor(inRecv)
            if (binop != null) {
                Object elem = translateInSort(be.leftExpression, binop.elemSort)
                if (elem == null) return null
                Object lMem = member(setFor(binop.leftKey), elem)
                Object rMem = member(setFor(binop.rightKey), elem)
                Object mem = setCombineMembership(binop.kind, lMem, rMem)
                return sym == 'in' ? mem : session.not(mem)
            }
            // Phase 36 — `x in m[k]` over a known Map<K, Set<V>>: lower to membership in the inner
            // set (an SMT array term, never minted as a named handle).
            NestedSetReceiver nr = nestedSetReceiverFor(inRecv)
            if (nr != null) {
                Object elem = translateInSort(be.leftExpression, nr.innerElemSort)
                if (elem == null) return null
                Object mem = member(nr.innerSet, elem)
                return sym == 'in' ? mem : session.not(mem)
            }
            // Phase 38 — `x in [a, b, c]` / `x in List.of(…)` / `x in [k: v]`: peephole disjunction
            // over the recognised factory's elements (or keys, for map factories — matching the
            // Groovy `in` semantics: `k in m` tests key membership, mirror of containsKey).
            FactoryContainer factoryR = factoryContainerFor(inRecv)
            if (factoryR != null) {
                List<Expression> probe = (factoryR.kind == 'map') ? factoryR.keys : factoryR.args
                Object disj = foldContainsDisjunction(be.leftExpression, probe)
                if (disj == null) return null
                return sym == 'in' ? disj : session.not(disj)
            }
            // Phase 99 — `i in lo..hi` (integer range → bounds) / `s in 'A'..'Z'` (char range → regex class).
            Object rangeMem = translateIntRangeContains(inRecv, be.leftExpression)
            if (rangeMem == null) rangeMem = translateStringRangeContains(inRecv, be.leftExpression)
            if (rangeMem != null) return sym == 'in' ? rangeMem : session.not(rangeMem)
            // Phase 513 — `v in xs` for a list or an array is `xs.isCase(v)`: its `contains(v)` (Phases 492, 511), and on a
            // null one whether `v` is null (measured, Groovy 6.0.0: `null in xs` holds for a null list, `1 in xs` doesn't)
            if (inRecv instanceof VariableExpression) {
                String ln = ((VariableExpression) inRecv).name
                if (isListTyped(ln) || declaredTypeOf(ln)?.isArray()) {
                    Token eq = Token.newSymbol(Types.COMPARE_EQUAL, -1, -1)
                    MethodCallExpression contains = new MethodCallExpression(inRecv, 'contains', new ArgumentListExpression(be.leftExpression))
                    contains.implicitThis = false
                    Object mem = translate(new TernaryExpression(new BooleanExpression(new BinaryExpression(inRecv, eq, ConstantExpression.NULL)),
                        new BinaryExpression(be.leftExpression, eq, ConstantExpression.NULL), contains))
                    if (mem == null) return null
                    return sym == 'in' ? mem : session.not(mem)
                }
            }
        }

        // Phase 486 — a number map's read compares as Groovy compares a null: below every number, equal only to null
        // (measured on Groovy 6.0.0: `null < 3`, `null <= 3`, `null != 3` and `null == null` hold; `null > 3`, `null >= 3`,
        // `null == 3` and `3 < null` don't). So `@Requires({ m.get('x') == 3 })` or `m.x >= 5` makes the value non-null,
        // and `m[k] < 1000` doesn't — the body's unboxing of it then has its obligation met, or not. Phase 488 — so does a
        // parameter's or a field's list or array element of a boxed number, in a quantifier too (`xs.every { it >= 0 }`),
        // in an assumed @Requires. Phase 492 — any list's or reference array's element, in a goal too
        if (op in [Types.COMPARE_EQUAL, Types.COMPARE_NOT_EQUAL, Types.COMPARE_LESS_THAN, Types.COMPARE_LESS_THAN_EQUAL,
                   Types.COMPARE_GREATER_THAN, Types.COMPARE_GREATER_THAN_EQUAL] && !literalEqInProgress.contains(be) &&
            !isNullLiteral(be.leftExpression) && !isNullLiteral(be.rightExpression) &&   // `m.get(k) == null` is Phase 483's
            !mentionsOld(be)) {   // a snapshot's reads (no value-null flags), as before
            // a map's in a quantifier, as before
            Object ln = (quantDepth == 0 ? numberMapReadNullity(be.leftExpression) : null) ?:
                elementReadNullity(be.leftExpression)
            Object rn = (quantDepth == 0 ? numberMapReadNullity(be.rightExpression) : null) ?:
                elementReadNullity(be.rightExpression)
            // Phase 492 — the other side's own nullity: a nullable `v`'s (`Collections.fill(xs, v)`'s `it == obj` made
            // every element non-null), a literal's or a primitive's false
            if (ln != null || rn != null) {
                ln = ln ?: otherSideNullity(be.leftExpression); rn = rn ?: otherSideNullity(be.rightExpression)
            }
            if (ln != null && rn != null) {
                Object core
                literalEqInProgress.add(be)
                try { core = translate(be) } finally { literalEqInProgress.remove(be) }
                if (core == null) return null
                Object either = session.or([ln, rn])
                switch (op) {
                    case Types.COMPARE_EQUAL:              return session.ite(either, session.and([ln, rn]), core)
                    case Types.COMPARE_NOT_EQUAL:          return session.not(session.ite(either, session.and([ln, rn]), session.not(core)))
                    case Types.COMPARE_LESS_THAN:          return session.ite(either, session.and([ln, session.not(rn)]), core)
                    case Types.COMPARE_LESS_THAN_EQUAL:    return session.ite(either, ln, core)
                    case Types.COMPARE_GREATER_THAN:       return session.ite(either, session.and([rn, session.not(ln)]), core)
                    default:                               return session.ite(either, rn, core)
                }
            }
        }

        // Phase 524 — values of two enum types (`C.L` and `D.L`, one simple name) are never equal, as Groovy's `==` is
        // their equals: only two nulls are (a constant is none). Before their two sorts meet in one comparison
        if ((op == Types.COMPARE_EQUAL || op == Types.COMPARE_NOT_EQUAL) && !literalEqInProgress.contains(be)) {
            ClassNode lt = enumTypeOfExpr(be.leftExpression), rt = enumTypeOfExpr(be.rightExpression)
            if (lt != null && rt != null && enumSortName(lt) != enumSortName(rt)) {
                Object ln = isEnumConstant(be.leftExpression) ? session.boolLit(false) : nullityOfExpr(be.leftExpression)
                Object rn = isEnumConstant(be.rightExpression) ? session.boolLit(false) : nullityOfExpr(be.rightExpression)
                if (ln != null && rn != null) {
                    Object eq = session.and([ln, rn])
                    return op == Types.COMPARE_EQUAL ? eq : session.not(eq)
                }
            }
        }

        // Phase 445 — a String equal to a String literal isn't null (`null == 'ab'` is false, `null != 'ab'` true): the
        // comparison carries the other side's nullity, so `@Requires({ xs[0] == 'ab' })` makes `xs[0]` non-null —
        if ((op == Types.COMPARE_EQUAL || op == Types.COMPARE_NOT_EQUAL) && !literalEqInProgress.contains(be)) {
            Expression other = isNonNullStringLiteral(be.rightExpression) ? be.leftExpression :
                               isNonNullStringLiteral(be.leftExpression) ? be.rightExpression : null
            // an element or a parameter: names whose nullity a contract states. A computed value's (`result` of
            // `s.reverse()`) isn't tied to its value, and would make `result == 'cba'` unprovable
            boolean stated = indexedAccessTarget(other) != null || (other instanceof VariableExpression &&
                vcMethod?.parameters?.any { it.name == ((VariableExpression) other).name }) ||
                receiverRefFieldKey(other) != null   // Phase 526 — a receiver's field: its flag is a contract's to state
            // Phase 487 — and a list's or a boxed array's element equal to a number literal (`null == 7` is false), so
            // `xs[1] == 7` makes it non-null; a map's read is Phase 486's. A parameter's or a field's only: a computed
            // list's flags (a channel's `toList()`, `result`) aren't tied to what was put in it
            Expression num = isNumberLiteral(be.rightExpression) ? be.leftExpression :
                             isNumberLiteral(be.leftExpression) ? be.rightExpression : null
            IndexedNullTarget nt = num != null ? indexedAccessTarget(num) : null
            if (other == null && nt != null && hasElementNullity(nt.containerName) && !isMapName(nt.containerName) &&
                boxedElementFormal(nt.containerName)) {
                other = num
                stated = true
            }
            // Phase 516 — an enum parameter equal to its constant isn't null (`null == L.Low` is false): beside a null-aware
            // `a == b` (Phase 515), a null enum's value would otherwise equal a constant there and not here
            if (other == null) {
                Expression en = isEnumConstant(be.rightExpression) ? be.leftExpression :
                                isEnumConstant(be.leftExpression) ? be.rightExpression : null
                if (isEnumParam(en)) { other = en; stated = true }
            }
            if (other != null && stated && (other.is(num) || isStringReceiver(other) || isEnumParam(other))) {
                Object nul = nullityOfExpr(other)
                if (nul != null) {
                    Object core
                    literalEqInProgress.add(be)
                    try { core = translate(be) } finally { literalEqInProgress.remove(be) }
                    if (core == null) return null
                    return op == Types.COMPARE_EQUAL ? session.and([session.not(nul), core]) : session.or([nul, core])
                }
            }
        }

        // Phase 515 — two reference parameters compare as Groovy compares a null: equal only to a null (`null == null`
        // holds, `null == ''` doesn't), so `s == t && s != null` makes `t` non-null. A null's value is free, and on values
        // alone two nulls could differ. A literal's side is Phase 445's, an element's Phase 492's
        if ((op == Types.COMPARE_EQUAL || op == Types.COMPARE_NOT_EQUAL) && !literalEqInProgress.contains(be) &&
            isReferenceParam(be.leftExpression) && isReferenceParam(be.rightExpression)) {
            Object ln = nullityOfExpr(be.leftExpression), rn = nullityOfExpr(be.rightExpression)
            if (ln != null && rn != null) {
                Object core
                literalEqInProgress.add(be)
                try { core = translate(be) } finally { literalEqInProgress.remove(be) }
                if (core == null) return null
                Object valueEq = op == Types.COMPARE_EQUAL ? core : session.not(core)
                // two nulls are one value, so a read keyed by either (`m[s]`, `m[t]`) reads the same entry
                session.assertDomainFact(session.implies(session.and([ln, rn]), valueEq))
                Object eq = session.ite(session.or([ln, rn]), session.and([ln, rn]), valueEq)
                return op == Types.COMPARE_EQUAL ? eq : session.not(eq)
            }
        }

        // Nullity: x == null / x != null, before we try to translate `null`.
        if (op == Types.COMPARE_EQUAL || op == Types.COMPARE_NOT_EQUAL) {
            VariableExpression ref = nullComparisonTarget(be)
            if (ref != null) {
                // Phase 495 — by its declaration, a primitive is never null (a spec's `value == null` at `c.send(i)` with an
                // int i read a free flag), or a rewrite's own (the channel engine's `i$a1`, Phase 491). Not a contract's
                // bare name looked up in the method (a callee's `result == null`, assumed at its call, read the caller's
                // int result, and contradicted itself)
                org.codehaus.groovy.ast.Variable av = ref.accessedVariable
                ClassNode rt = av != null ? (av.originType ?: av.type) : ref.originType
                Object isNull = rt != null && ClassHelper.isPrimitiveType(rt) ? session.boolLit(false) : nullityOf(ref.name)
                return op == Types.COMPARE_EQUAL ? isNull : session.not(isNull)
            }
            // Phase 522 — `b.level == null` for a receiver's enum field: its flag, `b$level`, which the receiver's invariant
            // states (`level != null`, Phase 496) and the domain closure ties to its value; Phase 526 — any reference field's
            Expression rf = isNullLiteral(be.rightExpression) ? be.leftExpression : isNullLiteral(be.leftExpression) ? be.rightExpression : null
            String fname = receiverRefFieldKey(rf)
            if (fname != null) {
                Object isNull = nullityOf(fname)
                return op == Types.COMPARE_EQUAL ? isNull : session.not(isNull)
            }
            // Phase 423 — `xs?.isEmpty() == null`: the safe call's own nullity (null couldn't be translated)
            Expression other = isNullLiteral(be.rightExpression) ? be.leftExpression :
                               isNullLiteral(be.leftExpression) ? be.rightExpression : null
            Object otherNull = other != null && isSafeCall(other) ? nullityOfExpr(other) : null
            if (otherNull != null) return op == Types.COMPARE_EQUAL ? otherNull : session.not(otherNull)
            // Phase 413 — `h.arr == null` / `!= null` for a modelled receiver array
            String nra = isNullLiteral(be.rightExpression) ? receiverFieldArray(be.leftExpression) :
                         isNullLiteral(be.leftExpression) ? receiverFieldArray(be.rightExpression) : null
            if (nra != null) {
                Object isNull = nullityOf(nra)
                return op == Types.COMPARE_EQUAL ? isNull : session.not(isNull)
            }
            // Phase 37 — xs[i] == null / xs.get(i) == null and their `!=` mirrors: lower to the
            // per-element nullity oracle. Lets a @Requires({ xs[i] != null }) constrain the same
            // flag the implicit deref obligation later asserts the negation of.
            // Phase 483 — a map's read: its key's presence and value-null flag
            if (other != null) {
                IndexedNullTarget mt = indexedAccessTarget(mapPropertySubscript(other))
                if (mt != null && isMapName(mt.containerName)) {
                    Object nul = nullityOfExpr(other)
                    if (nul != null) return op == Types.COMPARE_EQUAL ? nul : session.not(nul)
                }
            }
            // Phase 482 — a list's or an array's only: a map's `m.get(1) != null` read flags `m.put(1, null)` never
            // cleared, and a String key's crashed the method's checks
            IndexedNullTarget ind = indexedNullComparisonTarget(be)
            if (ind != null && hasElementNullity(ind.containerName)) {
                Object idxH = translate(ind.indexExpr)
                if (idxH != null) {
                    Object flag = session.select(elementNullityFor(ind.containerName), idxH)
                    Object isNull = session.eq(flag, session.intLit(1L))
                    return op == Types.COMPARE_EQUAL ? isNull : session.not(isNull)
                }
            }
            // Phase 495 — any other value of known nullity (`null == null`, a spec's `value == null` at `c.send(null)`)
            Object known = other != null && !(other instanceof VariableExpression) ? nullityOfExpr(other) : null
            if (known != null) return op == Types.COMPARE_EQUAL ? known : session.not(known)
        }

        // EncodingPack binary hook (Phase 188) — the domain-comparison slot. E.g. UnitsPack models
        // quantity-to-quantity `==`/`!=` here (dimension decides feasibility, SI magnitude settles the
        // value; a side unmodellable falls through to the loud skip exactly as before).
        for (EncodingPack pk : PackRegistry.packs()) {
            explainPackName = pk.name()
            try {
                Object pb = pk.translateBinary(this, be, op)
                if (!NO_MATCH.is(pb)) return pb
            } finally { explainPackName = null }
        }

        // Phase 47 — String concatenation via the {@code +} operator. When both operands are
        // String-typed, translate each in the String sort and dispatch to {@code stringConcat}
        // rather than the integer {@code plus}. The {@link #isStringReceiver} helper recognises
        // String literals, String parameters, and {@code xs[i]} on a {@code List<String>}.
        if (op == Types.PLUS && isStringReceiver(be.leftExpression) && isStringReceiver(be.rightExpression)) {
            Object strSort = session.declareSort('String')
            Object lH = translateInSort(be.leftExpression, strSort)
            Object rH = translateInSort(be.rightExpression, strSort)
            if (lH != null && rH != null) return session.stringConcat(lH, rH)
        }

        // Phase 47j — Groovy's match operator `s ==~ regex` is a whole-string match, semantically exactly
        // `s.matches(regex)`. Route it to the same `str.in_re` lowering: a String left and a regex literal
        // the inline parser handles. (`=~`, the *find* operator, returns a Matcher and stays out.)
        if (op == Types.MATCH_REGEX) {
            Object strSort = session.declareSort('String')
            return regexMatch(translateInSort(be.leftExpression, strSort), be.rightExpression, be.leftExpression)
        }

        // Phase 61 — BigDecimal arithmetic & comparison via Z3's exact Real sort. Fires when an
        // operand is a decimal (literal or BigDecimal-typed name) or the operator is `/` (Groovy's
        // `/` on integers is BigDecimal division: 5 / 2 == 2.5). Int operands are coerced via
        // int→real; the `b != 0` divide obligation is still collected as a DivideSite. Anything that
        // can't be lowered to Real returns null (loud skip) rather than the integer path.
        boolean cmpOp = (op == Types.COMPARE_EQUAL || op == Types.COMPARE_NOT_EQUAL ||
                         op == Types.COMPARE_LESS_THAN || op == Types.COMPARE_LESS_THAN_EQUAL ||
                         op == Types.COMPARE_GREATER_THAN || op == Types.COMPARE_GREATER_THAN_EQUAL)
        boolean decimalCmp = cmpOp && (isDecimalExpr(be.leftExpression) || isDecimalExpr(be.rightExpression))
        if (isDecimalExpr(be) || decimalCmp) {
            Object dl = asReal(be.leftExpression)
            Object dr = asReal(be.rightExpression)
            if (dl == null || dr == null) return null
            if (decimalCmp) {
                switch (op) {
                    case Types.COMPARE_EQUAL:              return session.eq(dl, dr)
                    case Types.COMPARE_NOT_EQUAL:          return session.not(session.eq(dl, dr))
                    case Types.COMPARE_LESS_THAN:          return session.lt(dl, dr)
                    case Types.COMPARE_LESS_THAN_EQUAL:    return session.le(dl, dr)
                    case Types.COMPARE_GREATER_THAN:       return session.gt(dl, dr)
                    case Types.COMPARE_GREATER_THAN_EQUAL: return session.ge(dl, dr)
                }
            }
            switch (be.operation.text) {
                case '/':
                    // Phase 143 — exact Real division only for a terminating divisor; Phase 529 — else Groovy's rounded
                    // quotient. One home for it, asReal's: this arm had its own copy, which no shape in the corpus reached
                    return asReal(be)
                case '+': return session.plus(dl, dr)
                case '-': return session.minus(dl, dr)
                case '*': return session.times(dl, dr)
            }
            return null
        }
        // Phase 67 — a decimal operand on an operator the Real path doesn't model (notably `%`, whose
        // BigDecimal remainder Z3's real theory has no clean primitive for): skip loudly rather than
        // fall through to the integer path below, which would translate the decimals as meaningless
        // int shadows (a spurious divide-by-zero / wrong remainder).
        if (isDecimalExpr(be.leftExpression) || isDecimalExpr(be.rightExpression)) return null

        // Phase 73 — IEEE-754 floating point: double/float arithmetic and comparison via Z3's FP theory.
        // Fires when an operand is FP (a double/float name or a Double/Float literal). Comparisons use
        // IEEE semantics (`==` is fp.eq, so NaN != NaN); arithmetic rounds RNE. Anything not purely FP
        // (e.g. an int operand) returns null → loud skip.
        boolean fpCmp = cmpOp && (isFpValued(be.leftExpression) || isFpValued(be.rightExpression))
        if (isFpValued(be) || fpCmp) {
            if (fpCmp) {
                Object fl = asFp(be.leftExpression), fr = asFp(be.rightExpression)
                if (fl == null || fr == null) return null
                switch (op) {
                    case Types.COMPARE_EQUAL:              return session.fpEq(fl, fr)
                    case Types.COMPARE_NOT_EQUAL:          return session.not(session.fpEq(fl, fr))
                    case Types.COMPARE_LESS_THAN:          return session.fpLt(fl, fr)
                    case Types.COMPARE_LESS_THAN_EQUAL:    return session.fpLeq(fl, fr)
                    case Types.COMPARE_GREATER_THAN:       return session.fpGt(fl, fr)
                    case Types.COMPARE_GREATER_THAN_EQUAL: return session.fpGeq(fl, fr)
                }
            }
            return asFp(be)   // arithmetic (or null → skip)
        }

        // Phase 323 — `xs + 1` (append), `xs - ys`, `xs * 2` (repeat), `xs << x` on a named list are list operations,
        // not arithmetic: translating the list as an Int shadow left the result unconstrained, and `return xs + 1`
        // was "refuted" on inputs where it holds. The modelled list forms (tryRecordListDerivedAssign) don't come
        // through here, so the rest skip loudly.
        if ((op == Types.PLUS || op == Types.MINUS || op == Types.MULTIPLY || op == Types.LEFT_SHIFT) &&
                (isNamedListOperand(be.leftExpression) || isNamedListOperand(be.rightExpression))) return null

        boolean logical = op == Types.LOGICAL_AND || op == Types.LOGICAL_OR
        // Phase 422 — a safe call's truth is false on a null receiver (its value's null case is unconstrained)
        Object L = logical && isSafeCall(be.leftExpression) ? truthy(be.leftExpression, null) : translate(be.leftExpression)
        Object R
        if (op == Types.LOGICAL_AND) {
            // Phase 380 — `A && B` means B only where A holds: A's simple lower bounds (`0 <= i`) fold B's ranges
            // (`(0..i).every { … }` ascends there), sparing the solver their direction test
            Map<String, Long> prevGuards = new HashMap<String, Long>(guardLowerBounds)
            Set<String> prevOrdered = new HashSet<String>(guardOrdered)
            collectLowerBounds(be.leftExpression, guardLowerBounds, guardOrdered)
            // and through an order between names: `0 <= m && m <= k` bounds k below by 0 too
            boolean grew = true
            for (int round = 0; grew && round < 8; round++) {
                grew = false
                for (String pair : guardOrdered) {
                    String[] xy = pair.split(' <= ')
                    if (xy.length != 2) continue
                    Long lx = guardLowerBounds.get(xy[0])
                    if (lx != null && xy[1] ==~ /[A-Za-z_][A-Za-z_0-9]*/ && (guardLowerBounds.get(xy[1]) == null || guardLowerBounds.get(xy[1]) < lx)) {
                        guardLowerBounds.put(xy[1], lx); grew = true
                    }
                }
            }
            try { R = isSafeCall(be.rightExpression) ? truthy(be.rightExpression, null) : translate(be.rightExpression) } finally {
                guardLowerBounds.clear(); guardLowerBounds.putAll(prevGuards)
                guardOrdered.clear(); guardOrdered.addAll(prevOrdered)
            }
        } else {
            R = logical && isSafeCall(be.rightExpression) ? truthy(be.rightExpression, null) : translate(be.rightExpression)
        }
        if (L == null || R == null) return null
        // Phase 423 — Groovy's `==` on a null: only a null equals it (`null == false` is false, `null != true` true,
        // measured). A boolean's, string's or decimal's null case is an unconstrained value, so equality reads the
        // nullities first; an integer's is a sentinel no number in range equals, which needs nothing more.
        if ((op == Types.COMPARE_EQUAL || op == Types.COMPARE_NOT_EQUAL) && !(session.isInt(L) && session.isInt(R))) {
            Object ln = valueNullity(be.leftExpression), rn = valueNullity(be.rightExpression)
            if (ln != null || rn != null) {
                Object f = session.boolLit(false)
                ln = ln ?: f; rn = rn ?: f
                Object same = session.ite(session.or([ln, rn]), session.and([ln, rn]), session.eq(L, R))
                return op == Types.COMPARE_EQUAL ? same : session.not(same)
            }
        }
        // Phase 129 — a String/sequence operand reached the arithmetic/comparison dispatch, which is typed for
        // the Int sort and would throw (an {@code ArithExpr} cast in {@code plus}, or a sort-mismatch in
        // {@code mkEq}). The static {@link #isStringReceiver} route above only fires when both operand
        // *expressions* are statically recognisable as String, so two shapes slip past it: a combiner's
        // `a + b` inlined at a fold site (formals bound to seq handles, their types invisible here), and a
        // String-returning call whose result was modelled as a generic Int handle then compared to a String.
        // Decide by the translated operand *sort* instead: `+` on two sequences is concatenation (the genuine
        // string concat the inline intended); a lone sequence operand against a non-sequence has no fragment
        // meaning — skip loudly rather than crash. Two sequences under `==`/`!=` fall through to the
        // sort-polymorphic {@code eq}/{@code ne} in the switch below (this is how the string-law examples run).
        if (op == Types.PLUS && session.isSeq(L) && session.isSeq(R)) return session.stringConcat(L, R)
        if (session.isSeq(L) != session.isSeq(R)) return null
        // Phase 48 — operator-text dispatch for {@code /} and {@code %}: Groovy's parser
        // assigns {@code %} a token outside {@code Types.MOD} (same caveat ObligationCollector
        // notes), so {@code op.text} is the robust key. Used for both div and mod for parity
        // with the existing divide-site collection logic.
        String opText = be.operation.text
        if (opText == '/' || opText == '\\') {
            // Groovy's `/` on integers is *BigDecimal* division (5 / 2 == 2.5G), not integer
            // division — outside the integer fragment, so skip loudly. Genuine integer division is
            // `a.intdiv(b)` (translateMethodCall) or `(int)(a / b)` (the CastExpression handler).
            // The `b != 0` safety obligation is still collected as a DivideSite.
            return null
        }
        if (opText == '%') {
            // Groovy's `%` operator is the truncated, sign-of-dividend remainder (-5 % 2 == -1),
            // i.e. `a.remainder(b)` — NOT the non-negative `a.mod(b)`.
            return session.intRem(L, R)
        }
        if (opText == '==>') {
            // Groovy 5's logical-implication operator (a BinaryExpression with the IMPLIES token):
            // `a ==> b` ≡ `!a || b`. The boolean-method form `a.implies(b)` is handled in
            // translateMethodCall; both reuse the backend's existing `implies` primitive.
            return session.implies(L, R)
        }
        Object bw = translateBitwise(op, be, L, R)
        if (bw != null) return bw
        switch (op) {
            case Types.PLUS:                return session.plus(L, R)
            case Types.MINUS:               return session.minus(L, R)
            case Types.MULTIPLY:
                // Phase 48 — NIA: any-operand multiplication translates directly through to
                // Z3's NIA solver. Previously (Phase 8a) this opted out when both operands
                // were non-literal, conservatively staying in QF_LIA. Z3's per-VC 2s timeout
                // now protects against the NIA-hang case (an "UNKNOWN" returns "could not
                // decide" — honest, never silent), and the suite-wide tryFoldConstant in
                // Phase 8a still folds closed numeric subexpressions before reaching here.
                return session.times(L, R)
            case Types.POWER:
                // Phase 93 — `base ** exp` exponentiation, backed by the `pow$(base, exp)` function. Z3 has
                // no variable-exponent power primitive, so the value comes from pow's defining axioms (base
                // `pow(b,0)==1`, step `pow(b,k)==b*pow(b,k-1)` for k>=1; Phase 93b, minted once by `powOf`).
                // Those unfold a literal exponent to a value (`2 ** 3` → 8) and prove the doubling recurrence
                // `2 ** (n+1) == 2 * (2 ** n)`; symbolic-exponent value facts stay "could not decide" — they
                // need induction the finite e-matching can't reach. Groovy's `**` returns Number, so the int
                // surface is `(base ** exp).intValue()` (translateMethodCall's intValue handler).
                return powOf(L, R)
            case Types.COMPARE_EQUAL:       return session.eq(L, R)
            case Types.COMPARE_NOT_EQUAL:   return session.ne(L, R)
            case Types.COMPARE_LESS_THAN:           return session.lt(L, R)
            case Types.COMPARE_LESS_THAN_EQUAL:     return session.le(L, R)
            case Types.COMPARE_GREATER_THAN:        return session.gt(L, R)
            case Types.COMPARE_GREATER_THAN_EQUAL:  return session.ge(L, R)
            case Types.COMPARE_TO:
                // Groovy's spaceship `a <=> b` (compareTo): the three-way sign. For Int operands it is
                // exactly -1 / 0 / 1 (Integer.compareTo), modelled as nested `ite`. A non-Int receiver
                // (e.g. String, whose `<=>` is lexicographic and arbitrary-valued) would need Z3 string
                // ordering, so it skips honestly rather than mis-applying int comparison.
                if (isStringReceiver(be.leftExpression) || isStringReceiver(be.rightExpression)) return null
                return session.ite(session.lt(L, R), session.intLit(-1L),
                           session.ite(session.eq(L, R), session.intLit(0L), session.intLit(1L)))
            case Types.LOGICAL_AND: {       // operands may be non-Boolean (Groovy truth): `xs && i > 0`
                Object lb = truthy(be.leftExpression, L), rb = truthy(be.rightExpression, R)
                return (lb == null || rb == null) ? null : session.and([lb, rb])
            }
            case Types.LOGICAL_OR: {
                Object lb = truthy(be.leftExpression, L), rb = truthy(be.rightExpression, R)
                return (lb == null || rb == null) ? null : session.or([lb, rb])
            }
            default:                        return null
        }
    }

    /**
     * Groovy's truncate-toward-zero integer division ({@code a.intdiv(b)} / {@code (int)(a / b)}).
     * Derived from the (sign-of-dividend) remainder: {@code (a - rem) / b} divides exactly, so the
     * Euclidean {@code intDiv} and truncation agree on it — and the identity
     * {@code intdiv(a,b)*b + a.remainder(b) == a} holds by construction.
     */
    private Object truncDiv(Object a, Object b) {
        session.intDiv(session.minus(a, session.intRem(a, b)), b)
    }

    /**
     * Bitwise / shift operators on Int operands: {@code & | ^ << >>}. Returns the handle, or null if
     * {@code op} isn't a bitwise op or the operands aren't Int (e.g. a set {@code a & b} reaching here —
     * the term-build throws on the sort mismatch and we skip loudly).
     *
     * <p><b>Shifts by a non-negative literal</b> stay in unbounded Int arithmetic — {@code x << k} is
     * {@code x * 2^k} and {@code x >> k} is {@code ⌊x / 2^k⌋} (Z3's flooring {@code intDiv}, so an
     * arithmetic right shift is faithful for negatives too). This matches how {@code *} / {@code intdiv}
     * are modelled (unbounded Int by default) and keeps the common power-of-two idioms quantifier-free.
     * <b>Bitwise {@code & | ^} and variable shifts</b> have no such arithmetic form, so they go through
     * Z3's <b>bit-vector theory at Java's 32-bit width</b> ({@link SmtBackend#bvAnd} et al.) — faithful
     * two's-complement semantics, bit-blasted (and so timeout-gated like the FP fragment).
     */
    private Object translateBitwise(int op, BinaryExpression be, Object L, Object R) {
        boolean shl = (op == Types.LEFT_SHIFT)
        boolean shr = (op == Types.RIGHT_SHIFT)
        boolean ushr = (op == Types.RIGHT_SHIFT_UNSIGNED)
        if (op != Types.BITWISE_AND && op != Types.BITWISE_OR && op != Types.BITWISE_XOR && !shl && !shr && !ushr) {
            return null
        }
        try {
            // `>>>` is the logical (zero-fill) shift: its result depends on the full 32-bit sign pattern, so unlike
            // `<<`/`>>` it has no unbounded-Int form even for a literal count — it always goes through the bit-vector.
            if (ushr) return session.bvLShr(L, R)
            if (shl || shr) {
                Long k = nonNegIntLiteral(be.rightExpression)
                if (k != null && k <= 31) {
                    Object pow = session.intLit(1L << k)
                    return shl ? session.times(L, pow) : session.intDiv(L, pow)
                }
                return shl ? session.bvShl(L, R) : session.bvShr(L, R)
            }
            if (op == Types.BITWISE_AND) {
                // Phase 103 — a low-bit mask `x & (2^k - 1)` keeps exactly the low k bits, which *is* the
                // Euclidean mod `x mod 2^k` for every x (two's-complement, negative, even unbounded — since
                // 2^k | 2^32). Model it arithmetically rather than as a bit-vector so it stays in LIA and
                // bridges to `%` / `+` / divisibility: the OpenJML round-up `n + ((-n) & 0x0f)` then proves
                // `result % 16 == 0` (a bit-vector `&` times out there). The non-mask operand is `x`; a
                // non-low-bit-mask `&` (e.g. `x & 0x0a`) keeps the faithful bit-vector path.
                Long maskR = nonNegIntLiteral(be.rightExpression)
                if (maskR != null && isLowBitMask(maskR)) return session.intMod(L, session.intLit(maskR + 1L))
                Long maskL = nonNegIntLiteral(be.leftExpression)
                if (maskL != null && isLowBitMask(maskL)) return session.intMod(R, session.intLit(maskL + 1L))
                return session.bvAnd(L, R)
            }
            switch (op) {
                case Types.BITWISE_OR:  return session.bvOr(L, R)
                case Types.BITWISE_XOR: return session.bvXor(L, R)
            }
            return null
        } catch (Exception ignored) {
            return null   // non-Int operands → loud skip
        }
    }

    /** Phase 103 — true if {@code m} is a low-bit mask {@code 2^k - 1} ({@code m+1} is a power of two), so
     *  {@code x & m} keeps the low k bits — exactly {@code x mod (m+1)}. ({@code m == 0} ⇒ {@code mod 1 == 0}.) */
    private static boolean isLowBitMask(long m) {
        m >= 0 && (m & (m + 1L)) == 0
    }

    /** The value of {@code e} if it is a non-negative integer literal, else null. */
    private static Long nonNegIntLiteral(Expression e) {
        if (!(e instanceof ConstantExpression)) return null
        Object v = ((ConstantExpression) e).value
        if (v instanceof Integer || v instanceof Long) {
            long n = ((Number) v).longValue()
            return n >= 0 ? (Long) n : null
        }
        return null
    }

    /** True if {@code t} is an integral (int/long/short/byte or their wrappers) cast target. */
    private static boolean isIntegralCastType(ClassNode t) {
        if (t == null) return false
        switch (t.nameWithoutPackage) {
            case 'int': case 'Integer':
            case 'long': case 'Long':
            case 'short': case 'Short':
            case 'byte': case 'Byte':
                return true
            default: return false
        }
    }

    private static boolean isCharCastType(ClassNode t) {
        t != null && (t.nameWithoutPackage == 'char' || t.nameWithoutPackage == 'Character')
    }

    /** Phase 102 — the single {@code SwitchStatement} forming a no-parameter closure's whole body, i.e. the
     *  switch-expression desugaring {@code { -> switch(...){...} }.call()}; else null. */
    private static SwitchStatement soleSwitchOf(ClosureExpression cl) {
        if (cl.parameters != null && cl.parameters.length > 0) return null
        if (!(cl.code instanceof BlockStatement)) return null
        List<Statement> stmts = ((BlockStatement) cl.code).statements
        (stmts.size() == 1 && stmts.get(0) instanceof SwitchStatement) ? (SwitchStatement) stmts.get(0) : null
    }

    /** The yielded value expression of a switch case/default body — a lone {@code return e} / {@code e} /
     *  {@code yield e} (possibly block-wrapped, possibly twice: Groovy 6.0.0-beta-3's first-class
     *  {@code SwitchExpression} wraps an arrow case's value as {@code Block(Yield(e))}), else null (a
     *  multi-statement / complex body is out of fragment). */
    private static Expression caseValueExpr(Statement code) {
        Statement st = code
        for (int depth = 0; depth < 2 && st instanceof BlockStatement; depth++) {
            List<Statement> ss = ((BlockStatement) st).statements
            // A break-terminated arm (`Block[Expr(e), Break]`) yields the same value — the break ends the arm
            // and does nothing else — so it is dropped. Reached by the pre-beta-3 IIFE shape
            // (`{ -> <SwitchStatement> }.call()`) on an older hosting runtime; since GROOVY-12399 a switch in
            // STATEMENT position is walked as branches by BodyEncoder rather than lowered here.
            if (ss.size() == 2 && ss.get(1) instanceof BreakStatement) ss = ss.subList(0, 1)
            if (ss.size() != 1) return null
            st = ss.get(0)
        }
        if (st instanceof ReturnStatement) return ((ReturnStatement) st).expression
        if (st instanceof ExpressionStatement) return ((ExpressionStatement) st).expression
        if (st instanceof YieldStatement) return ((YieldStatement) st).expression
        null
    }

    /**
     * Phase 102 — lower a switch EXPRESSION with *simple literal* case labels to an ite-chain
     * {@code ite(subj==l1, v1, ite(subj==l2, v2, … ite(subj==lN, vN, UNMATCHED)))}. The subject compares in its
     * own sort (int or String); the branch values share a result sort (int or String). UNMATCHED is the
     * {@code default ->} value, or — with no default — a fresh unconstrained term of the result sort: Groovy
     * yields {@code null} on no-match, so requiring it to satisfy a non-trivial postcondition is a sound
     * conservative refute, while a precondition that covers every case makes the branch dead and lets the proof
     * through. Skips (null) on a non-literal label, a complex case body, or a sort it can't model.
     */
    private Object translateSwitchExpr(SwitchStatement sw) {
        translateSwitchExpr(sw.expression, sw.caseStatements, sw.defaultStatement)
    }

    /** Groovy 6.0.0-beta-3 — a switch expression is a first-class {@code SwitchExpression} node (no IIFE
     *  desugaring any more); same lowering over its parts. */
    private Object translateSwitchExpr(SwitchExpression sw) {
        translateSwitchExpr(sw.expression, sw.caseStatements, sw.defaultStatement)
    }

    private Object translateSwitchExpr(Expression subject, List<CaseStatement> cases, Statement defaultStatement) {
        if (cases == null || cases.isEmpty()) return null
        Object subjH = translate(subject)
        if (subjH == null) return null
        boolean stringSubj = isStringReceiver(subject)
        if (!stringSubj && session.isReal(subjH)) return null     // decimal subject not modelled
        Object strSort = session.declareSort('String')
        Expression firstVal = caseValueExpr(cases.get(0).code)
        if (firstVal == null) return null
        boolean stringResult = isStringReceiver(firstVal)
        Expression defExpr = (defaultStatement == null || defaultStatement instanceof EmptyStatement)
                             ? null : caseValueExpr(defaultStatement)
        try {
            Object acc
            if (defExpr != null) {
                acc = translate(defExpr); if (acc == null) return null
            } else {
                acc = stringResult ? session.varOfSort('switch$def' + (quantCounter++), strSort)
                                   : session.intVar('switch$def' + (quantCounter++))
            }
            for (int k = cases.size() - 1; k >= 0; k--) {
                CaseStatement c = cases.get(k)
                if (!(c.expression instanceof ConstantExpression)) return null
                Expression val = caseValueExpr(c.code)
                if (val == null) return null
                Object cond = stringSubj
                    ? session.eq(translateInSort(subject, strSort), translateInSort(c.expression, strSort))
                    : session.eq(subjH, translate(c.expression))
                Object valH = translate(val)
                if (cond == null || valH == null) return null
                acc = session.ite(cond, valH, acc)
            }
            return acc
        } catch (Exception ignored) {
            return null     // sort mismatch among branches, etc. → loud skip
        }
    }

    /** Phase 116 — if {@code name(args)} is a registered equational combiner, translate {@code E[formals:=args]}
     *  (the {@code @Ensures} right-hand side with formals bound to the actual argument terms); else null. */
    private Object inlineCombiner(String name, List<Expression> args) {
        Object[] c = combiners.get(name + '/' + args.size())
        if (c == null) return null
        // Phase 362 — inlining relies on the combiner's body writing nothing: under the closed world, ledgered
        if (c.length > 2 && c[2] instanceof MethodNode && VerifyChecker.overridableElsewhere((MethodNode) c[2])) {
            MethodNode cm = (MethodNode) c[2]
            VerifyChecker.trustClosedWorld("${cm.declaringClass.name}#${cm.name}",
                'frame read off its body []: a subclass compiled elsewhere must write no more')
            VerifyChecker.recordFrameReliance(cm, Collections.<String> emptySet())   // Phase 364
        }
        return translateInstantiated((Expression) c[1], (List<String>) c[0], args)
    }

    /**
     * {@code expr[formals:=args]}: a callee's contract clause read at a call. Phase 450 — a named or literal argument is
     * spliced into the clause (`s != null` over `g(a)` reads a's nullity), any other is bound by value under a formal
     * shadowed while it translates: by value alone, `s != null` read the CALLER's `s` — `if (g(a)) s.size()` proved,
     * `s` unconstrained. Null when an argument or the clause doesn't translate.
     */
    Object translateInstantiated(Expression ensuresExpr, List<String> formals, List<Expression> args) {
        Map<String, Expression> sub = new HashMap<String, Expression>()
        Map<String, Object> bindings = new LinkedHashMap<String, Object>()
        for (int i = 0; i < formals.size(); i++) {
            Expression a = args.get(i)
            if (a instanceof VariableExpression || a instanceof ConstantExpression) { sub.put(formals.get(i), a); continue }
            Object h = translate(a)
            if (h == null) return null
            bindings.put(formals.get(i), h)
        }
        Expression inst = sub.isEmpty() ? ensuresExpr : PureEvaluator.substitute(ensuresExpr, sub)
        if (inst == null) return null
        Map<String, Object[]> saved = new LinkedHashMap<String, Object[]>()
        for (String f : bindings.keySet()) { saved.put(f, saveListOracles(f)); shadowName(f) }
        try {
            return translateWith(inst, bindings)
        } finally {
            saved.each { String k, Object[] v -> restoreListOracles(k, v) }
        }
    }

    /**
     * The translateMethodCall registry's "this handler's guard did not fire" sentinel (the canonical
     * constant lives on TheoryApi, so EncodingPacks share the identical object). Distinct from
     * {@code null}, which the branches use to mean "matched, but honestly untranslatable — abort the
     * whole dispatch" (e.g. an unsupported op on a String receiver must NOT fall through to the
     * list/array oracle). A handler ends with {@code return NO_MATCH} so control moves to the next
     * handler exactly where the old if-chain fell through.
     */
    private static final Object NO_MATCH = TheoryApi.NO_MATCH

    /** Keys of pack axioms already asserted on this encoder (≈ this VC) — {@link TheoryApi#axiomsOnce}.
     *  Per-VC scope matches the engine's own mint-once primitives (each VC is a fresh solver context). */
    private final Set<String> packAxiomKeys = new HashSet<String>()

    @Override
    boolean axiomsOnce(String key) { explainLastAxiomKey = key; packAxiomKeys.add(key) }

    private Object translateMethodCall(MethodCallExpression mce) {
        if (isChannelSelectMarker(mce)) return translateChannelSelect(mce)     // Phase 249/253 — the ALT marker
        String m = mce.methodAsString
        if (m == null) return null
        // Phase 102 — a switch EXPRESSION desugars to `{ -> <SwitchStatement> }.call()` (an IIFE closure).
        // Recognise that shape and lower the switch to an ite-chain, before the closure receiver is otherwise
        // translated. (Switch expressions only; switch statements stay an unsupported-statement skip.)
        if (m == 'call' && argList(mce).isEmpty() && mce.objectExpression instanceof ClosureExpression) {
            SwitchStatement sw = soleSwitchOf((ClosureExpression) mce.objectExpression)
            if (sw != null) {
                Object q = translateSwitchExpr(sw)
                if (q != null) return q
            }
        }
        // Phase 38c — strip a transparent immutability wrapper on the receiver so subsequent
        // dispatch sees the inner expression directly. Idempotent for non-wrapper receivers.
        Expression recv = unwrapImmutableWrap(mce.objectExpression)
        List<Expression> args = argList(mce)

        // ── The dispatch registry ─────────────────────────────────────────────────────────────
        // One ordered handler per method-call domain (order is load-bearing: earlier handlers take
        // precedence, e.g. String receivers before the list/array oracle). NO_MATCH → try the next
        // handler; anything else — including null, a matched branch's "honest skip, do NOT fall
        // through" abort — is the final answer.
        Object r
        r = tmcLoggingLevelCheck  (mce);               if (!NO_MATCH.is(r)) return r
        r = tmcAtomicCellRead     (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcCarrierFactory     (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcSamApply           (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcCarrierBindMap     (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcInlineCombiner     (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcOwnHelper          (mce); if (!NO_MATCH.is(r)) return r
        r = tmcIntegralNarrow     (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcReferenceIdentity  (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcTupleAccessors     (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcFpPredicates       (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcForallRange        (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcSortedness         (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcRangeMembership    (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcStaticConversions  (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcIntDivMod          (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcImplies            (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcAggregations       (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcMaxMin             (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcPacks              (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcSetsCardinality    (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcEveryAny           (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcEnumValuesSize     (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcMapReceiver        (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcSetReceiver        (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcFactoryFold        (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcNestedMapSet       (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcInlineSetOp        (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcCountOccurrences   (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcStringOps          (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcNamedReceiverOracle(mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        r = tmcEqualsNumeric      (mce, m, recv, args); if (!NO_MATCH.is(r)) return r
        return null
    }

    /** translateMethodCall registry — Phase 535: a logger's level check ({@code log.isDebugEnabled()}) is a boolean the
     *  logging configuration decides, so a fresh one, unconstrained. Its name marks it unmodelled, so a counterexample
     *  that rests on it names no failing call. */
    private Object tmcLoggingLevelCheck(MethodCallExpression mce) {
        if (loggingCallKind(mce, vcMethod?.declaringClass?.module) != 'enabled') return NO_MATCH
        recordLoggingTrust(mce)
        session.boolVar(mce.methodAsString + '$unmodelled$' + (havocCounter++))
    }

    /** Phase 535 — a logging call taken as changing nothing is a trusted fact about the logging implementation. */
    static void recordLoggingTrust(MethodCallExpression mce) {
        TrustLedger.record('external spec', "${loggerApiOf(mce)}#${mce.methodAsString}".toString(),
            'logging call: changes nothing the program reads (Phase 535)')
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcAtomicCellRead(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // AtomicInteger/AtomicLong as an int cell: `a.get()` is the cell's current value (the same raw int handle
        // the SSA write path rebinds on a modelled mutation). Only fires for a receiver known to be atomic, so a
        // 0-arg `.get()` on anything else stays an honest skip.
        if (m == 'get' && args.isEmpty()) {
            String cell = atomicCellNameOf(recv)
            if (cell != null) return atomicCellRead(cell)
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcCarrierFactory(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Phase M-C — `some(v)` / `none()` factory call of a two-case carrier → the datatype constructor.
        Object[] fac = carrierFactoryMatch(m, args.size())
        if (fac != null) {
            ClassNode cn = (ClassNode) fac[0]
            String ctor = (String) fac[1]
            sortFor(cn)   // ensure the datatype is declared
            if (ctor == 'None') return session.datatypeConstruct(cn.nameWithoutPackage, 'None', [])
            Object val = translateInSort(args.get(0), contentSortFor((FieldNode) fac[2]))
            if (val != null) return session.datatypeConstruct(cn.nameWithoutPackage, 'Some', [val])
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcSamApply(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Phase A (higher-order) — `f.apply(x)` on a stable named reference (a parameter/field/local `f`):
        // model `f` as an uninterpreted function over an uninterpreted value sort. We know nothing about what
        // `f` computes, only that it is a function (equal arguments → equal results), which is exactly an
        // uninterpreted-function symbol. This is the foundation for higher-order contract reasoning — notably
        // the @Monadic monad laws, which quantify over arbitrary `Function`s. Restricted to a VariableExpression
        // receiver so the UF key (`apply$<name>`) denotes a stable function; a computed receiver stays unmodelled.
        // `f.call(x)` is the RESOLVED spelling of the SAM call-operator shorthand `f(x)` — how a method
        // BODY's occurrence reaches the encoder (Groovy resolves `v(args)` → `v.call(args)`; contracts,
        // re-parsed pre-resolution, are normalised to `f.apply(x)` by ContractNormalizer instead). Gated on
        // a KNOWN Function-typed formal so an ordinary Closure.call() is never hijacked.
        boolean samCall = (m == 'call' && recv instanceof VariableExpression &&
            (functionReturnTypes.containsKey(fnName(((VariableExpression) recv).name)) ||
             biFunctionReturnTypes.containsKey(fnName(((VariableExpression) recv).name))))
        // Phase 200 — the 2-ary twin: `g.apply(a, b)` (or the shorthand `g(a, b)`) on a BiFunction-typed
        // formal models as a two-argument UF `apply2$g(a, b)` over the arguments' natural sorts. This is
        // what makes a time-by-process trace state `cs(i, r)` expressible — the Phase-173 move one arity
        // up. Int-like ranges only (the trace fragment); other ranges keep the loud skip.
        if ((m == 'apply' || samCall) && args.size() == 2 && recv instanceof VariableExpression) {
            String rn2 = fnName(((VariableExpression) recv).name)
            ClassNode brt = biFunctionReturnTypes.get(rn2)
            if (brt != null && isIntLikeType(brt)) {
                Object a0 = translate(args.get(0))
                Object a1 = translate(args.get(1))
                if (a0 != null && a1 != null) return session.applyUF('apply2$' + rn2, [a0, a1], sortFor(brt))
            }
            return NO_MATCH
        }
        if ((m == 'apply' || samCall) && args.size() == 1 && recv instanceof VariableExpression) {
            String rn = fnName(((VariableExpression) recv).name)   // call-site alias: formal → actual (Phase 185)
            ClassNode frt = functionReturnTypes.get(rn)
            // Phase 173 — a numeric-returning Function (e.g. Function<Integer,Integer>, a trace's serving/ticket over
            // time): model f.apply(i) as an Int-sorted UF over the argument's NATURAL sort, so the result partakes in
            // integer arithmetic and — being a stable applyUF term keyed by (apply$f, arg) — shares across contract
            // positions (pre/post/invariant). Without this the int arg was coerced into the Object value sort below,
            // which returns null, leaving f.apply(i) unmodelled (a fresh opaque value per occurrence — no sharing).
            if (frt != null && isIntLikeType(frt)) {
                Object narg = translate(args.get(0))
                if (narg != null) return session.applyUF('apply$' + rn, [narg], sortFor(frt))
            }
            Object vSort = session.declareSort('Object')
            Object range = functionRange(rn, vSort)              // Phase C — a bind function returns the carrier
            Object arg = translateInSort(args.get(0), vSort)
            if (arg != null) return session.applyUF('apply$' + rn, [arg], range)
        }

        // (The SAM call-operator shorthand `f(x)` in a re-parsed CONTRACT no longer reaches here: it is
        // canonicalised to `f.apply(x)` by ContractNormalizer before translation. The resolved BODY-side
        // spelling `f.call(x)` is handled in the apply branch above.)
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcCarrierBindMap(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Phase C — `m.bind(f)` / `m.map(p)` on a recognised wrapper carrier whose bind/map *bodies* are the
        // Identity-wrapper shape (verified, not assumed): model them by their definitions, so the monad/functor
        // laws compose with f.apply (Phase A) and the carrier datatype (Phase B).
        //   bind:  m.bind(f) == f.apply(content(m))            (f: value → carrier)
        //   map:   m.map(p)  == unit(p.apply(content(m)))      (p: value → value)
        if (args.size() == 1) {
            ClassNode ct = carrierTypeOf(recv)
            FieldNode cf = ct != null ? wrapperContentField(ct) : null
            if (cf != null) {
                Object cSort = contentSortFor(cf)
                Object recvH = (m == bindMethodName(ct) || m == mapMethodName(ct)) ? translate(recv) : null
                if (recvH != null && m == bindMethodName(ct) && isIdentityBind(ct, m, cf)) {
                    // m.bind(f) == f.apply(content(m)) ; f returns the carrier.
                    Object content = session.wrapperContent(ct.nameWithoutPackage, cSort, recvH)
                    Object r = applyFunction(args.get(0), content, sortFor(ct))
                    if (r != null) return r
                }
                if (recvH != null && m == mapMethodName(ct) && isIdentityMap(ct, m, cf)) {
                    // m.map(p) == unit(p.apply(content(m))) ; p returns a value.
                    Object content = session.wrapperContent(ct.nameWithoutPackage, cSort, recvH)
                    Object mapped = applyFunction(args.get(0), content, cSort)
                    if (mapped != null) return session.wrapperUnit(ct.nameWithoutPackage, cSort, mapped)
                }
            }
            // Phase M-D — a two-case carrier's case-split bind/map: `ite(is$Some(m), someCase, m)`. bind is the
            // same for any lawful Maybe; map's some-case is the discriminator — Vavr wraps in Some, Optional
            // collapses a null result to None (which is where its functor law breaks).
            Object[] mc = ct != null ? multiCaseInfo(ct) : null
            if (mc != null && isCanonicalWiring(ct, mc) && (m == bindMethodName(ct) || m == mapMethodName(ct))) {
                Object recvH = translate(recv)
                if (recvH != null) {
                    String tn = ct.nameWithoutPackage
                    FieldNode cfld = (FieldNode) mc[2]
                    Object cSort = contentSortFor(cfld)
                    sortFor(ct)   // ensure datatype declared
                    Object isSome = session.datatypeRecognize(tn, 'Some', recvH)
                    Object content = session.datatypeSelect(tn, 'Some', cfld.name, recvH)
                    if (m == bindMethodName(ct) && isMultiCaseBind(ct, m, mc)) {
                        Object someCase = applyFunction(args.get(0), content, sortFor(ct))   // f.apply(content): carrier
                        if (someCase != null) return session.ite(isSome, someCase, recvH)
                    }
                    if (m == mapMethodName(ct)) {
                        String kind = multiCaseMapKind(ct, m, mc)
                        Object mapped = kind != null ? applyFunction(args.get(0), content, cSort) : null   // g.apply(content): value
                        if (mapped != null) {
                            Object someV = session.datatypeConstruct(tn, 'Some', [mapped])
                            Object someCase = (kind == 'vavr') ? someV :
                                session.ite(session.eq(mapped, session.nullValue(cSort)),
                                            session.datatypeConstruct(tn, 'None', []), someV)
                            return session.ite(isSome, someCase, recvH)
                        }
                    }
                }
            }
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcInlineCombiner(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Phase 116 — equational combiner inlining: a call to a registered combiner `f(args)` (no `@Requires`,
        // `@Ensures({ result == E })`) is translated as `E[formals := args]`, so a reduction `acc = f(acc, x)`
        // matches the inline aggregation/extremum patterns instead of havocking `acc`. Sound — see {@link #combiners}.
        Object combined = inlineCombiner(m, args)
        if (combined != null) return combined
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcIntegralNarrow(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Phase 93 — `.intValue()` / `.longValue()` on an integral value is identity in the math-int model.
        // The motivating case is exponentiation: Groovy's `**` returns Number, so `(base ** exp).intValue()`
        // is how a power reaches an int context; translating the receiver yields the `pow$` term directly.
        // (Phase 95 attempt: modelling the 32-bit *wrap* here — `(2**31).intValue() == Integer.MIN_VALUE` —
        // is unsound to do at the leaf alone. The surrounding int arithmetic stays math-int, so a wrapped
        // leaf inside `2 * (2 ** n).intValue()` is inconsistent: the runtime wraps the `2 *` too, but the
        // model doesn't, breaking a runtime-true equality. Faithful narrowing needs a fully width-aware
        // arithmetic model, not a leaf truncation — tracked as a non-goal of this slice.)
        if ((m == 'intValue' || m == 'longValue') && args.isEmpty()) {
            Object r = translate(recv)
            if (r != null) return r
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcReferenceIdentity(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Phase 89 — `a.is(b)` reference identity (the method form of `a === b`): identity equality
        // when both receiver and argument are object-parameter references.
        if (m == 'is' && args.size() == 1) {
            Object idEq = refIdentityEq(recv, args.get(0))
            if (idEq != null) return idEq
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcTupleAccessors(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Phase 80 — t.size() / t.getVN() / t.second() on a tuple parameter. `.size()` → arity (a literal);
        // the slot accessors mint the k-th slot's typed entity. (Constructed/returned tuples fold via the
        // factory container instead — that path is checked downstream.)
        if (recv instanceof VariableExpression && tupleParams.containsKey(((VariableExpression) recv).name)) {
            String tn = ((VariableExpression) recv).name
            if (m == 'size' && args.isEmpty()) return session.intLit((long) tupleArity(tupleParams.get(tn)))
            if (args.isEmpty()) {
                Object te = tupleSlotEntity(tn, tupleSlotIndex(m))
                if (te != null) return te
            }
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcFpPredicates(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Phase 73 — Double.isNaN(x) / isInfinite(x) / isFinite(x) over an FP argument → IEEE predicates.
        if ((m == 'isNaN' || m == 'isInfinite' || m == 'isFinite') && args.size() == 1 &&
            isFpClassReceiver(recv) && isFpValued(args.get(0))) {
            Object x = asFp(args.get(0))
            if (x == null) return null
            if (m == 'isNaN') return session.fpIsNaN(x)
            if (m == 'isInfinite') return session.fpIsInfinite(x)
            return session.and([session.not(session.fpIsNaN(x)), session.not(session.fpIsInfinite(x))])  // isFinite
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcForallRange(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Forall.range(lo, hi, { i -> body }) -> bounded universal quantifier.
        // Accept both the imported `Forall` (a VariableExpression) and the
        // fully-qualified `verification.Forall` (a PropertyExpression) — the
        // latter is needed inside @Invariant, where groovy-contracts' loop
        // transform doesn't carry the import.
        boolean isForall = (recv instanceof VariableExpression && ((VariableExpression) recv).name == 'Forall') ||
                           (recv instanceof PropertyExpression && ((PropertyExpression) recv).propertyAsString == 'Forall')
        if (m == 'range' && isForall &&
            args.size() == 3 && args.get(2) instanceof ClosureExpression) {
            return translateForallRange(args.get(0), args.get(1), (ClosureExpression) args.get(2))
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcSortedness(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Sorted.ascending(a) / descending / strictlyAscending / strictlyDescending — the canonical
        // sortedness precondition, emitted as a FLAT 2-D axiom ∀ j,k. 0<=j<k<n ⟹ a[j] R a[k] with an
        // explicit multi-pattern trigger {a[j], a[k]} (see Sorted / forallMultiPattern). Reaches us the
        // three usual ways (bare import, FQN in a re-parsed @Invariant, resolved ClassExpression in a body).
        boolean isSortedClass = (recv instanceof VariableExpression && ((VariableExpression) recv).name == 'Sorted') ||
                                (recv instanceof PropertyExpression && ((PropertyExpression) recv).propertyAsString == 'Sorted') ||
                                (recv instanceof ClassExpression && ((ClassExpression) recv).type?.nameWithoutPackage == 'Sorted')
        if (isSortedClass && args.size() == 1) {
            Object q = translateSorted(m, args.get(0))
            if (q != null) return q
        }
        // Native idiom: `a.isSorted()` (Groovy 6 GDK on List/object-arrays plus the native int[]/long[]
        // overloads) — the receiver IS the array, ascending with ties (GDK semantics). The
        // property form `a.sorted` (the boolean getter) is handled in translate(PropertyExpression).
        if (m == 'isSorted' && args.isEmpty()) {
            Object q = translateSorted('ascending', recv, true)
            if (q != null) return q
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcRangeMembership(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Phase 74 — Range.containsWithinBounds(v): Groovy's *bounds-only* range membership (it ignores
        // the step — that is exactly what separates it from `contains`). Lowers to the inclusive interval
        // predicate min(lo,hi) <= v <= max(lo,hi) in v's sort — exact, symbolic, no enumeration.
        // Recognises a `lo..hi` literal and a `new NumberRange(lo,hi,step)` / `new IntRange(lo,hi)`
        // constructor. Numeric bounds only; a character/String range skips loudly.
        if (m == 'containsWithinBounds' && args.size() == 1) {
            Object q = translateContainsWithinBounds(recv, args.get(0))
            if (q != null) return q
        }

        // Phase 99 — `(lo..hi).contains(i)` for an integer range: step-1 integer membership is exactly the
        // bounds (the `i in lo..hi` operator lowers identically, in translateBinary).
        if (m == 'contains' && args.size() == 1) {
            Object q = translateIntRangeContains(recv, args.get(0))
            if (q == null) q = translateStringRangeContains(recv, args.get(0))
            if (q != null) return q
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcStaticConversions(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Sets.boundedBy(s, n) — the cardinality axiom (Phase 19): a set bounded by the domain [0, n).
        // Lowered to card(s) <= n ∧ (card(s) < n ∨ ∀ i ∈ [0,n)· i ∈ s), a faithful boolean definition.
        // `Sets` reaches us three ways: a bare import (VariableExpression) and FQN `verification.Sets`
        // (PropertyExpression) in re-parsed contracts, and a resolved ClassExpression when it appears in a
        // method *body* (e.g. a loop guard `Sets.boundedCount(...) < n`).
        // Phase 47e — static-class string/int conversions. Receiver reaches as one of three
        // shapes depending on whether the source is type-resolved: VariableExpression for
        // unresolved imports, PropertyExpression for FQN paths, ClassExpression after the
        // type checker has bound the class. Detect by simple name across all three.
        boolean isInteger = (recv instanceof VariableExpression && ((VariableExpression) recv).name == 'Integer') ||
                            (recv instanceof PropertyExpression && ((PropertyExpression) recv).propertyAsString == 'Integer') ||
                            (recv instanceof ClassExpression && ((ClassExpression) recv).type?.nameWithoutPackage == 'Integer')
        boolean isStringClass = (recv instanceof VariableExpression && ((VariableExpression) recv).name == 'String') ||
                                (recv instanceof PropertyExpression && ((PropertyExpression) recv).propertyAsString == 'String') ||
                                (recv instanceof ClassExpression && ((ClassExpression) recv).type?.nameWithoutPackage == 'String')
        if (isInteger && m == 'toString' && args.size() == 1) {
            Object n = translate(args.get(0))
            return n == null ? null : session.stringFromInt(n)
        }
        if (isInteger && m == 'parseInt' && args.size() == 1) {
            Object s = translateInSort(args.get(0), session.declareSort('String'))
            return s == null ? null : session.parseIntFromString(s)
        }
        if (isStringClass && m == 'valueOf' && args.size() == 1) {
            // Only the Int overload is modeled; String.valueOf on other types returns null
            // (honest skip — the caller's site is outside fragment).
            Object n = translate(args.get(0))
            return n == null ? null : session.stringFromInt(n)
        }
        // Phase 124 — instance form `x.toString()` on an integral value (the idiomatic Groovy default-branch
        // spelling). Mirrors `String.valueOf` / `Integer.toString`: convert the Int-sorted receiver via the
        // same Z3 intToString. Gated on the receiver being a String-free Int term so a non-int `.toString()`
        // stays an honest skip rather than a sort crash.
        if (m == 'toString' && args.isEmpty() && !isStringReceiver(recv)) {
            Object h = translate(recv)
            if (h != null && session.isInt(h)) return session.stringFromInt(h)
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcIntDivMod(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Groovy's integer-division / modulo *method* forms (the `/` and `%` operators are handled in
        // translateBinary). Receiver and divisor are integer expressions; translate() yields a non-null
        // Int handle only for the integral types the fragment models (else honest skip).
        //   a.intdiv(b)    — integer division, truncate toward zero
        //   a.remainder(b) — remainder, sign of dividend (same as the `%` operator)
        //   a.mod(b)       — BigInteger.mod: non-negative result (the b > 0 obligation is added in
        //                    the ObligationCollector, matching Groovy's "modulus not positive" throw)
        if (args.size() == 1 && (m == 'intdiv' || m == 'remainder' || m == 'mod')) {
            Object a = translate(recv)
            Object b = translate(args.get(0))
            if (a == null || b == null) return null
            if (m == 'remainder') return session.intRem(a, b)
            if (m == 'mod')       return session.intMod(a, b)
            return truncDiv(a, b)   // intdiv
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcImplies(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Groovy's `a.implies(b)` (DGM `Boolean.implies` = `!a || b`) — the method twin of the `==>`
        // operator (translateBinary). Both reduce to the backend's `implies`.
        if (m == 'implies' && args.size() == 1) {
            Object a = translate(recv)
            Object b = translate(args.get(0))
            return (a == null || b == null) ? null : session.implies(a, b)
        }
        return NO_MATCH
    }

    /** Phase 356 — a call that resolves to a contract-free helper of this class (or a sibling's static) IS that helper,
     *  ahead of the GDK built-ins below: in a contract `sum(4)` reads `this.sum(4)`, which the aggregation handler took
     *  for a list fold over `this` (heavy axioms; a timeout), so a helper named `sum`, `max` or `count` was shadowed.
     *  A translation that fails hands on to the other handlers, as before. */
    private Object tmcOwnHelper(MethodCallExpression mce) {
        if (pureEvaluator == null) return NO_MATCH
        Expression recv = mce.objectExpression
        boolean own = mce.implicitThis || (recv instanceof VariableExpression && ((VariableExpression) recv).name == 'this')
        if (!own || pureEvaluator.callInfo(mce) == null) return NO_MATCH
        Object h = translateCall(mce)
        h != null ? h : NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcAggregations(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Numeric sum/product aggregation over an *Int* list/array — the Groovy-idiomatic spellings:
        //   xs[lo..<hi].sum() / xs.sum() / xs.sum(init)        → init + sum$(arr,lo,hi)   (sum)
        //   xs.inject(1){ a,x -> a*x } / xs[lo..<hi].inject…   → init * prod$(arr,lo,hi)  (product fold)
        //   xs.inject(0){ a,x -> a+x }                         → init + sum$(arr,lo,hi)   (sum fold)
        // Lowered to the `sum$`/`prod$` primitives + their base/step axioms (see sumOf/prodOf).
        // Gated to Int-element lists: `sum()` is duck-typed (`['a','b'].sum() == 'ab'`) and the
        // primitives are Int-sorted, so a non-Int element list honestly skips (no Z3 sort mismatch).
        // Empty: Groovy's `[].sum()` is *null*; the `sum(init)`/`inject(init)` forms return `init`.
        if (m == 'sum' && (args.isEmpty() || args.size() == 1)) {
            Object[] r = listAggHandles(recv)
            if (r == null) return null
            // old.xs.sum() keys the array as old$xs, but the element type lives under the live name xs.
            String aggName = (String) r[0]
            String elemKey = aggName.startsWith('old$') ? aggName.substring('old$'.length()) : aggName
            ClassNode et = listElementTypes.get(elemKey)
            if (et == null) {                          // Int list/array → numeric sum
                if (args.isEmpty()) {
                    // Groovy's List/sublist `[].sum()` is *null*, not 0 — the no-arg fold is duck-typed and has no
                    // zero element; only a numeric *array* empties to 0. So for a List receiver the empty fold is an
                    // unconstrained value (mint-once per receiver, like maxMinOf's extremum): `int == xs.sum()` then
                    // can't be proven when xs may be empty (it refutes), while `xs.sum() == xs.sum()` stays
                    // reflexive. `xs.sum(0)` and an array `xs.sum()` keep the exact `0` base.
                    if (isListSemanticsSum(recv)) {
                        Object fresh = nullableSumCache.get(recv.text)
                        if (fresh == null) { fresh = session.intVar('sumNull$' + (quantCounter++)); nullableSumCache.put(recv.text, fresh) }
                        // A *statically* empty sublist is provably null with no sum$ axioms at all — keeping the
                        // refutation crisp instead of timing out on the recursive aggregation axioms.
                        if (isStaticEmptyRangeSubscript(recv)) return fresh
                        return session.ite(session.lt(r[2], r[3]), sumOf(r[1], r[2], r[3]), fresh)
                    }
                    return sumOf(r[1], r[2], r[3])
                }
                Object init = translate(args.get(0))
                if (init == null) return null
                return session.plus(init, sumOf(r[1], r[2], r[3]))
            }
            if (isDecimalElementType(et)) {             // List<BigDecimal> → Real sum (Phase 70)
                Object init = args.isEmpty() ? session.realLit('0') : asReal(args.get(0))
                if (init == null) return null
                Object base = sumRealOf(r[1], r[2], r[3])
                return args.isEmpty() ? base : session.plus(init, base)
            }
            if (isStringElementType(et)) {              // String list → concatenation (`['a','b'].sum()`)
                Object strSort = session.declareSort('String')
                Object init = args.isEmpty() ? session.litOfSort(strSort, '') : translateInSort(args.get(0), strSort)
                if (init == null) return null
                Object base = strConcatOf(r[1], r[2], r[3])
                return args.isEmpty() ? base : session.stringConcat(init, base)
            }
            return null                                 // other element domain → honest skip
        }
        if (m == 'inject' && args.size() == 2 && args.get(1) instanceof ClosureExpression) {
            String op = foldClosureOp((ClosureExpression) args.get(1))   // '*' (product), '+' (sum), or null
            if (op != null) {
                Object[] r = listAggHandles(recv)
                // Int-element only: the * / + folds are numeric (string concat is `sum()`, handled above).
                if (r != null && listElementTypes.get((String) r[0]) == null) {
                    Object init = translate(args.get(0))
                    if (init != null) {
                        if (op == '*') return session.times(init, prodOf(r[1], r[2], r[3]))
                        if (op == '+') return session.plus(init, sumOf(r[1], r[2], r[3]))
                    }
                }
            }
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcMaxMin(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // xs.max() / xs.min() over an Int *or* BigDecimal list/array — the witnessed-extremum spec a
        // Groovy developer writes as `result == a.max()` instead of spelling the every/any by hand.
        // Int contents (Phase 60) and Real contents (`List<BigDecimal>`, Phase 76) share the sort-generic
        // `maxMinOf`; other element domains (String/enum) skip honestly.
        if ((m == 'max' || m == 'min') && args.isEmpty()) {
            Object[] r = listAggHandles(recv)
            if (r == null) return null
            String aggName = (String) r[0]
            String elemKey = aggName.startsWith('old$') ? aggName.substring('old$'.length()) : aggName
            ClassNode et = listElementTypes.get(elemKey)
            Object nulls = aggName == elemKey ? elementNullsOf(aggName) : null   // Phase 492 — a null element is skipped
            if (et == null) {                              // Int list → Int extremum
                return maxMinOf(recv.text + '#' + m, r[1], r[2], r[3], m == 'max', session.intSort(), false, nulls)
            }
            if (isDecimalElementType(et)) {                // List<BigDecimal> → Real extremum
                return maxMinOf(recv.text + '#' + m, r[1], r[2], r[3], m == 'max', session.realSort(), false, nulls)
            }
            if (isFpElementType(et)) {                     // double[] / List<Double> → FP extremum (NaN-guarded)
                return maxMinOf(recv.text + '#' + m, r[1], r[2], r[3], m == 'max', sortFor(et), true, nulls)
            }
            return null                                    // String / enum element → skip
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — the {@link EncodingPack} slot: each ServiceLoader-discovered pack's
     *  recognisers run here, in name-sorted order, with this encoder as the {@link TheoryApi}. A pack
     *  returning anything but NO_MATCH — including null, the matched-but-untranslatable abort — is final,
     *  exactly like a built-in handler. (The number-theory spec helpers, formerly inline here, were the
     *  first migration — see {@code NumberTheoryPack}.) */
    private Object tmcPacks(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        for (EncodingPack p : PackRegistry.packs()) {
            explainPackName = p.name()
            try {
                Object r = p.translateCall(this, mce, m, recv, args)
                if (!NO_MATCH.is(r)) return r
            } finally { explainPackName = null }
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcSetsCardinality(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        boolean isSets = (recv instanceof VariableExpression && ((VariableExpression) recv).name == 'Sets') ||
                         (recv instanceof PropertyExpression && ((PropertyExpression) recv).propertyAsString == 'Sets') ||
                         (recv instanceof ClassExpression && ((ClassExpression) recv).type?.nameWithoutPackage == 'Sets')
        if (m == 'boundedBy' && isSets && args.size() == 2) {
            return translateSetsBounded(args.get(0), args.get(1))
        }
        // Sets.boundedCount(s, k) — the bounded-sum cardinality as a primitive (Phase 21), carrying
        // its bound axiom and (at set mutations) the per-add law. The recursive Phase-20 spelling
        // earns the same bound by induction; this form threads across a mutation. Distinct from
        // Groovy's GDK Collection.count(value) (which counts occurrences); the `bounded` prefix
        // marks the [0, k)-slice semantics.
        if (m == 'boundedCount' && isSets && args.size() == 2) {
            String key = setKeyFor(args.get(0))
            if (key == null) return null
            Object elemSort = setKeySortForKey(key)
            Object kH = translate(args.get(1))
            if (kH == null) return null
            if (elemSort == session.intSort()) {
                return setCountOf(setFor(key), kH)
            }
            // Phase 29 — enum-element set: when k equals the enum's domain size,
            // Sets.boundedCount(s, k) is morally the set's cardinality (no partial-domain "first k
            // constants" ordering exists). Alias to cardOf — the pigeonhole + full-coverage iff
            // were asserted at setFor time, so the user-visible identity
            // `Sets.boundedCount(s, N) == N ⟺ every enum constant ∈ s` follows by the iff.
            ClassNode enumType = elementTypeForSetKey(key)
            if (enumType != null && (enumType.isEnum() || isEnumLikeType(enumType))) {
                Long kLong = tryFoldToLong(args.get(1))
                int enumSize = enumConstantNames(enumType).size()
                if (kLong != null && kLong.longValue() == (long) enumSize) {
                    return cardOf(setFor(key))
                }
            }
            return null   // non-matching k or unsupported element sort — honest skip
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcEveryAny(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Native GDK quantifier idioms (Phase 9) — the universal a Groovy developer would
        // actually write, mapped to the same bounded `forall`. Only the recognised
        // range/indices/collection shapes become quantifiers; any other `every` returns
        // null and falls through to a loud "outside fragment" skip.
        if ((m == 'every' || m == 'any') && args.size() == 1 && args.get(0) instanceof ClosureExpression) {
            // Phase 75 — `iterate(seed, f).limit(n).every{ P }` over an infinite stream/iterator: a
            // property you cannot test (a true `every` over an unbounded source never returns), proved
            // by unrolling (literal limit) or by induction (unbounded). Tried before the collection forms.
            Object streamQ = translateStreamEvery(mce, recv, (ClosureExpression) args.get(0), m == 'any')
            if (streamQ != null) return streamQ
            Object q = translateBoundedQuantifier(recv, (ClosureExpression) args.get(0), m == 'any')
            // Phase 379 — not one nested in another quantifier's body (Phase 382: its term is over that one's variable)
            if (q != null && m == 'every' && quantDepth == 0) registerElementBounds(recv, (ClosureExpression) args.get(0), q)
            if (q != null) return q
        }
        return NO_MATCH
    }

    /**
     * Phase 380 — the ints {@code re} iterates as a half-open [lo, hi), or null when an end doesn't translate. Groovy
     * iterates a range whose `from` exceeds its `to` downwards, and `<..` / `..<` drop `from` / `to`, whichever way it
     * runs: ascending [from + exL, to + 1 - exR), descending [to + exR, from + 1 - exL) (`5..<0` is 5..1, `2<..<0` is 1).
     */
    Object[] rangeHalfOpen(RangeExpression re) {
        Integer fc = constIntOrNull(re.from), tc = constIntOrNull(re.to)
        long exL = re.exclusiveLeft ? 1L : 0L, exR = re.exclusiveRight ? 1L : 0L
        if (fc != null && tc != null) {
            long f = fc, t = tc
            return f <= t ? [session.intLit(f + exL), session.intLit(t + 1 - exR)] as Object[] :
                [session.intLit(t + exR), session.intLit(f + 1 - exL)] as Object[]
        }
        Object a = translate(re.from), b = translate(re.to)
        if (a == null || b == null || !session.isInt(a) || !session.isInt(b)) return null
        // a start at or below 0 and an end that is a size can't run backwards: `0..<xs.size()`, `0..a.length`; nor one at
        // or below an enclosing quantifier's constant start, up to its variable (`(0..n).any { ops[0..<it].sum(0) }`)
        String toName = re.to instanceof VariableExpression ? ((VariableExpression) re.to).name : null
        Long varLo = toName == null ? null : (quantLowerBounds.get(toName) != null ? quantLowerBounds.get(toName) : guardLowerBounds.get(toName))
        if (guardOrdered.contains(re.from.text + ' <= ' + re.to.text) ||   // an enclosing `&&` orders its ends
            (fc != null && ((fc <= 0 && isSizeExpr(re.to)) || (varLo != null && fc <= varLo))) ||
            startPlusNonNegative(re)) {
            // a constant start as a literal, so an enclosing quantifier reads it as its variable's lower bound
            Object lo = fc != null ? session.intLit((long) fc + exL) : offset(a, exL)
            return [lo, offset(b, 1L - exR)] as Object[]
        }
        Object up = session.le(a, b)
        if (reversedRanges != null && quantLowerBounds.isEmpty() && quantDepth == 0) {   // a hidden indicator, so a refutation
            // that runs it backwards can say so (not under a quantifier, whose bound variable it would capture)
            String n = '$rev$' + REVERSED.incrementAndGet()
            session.assertExpr(session.eq(session.intVar(n), session.ite(up, session.intLit(0L), session.intLit(1L))))
            reversedRanges.put(n, re.text)
        }
        Object lo = session.ite(up, offset(a, exL), offset(b, exR))
        Object hi = session.ite(up, offset(b, 1L - exR), offset(a, 1L - exL))
        [lo, hi] as Object[]
    }

    /** Phase 380 — set by the checker: each possibly-reversed range's hidden indicator ({@code $rev$N}, 1 when it runs
     *  backwards) → the range's text, for the note on a refutation that depends on it. */
    Map<String, String> reversedRanges
    private static final java.util.concurrent.atomic.AtomicInteger REVERSED = new java.util.concurrent.atomic.AtomicInteger()

    /** Phase 381 — `x..<x + d` (or `x..x + d`) with `d` evidently non-negative — a constant, a size, or a name an
     *  enclosing quantifier or `&&` bounds below by 0 — ascends: `flat[off[it]..<off[it] + members]`. */
    private boolean startPlusNonNegative(RangeExpression re) {
        if (!(re.to instanceof BinaryExpression) || ((BinaryExpression) re.to).operation.type != Types.PLUS) return false
        BinaryExpression sum = (BinaryExpression) re.to
        Expression d = sum.leftExpression.text == re.from.text ? sum.rightExpression :
            sum.rightExpression.text == re.from.text ? sum.leftExpression : null
        if (d == null) return false
        Long c = constLong(d)
        if (c != null) return c >= 0
        if (isSizeExpr(d)) return true
        if (d instanceof VariableExpression) {
            String n = ((VariableExpression) d).name
            Long lo = quantLowerBounds.get(n) != null ? quantLowerBounds.get(n) : guardLowerBounds.get(n)
            return lo != null && lo >= 0
        }
        false
    }

    /** `xs.size()`, `xs.size`, `a.length`: never negative. */
    private static boolean isSizeExpr(Expression e) {
        (e instanceof PropertyExpression && ((PropertyExpression) e).propertyAsString in ['length', 'size']) ||
            (e instanceof MethodCallExpression && ((MethodCallExpression) e).methodAsString == 'size' &&
             ((MethodCallExpression) e).arguments instanceof TupleExpression &&
             ((TupleExpression) ((MethodCallExpression) e).arguments).expressions.isEmpty())
    }

    /** Phase 380 — the lower bounds an enclosing `&&`'s left operand states (`c <= x`, `x >= c`, `c < x`, `x > c`). */
    private final Map<String, Long> guardLowerBounds = new HashMap<String, Long>()

    /** Phase 380 — `X <= Y` / `X < Y` an enclosing `&&` states, as `X.text <= Y.text`: the range `X..Y` ascends. */
    private final Set<String> guardOrdered = new HashSet<String>()

    private static void collectLowerBounds(Expression e, Map<String, Long> out, Set<String> ordered) {
        if (e instanceof NotExpression) return   // Phase 512 — IS-A BooleanExpression: `!(1 <= i)` bounds i above
        if (e instanceof BooleanExpression) { collectLowerBounds(((BooleanExpression) e).expression, out, ordered); return }
        if (!(e instanceof BinaryExpression)) return
        BinaryExpression be = (BinaryExpression) e
        int op = be.operation.type
        if (op == Types.LOGICAL_AND) {
            collectLowerBounds(be.leftExpression, out, ordered); collectLowerBounds(be.rightExpression, out, ordered); return
        }
        if (op == Types.COMPARE_LESS_THAN_EQUAL || op == Types.COMPARE_LESS_THAN) ordered.add(be.leftExpression.text + ' <= ' + be.rightExpression.text)
        if (op == Types.COMPARE_GREATER_THAN_EQUAL || op == Types.COMPARE_GREATER_THAN) ordered.add(be.rightExpression.text + ' <= ' + be.leftExpression.text)
        String v = null
        Long c = null
        if (be.rightExpression instanceof VariableExpression && (c = constLong(be.leftExpression)) != null) {
            v = ((VariableExpression) be.rightExpression).name
            if (op == Types.COMPARE_LESS_THAN) c = c + 1
            else if (op != Types.COMPARE_LESS_THAN_EQUAL) return
        } else if (be.leftExpression instanceof VariableExpression && (c = constLong(be.rightExpression)) != null) {
            v = ((VariableExpression) be.leftExpression).name
            if (op == Types.COMPARE_GREATER_THAN) c = c + 1
            else if (op != Types.COMPARE_GREATER_THAN_EQUAL) return
        }
        if (v != null && (out.get(v) == null || c > out.get(v))) out.put(v, c)
    }

    /** Phase 380 — the enclosing quantifiers' variables with a constant lower bound, and how deep in quantifiers. */
    private final Map<String, Long> quantLowerBounds = new HashMap<String, Long>()
    private int quantDepth = 0
    /** Phase 488 — the enclosing element quantifiers' parameters, and whose elements they are ({@code xs.every { it >= 0 }}) */
    private final Map<String, String> quantElementOf = new HashMap<String, String>()
    /** Phase 492 — the enclosing index quantifiers' variables: ints, never null (a generated `{ int k -> … }` is untyped) */
    private final Set<String> indexQuantNames = new HashSet<String>()

    /** Phase 382 — {@code t + k}, or {@code t} itself when k is 0: a folded `0..<a.length` keeps the bound term
     *  `a.length` (as before Phase 381), not `a.length + 0`, which the facts over `a.length` don't match. */
    private Object offset(Object t, long k) { k == 0L ? t : session.plus(t, session.intLit(k)) }

    /** Phase 380 — how many ints a constant range iterates. */
    static int rangeCount(int from, int to, boolean exL, boolean exR) {
        int n = Math.abs(to - from) + 1 - (exL ? 1 : 0) - (exR ? 1 : 0)
        if (from == to) n = (exL || exR) ? 0 : 1
        Math.max(n, 0)
    }

    /** Phase 379 — an {@code every} that bounds an array's elements: [the quantifier term, the array, its size, lb, ub]. */
    private final List<Object[]> elementBounds = new ArrayList<Object[]>()
    /** Phase 379 — each sum term made: [array, lo, hi, the term]. */
    private final List<Object[]> sumTerms = new ArrayList<Object[]>()

    /**
     * Phase 379 — {@code (0..<a.length).every { lb <= a[it] && a[it] <= ub }} (or {@code a.indices.every}, or
     * {@code a.every { v -> … }}) bounds every element by constants, so every sum over a range of it is bounded too:
     * {@code lb * (hi - lo) <= a[lo..<hi].sum() <= ub * (hi - lo)}. From the recursive sum axioms that takes induction,
     * which the solver can't do: `(0..<j.length).every { j[it] == 0 || j[it] == 1 }` never gave `0 <= j.sum()`, so a
     * callee needing `left <= joined.sum()` with `left = 0` timed out. The lemma is an implication from the quantifier's
     * own term (it holds whatever that term's polarity), guarded by the two arrays being equal (a callee's formal is
     * tied to its actual by an equation) and the range lying in the quantified one.
     */
    private void registerElementBounds(Expression recv, ClosureExpression body, Object q) {
        String arr = null
        String param = body.parameters != null && body.parameters.length == 1 ? body.parameters[0].name : 'it'
        boolean elementForm = false
        if (recv instanceof RangeExpression) {
            RangeExpression re = (RangeExpression) recv
            Integer from = constIntOrNull(re.from)
            if (from == null || from != 0 || re.exclusiveLeft) return   // Phase 380 — `0<..<n` skips index 0
            Expression to = re.to
            if (re.inclusive) return
            arr = lengthOf(to)
        } else if (recv instanceof PropertyExpression && ((PropertyExpression) recv).propertyAsString == 'indices' &&
                   ((PropertyExpression) recv).objectExpression instanceof VariableExpression) {
            arr = ((VariableExpression) ((PropertyExpression) recv).objectExpression).name
        } else if (recv instanceof VariableExpression) {
            arr = ((VariableExpression) recv).name
            elementForm = true
        }
        if (arr == null || body.code == null) return
        Expression cond = bodyCondition(body.code)
        if (cond == null) return
        final String a = arr, p = param
        final boolean ef = elementForm
        Long[] b = elementBound(cond) { Expression x ->
            ef ? (x instanceof VariableExpression && ((VariableExpression) x).name == p) :
                (x instanceof BinaryExpression && ((BinaryExpression) x).operation.type == Types.LEFT_SQUARE_BRACKET &&
                 ((BinaryExpression) x).leftExpression instanceof VariableExpression &&
                 ((VariableExpression) ((BinaryExpression) x).leftExpression).name == a &&
                 ((BinaryExpression) x).rightExpression instanceof VariableExpression &&
                 ((VariableExpression) ((BinaryExpression) x).rightExpression).name == p)
        }
        if (b == null || (b[0] == null && b[1] == null)) return
        Object arrT, sizeT
        try { arrT = arrayFor(a); sizeT = sizeOf(a) } catch (Throwable ignored) { return }
        Object[] bound = [q, arrT, sizeT, b[0], b[1]] as Object[]
        elementBounds.add(bound)
        for (Object[] st : new ArrayList<Object[]>(sumTerms)) sumBoundLemma(bound, st)
    }

    /** `a.length` / `a.size()` / `a.size`: the name {@code a}; null otherwise. */
    private static String lengthOf(Expression e) {
        if (e instanceof PropertyExpression && ((PropertyExpression) e).propertyAsString in ['length', 'size'] &&
            ((PropertyExpression) e).objectExpression instanceof VariableExpression) {
            return ((VariableExpression) ((PropertyExpression) e).objectExpression).name
        }
        if (e instanceof MethodCallExpression && ((MethodCallExpression) e).methodAsString == 'size' &&
            ((MethodCallExpression) e).objectExpression instanceof VariableExpression) {
            return ((VariableExpression) ((MethodCallExpression) e).objectExpression).name
        }
        null
    }

    private static Expression bodyCondition(Statement code) {
        Statement s = code
        if (s instanceof BlockStatement && ((BlockStatement) s).statements.size() == 1) s = ((BlockStatement) s).statements.get(0)
        if (s instanceof ExpressionStatement) return ((ExpressionStatement) s).expression
        if (s instanceof ReturnStatement) return ((ReturnStatement) s).expression
        null
    }

    /** Constant [lb, ub] (either null) the condition puts on the element {@code isElem} recognises; null if none. */
    private static Long[] elementBound(Expression e, Closure<Boolean> isElem) {
        if (e instanceof NotExpression) return null   // Phase 512 — IS-A BooleanExpression: `!(it > 5)` bounds it above
        if (e instanceof BooleanExpression) return elementBound(((BooleanExpression) e).expression, isElem)
        if (!(e instanceof BinaryExpression)) return null
        BinaryExpression be = (BinaryExpression) e
        int op = be.operation.type
        if (op == Types.LOGICAL_AND) {
            Long[] l = elementBound(be.leftExpression, isElem), r = elementBound(be.rightExpression, isElem)
            if (l == null) return r
            if (r == null) return l
            return [l[0] == null ? r[0] : (r[0] == null ? l[0] : Math.max(l[0], r[0])),
                    l[1] == null ? r[1] : (r[1] == null ? l[1] : Math.min(l[1], r[1]))] as Long[]
        }
        if (op == Types.LOGICAL_OR) {
            Long[] l = elementBound(be.leftExpression, isElem), r = elementBound(be.rightExpression, isElem)
            if (l == null || r == null) return null
            return [l[0] == null || r[0] == null ? null : Math.min(l[0], r[0]),
                    l[1] == null || r[1] == null ? null : Math.max(l[1], r[1])] as Long[]
        }
        Long c
        boolean elemLeft
        if (isElem(be.leftExpression) && (c = constLong(be.rightExpression)) != null) elemLeft = true
        else if (isElem(be.rightExpression) && (c = constLong(be.leftExpression)) != null) elemLeft = false
        else return null
        // normalise to `elem OP c`
        if (!elemLeft) {
            op = op == Types.COMPARE_GREATER_THAN ? Types.COMPARE_LESS_THAN : op == Types.COMPARE_LESS_THAN ? Types.COMPARE_GREATER_THAN :
                op == Types.COMPARE_GREATER_THAN_EQUAL ? Types.COMPARE_LESS_THAN_EQUAL :
                op == Types.COMPARE_LESS_THAN_EQUAL ? Types.COMPARE_GREATER_THAN_EQUAL : op
        }
        switch (op) {
            case Types.COMPARE_EQUAL: return [c, c] as Long[]
            case Types.COMPARE_GREATER_THAN_EQUAL: return [c, null] as Long[]
            case Types.COMPARE_GREATER_THAN: return [c + 1, null] as Long[]
            case Types.COMPARE_LESS_THAN_EQUAL: return [null, c] as Long[]
            case Types.COMPARE_LESS_THAN: return [null, c - 1] as Long[]
        }
        null
    }

    private static Long constLong(Expression e) {
        if (e instanceof ConstantExpression && ((ConstantExpression) e).value instanceof Number &&
            !(((ConstantExpression) e).value instanceof Double) && !(((ConstantExpression) e).value instanceof Float) &&
            !(((ConstantExpression) e).value instanceof BigDecimal)) {
            return ((Number) ((ConstantExpression) e).value).longValue()
        }
        if (e instanceof UnaryMinusExpression) {
            Long v = constLong(((UnaryMinusExpression) e).expression)
            return v == null ? null : -v
        }
        null
    }

    /** {@code bound}'s quantifier, the arrays equal and the range in it, implies the sum's bounds. */
    private void sumBoundLemma(Object[] bound, Object[] sum) {
        try {
            Object lo = sum[1], hi = sum[2], t = sum[3]
            List<Object> pre = new ArrayList<Object>()
            pre.add(bound[0])
            if (!bound[1].equals(sum[0])) pre.add(session.eq(bound[1], sum[0]))
            pre.add(session.le(session.intLit(0L), lo))
            pre.add(session.le(lo, hi))
            pre.add(session.le(hi, bound[2]))
            Object len = session.minus(hi, lo)
            List<Object> post = new ArrayList<Object>()
            if (bound[3] != null) post.add(session.le(session.times(session.intLit((Long) bound[3]), len), t))
            if (bound[4] != null) post.add(session.le(t, session.times(session.intLit((Long) bound[4]), len)))
            session.assertExpr(session.implies(session.and(pre), session.and(post)))
        } catch (Throwable ignored) {
            // arrays of different sorts: never equal, nothing to say
        }
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcEnumValuesSize(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Phase 28 — `Color.values().size()` (the method-form of `.length`) folds to the literal
        // enum-constant count, same as the property form above.
        if (m == 'size' && args.isEmpty()) {
            Integer cnt = enumValuesCountFor(recv)
            if (cnt != null) return session.intLit(cnt.longValue())
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcMapReceiver(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Map receivers: m.get(k) / m[k] read the value array; containsKey/size/isEmpty go through the
        // key-set (a set, so size is its cardinality and the membership/law machinery is shared). The
        // key argument is translated in the map's key sort (Phase 27 — Int by default, String/Enum
        // when typed).
        String mapLog = mapLogicalFor(recv)
        if (mapLog != null) {
            ClassNode[] mapPair = mapTypes.get(mapLog)
            Object kSort = sortFor(mapPair != null ? mapPair[0] : null)
            if (m == 'get' && args.size() == 1) {
                Object k = translateInSort(args.get(0), kSort)
                return k == null ? null : session.select(mapValsFor(mapLog), k)
            }
            if (m == 'containsKey' && args.size() == 1) {
                Object k = translateInSort(args.get(0), kSort)
                return k == null ? null : member(mapKeysFor(mapLog), k)
            }
            if (m == 'size' && args.isEmpty()) return cardOf(mapKeysFor(mapLog))
            if (m == 'isEmpty' && args.isEmpty()) return session.eq(cardOf(mapKeysFor(mapLog)), session.intLit(0L))
            // Phase 32a — m.containsValue(v) for enum-keyed maps: lower to the finite disjunction
            // (m[c_1] == v) ∨ … ∨ (m[c_N] == v) over the enum's key constants. The bounded
            // existential mirror of the Phase-30 finite-conjunction subset lowering. Int-keyed
            // and String-keyed maps skip (no finite key-domain to enumerate).
            if (m == 'containsValue' && args.size() == 1) {
                Object q = translateMapContainsValue(mapLog, args.get(0))
                if (q != null) return q
            }
            // Phase 39 — m.getOrDefault(k, d): the canonical defensive-read idiom. Lowers to
            // {@code ite(containsKey(k), m[k], d)}, with the default translated in the map's
            // value sort so types compose cleanly.
            if (m == 'getOrDefault' && args.size() == 2) {
                Object k = translateInSort(args.get(0), kSort)
                Object vSort = mapValueSort(mapLog)
                Object d = translateInSort(args.get(1), vSort)
                if (k == null || d == null) return null
                Object present = member(mapKeysFor(mapLog), k)
                Object value = session.select(mapValsFor(mapLog), k)
                return session.ite(present, value, d)
            }
            // keySet/values/putAll/etc. still need unbounded quantifiers or new theory —
            // out of fragment: null so it surfaces as a loud "skipped", never a silent pass.
            return null
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcSetReceiver(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Set receivers (s.contains(x) / s.size() / s.isEmpty()) take precedence over the list/array
        // oracles below: a set is a characteristic array, its size is the uninterpreted cardinality.
        // The element is translated in the set's element sort (Phase 27).
        String setKey = setKeyFor(recv)
        if (setKey != null) {
            Object elemSort = setKeySortForKey(setKey)
            if (m == 'contains' && args.size() == 1) {
                Object e = translateInSort(args.get(0), elemSort)
                return e == null ? null : member(setFor(setKey), e)
            }
            if (m == 'size' && args.isEmpty()) return cardOf(setFor(setKey))
            if (m == 'isEmpty' && args.isEmpty()) return session.eq(cardOf(setFor(setKey)), session.intLit(0L))
            // Phase 30 — s.containsAll(t) for enum-element sets, lowered to the finite conjunction
            // ∧ (c_i ∈ t ⟹ c_i ∈ s) over the enum's constants (the same shape Phase 29 uses for
            // full-coverage). Phase 31 — Int subset under a Sets.boundedBy(t, n) context, lowered
            // to a bounded universal over [0, n).
            if (m == 'containsAll' && args.size() == 1) {
                Object q = translateContainsAll(setKey, args.get(0))
                if (q != null) return q
            }
            // Phase 32b — s.equals(t) ≡ s.containsAll(t) ∧ t.containsAll(s), composed from the
            // subset lowering above. Verifies for any element sort the subset path handles (enum
            // always; Int with mutual bounds); otherwise the conjunction has a null operand and
            // the whole thing skips honestly.
            if (m == 'equals' && args.size() == 1) {
                Object q = translateSetEquals(setKey, args.get(0))
                if (q != null) return q
            }
            return null
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcFactoryFold(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Phase 38 — factory receiver (List.of / Set.of / Map.of / Groovy literals): peephole-fold
        // .size / .isEmpty / .contains / .containsKey / .containsValue / .get to ground SMT terms
        // when the receiver is a recognised immutable-container literal. Composes with other
        // dispatch paths cleanly — no named handle minted, no axioms emitted.
        FactoryContainer factory = factoryContainerFor(recv)
        if (factory != null) {
            Object q = foldFactoryMethodCall(factory, m, args)
            if (q != null) return q
            // Not a recognised op on this kind — fall through to honest skip rather than masking.
            return null
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcNestedMapSet(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Phase 36 — `m[k].contains(x)` / `m[k].containsAll(s)` on a Map<K, Set<V>>: lower through
        // the inner set as a transient SMT array term, never minted as a named handle. .size() and
        // mutations on the inner set are out of scope (would need to mint a handle and update law).
        NestedSetReceiver nr = nestedSetReceiverFor(recv)
        if (nr != null) {
            if (m == 'contains' && args.size() == 1) {
                Object e = translateInSort(args.get(0), nr.innerElemSort)
                return e == null ? null : member(nr.innerSet, e)
            }
            if (m == 'containsAll' && args.size() == 1) {
                Object q = translateNestedContainsAll(nr, args.get(0))
                if (q != null) return q
            }
            return null
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcInlineSetOp(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Phase 33 — inline set union / intersection on the receiver side: (s + t).contains(x)
        // and s.intersect(t).contains(x) lower lazily without minting a new set handle. The
        // operands must both be known sets with matching element sort; otherwise skip.
        SetBinop binop = setBinopFor(recv)
        if (binop != null) {
            if (m == 'contains' && args.size() == 1) {
                Object e = translateInSort(args.get(0), binop.elemSort)
                if (e == null) return null
                Object lMem = member(setFor(binop.leftKey), e)
                Object rMem = member(setFor(binop.rightKey), e)
                return setCombineMembership(binop.kind, lMem, rMem)
            }
            if (m == 'containsAll' && args.size() == 1) {
                Object q = translateContainsAllOnBinop(binop, args.get(0))
                if (q != null) return q
            }
            // .size() on a binop needs inclusion-exclusion (out of scope); other ops skip too.
            return null
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcCountOccurrences(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // xs.count(v) / old.a.count(v) -> the occurrence-count term. Lists route through bcount
        // bounded by [0, sizeOf) (Phase 41 — faithful to Groovy's GDK list count semantics under
        // size-changing mutations); arrays keep the unbounded count (Phase 12, permutation — fixed
        // size, no semantic mismatch). The receiver-name lookup tolerates both bare {@code xs} and
        // {@code old.xs} via {@link #isListName} stripping the {@code old$} prefix.
        if (m == 'count' && args.size() == 1 && !(args.get(0) instanceof ClosureExpression)) {
            // Phase 208 — a RANGE-subscript receiver (`r[0..<k].count(v)`) routes to the bounded range
            // oracle with its base/step axioms — the prefix-count spelling a merge/fill loop's
            // permutation invariant needs. Whole-array receivers keep their historic paths untouched.
            if (recv instanceof BinaryExpression &&
                ((BinaryExpression) recv).operation.type == Types.LEFT_SQUARE_BRACKET &&
                ((BinaryExpression) recv).rightExpression instanceof RangeExpression) {
                Object[] rh = listAggHandles(recv)
                if (rh != null) {
                    Object v = translate(args.get(0))
                    if (v == null) return null
                    return bcountRangeOf(rh[1], v, rh[2], rh[3])
                }
                return null
            }
            Object arr = arrayHandleFor(recv)
            if (arr != null) {
                Object v = translate(args.get(0))
                if (v == null) return null
                String rname = receiverArrayName(recv)
                if (rname != null && isListName(rname)) {
                    return session.bcount(arr, v, session.intLit(0L), sizeOf(rname))
                }
                // Phase 322 — an array's whole count meets its prefix count over the full length (an array's length
                // is fixed, so old.a's is a's).
                if (rname != null) noteWholeCount(arr, sizeOf(rname.startsWith('old$') ? rname.substring('old$'.length()) : rname))
                return session.count(arr, v)
            }
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcStringOps(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // Phase 46a — String-typed receivers route to the string-predicate translations
        // (startsWith/endsWith/contains/isEmpty) before the list-style named-receiver dispatch
        // below: the latter would mistakenly interpret {@code s.contains(p)} on a String as a
        // bounded existential over array indices.
        if (isStringReceiver(recv)) {
            Object strSort = session.declareSort('String')
            Object sH = translateInSort(recv, strSort)
            if (sH == null) return null
            // Phase 46b — {@code s.length()} and its GDK alias {@code s.size()} route to the
            // length oracle. {@code s.isEmpty()} lowers to {@code length(s) == 0} — replacing
            // the Phase-46a uninterpreted predicate with a length-coupled one, so
            // {@code s.isEmpty()} and {@code s.length() == 0} stay equivalent for the solver.
            if ((m == 'length' || m == 'size') && args.isEmpty()) return session.stringLength(sH)
            if (m == 'isEmpty' && args.isEmpty()) {
                return session.eq(session.stringLength(sH), session.intLit(0L))
            }
            if (args.size() == 1 && (m == 'startsWith' || m == 'endsWith' || m == 'contains')) {
                Object pH = translateInSort(args.get(0), strSort)
                if (pH == null) return null
                if (m == 'startsWith') return session.stringStartsWith(sH, pH)
                if (m == 'endsWith')   return session.stringEndsWith(sH, pH)
                if (m == 'contains')   return session.stringContainsSub(sH, pH)
            }
            // Phase 46e — {@code s.charAt(i)} returns the codepoint at position {@code i}. The
            // implicit bounds obligation ({@code 0 <= i < s.length()}) is synthesised by the
            // ObligationCollector as a {@link StringCharAtSite}, not here — translation returns
            // the value term only.
            if (m == 'charAt' && args.size() == 1) {
                Object idx = translate(args.get(0))
                return idx == null ? null : session.stringCharAt(sH, idx)
            }
            // Phase 47 — substring extraction. Groovy uses {@code (beginIndex, endIndex)} like
            // Java; Z3's {@code str.substr} takes {@code (offset, length)}. Convert by
            // {@code length = end - begin}. The single-arg form {@code s.substring(begin)} uses
            // {@code length = stringLength(s) - begin}. Implicit bounds obligations
            // ({@code 0 <= begin <= end <= length(s)}) live in the ObligationCollector.
            if (m == 'substring' && args.size() == 2) {
                Object begin = translate(args.get(0))
                Object end = translate(args.get(1))
                if (begin == null || end == null) return null
                Object len = session.minus(end, begin)
                return session.stringSubstring(sH, begin, len)
            }
            if (m == 'substring' && args.size() == 1) {
                Object begin = translate(args.get(0))
                if (begin == null) return null
                Object len = session.minus(session.stringLength(sH), begin)
                return session.stringSubstring(sH, begin, len)
            }
            // Phase 47 — {@code s.concat(t)} method form. The {@code +} operator form is
            // handled in {@link #translateBinary} where the type discrimination has the
            // operand handles already.
            if (m == 'concat' && args.size() == 1) {
                Object t = translateInSort(args.get(0), strSort)
                return t == null ? null : session.stringConcat(sH, t)
            }
            // Phase 47b/47f — {@code replace} / {@code replaceFirst} / {@code replaceAll}. Sound by
            // construction (the old {@code replace} path lowered replace-*all* to Z3's first-occurrence
            // {@code str.replace}, which over-claimed whenever the target occurred twice):
            //  (1) all-constant operands fold via the *real* Groovy/Java method → an exact literal. This
            //      works for any regex (the JDK computes it); a malformed regex/replacement just skips.
            //  (2) symbolic operands — {@code replace(CharSequence, CharSequence)} is literal replace-all,
            //      so it lowers to the uninterpreted replace-all model (sound weak axioms: absent ⇒ no-op,
            //      equal-length ⇒ length-preserving). {@code replaceFirst}/{@code replaceAll} take a *regex*:
            //      only a *plain-literal* pattern (no metacharacters) with a {@code $}/{@code \}-free
            //      replacement coincides with the string model — first-occurrence {@code str.replace} for
            //      {@code replaceFirst}, the replace-all model for {@code replaceAll}. Any real regex skips
            //      loudly rather than be mis-modelled as a literal substring.
            if ((m == 'replace' || m == 'replaceFirst' || m == 'replaceAll') && args.size() == 2) {
                String recvK = constStr(recv), oldK = constStr(args.get(0)), newK = constStr(args.get(1))
                if (recvK != null && oldK != null && newK != null) {
                    String folded
                    try {
                        folded = (m == 'replace')      ? recvK.replace(oldK, newK)
                               : (m == 'replaceFirst') ? recvK.replaceFirst(oldK, newK)
                               :                         recvK.replaceAll(oldK, newK)
                    } catch (Exception ignored) { return null }   // bad regex / replacement → honest skip
                    return session.litOfSort(strSort, folded)
                }
                Object oldSub = translateInSort(args.get(0), strSort)
                Object newSub = translateInSort(args.get(1), strSort)
                if (oldSub == null || newSub == null) return null
                if (m == 'replace') return session.stringReplaceAll(sH, oldSub, newSub)   // literal replace-all
                // replaceFirst / replaceAll: a plain-literal pattern + metachar-free replacement only.
                if (oldK == null || !isPlainLiteralRegex(oldK)) return null
                if (newK == null || newK.contains('$') || newK.contains('\\')) return null
                return (m == 'replaceFirst') ? session.stringReplace(sH, oldSub, newSub)
                                             : session.stringReplaceAll(sH, oldSub, newSub)
            }
            // Phase 47b — {@code s.indexOf(sub)} and {@code s.indexOf(sub, fromIndex)}.
            // Returns the leftmost position {@code i >= fromIndex} where {@code sub} occurs,
            // or {@code -1} if not found. No bounds obligation — {@code -1} is a legitimate
            // return value Groovy callers test against.
            if (m == 'indexOf' && args.size() == 1) {
                Object sub = translateInSort(args.get(0), strSort)
                if (sub == null) return null
                return session.stringIndexOf(sH, sub, session.intLit(0L))
            }
            if (m == 'indexOf' && args.size() == 2) {
                Object sub = translateInSort(args.get(0), strSort)
                Object from = translate(args.get(1))
                if (sub == null || from == null) return null
                return session.stringIndexOf(sH, sub, from)
            }
            // Phase 47c — {@code s.matches(regex)} for regex literals the inline parser can
            // handle (literals, alternation, concatenation, {@code .}, {@code */+/?},
            // character classes {@code [a-z]}/{@code [abc]}, groups). Unsupported features
            // return null and surface as honest skips.
            if (m == 'matches' && args.size() == 1) {
                return regexMatch(sH, args.get(0), recv)
            }
            // Phase 47f — {@code s.lastIndexOf(sub)} as uninterpreted with weak axioms.
            // Groovy's no-arg default for fromIndex is {@code length(s)} (search the whole string).
            if (m == 'lastIndexOf' && args.size() == 1) {
                Object sub = translateInSort(args.get(0), strSort)
                if (sub == null) return null
                return session.stringLastIndexOf(sH, sub, session.stringLength(sH))
            }
            if (m == 'lastIndexOf' && args.size() == 2) {
                Object sub = translateInSort(args.get(0), strSort)
                Object from = translate(args.get(1))
                if (sub == null || from == null) return null
                return session.stringLastIndexOf(sH, sub, from)
            }
            // Phase 47g — case folding. Uninterpreted with per-literal pinning (ASCII via
            // Locale.ROOT) and structural axioms (length, idempotence, cascade).
            if (m == 'toUpperCase' && args.isEmpty()) return session.stringToUpper(sH)
            if (m == 'toLowerCase' && args.isEmpty()) return session.stringToLower(sH)
            // Phase 47i — {@code s.reverse()} (GDK). Uninterpreted with per-literal pinning; literal
            // involution and length fall out, symbolic identities are out (no universals — see 47g).
            if (m == 'reverse' && args.isEmpty()) return session.stringReverse(sH)
            // Phase 427 — `s.trim()`, exactly: Java's leading/trailing characters `<= ' '` removed
            if (m == 'trim' && args.isEmpty()) return session.stringTrim(sH)
            // Phase 100 — `s.next(i)` / `s.next()` (Groovy 6: the last character incremented by `i`, default 1
            // — `'A'.next(2) == 'C'`, `'A'.next(25) == 'Z'`). First slice: *single-character* receivers, ASCII,
            // no wraparound. Modelled as a fresh single-char string whose code point is `charAt(s,0) + i`,
            // *conditioned* on `s` being single-char — so a multi-character receiver leaves the result
            // unconstrained (honest "could not decide"), never a wrong answer. Range membership (`in 'A'..'Z'`,
            // Phase 99b) bridges to the result's char code in Z3, so `'A'.next(i)` for `i in 0..25` proves
            // `result in 'A'..'Z'`.
            if (m == 'next' && args.size() <= 1) {
                Object iH = args.isEmpty() ? session.intLit(1L) : translate(args.get(0))
                if (iH == null) return null
                Object zero = session.intLit(0L), one = session.intLit(1L)
                Object r = session.varOfSort('next$' + (quantCounter++), strSort)
                Object sSingle = session.eq(session.stringLength(sH), one)
                session.assertExpr(session.implies(sSingle, session.and([
                    session.eq(session.stringLength(r), one),
                    session.eq(session.stringCharAt(r, zero),
                               session.plus(session.stringCharAt(sH, zero), iH))])))
                return r
            }
            // {@code s.equalsIgnoreCase(t)} ≡ {@code toLower(s) == toLower(t)}. ASCII-faithful,
            // matches the Locale.ROOT contract used at the literal mint.
            if (m == 'equalsIgnoreCase' && args.size() == 1) {
                Object t = translateInSort(args.get(0), strSort)
                if (t == null) return null
                return session.eq(session.stringToLower(sH), session.stringToLower(t))
            }
            return null   // unsupported op on a String receiver — honest skip, don't fall through to list dispatch
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcNamedReceiverOracle(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // size() / isEmpty() / contains() need a named receiver for their oracle. The receiver
        // can be a bare {@code xs} (VariableExpression) or {@code old.xs} (PropertyExpression with
        // an old receiver) — the old form maps to the entry-snapshot key {@code old$xs}, which
        // checkPath pins to the entry value before any size-changing mutation runs.
        String rn = null
        if (!mce.implicitThis && recv instanceof VariableExpression) {
            rn = ((VariableExpression) recv).name
        } else if (recv instanceof PropertyExpression && isOldReceiver(((PropertyExpression) recv).objectExpression)) {
            rn = 'old$' + ((PropertyExpression) recv).propertyAsString
        }
        if (rn != null) {
            if (m == 'size' && args.isEmpty()) {
                return sizeOf(rn)
            }
            if (m == 'isEmpty' && args.isEmpty()) {
                return session.eq(sizeOf(rn), session.intLit(0L))
            }
            // Phase 511 — `xs.contains(null)`: some element is null, by its flags (so `!xs.contains(null)` states each
            // isn't); a primitive array's never is
            Expression a0 = args.size() == 1 ? args.get(0) : null
            if (m == 'contains' && (a0 instanceof ConstantExpression && ((ConstantExpression) a0).value == null ||
                    a0 instanceof VariableExpression && ((VariableExpression) a0).name == 'null')) {
                if (rn.startsWith('old$') || !hasElementNullity(rn)) return null
                ClassNode dt = declaredTypeOf(rn)
                if (dt != null && dt.isArray() && ClassHelper.isPrimitiveType(dt.componentType) ||
                    nonNullElementContainers.contains(rn)) return session.boolLit(false)
                Object iv = session.boundIntVar('containsNull$q' + (quantCounter++))
                // the negation of `xs.every { it != null }`'s quantifier, triggered as it is, by the element
                return session.not(session.forall([iv], session.implies(session.and([session.le(session.intLit(0L), iv),
                    session.lt(iv, sizeOf(rn))]), session.not(session.eq(session.select(elementNullityFor(rn), iv),
                    session.intLit(1L)))), [session.select(arrayFor(rn), iv)]))
            }
            if (m == 'contains' && args.size() == 1) {
                // Precise membership: ∃ i. 0 <= i < rn.size ∧ rn[i] == y, over the modelled contents
                // (an upgrade from the old opaque uninterpreted predicate — `contains` now relates to
                // actual element values, e.g. `xs.contains(xs[k])`).
                Object y = translate(args.get(0))
                if (y == null) return null
                Object iv = session.boundIntVar('contains$q' + (quantCounter++))
                Object sel = session.select(arrayFor(rn), iv)
                Object range = session.and([session.le(session.intLit(0L), iv), session.lt(iv, sizeOf(rn))])
                Object eq = session.eq(sel, y)
                // Phase 492 — a null element is one only a null is (`[null].contains(0)` is false), as its `==` is
                Object nulls = rn.startsWith('old$') ? null : elementNullsOf(rn)
                Object yNull = nulls == null ? null : otherSideNullity(args.get(0))
                if (yNull != null) {
                    Object iNull = session.eq(session.select(nulls, iv), session.intLit(1L))
                    eq = yNull == session.boolLit(false) ? session.and([session.not(iNull), eq]) :
                        session.ite(session.or([iNull, yNull]), session.and([iNull, yNull]), eq)
                }
                return session.exists([iv], session.and([range, eq]), [sel])
            }
            // Phase 39 — common non-mutating list idioms as syntactic sugar for the existing
            // array-access path. {@code xs.get(i)} → {@code (select xs i)}; the bounds check
            // travels through the existing IndexSite machinery because BodyEncoder's
            // ObligationCollector lifts the same shape (xs.get(i) is also a deref site).
            if (m == 'get' && args.size() == 1) {
                Object idx = translate(args.get(0))
                return idx == null ? null : session.select(arrayFor(rn), idx)
            }
            // {@code xs.first()} / {@code xs.head()} → {@code xs[0]}. Sugar; the caller still
            // needs {@code xs.size() > 0} to discharge the implicit bounds check on xs[0].
            if ((m == 'first' || m == 'head') && args.isEmpty()) {
                return session.select(arrayFor(rn), session.intLit(0L))
            }
            // {@code xs.last()} → {@code xs[size - 1]}.
            if (m == 'last' && args.isEmpty()) {
                Object lastIdx = session.minus(sizeOf(rn), session.intLit(1L))
                return session.select(arrayFor(rn), lastIdx)
            }
        }
        return NO_MATCH
    }

    /** translateMethodCall registry — see {@link #NO_MATCH} for the return convention. */
    private Object tmcEqualsNumeric(MethodCallExpression mce, String m, Expression recv, List<Expression> args) {
        // equals(): accept the method form of numeric equality, x.equals(y) === x == y.
        if (m == 'equals' && args.size() == 1) {
            Object l = translate(recv)
            Object r = translate(args.get(0))
            return (l == null || r == null) ? null : session.eq(l, r)
        }
        return NO_MATCH
    }


    /**
     * Phase 8a — pure same-class function calls. Three cases, in order:
     * <ol>
     *   <li><b>Closed evaluation:</b> all arguments fold to constants → compute the call to a
     *       literal ({@code pow2(10)} → 1024), via {@link PureEvaluator}.</li>
     *   <li><b>Bounded symbolic unfolding:</b> a symbolic argument with fuel remaining → inline the
     *       function's (single-expression) body, substituting the arguments, and translate that —
     *       re-entering here for nested calls, so recursion unfolds one level per call. A ternary
     *       body becomes an {@code ite}. (cf. F\*'s {@code fuel}.)</li>
     *   <li><b>Uninterpreted bottom:</b> fuel exhausted, or a body we can't inline → model the call
     *       as an unknown-but-fixed integer {@link SmtSession#uninterpretedFunc}. Sound: the result
     *       is constrained only through the levels actually unfolded.</li>
     * </ol>
     * {@link #unfoldDepth} is a per-encoder (≈ per-VC) total-unfold budget; it only decrements, which
     * guarantees termination. A consequence is that two separate applications of the same function in
     * one obligation may unfold to different depths, so proofs that rely on syntactically equating
     * them are not guaranteed — that is the inductive case (Phase 7), not this one.
     */
    private Object translateCall(Expression e) {
        // Phase 218 — @Pure admission: a registry-spec'd JDK method in a contract/body expression
        // becomes an uninterpreted function whose defining axiom is the SPEC's own @Ensures, guarded
        // by its @Requires. Tried first: it needs no PureEvaluator and covers cross-class statics.
        Object spec = translateSpecCall(e)
        if (spec != null) return spec

        if (pureEvaluator == null) return null

        // (1) closed evaluation
        Long v = pureEvaluator.tryEvaluate(e)
        if (v != null) return session.intLit(v)

        PureEvaluator.Call c = pureEvaluator.callInfo(e)
        // Phase 558 — or a contracted @Pure function (`frames(left, rolls, i)` under a @Requires): the same shared
        // term, defined by its body where its @Requires holds. Before, such a call was no term at all, and a contract
        // naming it was outside the fragment
        if (c == null) c = pureEvaluator.guardedCallInfo(e)
        if (c == null) {
            // Phase 401 — inside a pure helper's body a CONTRACTED call (no pure function itself) is its @Ensures'
            // value (`viaLiteral() { isqrt(5) }`): the body failed to translate, so the helper's own symbol was left
            // unconstrained, whatever its callee promised
            // Phase 450 — and in a condition (`g(a) ? a.size() : 0`, `if (g(a))`): a statement's call is hoisted to a
            // local and replayed, but a condition's wasn't, so its @Ensures was never read
            if ((pureBodyDepth > 0 || conditionDepth > 0) && contractedValue != null) return contractedValue.call(e)
            return null   // not a same-class call — outside the fragment
        }

        // The call as a *shared* uninterpreted symbol f#(args). Two occurrences of the same call are the
        // same term (congruence) — which is what lets an inductive proof equate `chain(u,d)` with the
        // hypothesis's `chain(next[u],d-1)`, where the old inline-the-body unfolding produced unequal terms
        // at different fuel depths.
        // Phase 211 — each argument in its DECLARED sort: a String-typed parameter of a pure helper
        // (`pads(String pad, int k)`) must arrive as a String term, or the UF declaration and every
        // occurrence's congruence break on a sort mismatch. Int params keep the historic translate path.
        ClassNode[] pts = pureEvaluator.paramTypes(c)
        List<Object> handles = new ArrayList<Object>()
        for (int ai = 0; ai < c.args.size(); ai++) {
            Expression a = c.args.get(ai)
            ClassNode pt = (pts != null && ai < pts.length) ? pts[ai] : null
            // Phase 550 — a String actual for a formal of another type (`sb(Object o)` called as `sb('k')`: an Object is an
            // Int handle, a String a String term): no shared symbol can take it — `declare-fun sb (Int) Int` was applied to
            // a String and the method's implicit checks crashed. Declined: the call is no pure term here, and its contract
            // (or its frame) reads it instead. (Comparing sorts generally declined enum lattices' calls, whose static
            // types don't always name the sort they translate in.)
            ClassNode at = pt != null && pt.name != 'java.lang.String' ? staticTypeOf(a) : null
            if (at != null && at.name == 'java.lang.String') return null
            Object h = (pt != null && pt.name == 'java.lang.String')
                ? translateInSort(a, session.declareSort('String'))
                : translate(a)
            if (h == null) return null
            handles.add(h)
        }
        // The call's shared symbol f#(args). Int-returning helpers keep the historic Int-only declaration
        // (byte-identical to before); a helper whose return type is an enum or Boolean (e.g. a security
        // lattice's leq/join/meet) is declared over its real range sort via applyUF, which also infers the
        // domain sorts from the argument handles. Without this, an enum-sorted argument hits a sort mismatch
        // against the Int-only declaration. The range comes from the callee's signature, so it is stable
        // across occurrences (congruence) even before the body is unfolded.
        ClassNode pureRt = pureEvaluator.returnType(c)
        // Phase 469 — a function reading state (a field, an array's or a list's contents) takes that state's current
        // value as further arguments, under its own symbol (`h$st`: never one of an overload's): two calls agree only in
        // one state. Where no snapshot names the state, each call is its own value (still defined by the body below).
        PureEvaluator.StateReads reads = pureEvaluator.stateReads(c)
        List<Object> state = reads == null ? null : stateSnapshot(reads, c.args)
        Object fSharp
        String fresh = null
        if (state == null) {
            fresh = c.name + '#call' + (havocCounter++)
            fSharp = isNonIntPureRange(pureRt) ? session.varOfSort(fresh, sortFor(pureRt)) : session.intVar(fresh)
        } else if (!state.isEmpty()) {
            List<Object> all = new ArrayList<Object>(handles)
            all.addAll(state)
            fSharp = session.applyUF(c.name + '$st', all, isNonIntPureRange(pureRt) ? sortFor(pureRt) : session.intSort())
        } else {
            fSharp = isNonIntPureRange(pureRt)
                ? session.applyUF(c.name, handles, sortFor(pureRt))
                : session.uninterpretedFunc(c.name, handles)
        }

        // Assert its defining equation f#(args) == body[params↦args] (the function's definition — sound by
        // its purity). Asserted once per distinct term and fuel-bounded, so recursion unfolds to a finite
        // depth *as equations* over the shared symbol — making the definition visible across a lemma boundary
        // (Phase 8a, the recursive-defs-in-contracts upgrade). When fuel runs out, or the body is un-encodable,
        // f#(args) is left fully uninterpreted — a sound over-approximation.
        // Phase 558 — a guarded function's equation holds where its @Requires does. Outside it the body may throw, or
        // recurse without end (its measure is proved under the @Requires only): an equation asserted there could be
        // unsatisfiable, and prove anything. A guard that doesn't translate leaves the term undefined.
        Object[] guardSpec = c.guarded ? pureEvaluator.guardOf(c) : null
        Object guard = guardSpec == null ? null : translateInstantiated((Expression) guardSpec[1], (List<String>) guardSpec[0], c.args)
        boolean definable = guardSpec == null || guard != null
        if (definable && unfoldDepth > 0 && definedCalls.add(fSharp)) {
            List<Expression> loopFacts = new ArrayList<Expression>()
            Expression body = pureEvaluator.unfoldBody(c, loopFacts)
            if (body != null) {
                int prev = unfoldDepth
                unfoldDepth = prev - 1
                if (guard != null) session.pushAssertGuard(guard)
                try {
                    // Phase 211 — a String-valued body translates in the String sort (its ternary
                    // branches are String terms); other ranges keep the historic natural translation.
                    pureBodyDepth++
                    Object bodyH
                    try {
                        bodyH = (pureRt != null && pureRt.name == 'java.lang.String')
                            ? translateInSort(body, session.declareSort('String'))
                            : translate(body)
                    } finally { pureBodyDepth-- }
                    if (bodyH != null) session.assertExpr(session.eq(fSharp, bodyH))
                    if (bodyH != null) fresh = null   // Phase 471 — defined by its body: a value the state fixes
                    // Phase 355 — a summarised loop's exit facts over its fresh `$loopK$…` names (each one it can't
                    // translate is left out: weaker, still sound)
                    if (bodyH != null) for (Expression lf : loopFacts) {
                        Object fh = translate(lf)
                        if (fh != null) session.assertExpr(fh)
                    }
                } finally {
                    if (guard != null) session.popAssertGuard()
                    unfoldDepth = prev
                }
            }
        }
        if (fresh != null) {
            session.witnessTaints().add('unknown:' + fresh)   // Phase 472 — for every obligation's failing call
        }
        return fSharp
    }

    /** Phase 469 — the current values of what a function reads ({@link PureEvaluator.StateReads}): each field's value,
     *  or its contents; each container argument's contents. Null when an argument isn't a named container, or a value
     *  doesn't translate. */
    private List<Object> stateSnapshot(PureEvaluator.StateReads reads, List<Expression> args) {
        List<Object> out = new ArrayList<Object>()
        for (String f : reads.fields) {
            if (contentsSnapshot(f, out)) continue
            Object v = translate(new VariableExpression(f))
            if (v == null) return null
            out.add(v)
        }
        for (Integer i : reads.params) {
            Expression a = args.get(i)
            String n = a instanceof VariableExpression ? ((VariableExpression) a).name :
                a instanceof PropertyExpression && ((PropertyExpression) a).objectExpression instanceof VariableExpression &&
                    ((VariableExpression) ((PropertyExpression) a).objectExpression).isThisExpression() ?
                    ((PropertyExpression) a).propertyAsString : null
            if (n == null || !contentsSnapshot(n, out)) return null
        }
        out
    }

    /** Phase 469 — a container name's contents, added to {@code out}: a map's values and keys, a set's members, an
     *  array's or a list's elements and size. False when {@code n} names none of them. */
    private boolean contentsSnapshot(String n, List<Object> out) {
        if (isMapName(n)) { out.add(mapValsFor(n)); out.add(mapKeysFor(n)); out.add(mapVnullFor(n)); return true }   // Phase 483 — its nulls too
        if (isSetName(n)) { out.add(setFor(n)); return true }
        if (isArrayTyped(n) || isListTyped(n)) { out.add(arrayFor(n)); out.add(sizeOf(n)); return true }
        false
    }

    /**
     * Lower {@code Sets.boundedBy(s, n)} (the cardinality axiom) to
     * {@code card(s) <= n ∧ (card(s) < n ∨ coverage)} where {@code coverage} is the
     * "every domain element ∈ s" predicate. Two element-sort cases:
     *
     * - **Int** (Phase 19): {@code coverage = ∀ i. 0 <= i < n ⟹ i ∈ s} — bounded universal over
     *   {@code [0, n)}, the natural domain when {@code s} is Int-element.
     * - **Enum** (Phase 29): {@code coverage = c1 ∈ s ∧ … ∧ cN ∈ s} — finite conjunction over
     *   the enum's constants, applied when {@code n} folds to the enum's domain size. Without an
     *   ordering on the enum sort there is no "first n constants" notion, so non-matching {@code n}
     *   skips with an honest "outside fragment" diagnostic.
     */
    /** Ground UF terms whose spec-derived defining axiom has been asserted (assert-once per term). */
    private final Set<Object> specDefined = new HashSet<Object>()

    /**
     * Phase 218 — {@code @Pure} admission for external-spec methods. {@code Math.abs(E)} (in a contract
     * or body expression) becomes the uninterpreted term {@code jdk$java_lang_Math$abs(E)} with, asserted
     * once per ground term, the guarded instantiation of the skeleton's own contract:
     * {@code requires[a↦E] ⟹ ensures[result↦UF(E), a↦E]}. The guard is what keeps the edge honest —
     * where the context admits a requires-violating argument, no facts flow and the term stays opaque.
     * A spec with no @Ensures yields a bare (opaque) UF: sound, weak, honest. v1 fragment: int-like
     * signatures; non-{@code @Pure} specs are refused (an impure method is not a function).
     */
    private Object translateSpecCall(Expression e) {
        if (!(e instanceof MethodCall)) return null
        String name = ((MethodCall) e).methodAsString
        if (name == null) return null
        String fqn = specOwnerFqn(e)
        if (fqn == null) return null
        List<Expression> args = e instanceof MethodCallExpression ? argList((MethodCallExpression) e)
            : (((StaticMethodCallExpression) e).arguments instanceof ArgumentListExpression ?
               ((ArgumentListExpression) ((StaticMethodCallExpression) e).arguments).expressions : null)
        if (args == null) return null
        // Phase 219 — typed disambiguation for same-arity overload pairs (abs(int)/abs(long)):
        // confident static inference per argument ('int'/'long', null = wildcard); a confident
        // contradiction with the matched spec's formals declines admission rather than mis-bind.
        List<String> argKinds = args.collect { Expression a -> staticNumericKind(a) }
        MethodNode spec = SpecRegistry.lookup(fqn, name, args.size(), argKinds)
        if (spec == null || !SpecRegistry.isPure(spec)) return null
        for (int ki = 0; ki < args.size(); ki++) {
            String kind = argKinds.get(ki)
            String formal = spec.parameters[ki].type.name
            if (kind != null && formal in ['int', 'long', 'java.lang.Integer', 'java.lang.Long'] &&
                kind != (formal.contains('Long') || formal == 'long' ? 'long' : 'int')) {
                return null
            }
        }
        boolean boolRet = spec.returnType?.name in ['boolean', 'java.lang.Boolean']   // predicates (Character.isDigit)
        if (!spec.parameters.every { Parameter p -> isIntLikeType(p.type) } ||
            !(isIntLikeType(spec.returnType) || boolRet)) return null
        List<Object> handles = new ArrayList<Object>()
        for (Expression a : args) {
            Object h = translate(a)
            if (h == null) return null
            handles.add(h)
        }
        Object uf = session.applyUF('jdk$' + fqn.replace('.', '_') + '$' + name, handles,
            boolRet ? session.boolSort() : session.intSort())
        if (specDefined.add(uf)) {
            Expression ensAst = SpecRegistry.contractAst(spec, 'ensures')
            if (ensAst != null) {
                Expression reqAst = SpecRegistry.contractAst(spec, 'requires')
                // bind the skeleton's formals to the actual handles (and `result` to the UF term),
                // translate the contract in that scope, then restore — no AST substitution needed.
                Map<String, Object> saved = new LinkedHashMap<String, Object>()
                spec.parameters.eachWithIndex { Parameter p, int i ->
                    saved.put(p.name, peekVar(p.name)); bind(p.name, handles.get(i))
                }
                saved.put('result', peekVar('result')); bind('result', uf)
                try {
                    Object ens = translateBool(ensAst)
                    Object req = reqAst != null ? translateBool(reqAst) : null
                    if (ens != null && (reqAst == null || req != null)) {
                        Object axiom = req == null ? ens : session.implies(req, ens)
                        session.assertExpr(axiom)
                        // Phase 231 — VERIFY_EXPLAIN heritage: the admission axiom is a trusted fact
                        if (Reporter.EXPLAIN) {
                            session.explainNoteFact("TRUSTED spec ${fqn}#${name} admission axiom".toString(), axiom)
                        }
                    }
                } finally {
                    saved.each { String n, Object h -> if (h != null) bind(n, h) else env.remove(n) }
                }
            }
        }
        uf
    }

    /** Confident static numeric kind of an expression — 'int', 'long', or null (unknown/wildcard).
     *  Only shapes whose kind is certain answer: declared-type variables, literals, casts, unary
     *  minus, ternaries with agreeing branches, and arithmetic (long if either side is long). */
    private String staticNumericKind(Expression e) {
        if (e instanceof MethodCall && (e instanceof MethodCallExpression || e instanceof StaticMethodCallExpression)) {
            // a nested spec call's kind is its matched skeleton's return type (Math.min(x, hi) inside
            // Math.max(lo, …)); resolution recurses through the same typed lookup
            String fqn = specOwnerFqn((Expression) e)
            if (fqn != null) {
                List<Expression> inner = e instanceof MethodCallExpression ? argList((MethodCallExpression) e)
                    : (((StaticMethodCallExpression) e).arguments instanceof ArgumentListExpression ?
                       ((ArgumentListExpression) ((StaticMethodCallExpression) e).arguments).expressions : null)
                if (inner != null) {
                    MethodNode nested = SpecRegistry.lookup(fqn, ((MethodCall) e).methodAsString, inner.size(),
                        inner.collect { Expression a -> staticNumericKind(a) })
                    String rn = nested?.returnType?.name
                    if (rn == 'long' || rn == 'java.lang.Long') return 'long'
                    if (rn in ['int', 'java.lang.Integer', 'char', 'java.lang.Character', 'short', 'byte']) return 'int'
                }
            }
            return null
        }
        if (e instanceof CastExpression) {
            String n = ((CastExpression) e).type?.name
            if (n == 'long' || n == 'java.lang.Long') return 'long'
            if (n == 'int' || n == 'java.lang.Integer') return 'int'
            return staticNumericKind(((CastExpression) e).expression)
        }
        if (e instanceof ConstantExpression) {
            Object v = ((ConstantExpression) e).value
            if (v instanceof Long) return 'long'
            if (v instanceof Integer || v instanceof Short || v instanceof Byte) return 'int'
            return null
        }
        if (e instanceof VariableExpression) {
            String vn = ((VariableExpression) e).name
            ClassNode t = scalarTypes.get(vn)
            if (t == null && vcMethod != null) {
                Parameter mp = vcMethod.parameters.find { it.name == vn }   // contract/body formals
                t = mp?.type
            }
            String n = t?.name
            if (n == 'long' || n == 'java.lang.Long') return 'long'
            if (n in ['int', 'java.lang.Integer', 'short', 'java.lang.Short', 'byte', 'java.lang.Byte', 'char', 'java.lang.Character']) return 'int'
            // Phase 346 — a local isn't in scalarTypes; its declared width is in integralNames (Phase 333, a name
            // declared both int and long dropped), so `int t = Math.abs(i)` over a local `int i` picks abs(int)
            Integer bits = t == null ? integralNames?.get(vn) : null
            if (bits == 64) return 'long'
            if (bits != null) return 'int'   // a byte's or short's arithmetic is an int's (Phase 552)
            return null
        }
        if (e instanceof UnaryMinusExpression) return staticNumericKind(((UnaryMinusExpression) e).expression)
        if (e instanceof TernaryExpression) {
            String a = staticNumericKind(((TernaryExpression) e).trueExpression)
            String b = staticNumericKind(((TernaryExpression) e).falseExpression)
            return a == b ? a : (a == 'long' || b == 'long' ? 'long' : null)
        }
        if (e instanceof BinaryExpression) {
            int op = ((BinaryExpression) e).operation.type
            if (op in [Types.PLUS, Types.MINUS, Types.MULTIPLY, Types.MOD, Types.REMAINDER, Types.INTDIV]) {
                String a = staticNumericKind(((BinaryExpression) e).leftExpression)
                String b = staticNumericKind(((BinaryExpression) e).rightExpression)
                if (a == 'long' || b == 'long') return 'long'
                if (a == 'int' && b == 'int') return 'int'
            }
            return null
        }
        null
    }

    /** The registry FQN a call's receiver denotes: a resolved ClassExpression / static-call owner, a
     *  bare capitalised name (contract re-parses are unresolved — try the auto-import packages), or a
     *  fully-qualified property chain (`java.util.Objects`). Null when no spec exists. */
    private static String specOwnerFqn(Expression e) {
        if (e instanceof StaticMethodCallExpression) {
            String n = ((StaticMethodCallExpression) e).ownerType?.name
            return SpecRegistry.hasSpec(n) ? n : null
        }
        if (!(e instanceof MethodCallExpression)) return null
        Expression obj = ((MethodCallExpression) e).objectExpression
        if (obj instanceof ClassExpression) {
            String n = ((ClassExpression) obj).type?.name
            return SpecRegistry.hasSpec(n) ? n : null
        }
        if (obj instanceof VariableExpression) {
            String n = ((VariableExpression) obj).name
            if (n != null && !n.isEmpty() && Character.isUpperCase(n.charAt(0))) {
                for (String p : ['java.lang.', 'java.util.']) {
                    if (SpecRegistry.hasSpec(p + n)) return p + n
                }
            }
            return null
        }
        if (obj instanceof PropertyExpression) {
            String n = obj.text
            return SpecRegistry.hasSpec(n) ? n : null
        }
        null
    }

    private Object translateSetsBounded(Expression setExpr, Expression nExpr) {
        String key = setKeyFor(setExpr)
        if (key == null) return null
        Object nH = translate(nExpr)
        if (nH == null) return null
        Object setH = setFor(key)
        Object card = cardOf(setH)
        Object elemSort = setKeySortForKey(key)
        if (elemSort == session.intSort()) {
            // Phase 31 — record the bound so a later s.containsAll(t) on Int sets can find a
            // domain to range its universal over. Side-effect, scoped per encoder/session.
            intSubsetBounds.put(key, nH)
            Object everyDomain = domainCoverageForall(setH, nH)
            return session.and([session.le(card, nH), session.or([session.lt(card, nH), everyDomain])])
        }
        // Phase 29 — enum case: only meaningful when n matches the enum's domain size.
        ClassNode enumType = elementTypeForSetKey(key)
        if (enumType != null && (enumType.isEnum() || isEnumLikeType(enumType))) {
            Long nLong = tryFoldToLong(nExpr)
            int enumSize = enumConstantNames(enumType).size()
            if (nLong != null && nLong.longValue() == (long) enumSize) {
                Object everyEnum = finiteEnumCoverage(setH, enumType)
                return session.and([session.le(card, nH), session.or([session.lt(card, nH), everyEnum])])
            }
        }
        null   // non-matching n or unsupported element sort — honest skip
    }

    /**
     * Translate {@code Forall.range(lo, hi, { i -> body })} to the bounded
     * universal {@code ∀ i. (lo <= i < hi) ⇒ body}. The closure's single
     * parameter is bound to a fresh quantified integer while the body is
     * translated — shadowing any same-named variable in scope, restored
     * afterwards — and the {@code (select arr i)} terms the body produces become
     * the quantifier's instantiation triggers.
     */
    private Object translateForallRange(Expression lo, Expression hi, ClosureExpression clo) {
        String pname = closureParamName(clo)
        Expression bodyExpr = singleExprOf(clo?.code)
        if (pname == null || bodyExpr == null) return null
        return emitForall(pname, translate(lo), translate(hi), bodyExpr, null)
    }

    /**
     * {@code Sorted.ascending(a)} (and {@code descending} / {@code strictlyAscending} /
     * {@code strictlyDescending}) over a bare array/list variable — the canonical sortedness
     * precondition, emitted as the flat two-variable axiom
     * {@code ∀ j,k. 0 <= j < k < n ⇒ a[j] R a[k]} with the multi-pattern trigger {@code {a[j], a[k]}}
     * (via {@link SmtBackend#forallMultiPattern}). This pins the instantiation the hand-nested
     * {@code every} leaves to Z3's auto-pattern, so the random-access "gap" fact ({@code a[i] R a[mid]})
     * fires in one deterministic step. Pure sugar over the asserted fact — no new assumption.
     *
     * <p>The element comparison ({@code <=} / {@code <}) rides Z3's numeric order, so an Int or exact-Real
     * element sort verifies and any other (e.g. String) cleanly skips via the {@code try} — the term is
     * only built here, never asserted, so a sort-mismatch throw can't corrupt the session.
     */
    private Object translateSorted(String m, Expression arg, boolean gdk = false) {
        if (!(arg instanceof VariableExpression)) return null
        boolean strict, ascending
        switch (m) {
            case 'ascending':          ascending = true;  strict = false; break
            case 'descending':         ascending = false; strict = false; break
            case 'strictlyAscending':  ascending = true;  strict = true;  break
            case 'strictlyDescending': ascending = false; strict = true;  break
            default: return null
        }
        String name = ((VariableExpression) arg).name
        try {
            Object arr = arrayFor(name)
            Object hi = sizeOf(name)
            if (arr == null || hi == null) return null
            Object jv = session.boundIntVar('sortJ$q' + (quantCounter++))
            Object kv = session.boundIntVar('sortK$q' + (quantCounter++))
            Object aj = session.select(arr, jv)
            Object ak = session.select(arr, kv)
            if (aj == null || ak == null) return null
            Object range = session.and([session.le(session.intLit(0L), jv), session.lt(jv, kv), session.lt(kv, hi)])
            Object rel = ascending ? (strict ? session.lt(aj, ak) : session.le(aj, ak))
                                   : (strict ? session.lt(ak, aj) : session.le(ak, aj))
            // Phase 492 — Groovy's own `isSorted()` puts nulls first (measured: `[null, 1]` is sorted, `[1, null]` isn't);
            // `Sorted.ascending(xs)` compares each pair, so a null in one throws (`[null]` alone is sorted)
            Object nulls = elementNullsOf(name)
            if (nulls != null) {
                Object one = session.intLit(1L)
                Object nj = session.eq(session.select(nulls, jv), one)
                Object nk = session.eq(session.select(nulls, kv), one)
                rel = gdk ? session.ite(nj, session.boolLit(true), session.and([session.not(nk), rel])) :
                    session.and([session.not(nj), session.not(nk), rel])
            }
            Object body = session.implies(range, rel)
            return session.forallMultiPattern([jv, kv], body, [aj, ak])
        } catch (Exception ignored) {
            return null   // unmodelled element sort / no size oracle → honest skip
        }
    }

    /**
     * Phase 99 — `i in lo..hi` and `(lo..hi).contains(i)` for an *integer* range and integer value. The
     * default `..`/`..<` range has step 1, so every integer in the (order-agnostic) interval is a member —
     * i.e. {@code contains} coincides exactly with {@link #translateContainsWithinBounds} there. Guarded to
     * integral endpoints AND an integral value: for a decimal range or value the two diverge (a
     * step-sensitive `(1..3).contains(2.5)` is {@code false} while 2.5 is *within bounds*), so those skip.
     */
    private Object translateIntRangeContains(Expression rangeRecv, Expression value) {
        if (!(rangeRecv instanceof RangeExpression)) return null
        RangeExpression re = (RangeExpression) rangeRecv
        // Integer range (step 1, integer endpoints) — so contains is integer membership = bounds. The endpoint
        // literals carry a reliable type; the queried value is a free closure variable (AST type Object), so
        // gate it by its *modelled sort* instead: an Int term is fine, a decimal/Real one is skipped because
        // step-sensitive contains diverges from pure bounds there (a non-Int term makes the bounds comparison
        // throw inside translateContainsWithinBounds → a clean null skip anyway).
        if (!isIntLikeType(re.from?.getType()) || !isIntLikeType(re.to?.getType())) return null
        Object vH = translate(value)
        if (vH == null || session.isReal(vH)) return null
        return translateContainsWithinBounds(rangeRecv, value)
    }

    /**
     * Phase 99b — `s in 'A'..'Z'` / `('A'..'Z').contains(s)` for a single-character {@code String} range.
     * Such a range *is* the regex character class {@code [A-Z]}, so it lowers to {@code str.in_re(s,
     * re.range('A','Z'))} — the identical construction the regex engine uses for {@code [a-z]} (Phase 47d).
     * That gives the semantics for free: {@code re.range} matches exactly one character in the code-point
     * interval, so a multi-character or empty {@code s} is (correctly) a non-member, no length constraint
     * needed. Endpoints are constant single-char Strings, so direction and {@code ..<}/{@code <..} exclusivity
     * collapse to constant code-point arithmetic on the {@code [lo, hi]} interval; an empty interval matches
     * nothing. The value must be String-typed (multi-char / symbolic endpoints, or a non-String value, skip).
     */
    private Object translateStringRangeContains(Expression rangeRecv, Expression value) {
        if (!(rangeRecv instanceof RangeExpression) || !isStringReceiver(value)) return null
        RangeExpression re = (RangeExpression) rangeRecv
        Integer fromCode = singleCharCode(re.from)
        Integer toCode = singleCharCode(re.to)
        if (fromCode == null || toCode == null) return null
        int lo, hi
        if (fromCode <= toCode) {                 // ascending: exclusiveLeft drops `from`, exclusiveRight `to`
            lo = fromCode + (re.exclusiveLeft ? 1 : 0); hi = toCode - (re.exclusiveRight ? 1 : 0)
        } else {                                  // descending: the `to` endpoint is the minimum
            lo = toCode + (re.exclusiveRight ? 1 : 0); hi = fromCode - (re.exclusiveLeft ? 1 : 0)
        }
        Object strSort = session.declareSort('String')
        Object vH = translateInSort(value, strSort)
        if (vH == null) return null
        if (lo > hi) return session.boolLit(false)   // empty range — nothing is a member
        Object regex = session.reRange(session.litOfSort(strSort, String.valueOf((char) lo)),
                                       session.litOfSort(strSort, String.valueOf((char) hi)))
        return session.stringInRegex(vH, regex)
    }

    /** The code point of a single-character {@code String}/{@code Character} constant, else null. */
    private static Integer singleCharCode(Expression e) {
        if (e instanceof ConstantExpression) {
            Object v = ((ConstantExpression) e).value
            if (v instanceof String && ((String) v).length() == 1) return (int) ((String) v).charAt(0)
            if (v instanceof Character) return (int) ((Character) v).charValue()
        }
        null
    }

    /**
     * {@code range.containsWithinBounds(v)} for every Groovy range form — fully-closed {@code a..b},
     * left-open {@code a<..b}, right-open {@code a..<b}, open {@code a<..<b} — plus the
     * {@code new NumberRange(a,b,step)} / {@code new IntRange(a,b)} constructors (always closed).
     *
     * <p>{@code containsWithinBounds} ignores the step, so it lowers to an interval with per-endpoint
     * strictness. Decoded from {@code NumberRange.containsWithinBounds} (which sorts its endpoints and is
     * {@code reverse}-aware), each endpoint keeps <em>its own</em> inclusivity in both order-orientations,
     * giving an order-agnostic predicate exact for forward, reverse, <em>and</em> equal bounds:
     * {@code (a ≤/< v ∧ v ≤/< b) || (b ≤/< v ∧ v ≤/< a)} — {@code ≤} where the endpoint is inclusive,
     * {@code <} where exclusive. The comparisons are built as synthetic {@code <}/{@code <=} expressions
     * and re-translated, so they ride the per-sort dispatch (Int / exact Real) — decimal bounds for free.
     *
     * <p>Pure bounds for <em>every</em> range kind — this is the documented {@code Range} contract
     * ({@code containsWithinBounds} is "between the from and to values", explicitly distinct from
     * {@code contains}; the interface Javadoc gives {@code containsWithinBounds(2) == true} while
     * {@code contains(2) == false}). {@code IntRange.containsWithinBounds} used to delegate to
     * {@code contains} (integer membership), so {@code (2..4).containsWithinBounds(2.5)} returned
     * {@code false} while {@code NumberRange} returned {@code true} for the same interval — fixed in
     * GROOVY-12067 ({@code IntRange} is now pure-bounds too). The verifier models pure bounds for all range
     * kinds, matching both the fixed runtime and the contract, so any numeric {@code v} is exact regardless
     * of endpoint type. A character/{@code String} range skips (no modelled order). The {@code try} keeps a
     * non-arithmetic comparison a clean skip — terms aren't asserted until {@code checkPath}, so a throw
     * can't corrupt the session.
     */
    private Object translateContainsWithinBounds(Expression recv, Expression value) {
        Expression lo, hi
        boolean loIncl = true, hiIncl = true     // constructors below are always fully-closed
        if (recv instanceof RangeExpression) {
            RangeExpression re = (RangeExpression) recv
            lo = re.from; hi = re.to
            loIncl = !re.exclusiveLeft
            hiIncl = !re.exclusiveRight
        } else if (recv instanceof ConstructorCallExpression) {
            ConstructorCallExpression cce = (ConstructorCallExpression) recv
            String tn = cce.type?.nameWithoutPackage
            List<Expression> cargs = ctorArgList(cce)
            // NumberRange(from, to[, step]) / IntRange(from, to): endpoints are the first two args (the
            // step is irrelevant to a bounds test). Reject the boolean-first IntRange(inclusive, …) overload.
            boolean boolFirst = !cargs.isEmpty() && cargs.get(0) instanceof ConstantExpression &&
                                ((ConstantExpression) cargs.get(0)).value instanceof Boolean
            if (!((tn == 'NumberRange' || tn == 'IntRange') && cargs.size() >= 2 && !boolFirst)) return null
            lo = cargs.get(0); hi = cargs.get(1)
        } else {
            return null
        }
        // Numeric-only: a character/String range would reach an arithmetic comparison on a String sort.
        if (isStringReceiver(lo) || isStringReceiver(hi) || isStringReceiver(value)) return null
        try {
            // Each endpoint keeps its own inclusivity; OR the two orderings to be min/max-agnostic.
            Object loV = translateCompare(lo, value, loIncl)     // a ≤/< v
            Object vHi = translateCompare(value, hi, hiIncl)     // v ≤/< b
            Object hiV = translateCompare(hi, value, hiIncl)     // b ≤/< v
            Object vLo = translateCompare(value, lo, loIncl)     // v ≤/< a
            if (loV == null || vHi == null || hiV == null || vLo == null) return null
            return session.or([session.and([loV, vHi]), session.and([hiV, vLo])])
        } catch (Exception ignored) {
            return null   // non-arithmetic sort or unmodelled bound — loud skip, never a crash
        }
    }

    /** Translate {@code l < r} (inclusive=false) or {@code l <= r} (inclusive=true), routed through per-sort dispatch. */
    private Object translateCompare(Expression l, Expression r, boolean inclusive) {
        int tok = inclusive ? Types.COMPARE_LESS_THAN_EQUAL : Types.COMPARE_LESS_THAN
        BinaryExpression be = new BinaryExpression(l, Token.newSymbol(tok, -1, -1), r)
        return translate(be)
    }

    private static List<Expression> ctorArgList(ConstructorCallExpression cce) {
        Expression a = cce.arguments
        if (a instanceof ArgumentListExpression) return ((ArgumentListExpression) a).expressions
        if (a instanceof TupleExpression) return ((TupleExpression) a).expressions
        return Collections.<Expression> emptyList()
    }

    /** A compound-assignment op type → its base binary op type, or -1 if not a modelled compound assignment. */
    static int compoundBaseOp(int t) {
        if (t == Types.PLUS_EQUAL)     return Types.PLUS
        if (t == Types.MINUS_EQUAL)    return Types.MINUS
        if (t == Types.MULTIPLY_EQUAL) return Types.MULTIPLY
        if (t == Types.DIVIDE_EQUAL)   return Types.DIVIDE
        if (t == Types.MOD_EQUAL)      return Types.MOD
        // Phase 354 — Groovy 6 spells `%=` REMAINDER_EQUAL (as `%` is REMAINDER, Phase 343): `r %= 3` was a
        // "statement with no modelled effect"; and the rest of the operators the encoder translates
        if (t == Types.REMAINDER_EQUAL)            return Types.REMAINDER
        if (t == Types.INTDIV_EQUAL)               return Types.INTDIV
        if (t == Types.POWER_EQUAL)                return Types.POWER
        if (t == Types.LEFT_SHIFT_EQUAL)           return Types.LEFT_SHIFT
        if (t == Types.RIGHT_SHIFT_EQUAL)          return Types.RIGHT_SHIFT
        if (t == Types.RIGHT_SHIFT_UNSIGNED_EQUAL) return Types.RIGHT_SHIFT_UNSIGNED
        if (t == Types.BITWISE_AND_EQUAL)          return Types.BITWISE_AND
        if (t == Types.BITWISE_OR_EQUAL)           return Types.BITWISE_OR
        if (t == Types.BITWISE_XOR_EQUAL)          return Types.BITWISE_XOR
        -1
    }

    /** True if {@code e} is a compound assignment {@code lhs += rhs} (or {@code -= *= /= %= **= &= |= ^= <<= >>=} …). */
    static boolean isCompoundAssign(Expression e) {
        e instanceof BinaryExpression && compoundBaseOp(((BinaryExpression) e).operation.type) >= 0
    }

    /**
     * Desugar a compound assignment {@code lhs OP= rhs} to the plain assignment {@code lhs = (lhs OP rhs)},
     * so the existing assignment handling (variable / field / array-element targets) applies unchanged.
     * Phase 85 — purely a statement-level rewrite; contract closures never contain assignments.
     */
    static BinaryExpression desugarCompoundAssign(BinaryExpression be) {
        Token op = be.operation
        Token baseTok = Token.newSymbol(compoundBaseOp(op.type), op.startLine, op.startColumn)
        Expression combined = new BinaryExpression(be.leftExpression, baseTok, be.rightExpression)
        Token assignTok = Token.newSymbol(Types.ASSIGN, op.startLine, op.startColumn)
        new BinaryExpression(be.leftExpression, assignTok, combined)
    }

    /** The {@code ++}/{@code --} operation and operand of a postfix/prefix expression, or null. */
    private static Object[] incDecParts(Expression e) {
        if (e instanceof PostfixExpression) return [((PostfixExpression) e).operation, ((PostfixExpression) e).expression] as Object[]
        if (e instanceof PrefixExpression)  return [((PrefixExpression) e).operation, ((PrefixExpression) e).expression] as Object[]
        null
    }

    /** True if {@code e} is an increment/decrement {@code i++} / {@code ++i} / {@code i--} / {@code --i}. */
    /**
     * Phase 341 — a statement {@code xs << a << b} (a left-nested chain of left shifts on a variable) as the calls it
     * makes on a list, {@code xs.add(a)} then {@code xs.add(b)}; null for any other expression. Whether {@code xs} is a
     * list is the caller's to check (on an int it is a shift whose value a statement discards), or, with
     * {@code collectionOnly}, the receiver's declared type must be a {@code java.util.Collection} (a StringBuilder's or
     * a File's {@code <<} is no add).
     */
    static List<MethodCallExpression> leftShiftAdds(Expression e, boolean collectionOnly = false) {
        List<Expression> pushed = new ArrayList<Expression>()
        Expression cur = e
        while (cur instanceof BinaryExpression && ((BinaryExpression) cur).operation.type == Types.LEFT_SHIFT) {
            pushed.add(0, ((BinaryExpression) cur).rightExpression)
            cur = ((BinaryExpression) cur).leftExpression
        }
        if (pushed.isEmpty() || !(cur instanceof VariableExpression)) return null
        if (collectionOnly && !declaredCollection((VariableExpression) cur)) return null
        List<MethodCallExpression> out = new ArrayList<MethodCallExpression>()
        for (Expression v : pushed) {
            MethodCallExpression add = new MethodCallExpression(cur, 'add', new ArgumentListExpression(v))
            add.implicitThis = false   // Phase 490 — a call on `xs` (its receiver non-null after it, Phase 418)
            add.setSourcePosition(v)
            out.add(add)
        }
        out
    }

    static boolean isIncDec(Expression e) {
        Object[] p = incDecParts(e)
        if (p == null) return false
        int t = ((Token) p[0]).type
        t == Types.PLUS_PLUS || t == Types.MINUS_MINUS
    }

    /**
     * Desugar an increment/decrement <em>statement</em> {@code i++} / {@code ++i} / {@code i--} / {@code --i}
     * to {@code i = i + 1} / {@code i = i - 1}. As a statement the pre/post distinction is irrelevant (it
     * differs only in the expression's *value*, which a statement discards) — and the operand may be a
     * variable, array element, or field, so the existing assignment paths apply (Phase 86).
     */
    static BinaryExpression desugarIncDec(Expression e) {
        Object[] p = incDecParts(e)
        Token op = (Token) p[0]
        Expression operand = (Expression) p[1]
        int baseType = (op.type == Types.PLUS_PLUS) ? Types.PLUS : Types.MINUS
        Token baseTok = Token.newSymbol(baseType, op.startLine, op.startColumn)
        Expression combined = new BinaryExpression(operand, baseTok, new ConstantExpression(Integer.valueOf(1)))
        Token assignTok = Token.newSymbol(Types.ASSIGN, op.startLine, op.startColumn)
        new BinaryExpression(operand, assignTok, combined)
    }

    /**
     * Phase 373 — a call that runs a callable: {@code Closure.call}/{@code doCall}, or the single abstract method of a
     * {@code @FunctionalInterface} value ({@code accept}, {@code apply}, {@code test}, {@code run}, {@code compare}, …).
     * Its body is code the call site doesn't see, and it may write anything it reaches — {@code this}'s fields too.
     */
    static boolean isCallableCall(Expression e) {
        if (!(e instanceof MethodCallExpression)) return false
        MethodCallExpression mce = (MethodCallExpression) e
        if (mce.implicitThis) return false
        String m = mce.methodAsString
        ClassNode t = staticTypeOf(mce.objectExpression)
        if (m == null || t == null) return false
        if (t.isDerivedFrom(ClassHelper.CLOSURE_TYPE) || t.name == 'groovy.lang.Closure') return m == 'call' || m == 'doCall'
        if (!t.isInterface()) return false
        boolean functional = t.name.startsWith('java.util.function.') || t.name in CALLABLE_INTERFACES
        if (!functional && t.isResolved()) {
            try { functional = t.typeClass.isAnnotationPresent(FunctionalInterface) } catch (Throwable ignored) { }
        }
        if (!functional) return false
        MethodNode sam = ClassHelper.findSAM(t)
        sam != null && sam.name == m
    }

    private static final Set<String> CALLABLE_INTERFACES = ['java.lang.Runnable', 'java.util.concurrent.Callable',
                                                             'java.util.Comparator'] as Set

    /** The static type of {@code e} as STC inferred it, else its declared type (a parameter or local's). */
    /** Phase 414 — {@code a.clone()} on an array: a new array, never null. */
    static boolean isArrayClone(Expression e) {
        if (!(e instanceof MethodCallExpression)) return false
        MethodCallExpression mce = (MethodCallExpression) e
        if (mce.safe || mce.methodAsString != 'clone' || !(mce.arguments instanceof TupleExpression) ||
            !((TupleExpression) mce.arguments).expressions.isEmpty()) return false
        ClassNode t = staticTypeOf(mce.objectExpression)
        t != null && t.isArray()
    }

    static ClassNode staticTypeOf(Expression e) {
        ClassNode t = (ClassNode) e.getNodeMetaData(org.codehaus.groovy.transform.stc.StaticTypesMarker.INFERRED_TYPE)
        if (t != null) return t
        if (e instanceof VariableExpression) {
            org.codehaus.groovy.ast.Variable v = ((VariableExpression) e).accessedVariable
            if (v != null) return v.originType ?: v.type
        }
        e.type
    }

    /** Phase 373 — does {@code st}'s own expression (not its sub-statements) run a callable, anywhere in it? */
    static boolean containsCallableCall(Statement st) {
        boolean[] found = [false]
        for (Expression e : ownExpressions(st)) {
            e.visit(new CodeVisitorSupport() {
                @Override void visitMethodCallExpression(MethodCallExpression c) {
                    if (isCallableCall(c)) found[0] = true
                    super.visitMethodCallExpression(c)
                }
            })
        }
        found[0]
    }

    /**
     * Phase 373 — the names {@code st}'s own expression writes BESIDES its top-level assignment: an assignment or
     * `++`/`--` inside it (`int e = (d = 0) + 1`, `if ((n = m) > 0)`, `b ? (d = 0) : 1`, an unhoisted `x = i++ + i`), and
     * what a closure literal in it writes (`3.times { d = 0 }` — the call may run it). A replay that bound only the
     * top-level target read every one of them stale.
     */
    static Set<String> nestedTargets(Statement st) { nestedTargets(st, false) }

    /** Phase 391 — {@code literalArgs} false leaves out what a closure literal handed to the statement's own call writes
     *  (`h({ x -> x[0] = 1 }, a)`): that is the call's to frame, by the literal it runs (Phase 390's site frame).
     *  Phase 505 — and the lists a call inside it writes ({@link #nestedListWrites}). */
    static Set<String> nestedTargets(Statement st, boolean skipLiteralArgs) {
        Set<String> out = nestedAssignTargets(st, skipLiteralArgs)
        for (MethodCallExpression c : nestedListWrites(st)) out.add(listWriteName(c))
        out
    }

    /** Phase 505 — the lists written by a call inside {@code st}'s own expression that the passes don't take as the
     *  statement's write: not a call statement's own call ({@code xs.add(v)}), nor a removal whose value the statement
     *  keeps ({@code Integer r = xs.pop()}, {@code return xs.pop()}), each modelled. One left inside by
     *  {@link #expandStatementRemovals} isn't lowered, and a write used as a value
     *  ({@code boolean t = xs.remove(o)}) isn't modelled, so a replay that read the statement as its top-level binding kept
     *  the list as it was. A list's, by a name or a receiver's field ({@code b.xs}), outside a closure. */
    static List<MethodCallExpression> nestedListWrites(Statement st) {
        Expression e = ownExpressions(st).isEmpty() ? null : ownExpressions(st).get(0)
        if (e == null) return Collections.<MethodCallExpression> emptyList()
        Expression top = null
        if (st instanceof ExpressionStatement) {
            top = e instanceof BinaryExpression && ((BinaryExpression) e).operation.type == Types.ASSIGN ?
                bareRemoval(((BinaryExpression) e).rightExpression) : e
        } else if (st instanceof ReturnStatement) {
            top = bareRemoval(e)
        }
        List<MethodCallExpression> out = new ArrayList<MethodCallExpression>()
        Expression t = top
        e.visit(new CodeVisitorSupport() {
            @Override void visitClosureExpression(ClosureExpression ce) { }
            @Override void visitMethodCallExpression(MethodCallExpression c) {
                if (!c.is(t) && c.methodAsString in LIST_WRITERS && listWriteName(c) != null) out.add(c)
                super.visitMethodCallExpression(c)
            }
        })
        out
    }

    /** Phase 505 — the GDK and JDK calls that write the list they're called on */
    private static final Set<String> LIST_WRITERS = ['add', 'addAll', 'addFirst', 'addLast', 'clear', 'leftShift', 'pop',
        'push', 'putAt', 'remove', 'removeAll', 'removeAt', 'removeFirst', 'removeIf', 'removeLast', 'replaceAll',
        'retainAll', 'set', 'shuffle', 'sort', 'swap', 'unique'] as Set<String>

    /** Phase 505 — the list {@code c} is called on, as the passes name it ({@code xs}, a receiver's {@code b$xs}); null
     *  when that isn't a list read by a name or a receiver's field */
    private static String listWriteName(MethodCallExpression c) {
        Expression r = c.objectExpression
        String n = r instanceof VariableExpression ? ((VariableExpression) r).name :
            r instanceof PropertyExpression && ((PropertyExpression) r).objectExpression instanceof VariableExpression &&
                ((PropertyExpression) r).propertyAsString != null ?
                ((VariableExpression) ((PropertyExpression) r).objectExpression).name + '$' + ((PropertyExpression) r).propertyAsString : null
        if (n == null || n == 'this') return null
        ClassNode rt = listReceiverType(r)
        rt != null && !rt.isArray() && isSequenceType(rt) ? n : null
    }

    /** Phase 505 — {@code e} when it is a removal, under any casts; else null */
    private static Expression bareRemoval(Expression e) {
        Expression x = e
        while (x instanceof CastExpression) x = ((CastExpression) x).expression
        isRemovalCall(x) ? x : null
    }

    /** Phase 373's assignments and increments inside {@code st}, and what a closure literal in it writes */
    private static Set<String> nestedAssignTargets(Statement st, boolean skipLiteralArgs) {
        Set<String> out = new LinkedHashSet<String>()
        Expression top = st instanceof ExpressionStatement ? ((ExpressionStatement) st).expression : null
        Set<ClosureExpression> skipped = Collections.newSetFromMap(new IdentityHashMap<ClosureExpression, Boolean>())
        if (skipLiteralArgs && top instanceof MethodCall && !isCallableCall(top) &&
                ((MethodCall) top).arguments instanceof TupleExpression) {
            for (Expression a : ((TupleExpression) ((MethodCall) top).arguments).expressions) {
                Expression b = a
                while (b instanceof CastExpression) b = ((CastExpression) b).expression
                if (b instanceof ClosureExpression) skipped.add((ClosureExpression) b)
            }
        }
        for (Expression e : ownExpressions(st)) {
            e.visit(new CodeVisitorSupport() {
                @Override void visitClosureExpression(ClosureExpression ce) { if (!skipped.contains(ce)) super.visitClosureExpression(ce) }
                void target(Expression t) {
                    if (t instanceof VariableExpression) out.add(((VariableExpression) t).name)
                    else if (t instanceof BinaryExpression && ((BinaryExpression) t).operation.type == Types.LEFT_SQUARE_BRACKET) target(((BinaryExpression) t).leftExpression)
                    else if (t instanceof PropertyExpression) out.add(((PropertyExpression) t).propertyAsString)
                }
                @Override void visitBinaryExpression(BinaryExpression be) {
                    if (!be.is(top) && Types.ofType(be.operation.type, Types.ASSIGNMENT_OPERATOR)) target(be.leftExpression)
                    super.visitBinaryExpression(be)
                }
                @Override void visitDeclarationExpression(DeclarationExpression de) { super.visitDeclarationExpression(de) }
                @Override void visitPostfixExpression(PostfixExpression pe) { if (!pe.is(top)) target(pe.expression); super.visitPostfixExpression(pe) }
                @Override void visitPrefixExpression(PrefixExpression pe) { if (!pe.is(top)) target(pe.expression); super.visitPrefixExpression(pe) }
            })
        }
        out
    }

    /** The expressions a statement evaluates itself — a condition, a returned or asserted value — not its sub-statements'. */
    private static List<Expression> ownExpressions(Statement st) {
        if (st instanceof ExpressionStatement) return [((ExpressionStatement) st).expression]
        if (st instanceof ReturnStatement) return [((ReturnStatement) st).expression]
        if (st instanceof org.codehaus.groovy.ast.stmt.IfStatement) return [(Expression) ((org.codehaus.groovy.ast.stmt.IfStatement) st).booleanExpression]
        if (st instanceof org.codehaus.groovy.ast.stmt.AssertStatement) return [(Expression) ((org.codehaus.groovy.ast.stmt.AssertStatement) st).booleanExpression]
        if (st instanceof org.codehaus.groovy.ast.stmt.ThrowStatement) return [((org.codehaus.groovy.ast.stmt.ThrowStatement) st).expression]
        if (st instanceof SwitchStatement) return [((SwitchStatement) st).expression]
        Collections.<Expression> emptyList()
    }

    /**
     * Expand each statement's single <em>expression-position</em> increment/decrement into an explicit
     * two-statement sequence, so the path/loop processors see only plain assignments. A <b>post</b>-form
     * (`x = i++`, `a[i++] = v`, `x = a[i++]`) becomes `[…uses i…, i = i + 1]` — the old value is used, then the
     * side effect — and a <b>pre</b>-form (`x = ++i`) becomes `[i = i + 1, x = i]` — side effect first, then the
     * new value. A <em>top-level</em> `i++` statement is left alone ({@link #desugarIncDec} handles it), as is a
     * statement with no inc/dec, or with more than one (sequencing several is ambiguous — skip loudly rather
     * than risk mis-ordering). Phase: `++`/`--` in expression position.
     */
    static List<Statement> expandIncDecStatements(List<Statement> stmts) {
        List<Statement> out = new ArrayList<Statement>(stmts.size())
        for (Statement st0 : stmts) {
            List<Statement> lowered = expandStatementRemovals(st0)   // Phase 505
            for (Statement st : (lowered ?: [st0])) {
                List<Statement> exp = expandStatementIncDec(st)
                if (exp != null) out.addAll(exp) else out.add(st)
            }
        }
        out
    }

    /**
     * Phase 505 — a removal inside a statement's expression ({@code xs.pop() + xs.get(0)}, {@code g(xs.pop())},
     * {@code if (xs.pop() > 0)}) as a declaration of its value before the statement, where it runs. The passes take a
     * kept removal's value and write (Phase 504) only at the top of a statement: inside one, the write was dropped, so
     * a read after it, in the statement or after it, saw the list as it was. A part evaluated before a removal is kept
     * in a local first, as its value was ({@code xs.get(0) + xs.pop()}). Phase 506 — one that may not run (under
     * {@code &&}, {@code ||}, {@code ?:} or an elvis) runs in an if, on its way only, its value a local. Null — the
     * statement as it was — when it has no removal inside, or one not lowered (a {@code ?.} call's argument, a
     * closure, an elvis's boxed left value not a name) or beside another write inside it.
     */
    private static List<Statement> expandStatementRemovals(Statement st) {
        Expression own, top
        if (st instanceof ExpressionStatement) {
            own = ((ExpressionStatement) st).expression
            top = own instanceof BinaryExpression && ((BinaryExpression) own).operation.type == Types.ASSIGN ?
                bareRemoval(((BinaryExpression) own).rightExpression) : own
        } else if (st instanceof ReturnStatement) {
            own = ((ReturnStatement) st).expression
            top = own == null ? null : bareRemoval(own)
        } else if (st instanceof org.codehaus.groovy.ast.stmt.IfStatement) {
            own = ((org.codehaus.groovy.ast.stmt.IfStatement) st).booleanExpression.expression
            top = null
        } else {
            return null
        }
        if (own == null || !nestedRemoval(own, top) || !nestedAssignTargets(st, false).isEmpty() || anyIncDec(own) ||
            containsCallableCall(st)) return null
        RemovalLowering rl = new RemovalLowering(top)
        Statement main
        if (st instanceof ExpressionStatement && own instanceof BinaryExpression &&
                ((BinaryExpression) own).operation.type == Types.ASSIGN) {
            BinaryExpression be = (BinaryExpression) own
            Expression lhs = be.leftExpression
            Expression rhs
            if (lhs instanceof BinaryExpression && ((BinaryExpression) lhs).operation.type == Types.LEFT_SQUARE_BRACKET) {
                // `a[i] = v`: the list, the index, then the value
                BinaryExpression sub = (BinaryExpression) lhs
                List<Expression> vs = rl.sequence([sub.leftExpression, sub.rightExpression, be.rightExpression])
                if (!vs.get(0).is(sub.leftExpression) || !vs.get(1).is(sub.rightExpression)) {
                    BinaryExpression nsub = new BinaryExpression(vs.get(0), sub.operation, vs.get(1))
                    nsub.setSourcePosition(sub)
                    lhs = nsub
                }
                rhs = vs.get(2)
            } else {
                if (!(lhs instanceof VariableExpression) && !(lhs instanceof PropertyExpression)) return null
                rhs = rl.lower(be.rightExpression)
            }
            if (rl.failed) return null
            BinaryExpression nb = be instanceof DeclarationExpression ?
                new DeclarationExpression((VariableExpression) lhs, be.operation, rhs) : new BinaryExpression(lhs, be.operation, rhs)
            nb.setSourcePosition(be)
            nb.copyNodeMetaData(be)
            main = new ExpressionStatement(nb)
        } else if (st instanceof org.codehaus.groovy.ast.stmt.IfStatement) {
            org.codehaus.groovy.ast.stmt.IfStatement ifs = (org.codehaus.groovy.ast.stmt.IfStatement) st
            Expression c = rl.lower(own)
            if (rl.failed) return null
            BooleanExpression nc = new BooleanExpression(c)
            nc.setSourcePosition(ifs.booleanExpression)
            main = new org.codehaus.groovy.ast.stmt.IfStatement(nc, ifs.ifBlock, ifs.elseBlock)
        } else {
            Expression v = rl.lower(own)
            if (rl.failed) return null
            main = st instanceof ReturnStatement ? new ReturnStatement(v) : new ExpressionStatement(v)
        }
        main.setSourcePosition(st)
        main.copyNodeMetaData(st)
        List<Statement> out = new ArrayList<Statement>(rl.pre)
        out.add(main)
        out
    }

    /** Phase 505 — a call that removes an element and returns it, as {@link #removedElementTarget} names them, on a
     *  list it reads by a name or a property ({@code b.xs.pop()}) */
    private static boolean isRemovalCall(Expression e) {
        if (!(e instanceof MethodCallExpression)) return false
        MethodCallExpression mce = (MethodCallExpression) e
        String m = mce.methodAsString
        List<Expression> args = argList(mce)
        if (mce.safe || mce.spreadSafe || !(m == 'pop' || m == 'removeLast') && !(m == 'removeAt' || m == 'remove' &&
                args.size() == 1 && staticTypeOf(args[0])?.name == 'int')) return false
        if (args.size() != (m == 'pop' || m == 'removeLast' ? 0 : 1)) return false
        Expression r = mce.objectExpression
        if (!(r instanceof VariableExpression) && !(r instanceof PropertyExpression)) return false
        ClassNode rt = listReceiverType(r)
        rt != null && !rt.isArray() && isSequenceType(rt)
    }

    /** Phase 505 — {@code xs.add(v)} on a list, whose value is always true */
    private static boolean isListAdd(Expression e) {
        if (!(e instanceof MethodCallExpression)) return false
        MethodCallExpression mce = (MethodCallExpression) e
        if (mce.safe || mce.spreadSafe || mce.methodAsString != 'add' || argList(mce).size() != 1) return false
        Expression r = mce.objectExpression
        if (!(r instanceof VariableExpression) && !(r instanceof PropertyExpression)) return false
        ClassNode rt = listReceiverType(r)
        rt != null && !rt.isArray() && isSequenceType(rt)
    }

    /** Phase 505 — the type of the list a call is made on: a receiver's field ({@code b.xs}) by its declaration, as a
     *  contract's or an untyped body's property carries none */
    private static ClassNode listReceiverType(Expression r) {
        ClassNode t = staticTypeOf(r)
        if (isSequenceType(t) || !(r instanceof PropertyExpression)) return t
        PropertyExpression pe = (PropertyExpression) r
        if (!(pe.objectExpression instanceof VariableExpression) || pe.propertyAsString == null) return t
        ClassNode ot = staticTypeOf(pe.objectExpression)
        FieldNode f = ot?.getField(pe.propertyAsString)
        f != null ? f.type : t
    }

    /** Phase 505 — is there a removal in {@code e} other than {@code top} itself (outside a closure)? */
    private static boolean nestedRemoval(Expression e, Expression top) {
        boolean[] found = [false]
        e.visit(new CodeVisitorSupport() {
            @Override void visitClosureExpression(ClosureExpression ce) { }
            @Override void visitMethodCallExpression(MethodCallExpression c) {
                if (!c.is(top) && (isRemovalCall(c) || isListAdd(c))) found[0] = true
                super.visitMethodCallExpression(c)
            }
        })
        found[0]
    }

    private static final java.util.concurrent.atomic.AtomicInteger REMOVED_COUNTER =
        new java.util.concurrent.atomic.AtomicInteger()

    /** Phase 505 — an expression's removals moved out in the order they run ({@link #expandStatementRemovals}). */
    private static final class RemovalLowering {
        final Expression top
        final List<Statement> pre = new ArrayList<Statement>()
        boolean failed = false

        RemovalLowering(Expression top) { this.top = top }

        /** {@code e} with each removal in it a local declared in {@link #pre}; {@link #failed} when one may not run */
        Expression lower(Expression e) {
            if (failed || e == null || !nestedRemoval(e, null)) return e
            if (e instanceof MethodCallExpression) {
                MethodCallExpression mce = (MethodCallExpression) e
                if (mce.safe || mce.spreadSafe || !(mce.arguments instanceof TupleExpression)) { failed = true; return e }
                List<Expression> parts = new ArrayList<Expression>()
                parts.add(mce.objectExpression)
                parts.addAll(((TupleExpression) mce.arguments).expressions)
                List<Expression> vs = sequence(parts)
                MethodCallExpression c = mce
                if ((0..<parts.size()).any { int k -> !vs.get(k).is(parts.get(k)) }) {
                    c = new MethodCallExpression(vs.get(0), mce.method, new ArgumentListExpression(vs.subList(1, vs.size())))
                    c.implicitThis = mce.implicitThis
                    c.methodTarget = mce.methodTarget
                    c.copyNodeMetaData(mce)
                    c.setSourcePosition(mce)
                }
                if (mce.is(top)) return c
                if (isListAdd(mce)) {   // `boolean t = xs.add(v)`: the add, and then its value, always true for a list
                    Statement call = new ExpressionStatement(c)
                    call.setSourcePosition(mce)
                    pre.add(call)
                    return ConstantExpression.PRIM_TRUE
                }
                return isRemovalCall(mce) ? hoist(c, mce) : c
            }
            if (e instanceof StaticMethodCallExpression) {
                StaticMethodCallExpression sce = (StaticMethodCallExpression) e
                if (!(sce.arguments instanceof TupleExpression)) { failed = true; return e }
                List<Expression> parts = ((TupleExpression) sce.arguments).expressions
                List<Expression> vs = sequence(parts)
                StaticMethodCallExpression c = new StaticMethodCallExpression(sce.ownerType, sce.method, new ArgumentListExpression(vs))
                c.metaMethod = sce.metaMethod
                c.copyNodeMetaData(sce)
                c.setSourcePosition(sce)
                return c
            }
            if (e instanceof ConstructorCallExpression) {
                ConstructorCallExpression cce = (ConstructorCallExpression) e
                if (!(cce.arguments instanceof TupleExpression)) { failed = true; return e }
                List<Expression> vs = sequence(((TupleExpression) cce.arguments).expressions)
                ConstructorCallExpression c = new ConstructorCallExpression(cce.type, new ArgumentListExpression(vs))
                c.copyNodeMetaData(cce)
                c.setSourcePosition(cce)
                return c
            }
            if (e instanceof BinaryExpression && !(e instanceof DeclarationExpression)) {
                BinaryExpression be = (BinaryExpression) e
                int op = be.operation.type
                if (Types.ofType(op, Types.ASSIGNMENT_OPERATOR)) { failed = true; return e }
                Expression l, r
                if (op == Types.LOGICAL_AND || op == Types.LOGICAL_OR) {
                    l = lower(be.leftExpression)
                    r = be.rightExpression
                    if (nestedRemoval(r, null)) return shortCircuit(be, l)   // Phase 506
                } else {
                    List<Expression> vs = sequence([be.leftExpression, be.rightExpression])
                    l = vs.get(0); r = vs.get(1)
                }
                BinaryExpression b = new BinaryExpression(l, be.operation, r)
                b.copyNodeMetaData(be)
                b.setSourcePosition(be)
                return b
            }
            if (e instanceof TernaryExpression) {
                TernaryExpression te = (TernaryExpression) e
                if (e instanceof ElvisOperatorExpression ? nestedRemoval(te.falseExpression, null) :
                        nestedRemoval(te.trueExpression, null) || nestedRemoval(te.falseExpression, null)) {
                    return arms(te)   // Phase 506
                }
                Expression c = lower(te.booleanExpression.expression)
                BooleanExpression bc = new BooleanExpression(c)
                bc.setSourcePosition(te.booleanExpression)
                TernaryExpression t = e instanceof ElvisOperatorExpression ?
                    new ElvisOperatorExpression(c, te.falseExpression) : new TernaryExpression(bc, te.trueExpression, te.falseExpression)
                t.copyNodeMetaData(te)
                t.setSourcePosition(te)
                return t
            }
            if (e instanceof NotExpression || e instanceof BooleanExpression || e instanceof UnaryMinusExpression ||
                    e instanceof CastExpression) {
                Expression inner = e instanceof NotExpression ? ((NotExpression) e).expression :
                    e instanceof BooleanExpression ? ((BooleanExpression) e).expression :
                    e instanceof UnaryMinusExpression ? ((UnaryMinusExpression) e).expression : ((CastExpression) e).expression
                Expression v = lower(inner)
                Expression w = e instanceof NotExpression ? new NotExpression(v) :
                    e instanceof BooleanExpression ? new BooleanExpression(v) :
                    e instanceof UnaryMinusExpression ? new UnaryMinusExpression(v) :
                    (Expression) new CastExpression(((CastExpression) e).type, v, ((CastExpression) e).ignoringAutoboxing)
                w.copyNodeMetaData(e)
                w.setSourcePosition(e)
                return w
            }
            failed = true
            e
        }

        /**
         * Phase 506 — {@code l && r} (or {@code ||}) with a removal in {@code r}, which runs only when {@code l} lets it:
         * its value a local, set by an if that runs {@code r}, its removals inside it, only then —
         * {@code boolean $a = false; if (l) { …; if (r) $a = true }} ({@code ||}: {@code true}, {@code !l}, {@code !r}).
         */
        private Expression shortCircuit(BinaryExpression be, Expression l) {
            boolean and = be.operation.type == Types.LOGICAL_AND
            RemovalLowering inner = new RemovalLowering(null)
            Expression r = inner.lower(be.rightExpression)
            if (inner.failed) { failed = true; return be }
            Statement d = declare('$cond' + REMOVED_COUNTER.incrementAndGet(), new ConstantExpression(!and, true), be,
                ClassHelper.boolean_TYPE)
            DeclarationExpression de = (DeclarationExpression) ((ExpressionStatement) d).expression
            List<Statement> body = new ArrayList<Statement>(inner.pre)
            body.add(when(and ? r : new NotExpression(r), assign(de, new ConstantExpression(and, true), be), be.rightExpression))
            pre.add(d)
            pre.add(when(and ? l : new NotExpression(l), block(body), be.leftExpression))
            use(de, be)
        }

        /**
         * Phase 506 — a ternary ({@code c ? t : f}) with a removal in an arm, which runs only on its way: its value a
         * local, set in an if's arms, each arm's removals inside it — {@code T $t = <zero>; if (c) { …; $t = t } else
         * { …; $t = f }}; an elvis ({@code a ?: f}), {@code T $t = a; if (!$t) { …; $t = f }}.
         */
        private Expression arms(TernaryExpression te) {
            boolean elvis = te instanceof ElvisOperatorExpression
            Expression c = lower(elvis ? te.trueExpression : te.booleanExpression.expression)
            if (failed) return te
            ClassNode t = armType(te)
            Expression zero = elvis ? c : zeroOf(t)
            if (zero == null) { failed = true; return te }
            Statement d = declare('$value' + REMOVED_COUNTER.incrementAndGet(), zero, te, t)
            DeclarationExpression de = (DeclarationExpression) ((ExpressionStatement) d).expression
            Statement no = arm(de, te.falseExpression, te)
            Statement yes = elvis ? null : arm(de, te.trueExpression, te)
            if (failed) return te
            pre.add(d)
            if (elvis) {
                Expression falsy = falsyOf(use(de, te), c, t, te)
                if (falsy == null) { failed = true; return te }
                pre.add(when(falsy, no, te.falseExpression))
            } else {
                org.codehaus.groovy.ast.stmt.IfStatement ifs = new org.codehaus.groovy.ast.stmt.IfStatement(boolOf(c, te.booleanExpression), yes, no)
                ifs.setSourcePosition(te)
                pre.add(ifs)
            }
            use(de, te)
        }

        /** an arm's removals, then its value kept in {@code de}'s local */
        private Statement arm(DeclarationExpression de, Expression v, Expression at) {
            RemovalLowering inner = new RemovalLowering(null)
            Expression w = inner.lower(v)
            if (inner.failed) { failed = true; return null }
            List<Statement> body = new ArrayList<Statement>(inner.pre)
            body.add(assign(de, w, at))
            block(body)
        }

        /** a ternary's type: as STC inferred it, else its arms' when they agree */
        private static ClassNode armType(TernaryExpression te) {
            ClassNode t = (ClassNode) te.getNodeMetaData(org.codehaus.groovy.transform.stc.StaticTypesMarker.INFERRED_TYPE)
            if (t != null) return t
            ClassNode a = loweredType(te.trueExpression), b = loweredType(te.falseExpression)
            a == b ? a : ClassHelper.OBJECT_TYPE
        }

        /** the value a local of type {@code t} starts with until an arm sets it, never read: its primitive's zero (a
         *  boxed one's too, as a null isn't in the passes' fragment), else null; none for a primitive not listed */
        private static Expression zeroOf(ClassNode t) {
            ClassNode u = ClassHelper.getUnwrapper(t)
            if (u == ClassHelper.boolean_TYPE) return new ConstantExpression(false, true)
            if (u == ClassHelper.int_TYPE) return new ConstantExpression(0, true)
            if (u == ClassHelper.long_TYPE) return new ConstantExpression(0L, true)
            if (u == ClassHelper.double_TYPE) return new ConstantExpression(0.0d, true)
            ClassHelper.isPrimitiveType(t) ? null : ConstantExpression.NULL
        }

        /** an elvis's left value {@code v} false by Groovy truth, spelt out (the passes' conditions take a boolean):
         *  a number's zero or a boolean's false, or a boxed one's null — asked of the value it was kept from,
         *  {@code c}, a name the passes know the nullity of; null for another type, or a boxed value not a name */
        private static Expression falsyOf(Expression v, Expression c, ClassNode t, Expression at) {
            ClassNode u = ClassHelper.getUnwrapper(t)
            Expression f
            if (u == ClassHelper.boolean_TYPE) f = new NotExpression(v)
            else if (u == ClassHelper.int_TYPE || u == ClassHelper.long_TYPE) {
                f = new BinaryExpression(v, Token.newSymbol(Types.COMPARE_EQUAL, at.lineNumber, at.columnNumber),
                    new ConstantExpression(u == ClassHelper.int_TYPE ? (Object) 0 : (Object) 0L, true))
            } else return null
            ClassNode ct = staticTypeOf(c)
            if (ct != null && ClassHelper.isPrimitiveType(ct)) return f
            if (!(c instanceof VariableExpression)) return null
            new BinaryExpression(new BinaryExpression(c, Token.newSymbol(Types.COMPARE_EQUAL, at.lineNumber, at.columnNumber),
                ConstantExpression.NULL), Token.newSymbol(Types.LOGICAL_OR, at.lineNumber, at.columnNumber), f)
        }

        private static Statement when(Expression c, Statement then, Expression at) {
            org.codehaus.groovy.ast.stmt.IfStatement ifs = new org.codehaus.groovy.ast.stmt.IfStatement(boolOf(c, at), then, EmptyStatement.INSTANCE)
            ifs.setSourcePosition(at)
            ifs
        }

        private static BooleanExpression boolOf(Expression c, Expression at) {
            BooleanExpression b = new BooleanExpression(c)
            b.setSourcePosition(at)
            b
        }

        private static Statement assign(DeclarationExpression de, Expression v, Expression at) {
            VariableExpression d = (VariableExpression) de.leftExpression
            VariableExpression x = new VariableExpression(d.name, d.originType)
            x.accessedVariable = d
            x.setSourcePosition(at)
            BinaryExpression a = new BinaryExpression(x, Token.newSymbol(Types.ASSIGN, at.lineNumber, at.columnNumber), v)
            a.setSourcePosition(at)
            Statement s = new ExpressionStatement(a)
            s.setSourcePosition(at)
            s
        }

        private static Statement block(List<Statement> body) {
            BlockStatement b = new BlockStatement(body, new org.codehaus.groovy.ast.VariableScope())
            if (!body.isEmpty()) b.setSourcePosition(body.get(0))
            b
        }

        /** {@code parts} lowered left to right; a value before a part that removes, read before it, is kept first */
        List<Expression> sequence(List<Expression> parts) {
            List<Expression> vs = new ArrayList<Expression>()
            for (Expression part : parts) {
                int mark = pre.size()
                Expression v = lower(part)
                if (pre.size() > mark) {
                    List<Statement> kept = new ArrayList<Statement>()
                    for (int j = 0; j < vs.size(); j++) {
                        Expression w = vs.get(j)
                        if (w instanceof VariableExpression || w instanceof ConstantExpression || w instanceof ClassExpression ||
                            w instanceof PropertyExpression && ((PropertyExpression) w).objectExpression instanceof VariableExpression) continue
                        kept.add(declare('$kept' + REMOVED_COUNTER.incrementAndGet(), w, w))
                        vs.set(j, use((DeclarationExpression) ((ExpressionStatement) kept.last()).expression, w))
                    }
                    pre.addAll(mark, kept)
                }
                vs.add(v)
            }
            vs
        }

        /** the removal {@code c} (as {@code orig} was written) declared as a local of its own, and that local */
        private Expression hoist(MethodCallExpression c, MethodCallExpression orig) {
            Statement d = declare('$removed' + REMOVED_COUNTER.incrementAndGet(), c, orig)
            pre.add(d)
            use((DeclarationExpression) ((ExpressionStatement) d).expression, orig)
        }

        private static Statement declare(String name, Expression value, Expression at) {
            declare(name, value, at, loweredType(at))
        }

        private static Statement declare(String name, Expression value, Expression at, ClassNode t) {
            VariableExpression v = new VariableExpression(name, t)
            v.accessedVariable = v
            v.setSourcePosition(at)
            DeclarationExpression de = new DeclarationExpression(v, Token.newSymbol(Types.ASSIGN, at.lineNumber, at.columnNumber), value)
            de.setSourcePosition(at)
            Statement s = new ExpressionStatement(de)
            s.setSourcePosition(at)
            s
        }

        private static Expression use(DeclarationExpression de, Expression at) {
            VariableExpression d = (VariableExpression) de.leftExpression
            VariableExpression v = new VariableExpression(d.name, d.originType)
            v.accessedVariable = d
            v.setSourcePosition(at)
            v.putNodeMetaData(LOWERED_FROM_KEY, at)
            v
        }
    }

    /** Phase 505 — the type of a local {@link #expandStatementRemovals} keeps {@code e} in: as STC inferred it, else (a
     *  body not yet checked) a list's element, read or removed ({@code b.xs.pop()}, {@code b.xs.get(0)}), or its size */
    private static ClassNode loweredType(Expression e) {
        ClassNode t = (ClassNode) e.getNodeMetaData(org.codehaus.groovy.transform.stc.StaticTypesMarker.INFERRED_TYPE)
        if (t != null) return t
        Expression r = e instanceof MethodCallExpression ? ((MethodCallExpression) e).objectExpression :
            e instanceof BinaryExpression && ((BinaryExpression) e).operation.type == Types.LEFT_SQUARE_BRACKET ?
                ((BinaryExpression) e).leftExpression : null
        ClassNode rt = r instanceof VariableExpression || r instanceof PropertyExpression ? listReceiverType(r) : null
        if (rt != null && !rt.isArray() && isSequenceType(rt)) {
            String m = e instanceof MethodCallExpression ? ((MethodCallExpression) e).methodAsString : 'getAt'
            if (m == 'size') return ClassHelper.int_TYPE
            if ((isRemovalCall(e) || m in ['get', 'getAt', 'first', 'head', 'last']) && rt.genericsTypes?.length == 1) {
                return rt.genericsTypes[0].type
            }
        }
        (e instanceof VariableExpression ? staticTypeOf(e) : null) ?: e.type ?: ClassHelper.OBJECT_TYPE
    }

    /** Phase 505 — on a local {@link #expandStatementRemovals} reads in place of a part of the statement: that part */
    static final String LOWERED_FROM_KEY = 'verification.loweredFrom'

    private static List<Statement> expandStatementIncDec(Statement st) {
        if (!(st instanceof ExpressionStatement)) return null
        Expression e = ((ExpressionStatement) st).expression
        if (isIncDec(e)) return null                 // top-level `i++` — desugarIncDec handles it
        // Phase 127 — array store `arr[idx] = value` whose value mutates a variable used in idx (e.g.
        // `a[i] = ++i`, `r[i] = spec(++i)`): snapshot idx into a fresh local first so the index reads the
        // pre-value, then the value's inc/dec hoists cleanly. Without this the store lands at the wrong slot.
        List<Statement> snapped = expandArrayStoreSnapshot(st, e)
        if (snapped != null) return snapped
        List<Object[]> incs = new ArrayList<Object[]>()   // each: [operand, isPre, opToken]
        collectIncDecs(e, incs)
        if (incs.isEmpty()) return null
        // Phase 374 — one in the right operand of `&&`/`||` runs only when the left lets it: hoisted, it ran always
        // (`boolean t = b && (i++ >= 0); 100.intdiv(i)` read i == 1 for b false). Left to the in-order lowering.
        if (shortCircuitIncDec(e)) return null
        for (Object[] inc : incs) {
            if (!(inc[0] instanceof VariableExpression)) return null     // array-element/field target → skip
        }
        // Two sound routes to hoist. Either closes the unsound case where a variable is read again *after*
        // its own inc/dec — `x = i++ + i`, where Java advances `i` mid-statement so the 2nd `i` is the new
        // value — which must NOT be hoisted (it would silently mis-model).
        if (!(appearsOnceSafe(e, incs) || evalOrderAssignSafe(e, incs))) return null
        Expression rewritten = replaceAllIncDec(e)
        if (anyIncDec(rewritten)) return null                            // an inc/dec the rewriter couldn't reach → skip
        List<Statement> pre = new ArrayList<Statement>(), post = new ArrayList<Statement>()
        for (Object[] inc : incs) {
            (((boolean) inc[1]) ? pre : post).add(incAssignStatement((Expression) inc[0], (Token) inc[2], st))
        }
        Statement mainStmt = new ExpressionStatement(rewritten)
        mainStmt.setSourcePosition(st)
        List<Statement> out = new ArrayList<Statement>(pre)
        out.add(mainStmt)
        out.addAll(post)
        out
    }

    private static final java.util.concurrent.atomic.AtomicInteger SNAP_COUNTER =
        new java.util.concurrent.atomic.AtomicInteger()

    /**
     * Phase 127 — for an array store {@code arr[idx] = value} whose {@code value} increments a variable that
     * also appears in {@code idx} (so the index must read the *pre*-value, but a naive hoist of the increment
     * before the statement would make it read the post-value), snapshot {@code idx} into a fresh local and
     * rewrite to {@code [$snapN = idx, arr[$snapN] = value]}. The rewritten store's index no longer aliases the
     * incremented variable, so the value's inc/dec then hoists soundly through the normal routes. Returns null
     * when the shape doesn't apply (the normal expansion handles everything else, including `a[i++] = v`).
     */
    private static List<Statement> expandArrayStoreSnapshot(Statement st, Expression e) {
        if (!(e instanceof BinaryExpression) || ((BinaryExpression) e).operation.type != Types.ASSIGN) return null
        BinaryExpression be = (BinaryExpression) e
        if (!(be.leftExpression instanceof BinaryExpression)) return null
        BinaryExpression sub = (BinaryExpression) be.leftExpression
        if (sub.operation.type != Types.LEFT_SQUARE_BRACKET || !(sub.leftExpression instanceof VariableExpression)) return null
        Expression idx = sub.rightExpression
        Expression value = be.rightExpression
        if (anyIncDec(idx) || !anyIncDec(value)) return null      // index has its own inc/dec, or nothing to snapshot for
        List<Object[]> incs = new ArrayList<Object[]>()
        collectIncDecs(value, incs)
        boolean aliases = false
        for (Object[] inc : incs) {
            if (!(inc[0] instanceof VariableExpression)) return null
            if (countVarOccurrences(idx, ((VariableExpression) inc[0]).name) > 0) aliases = true
        }
        if (!aliases) return null                                 // index doesn't read an incremented var → normal routes suffice
        String tmp = '$snap' + SNAP_COUNTER.incrementAndGet()
        Token assignTok = Token.newSymbol(Types.ASSIGN, st.lineNumber, st.columnNumber)
        Statement snapStmt = new ExpressionStatement(new BinaryExpression(new VariableExpression(tmp), assignTok, idx))
        snapStmt.setSourcePosition(st)
        BinaryExpression newSub = new BinaryExpression(sub.leftExpression, sub.operation, new VariableExpression(tmp))
        Statement mainStmt = new ExpressionStatement(new BinaryExpression(newSub, be.operation, value))
        mainStmt.setSourcePosition(st)
        List<Statement> expanded = expandStatementIncDec(mainStmt)
        List<Statement> out = new ArrayList<Statement>()
        out.add(snapStmt)
        if (expanded != null) out.addAll(expanded) else out.add(mainStmt)
        out
    }

    /**
     * Route 1 — every inc/dec is on a variable that occurs *exactly once* in the statement (only at its own
     * inc/dec site). There is then no ordering interaction at all: pre-forms move before, post-forms after, in
     * any order, same result. Shape-agnostic (it just counts), so it covers method-call args etc. too. Enables
     * the two-cursor `dst[j++] = src[i++]` (distinct `i`, `j`, each once).
     */
    private static boolean appearsOnceSafe(Expression e, List<Object[]> incs) {
        Set<String> seen = new HashSet<String>()
        for (Object[] inc : incs) {
            String name = ((VariableExpression) inc[0]).name
            if (!seen.add(name)) return false                    // same var incremented twice → order matters
            if (countVarOccurrences(e, name) != 1) return false  // var read elsewhere → can't move blindly
        }
        true
    }

    /**
     * Route 2 — evaluation-order analysis for idioms like `dst[i] = src[i++]`, where a variable appears more
     * than once but the hoist is still sound. Restricted to a slice we can reason about exactly: an assignment
     * {@code LHS = RHS} with (a) only sub-expressions whose evaluation order is plain left-to-right (variables,
     * constants, arithmetic/subscript {@code BinaryExpression}s, inc/decs — no method calls, properties or
     * ternaries), (b) no inc/dec in the LHS, and (c) every inc/dec on a simple variable that is not the
     * assignment target. Java evaluates the LHS index, then the RHS, then stores. The check, per inc/dec, in
     * evaluation order:
     * <ul>
     *   <li><b>post</b> ({@code i++}) hoists to *after* the statement (every read sees the old value), so it
     *       must be the <em>last</em> occurrence of its variable — e.g. {@code dst[i] = src[i++]} (the LHS `i`
     *       is earlier, reads old), but not {@code x = i++ + i} (a later read would want the new value).</li>
     *   <li><b>pre</b> ({@code ++i}) hoists to *before* the statement (every read sees the new value), so it
     *       must be the <em>first</em> occurrence — e.g. {@code x = ++i + i}, but not {@code dst[i] = src[++i]}
     *       (the LHS index `i`, evaluated first, must read the old value).</li>
     * </ul>
     */
    private static boolean evalOrderAssignSafe(Expression e, List<Object[]> incs) {
        Expression lhs, rhs
        if (e instanceof DeclarationExpression) {
            lhs = ((DeclarationExpression) e).leftExpression; rhs = ((DeclarationExpression) e).rightExpression
        } else if (e instanceof BinaryExpression && ((BinaryExpression) e).operation.type == Types.ASSIGN) {
            lhs = ((BinaryExpression) e).leftExpression; rhs = ((BinaryExpression) e).rightExpression
        } else {
            return false                                          // not a plain assignment → out of this slice
        }
        if (!onlySafeShapes(lhs) || !onlySafeShapes(rhs)) return false   // unknown eval order → bail
        if (anyIncDec(lhs)) return false                          // the slice: inc/decs live in the RHS only
        // The assignment target variable (if a simple var): excluded from reads, and never itself inc/dec'd
        // here — `i = i++` / `i = ++i` would clobber (Java's store wins; the hoisted increment would not).
        String target = (lhs instanceof VariableExpression) ? ((VariableExpression) lhs).name : null
        for (Object[] inc : incs) {
            if (((VariableExpression) inc[0]).name == target) return false
        }
        // Evaluation-order occurrences (reads + inc/dec operands), skipping the simple-var write target.
        List<Object[]> ev = new ArrayList<Object[]>()             // each: [varName, kind] (0 read, 1 post, 2 pre)
        if (!(lhs instanceof VariableExpression)) evalOrderOccurrences(lhs, ev)  // array LHS: its index reads count
        evalOrderOccurrences(rhs, ev)
        for (int p = 0; p < ev.size(); p++) {
            int kind = (int) ev[p][1]
            if (kind == 0) continue
            String v = (String) ev[p][0]
            if (kind == 1) {                                      // post-inc hoists *after* — must be the LAST read
                for (int q = p + 1; q < ev.size(); q++) if (ev[q][0] == v) return false
            } else {                                              // pre-inc hoists *before* — must be the FIRST read
                for (int q = 0; q < p; q++) if (ev[q][0] == v) return false
            }
        }
        true
    }

    /** True iff {@code e} is built only from shapes whose evaluation order is plain left-to-right. */
    private static boolean onlySafeShapes(Expression e) {
        if (e instanceof VariableExpression || e instanceof ConstantExpression) return true
        if (isIncDec(e)) return onlySafeShapes((Expression) incDecParts(e)[1])
        if (e instanceof BinaryExpression) {
            BinaryExpression be = (BinaryExpression) e
            return onlySafeShapes(be.leftExpression) && onlySafeShapes(be.rightExpression)
        }
        false
    }

    /** Append {@code [varName, kind]} (0 read, 1 post-inc, 2 pre-inc) for each occurrence in evaluation order. */
    private static void evalOrderOccurrences(Expression e, List<Object[]> ev) {
        if (e instanceof VariableExpression) { ev.add([((VariableExpression) e).name, 0] as Object[]); return }
        if (e instanceof ConstantExpression) return
        if (isIncDec(e)) {
            Expression op = (Expression) incDecParts(e)[1]
            if (op instanceof VariableExpression) ev.add([((VariableExpression) op).name, (e instanceof PrefixExpression) ? 2 : 1] as Object[])
            else evalOrderOccurrences(op, ev)
            return
        }
        if (e instanceof BinaryExpression) {
            evalOrderOccurrences(((BinaryExpression) e).leftExpression, ev)
            evalOrderOccurrences(((BinaryExpression) e).rightExpression, ev)
        }
    }

    /** Collect every inc/dec in the BinaryExpression-reachable shapes as {@code [operand, isPre, opToken]}. */
    private static void collectIncDecs(Expression e, List<Object[]> out) {
        if (isIncDec(e)) {
            Object[] p = incDecParts(e)
            out.add([(Expression) p[1], (e instanceof PrefixExpression), (Token) p[0]] as Object[])
            return
        }
        if (e instanceof BinaryExpression) {
            collectIncDecs(((BinaryExpression) e).leftExpression, out)
            collectIncDecs(((BinaryExpression) e).rightExpression, out)
        }
    }

    /** Phase 374 — is there an inc/dec inside the right operand of a `&&` or `||` in {@code e}? */
    private static boolean shortCircuitIncDec(Expression e) {
        boolean[] found = [false]
        e.visit(new org.codehaus.groovy.ast.CodeVisitorSupport() {
            @Override void visitBinaryExpression(BinaryExpression be) {
                int op = be.operation.type
                if ((op == Types.LOGICAL_AND || op == Types.LOGICAL_OR) && anyIncDec(be.rightExpression)) found[0] = true
                super.visitBinaryExpression(be)
            }
        })
        found[0]
    }

    /** Replace every inc/dec (BinaryExpression-reachable) with its operand, preserving source positions. */
    private static Expression replaceAllIncDec(Expression e) {
        if (isIncDec(e)) return (Expression) incDecParts(e)[1]
        if (e instanceof BinaryExpression) {
            BinaryExpression be = (BinaryExpression) e
            return stampedBinary(replaceAllIncDec(be.leftExpression), be.operation, replaceAllIncDec(be.rightExpression), be)
        }
        e
    }

    /** Total occurrences of the variable {@code name} anywhere in {@code e} (a complete traversal — sound). */
    private static int countVarOccurrences(Expression e, String name) {
        int[] c = [0] as int[]
        e.visit(new org.codehaus.groovy.ast.CodeVisitorSupport() {
            @Override void visitVariableExpression(VariableExpression ve) { if (ve.name == name) c[0]++ }
        })
        c[0]
    }

    /** True if any inc/dec remains anywhere in {@code e} (a complete traversal). */
    private static boolean anyIncDec(Expression e) {
        boolean[] f = [false] as boolean[]
        e.visit(new org.codehaus.groovy.ast.CodeVisitorSupport() {
            @Override void visitPostfixExpression(PostfixExpression pe) { if (isIncDec(pe)) f[0] = true; super.visitPostfixExpression(pe) }
            @Override void visitPrefixExpression(PrefixExpression pe) { if (isIncDec(pe)) f[0] = true; super.visitPrefixExpression(pe) }
        })
        f[0]
    }

    /** The hoisted increment statement {@code operand = operand ± 1}, carrying {@code src}'s source position. */
    private static Statement incAssignStatement(Expression operand, Token op, Statement src) {
        int baseType = (op.type == Types.PLUS_PLUS) ? Types.PLUS : Types.MINUS
        Token baseTok = Token.newSymbol(baseType, op.startLine, op.startColumn)
        Expression incExpr = new BinaryExpression(operand,
            Token.newSymbol(Types.ASSIGN, op.startLine, op.startColumn),
            new BinaryExpression(operand, baseTok, new ConstantExpression(Integer.valueOf(1))))
        Statement incStmt = new ExpressionStatement(incExpr)
        incStmt.setSourcePosition(src)
        incStmt
    }

    /**
     * A reconstructed BinaryExpression carrying the source position of the node it replaces. Without the
     * position, an implicit obligation anchored to the synthetic node (e.g. the bounds check on a rewritten
     * {@code a[i]} from {@code a[i++]}) has its diagnostic *silently dropped* — the Phase-49c trap.
     */
    private static BinaryExpression stampedBinary(Expression l, Token op, Expression r, Expression src) {
        BinaryExpression b = new BinaryExpression(l, op, r)
        b.setSourcePosition(src)
        b
    }

    /**
     * Translate a postcondition as a <em>proof goal</em> (as opposed to an assumption). Walks the goal to
     * mark the positive-polarity stream-{@code every} nodes, so the unbounded-stream induction encoding —
     * which is stronger than the {@code every} it stands for, hence sound only when proven, not assumed —
     * may fire for exactly those. Cleared afterwards so ordinary (assumption) translations never see it.
     */
    Object translateGoal(Expression e) {
        goalPositiveEvery.clear()
        markPositiveEvery(e, true)
        try {
            return translateBool(e)
        } finally {
            goalPositiveEvery.clear()
        }
    }

    /**
     * Phase 8c — translate {@code e} in a <b>boolean position</b> (a contract, assert, guard, or boolean-operator
     * operand), applying **Groovy truth** to a non-Boolean value as Groovy itself does. Recurses through
     * {@code &&}/{@code ||}/{@code !}/{@code ==>} (coercing each operand), and at a leaf coerces a non-Boolean via
     * {@link #truthy}. Returns null (caller skips loudly) when an operand's truth can't be modelled — never a
     * silent drop or a sort-mismatch crash. This is what makes `@Requires({ xs })`, `assert s`, and
     * `@Ensures({ result })` mean what they mean in Groovy.
     */
    Object translateBool(Expression e) {
        return truthy(e, translate(e))            // translate handles the structure (incl. &&/||/! operand
                                                  // coercion); this coerces the result to Boolean if it isn't one
    }

    /**
     * Groovy truth of {@code e} (whose translated value is {@code h}) as a Boolean term — by *sort* where the
     * value carries it (already Boolean → unchanged; Int → {@code != 0}; String/Seq → non-null ∧ length &gt; 0)
     * and by *name* otherwise (a list/set/map → non-null ∧ size &gt; 0; a plain object reference → non-null).
     * Returns null when the kind's truth isn't modelled (a decimal, an {@code asBoolean()}-customiser, or an
     * un-nameable reference) so the caller skips loudly — never a silent pass or a crash.
     */
    private Object truthy(Expression e, Object h) {
        // Phase 422 — `x?.m()` is null, so false, when x is; else the call's truth
        if (isSafeCall(e)) {
            Object recvNull = nullityOfExpr(((MethodCallExpression) e).objectExpression)
            MethodCallExpression c = unsafeCopy((MethodCallExpression) e)
            Object inner = recvNull == null ? null : truthy(c, translate(c))
            return inner == null ? null : session.and([session.not(recvNull), inner])
        }
        if (h != null && session.isBool(h)) return h                  // already Boolean — nothing to coerce
        // A known sized container is checked first — its value handle may be Int-sorted (a size), which would
        // otherwise be mis-read as integral truth. Groovy truth: non-null ∧ size > 0.
        if (e instanceof VariableExpression) {
            String name = ((VariableExpression) e).name
            if (listElementTypes.containsKey(name) || listNames.contains(name) ||
                setElementTypes.containsKey(name) || mapTypes.containsKey(name)) {
                return session.and([session.not(nullityOf(name)), session.gt(sizeOf(name), session.intLit(0L))])
            }
        }
        if (h != null) {
            if (session.isSeq(h)) {                                   // String: non-null ∧ length > 0
                Object lenPos = session.gt(session.stringLength(h), session.intLit(0L))
                if (!(e instanceof VariableExpression)) return lenPos // a literal / concat is non-null by construction
                return session.and([session.not(nullityOf(((VariableExpression) e).name)), lenPos])
            }
            if (session.isInt(h)) {                                   // integral truth: != 0
                Object nonZero = session.ne(h, session.intLit(0L))
                // Phase 507 — and a boxed name's null is false (`!n`, `if (n)` on a null `Integer n`)
                ClassNode dt = e instanceof VariableExpression ? declaredTypeOf(e) : null
                if (dt == null || !isIntLikeType(dt) || ClassHelper.isPrimitiveType(dt)) return nonZero
                return session.and([session.not(nullityOf(((VariableExpression) e).name)), nonZero])
            }
        }
        if (e instanceof VariableExpression) {                       // a plain object reference: non-null
            String name = ((VariableExpression) e).name
            ClassNode st = scalarTypes.get(name)
            if (objectParams.containsKey(name) || (st != null && isPlainObjectTruth(st))) {
                return session.not(nullityOf(name))
            }
        }
        null
    }

    /**
     * Polarity walk: record the stream-{@code every} call nodes reachable in <em>positive</em> polarity.
     * Positive polarity is preserved through {@code &&}/{@code ||} and the consequent of {@code ==>};
     * flipped by {@code !} and the antecedent of {@code ==>}. Any other construct (comparisons, ternary
     * condition, method arguments, …) is treated as polarity-indeterminate and stops the walk — so the
     * stronger induction encoding is only ever used where it is genuinely sound.
     */
    private void markPositiveEvery(Expression e, boolean positive) {
        if (e == null) return
        if (positive && isStreamEveryCall(e)) goalPositiveEvery.add(e)
        if (e instanceof NotExpression) {
            markPositiveEvery(((NotExpression) e).expression, !positive)
        } else if (e instanceof BooleanExpression) {
            markPositiveEvery(((BooleanExpression) e).expression, positive)
        } else if (e instanceof BinaryExpression) {
            BinaryExpression be = (BinaryExpression) e
            int op = be.operation.type
            if (op == Types.LOGICAL_AND || op == Types.LOGICAL_OR) {
                markPositiveEvery(be.leftExpression, positive)
                markPositiveEvery(be.rightExpression, positive)
            } else if (be.operation.text == '==>') {
                markPositiveEvery(be.leftExpression, !positive)   // antecedent flips
                markPositiveEvery(be.rightExpression, positive)
            }
            // other binary ops (comparisons, etc.) are not boolean-goal positions — stop here.
        } else if (e instanceof TernaryExpression) {
            TernaryExpression te = (TernaryExpression) e
            markPositiveEvery(te.trueExpression, positive)
            markPositiveEvery(te.falseExpression, positive)
        }
    }

    /** True if {@code e} is {@code <iterate-source>[.limit/.take(n)].every|any{ … }} — an infinite-stream quantifier. */
    private boolean isStreamEveryCall(Expression e) {
        if (!(e instanceof MethodCallExpression)) return false
        MethodCallExpression mc = (MethodCallExpression) e
        String m = mc.methodAsString
        if (m != 'every' && m != 'any') return false
        List<Expression> a = argList(mc)
        if (a.size() != 1 || !(a.get(0) instanceof ClosureExpression)) return false
        return parseStreamSource(unwrapImmutableWrap(mc.objectExpression)) != null
    }

    /**
     * Recognise an {@code iterate(seed, f)[.limit(n)|.take(n)]} chain — the generator shape behind an
     * infinite {@code Stream}/iterator. Returns {@code [seed, fClosure, limitExpr-or-null]}, or null.
     * The holder of {@code iterate} is not pinned (works for {@code Stream}/{@code IntStream}/a GDK
     * iterator); we key on the method shape: {@code iterate(seed, oneArgClosure)}.
     */
    private Expression[] parseStreamSource(Expression recv) {
        if (recv == null) return null
        Expression inner = recv
        Expression limit = null
        if (recv instanceof MethodCallExpression) {
            MethodCallExpression mc = (MethodCallExpression) recv
            String m = mc.methodAsString
            if (m == 'limit' || m == 'take') {
                List<Expression> la = argList(mc)
                if (la.size() == 1) { limit = la.get(0); inner = unwrapImmutableWrap(mc.objectExpression) }
            }
        }
        String im = null
        List<Expression> ia = null
        if (inner instanceof MethodCallExpression) {
            im = ((MethodCallExpression) inner).methodAsString
            ia = argList((MethodCallExpression) inner)
        } else if (inner instanceof StaticMethodCallExpression) {
            im = ((StaticMethodCallExpression) inner).method
            ia = exprsOf(((StaticMethodCallExpression) inner).arguments)
        }
        if (im != 'iterate' || ia == null || ia.size() != 2 || !(ia.get(1) instanceof ClosureExpression)) return null
        return [ia.get(0), ia.get(1), limit] as Expression[]
    }

    /**
     * Translate {@code iterate(seed, f).limit(n).every|any{ P }} (Phase 75). A {@code .limit(n)}/{@code .take(n)}
     * is <em>required</em> (see the runtime-termination note in the body); given one, two regimes:
     * <ul>
     *   <li><b>bounded unroll</b> — a literal {@code .limit(N)} (N ≤ {@link #STREAM_UNROLL_CAP}) expands to
     *       {@code ⋀ₖ P(fᵏ(seed))} (or {@code ⋁} for {@code any}); an <em>exact</em> equivalence — it proves
     *       exactly the bounded contract the runtime checks, and a failing element gives a counterexample.</li>
     *   <li><b>induction</b> — a <em>symbolic</em> or large limit: {@code every{P}} becomes
     *       {@code P(seed) ∧ ∀x. (P(x) ⟹ P(f(x)))} — base + preservation, the same induction the loop VCs do.
     *       This proves P for <em>all</em> elements (hence for the runtime's actual {@code n}, whatever it is) —
     *       the verifier reaching past the runtime's spot-check depth. It is <em>stronger</em> than the bounded
     *       {@code every} (sufficient, not necessary), so it is emitted only in positive goal position
     *       ({@link #goalPositiveEvery}); {@code any} (an existential) is not provable this way and skips.</li>
     * </ul>
     * Int-element streams only (a decimal/FP seed skips). Returns null (loud skip / fall-through) otherwise.
     */
    private Object translateStreamEvery(MethodCallExpression mce, Expression recv, ClosureExpression pred, boolean existential) {
        Expression[] src = parseStreamSource(recv)
        if (src == null) return null
        Expression seed = src[0]
        ClosureExpression f = (ClosureExpression) src[1]
        Expression limit = src[2]
        if (isDecimalExpr(seed) || isFpValued(seed)) return null   // Int-element streams only, this slice

        // Dual runtime+verify: groovy-contracts compiles this contract into an *eager* runtime assert, so a
        // terminal `every`/`any` over an unbounded source would loop forever at runtime (a true `every`
        // never short-circuits). We therefore require a `.limit(n)`/`.take(n)` bound — that is what lets the
        // contract degrade to a terminating runtime spot-check. Without one, skip loudly (it must not be
        // blessed as a verified-but-hanging contract). The bound's *value* is the runtime's spot-check
        // depth; the verifier still proves far beyond it (all elements, by induction below).
        if (limit == null) return null

        Integer litN = constIntLimit(limit)
        if (litN != null && litN >= 0 && litN <= STREAM_UNROLL_CAP) {
            // Bounded unroll — exact.
            Object cur = translate(seed)
            if (cur == null) return null
            List<Object> terms = new ArrayList<Object>()
            for (int k = 0; k < litN; k++) {
                Object pk = evalClosure(pred, cur)
                if (pk == null) return null
                terms.add(pk)
                if (k < litN - 1) {
                    cur = evalClosure(f, cur)
                    if (cur == null) return null
                }
            }
            if (terms.isEmpty()) {                       // limit(0): empty stream — every⇒true, any⇒false
                Object tru = session.le(session.intLit(0L), session.intLit(0L))
                return existential ? session.not(tru) : tru
            }
            return existential ? session.or(terms) : session.and(terms)
        }

        // Induction — symbolic / large limit (runtime checks the actual n; we prove all elements).
        // Universal only, positive goal only.
        if (existential) return null
        if (!goalPositiveEvery.contains(mce)) return null
        Object seedTerm = translate(seed)
        if (seedTerm == null) return null
        Object base = evalClosure(pred, seedTerm)                 // P(seed)
        if (base == null) return null
        Object x = session.boundIntVar('gvStream$' + (quantCounter++))
        Object px = evalClosure(pred, x)                          // P(x)
        Object fx = evalClosure(f, x)                             // f(x)
        if (px == null || fx == null) return null
        Object pfx = evalClosure(pred, fx)                        // P(f(x))
        if (pfx == null) return null
        Object step = session.forall([x], session.implies(px, pfx), new ArrayList<Object>())
        return session.and([base, step])
    }

    /** Evaluate a one-parameter closure body with its parameter bound to {@code argTerm} (an SMT handle). */
    private Object evalClosure(ClosureExpression clo, Object argTerm) {
        String p = closureParamName(clo)
        Expression body = singleExprOf(clo?.code)
        if (p == null || body == null || argTerm == null) return null
        Object prev = env.get(p)
        env.put(p, argTerm)
        try {
            return translate(body)
        } finally {
            if (prev == null) env.remove(p) else env.put(p, prev)
        }
    }

    /** The literal int value of a {@code .limit(n)} argument, or null for an absent / non-literal (symbolic) bound. */
    private static Integer constIntLimit(Expression limit) {
        if (limit == null) return null
        if (limit instanceof ConstantExpression && ((ConstantExpression) limit).value instanceof Number) {
            return ((Number) ((ConstantExpression) limit).value).intValue()
        }
        null
    }

    private static List<Expression> exprsOf(Expression a) {
        if (a instanceof ArgumentListExpression) return ((ArgumentListExpression) a).expressions
        if (a instanceof TupleExpression) return ((TupleExpression) a).expressions
        return Collections.<Expression> emptyList()
    }

    /**
     * Native GDK quantifier idioms (Phase 9), each a bounded universal:
     * <ul>
     *   <li>{@code (lo..<hi).every { … }} / {@code (lo..hi).every { … }} — over the index range;</li>
     *   <li>{@code xs.indices.every { … }} — over {@code [0, xs.size)};</li>
     *   <li>{@code xs.every { it … }} — over the <em>elements</em>: the closure parameter is
     *       {@code (select xs i)}, the universal ranging {@code i} over {@code [0, xs.size)}.</li>
     * </ul>
     * These read like ordinary Groovy and stay runtime-evaluable, so the groovy-contracts check
     * still works. Returns null for any other receiver shape — a loud skip, never a silent pass.
     */
    private Object translateBoundedQuantifier(Expression recv, ClosureExpression clo, boolean existential) {
        String pname = closureParamName(clo)
        Expression bodyExpr = singleExprOf(clo?.code)
        if (pname == null || bodyExpr == null) return null

        // (lo..<hi).every|any / (lo..hi).every|any  -> index over the range
        if (recv instanceof RangeExpression) {
            // Phase 380 — the ints it iterates, as [lo, hi): either direction, either end excluded (`n..0` was read as
            // the empty [n, 1), so `(n..0).every { … }` proved unchecked; `0<..<n` included 0)
            Object[] lh = rangeHalfOpen((RangeExpression) recv)
            if (lh == null) return null
            return emitQuantifier(pname, lh[0], lh[1], bodyExpr, null, existential)
        }

        // xs.indices.every|any  -> index over [0, xs.size)
        if (recv instanceof PropertyExpression) {
            PropertyExpression pe = (PropertyExpression) recv
            if (pe.propertyAsString == 'indices' && pe.objectExpression instanceof VariableExpression) {
                String xs = ((VariableExpression) pe.objectExpression).name
                return emitQuantifier(pname, session.intLit(0L), sizeOf(xs), bodyExpr, null, existential)
            }
            return null
        }

        // xs.every|any { it … }  -> element over [0, xs.size); the parameter is the element xs[i]
        if (recv instanceof VariableExpression) {
            String xs = ((VariableExpression) recv).name
            // Phase 444 — a String element's parameter is a String: `it.size()` is its length, not an int of its own
            ClassNode et = listElementTypes.get(xs)
            Map<String, ClassNode> prevTypes = et != null && et.name == 'java.lang.String' ? pushScalarTypes([(pname): et]) : null
            // Phase 492 — a primitive parameter (`xs.every { int t -> t > 0 }`) throws on a null element: one it holds of isn't
            boolean unboxed = clo.parameters?.length == 1 && !clo.parameters[0].dynamicTyped &&
                ClassHelper.isPrimitiveType(clo.parameters[0].type)
            try {
                return emitQuantifier(pname, session.intLit(0L), sizeOf(xs), bodyExpr, arrayFor(xs), existential, xs, unboxed)
            } finally {
                if (prevTypes != null) popScalarTypes(prevTypes)
            }
        }

        return null
    }

    private Object emitForall(String pname, Object loH, Object hiH, Expression bodyExpr, Object elementArr) {
        emitQuantifier(pname, loH, hiH, bodyExpr, elementArr, false)
    }

    /**
     * Emit a bounded quantifier over the closure's parameter, binding it while the body translates
     * — shadowing any same-named variable in scope, restored afterwards. {@code existential=false}
     * gives {@code ∀ i. (lo <= i < hi) ⇒ body}; {@code existential=true} gives
     * {@code ∃ i. (lo <= i < hi) ∧ body}. When {@code elementArr} is non-null the parameter is an
     * <em>element</em>, bound to {@code (select arr i)} (also the instantiation trigger); otherwise it
     * is the index {@code i} and the body's own {@code (select arr i)} terms become the triggers.
     */
    private Object emitQuantifier(String pname, Object loH, Object hiH, Expression bodyExpr,
                                  Object elementArr, boolean existential, String elementOf = null, boolean unboxed = false) {
        if (loH == null || hiH == null) return null
        Object iv = session.boundIntVar(pname + '$q' + (quantCounter++))
        List<Object> triggers = new ArrayList<Object>()
        Object binding = iv
        if (elementArr != null) {
            Object sel = session.select(elementArr, iv)
            triggers.add(sel)
            binding = sel
        }
        Object prevBinding = env.get(pname)
        List<Object> prevSink = triggerSink
        env.put(pname, binding)
        // Phase 445 — the parameter is the element: its nullity is the element's (`xs.every { it != null }`)
        Object prevNull = elementOf != null ? nullEnv.get(pname) : null
        String prevOf = quantElementOf.get(pname)
        if (elementOf != null) quantElementOf.put(pname, elementOf) else quantElementOf.remove(pname)
        if (elementOf != null) {
            nullEnv.put(pname, nonNullElementContainers.contains(elementOf) ? session.boolLit(false) :
                session.eq(session.select(elementNullityFor(elementOf), iv), session.intLit(1L)))
        }
        triggerSink = triggers
        // Phase 380 — an index quantifier's variable is at least its range's constant start (so `0..<it` inside ascends)
        Long prevLo = quantLowerBounds.get(pname)
        boolean prevIndex = indexQuantNames.contains(pname)
        if (elementArr == null) indexQuantNames.add(pname) else indexQuantNames.remove(pname)   // Phase 492
        Long loConst = elementArr == null ? constLongOf(loH) : null
        if (loConst != null) quantLowerBounds.put(pname, loConst) else quantLowerBounds.remove(pname)
        quantDepth++
        try {
            Object bodyH = translate(bodyExpr)
            if (bodyH == null) return null
            Object nulls = unboxed ? elementNullsOf(elementOf) : null
            if (nulls != null) bodyH = session.and([session.not(session.eq(session.select(nulls, iv), session.intLit(1L))), bodyH])
            Object range = session.and([session.le(loH, iv), session.lt(iv, hiH)])
            if (existential) {
                return session.exists([iv], session.and([range, bodyH]), triggers)
            }
            return session.forall([iv], session.implies(range, bodyH), triggers)
        } finally {
            triggerSink = prevSink
            if (prevBinding == null) env.remove(pname) else env.put(pname, prevBinding)
            if (elementOf != null) { if (prevNull == null) nullEnv.remove(pname) else nullEnv.put(pname, prevNull) }
            if (prevOf == null) quantElementOf.remove(pname) else quantElementOf.put(pname, prevOf)
            quantDepth--
            if (prevLo == null) quantLowerBounds.remove(pname) else quantLowerBounds.put(pname, prevLo)
            if (prevIndex) indexQuantNames.add(pname) else indexQuantNames.remove(pname)
        }
    }

    /** Phase 380 — an integer literal term's value (as the solver prints it), else null. */
    private static Long constLongOf(Object term) {
        try { return Long.parseLong(String.valueOf(term)) } catch (NumberFormatException ignored) { return null }
    }

    /** True if {@code e} is the {@code this} receiver of an instance-field access. */
    private static boolean isThisReceiver(Expression e) {
        e instanceof VariableExpression && ((VariableExpression) e).name == 'this'
    }

    /** True if {@code e} is the {@code old} map of a postcondition ({@code old.field}). */
    static boolean isOldReceiver(Expression e) {
        e instanceof VariableExpression && ((VariableExpression) e).name == 'old'
    }

    /** The array-content handle for a named array {@code xs} or the entry snapshot {@code old.xs}; null otherwise. */
    private Object arrayHandleFor(Expression recv) {
        if (recv instanceof VariableExpression) {
            return arrayFor(((VariableExpression) recv).name)
        }
        String ra = receiverFieldArray(recv)   // Phase 413
        if (ra != null) return arrayFor(ra)
        if (recv instanceof PropertyExpression && isOldReceiver(((PropertyExpression) recv).objectExpression)) {
            return arrayFor('old$' + ((PropertyExpression) recv).propertyAsString)
        }
        null
    }

    /**
     * Phase 41 — the canonical array-name for a receiver shape, mirroring {@link #arrayHandleFor}:
     * a bare {@code xs} returns {@code "xs"}; an {@code old.xs} snapshot returns {@code "old$xs"}.
     * Used by the {@code .count} dispatch to decide bounded vs unbounded count and to look up
     * the right {@code sizeOf} oracle.
     */
    private static String receiverArrayName(Expression recv) {
        if (recv instanceof VariableExpression) {
            return ((VariableExpression) recv).name
        }
        if (recv instanceof PropertyExpression && isOldReceiverStatic(((PropertyExpression) recv).objectExpression)) {
            return 'old$' + ((PropertyExpression) recv).propertyAsString
        }
        null
    }

    /** Static mirror of {@link #isOldReceiver} for use from static helpers. */
    private static boolean isOldReceiverStatic(Expression e) {
        e instanceof VariableExpression && ((VariableExpression) e).name == 'old'
    }

    /** The closure's single parameter name, or Groovy's implicit {@code it}; null if it has several. */
    private static String closureParamName(ClosureExpression clo) {
        if (clo == null) return null
        Parameter[] ps = clo.parameters
        if (ps == null || ps.length == 0) return 'it'
        if (ps.length == 1) return ps[0].name
        return null
    }

    /** The single expression a closure/contract body reduces to, or null if it isn't a lone expression. */
    private static Expression singleExprOf(Statement code) {
        if (code instanceof BlockStatement) {
            List<Statement> ss = ((BlockStatement) code).statements
            return ss.size() == 1 ? singleExprOf(ss.get(0)) : null
        }
        if (code instanceof ExpressionStatement) return ((ExpressionStatement) code).expression
        if (code instanceof ReturnStatement) return ((ReturnStatement) code).expression
        return null
    }

    /** The reference operand of a {@code x == null}/{@code x != null}, or null if neither shape. */
    private static VariableExpression nullComparisonTarget(BinaryExpression be) {
        if (isNullLiteral(be.rightExpression) && be.leftExpression instanceof VariableExpression) {
            return (VariableExpression) be.leftExpression
        }
        if (isNullLiteral(be.leftExpression) && be.rightExpression instanceof VariableExpression) {
            return (VariableExpression) be.rightExpression
        }
        return null
    }

    /** Phase 37 — a recognised indexed access ({@code xs[i]} or {@code xs.get(i)}). Public so {@code VerifyChecker.Collect} can spot deref sites by the same rule the contract translation uses. */
    @CompileStatic static class IndexedNullTarget {
        String containerName
        Expression indexExpr
    }

    /** Recognise {@code xs[i] == null} / {@code null == xs[i]} (and {@code .get(i)} mirror); returns the indexed-access target. */
    private static IndexedNullTarget indexedNullComparisonTarget(BinaryExpression be) {
        Expression maybeIdx
        if (isNullLiteral(be.rightExpression)) maybeIdx = be.leftExpression
        else if (isNullLiteral(be.leftExpression)) maybeIdx = be.rightExpression
        else return null
        return indexedAccessTarget(maybeIdx)
    }

    /**
     * If {@code e} is {@code xs[i]} (BinaryExpression with LEFT_SQUARE_BRACKET) or {@code xs.get(i)}
     * over a named container, return its {@link IndexedNullTarget}; null otherwise. The check is
     * shape-based and permissive — any name with a single-arg subscript / get call qualifies —
     * since the implicit deref obligation depends on the *use*, not on declared type metadata.
     */
    static IndexedNullTarget indexedAccessTarget(Expression e) {
        if (e instanceof BinaryExpression) {
            BinaryExpression be = (BinaryExpression) e
            if (be.operation.type == Types.LEFT_SQUARE_BRACKET &&
                be.leftExpression instanceof VariableExpression) {
                IndexedNullTarget t = new IndexedNullTarget()
                t.containerName = ((VariableExpression) be.leftExpression).name
                t.indexExpr = be.rightExpression
                return t
            }
        }
        if (e instanceof MethodCallExpression) {
            MethodCallExpression mce = (MethodCallExpression) e
            if (mce.methodAsString == 'get' && mce.objectExpression instanceof VariableExpression) {
                List<Expression> args = argList(mce)
                if (args.size() == 1) {
                    IndexedNullTarget t = new IndexedNullTarget()
                    t.containerName = ((VariableExpression) mce.objectExpression).name
                    t.indexExpr = args.get(0)
                    return t
                }
            }
        }
        return null
    }

    /**
     * Phase 489 — a call that returns an element of a named list or array: {@code xs.first()} / {@code xs.head()} (index
     * 0), {@code xs.last()} (index -1, the last by Phase 369's {@link #indexTerm}), and {@code xs.max()} / {@code xs.min()}
     * (no index: null when every element is, or the list is empty — measured on Groovy 6.0.0, they skip nulls). Not a
     * safe call's. Null for anything else.
     */
    static IndexedNullTarget elementCallTarget(Expression e) {
        if (!(e instanceof MethodCallExpression)) return null
        MethodCallExpression mce = (MethodCallExpression) e
        String m = mce.methodAsString
        if (mce.safe || mce.spreadSafe || !(mce.objectExpression instanceof VariableExpression) || !argList(mce).isEmpty() ||
            !(m in ['first', 'head', 'last', 'max', 'min'])) return null
        // a list's or an array's, by its declaration — a channel's `first()` is a receive
        org.codehaus.groovy.ast.Variable v = ((VariableExpression) mce.objectExpression).accessedVariable
        if (!isSequenceType(v == null ? null : (v.originType ?: v.type))) return null
        elementCallOf(mce)
    }

    /**
     * Phase 493 — a call that removes an element of a named list and returns it: {@code xs.pop()} (the first — Groovy
     * 2.5+), {@code xs.removeLast()} (the last, index -1 by {@link #indexTerm}), {@code xs.removeAt(i)} and
     * {@code xs.remove(i)} with an int {@code i} (a boxed one is {@code remove(Object)}, which returns a boolean). Its
     * nullity is that element's read before the call, as an unboxing obligation reads it. Not a safe call's. Null for
     * anything else.
     */
    static IndexedNullTarget removedElementTarget(Expression e) {
        if (!(e instanceof MethodCallExpression)) return null
        MethodCallExpression mce = (MethodCallExpression) e
        String m = mce.methodAsString
        List<Expression> args = argList(mce)
        if (mce.safe || mce.spreadSafe || !(mce.objectExpression instanceof VariableExpression)) return null
        Expression idx = m == 'pop' && args.isEmpty() ? new ConstantExpression(0) :
            m == 'removeLast' && args.isEmpty() ? new ConstantExpression(-1) :
            (m == 'removeAt' || m == 'remove' && staticTypeOf(args[0])?.name == 'int') && args.size() == 1 ? args[0] : null
        if (idx == null) return null
        org.codehaus.groovy.ast.Variable v = ((VariableExpression) mce.objectExpression).accessedVariable
        ClassNode rt = v == null ? null : (v.originType ?: v.type)
        if (rt == null || rt.isArray() || !isSequenceType(rt)) return null
        IndexedNullTarget t = new IndexedNullTarget()
        t.containerName = ((VariableExpression) mce.objectExpression).name
        t.indexExpr = idx
        t
    }

    private static boolean isSequenceType(ClassNode rt) {
        // (a registry spec's formal is unresolved: its `List` is named so)
        try { return rt != null && (rt.isArray() || rt.name in ['java.util.List', 'List'] || rt.implementsInterface(ClassHelper.make(List))) }
        catch (Throwable ignored) { return false }
    }

    private static IndexedNullTarget elementCallOf(MethodCallExpression mce) {
        String m = mce.methodAsString
        IndexedNullTarget t = new IndexedNullTarget()
        t.containerName = ((VariableExpression) mce.objectExpression).name
        t.indexExpr = m in ['first', 'head'] ? new ConstantExpression(0) : m == 'last' ? new ConstantExpression(-1) : null
        t
    }

    static boolean isNullLiteral(Expression e) {
        e instanceof ConstantExpression && ((ConstantExpression) e).value == null
    }

    private static List<Expression> argList(MethodCallExpression mce) {
        Expression a = mce.arguments
        if (a instanceof ArgumentListExpression) return ((ArgumentListExpression) a).expressions
        if (a instanceof TupleExpression) return ((TupleExpression) a).expressions
        return Collections.<Expression> emptyList()
    }

}
