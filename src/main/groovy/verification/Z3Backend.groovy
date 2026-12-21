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

import com.microsoft.z3.ArithExpr
import com.microsoft.z3.ArrayExpr
import com.microsoft.z3.BitVecExpr
import com.microsoft.z3.BoolExpr
import com.microsoft.z3.Context
import com.microsoft.z3.Expr
import com.microsoft.z3.FPExpr
import com.microsoft.z3.FPRMExpr
import com.microsoft.z3.FPSort
import com.microsoft.z3.FuncDecl
import com.microsoft.z3.DatatypeSort
import com.microsoft.z3.Constructor
import com.microsoft.z3.IntExpr
import com.microsoft.z3.RealExpr
import com.microsoft.z3.IntNum
import com.microsoft.z3.RatNum
import java.math.BigInteger
import com.microsoft.z3.Model
import com.microsoft.z3.SeqExpr
import com.microsoft.z3.Params
import com.microsoft.z3.Pattern
import com.microsoft.z3.Quantifier
import com.microsoft.z3.Solver
import com.microsoft.z3.Sort
import com.microsoft.z3.Status
import com.microsoft.z3.enumerations.Z3_decl_kind
import groovy.transform.CompileStatic

import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.atomic.AtomicLong

/**
 * Z3 implementation via the z3-turnkey distribution
 * (tools.aqua:z3-turnkey), which bundles native libraries for
 * linux/mac/windows on amd64 and aarch64. No system Z3 install needed.
 *
 * One Context per call to {@link #session()}; solver state isn't amortised
 * across call sites. The per-check timeout is configured here (default 2 seconds,
 * {@code VERIFY_Z3_TIMEOUT_MS} to override — generous for QF_LIA, tight enough
 * that NIA blow-ups don't hang the compiler).
 */
@CompileStatic
class Z3Backend implements SmtBackend {

    final int timeoutMs
    /** Phase 383 — the configured budget, before any load scaling: the VC cache keys on it, so a proof found under a
     *  scaled budget is reused, and the counts the perf budget asserts don't drift with the machine's load. */
    final int baseTimeoutMs

    Z3Backend(int timeoutMs = 2000, int baseTimeoutMs = timeoutMs) {
        this.timeoutMs = timeoutMs
        this.baseTimeoutMs = baseTimeoutMs
        effectiveBudgetPeak.accumulateAndGet((long) timeoutMs, (a, b) -> Math.max(a, b))
    }

    /** Phase 383 — the largest per-check budget a backend was made with (the load-scaled one), for the perf line. */
    private static final AtomicLong effectiveBudgetPeak = new AtomicLong()
    static long effectiveBudgetMax() { effectiveBudgetPeak.get() }

    @Override
    SmtSession session() {
        Context ctx = new Context()
        Solver solver = ctx.mkSolver()
        Params p = ctx.mkParams()
        p.add("timeout", timeoutMs)
        solver.setParameters(p)
        Z3Session z = new Z3Session(ctx, solver, timeoutMs)
        z.keyTimeoutMs = baseTimeoutMs
        z
    }

    /**
     * Phase 34 — process-wide VC cache. Two checks built from the same set of asserted Z3
     * expressions (compared structurally via {@link com.microsoft.z3.Expr#toString}) and the
     * same timeout produce the same {@link CheckResult}, so we look up before calling the
     * solver. Within {@code ./gradlew verify} (one JVM, ~250 tests, many shared trivial VCs
     * for arithmetic/bounds/null obligations), the suite gains a high hit rate without any
     * loss of soundness — counterexamples are pure {@code Map<String, Long>} / {@code String}
     * data, so cached refutations re-render correctly in any session whose declared variables
     * carry the cached names.
     */
    static final Map<String, CheckResult> vcCache = new ConcurrentHashMap<>()
    private static final AtomicLong vcHits = new AtomicLong()
    private static final AtomicLong vcMisses = new AtomicLong()
    static int dumpCounter = 0   // VERIFY_DUMP_SMT — process-wide sequence number for emitted benchmarks
    static long vcCacheHits() { vcHits.get() }
    static long vcCacheMisses() { vcMisses.get() }
    static int  vcCacheSize()  { vcCache.size() }
    static void resetVCCacheStats() { vcHits.set(0); vcMisses.set(0) }
    static void recordVCCacheHit()   { vcHits.incrementAndGet() }
    static void recordVCCacheMiss()  { vcMisses.incrementAndGet() }

    // Phase 195 — perf-budget counters. The check/VC counts are deterministic given the corpus and the
    // encoder (the regression signal a wall-clock budget can't give across machines); the millisecond
    // figures are the machine-dependent backstop. Asserted against ceilings by PerfBudget (test scope).
    private static final AtomicLong solverMs = new AtomicLong()       // total ms inside solver.check()
    private static final AtomicLong solverMsPeak = new AtomicLong()   // slowest single check
    private static final AtomicLong unknowns = new AtomicLong()       // UNKNOWN results (timeouts etc.)
    private static final AtomicLong slowChecks = new AtomicLong()     // checks over 500 ms
    static long solverMsTotal()   { solverMs.get() }
    static long solverMsMax()     { solverMsPeak.get() }
    static long unknownResults()  { unknowns.get() }
    static long slowCheckCount()  { slowChecks.get() }
    static void recordSolverCheck(long elapsedMs, boolean unknown) {
        solverMs.addAndGet(elapsedMs)
        solverMsPeak.accumulateAndGet(elapsedMs, (a, b) -> Math.max(a, b))
        if (elapsedMs > 500) slowChecks.incrementAndGet()
        if (unknown) unknowns.incrementAndGet()
    }
}

@CompileStatic
class Z3Session implements SmtSession {

    private final Set<String> taints = new LinkedHashSet<String>()   // Phase 406 (Phase 412: in the order added)
    @Override Set<String> witnessTaints() { taints }

    @Override String constName(Object term) {
        term instanceof Expr && ((Expr) term).isConst() ? ((Expr) term).getFuncDecl().getName().toString() : null
    }

    private final Context ctx
    private final Solver solver
    private Model lastModel    // Phase 126 — retained after a SAT check so callers can eval extra terms (array elements)
    private final Map<String, Expr> displayAliases = new LinkedHashMap<String, Expr>()   // Phase 311 — see displayAs
    private final Map<String, IntExpr> vars = [:]
    private final Map<String, BoolExpr> boolVars = [:]
    private final Map<String, FuncDecl> funcs = [:]
    private final Map<String, ArrayExpr> arrays = [:]
    private final Map<String, ArrayExpr> sets = [:]
    /** Phase 27 — uninterpreted sorts keyed by source-level name (e.g. "String", "Color"). */
    private final Map<String, Sort> sorts = [:]
    /**
     * Phase 27 — variables of an arbitrary sort, keyed by {@code name + ':' + sortName}. A
     * {@code String} parameter {@code s} and a {@code Color} parameter {@code s} would otherwise
     * collide; the sort tag disambiguates while keeping the displayed name clean.
     */
    private final Map<String, Expr> sortedVars = [:]
    /**
     * Phase 27 — interned literals keyed by {@code sortName + ':' + literalKey}. Each new mint
     * within a sort gets pairwise-distinct assertions against every previously-minted constant
     * of that sort (see {@link #sortLiteralsBySort}).
     */
    private final Map<String, Expr> sortedLits = [:]
    /** All literals minted per sort, for the pairwise-distinct cascade in {@link #litOfSort}. */
    private final Map<String, List<Expr>> sortLiteralsBySort = [:]
    /**
     * Reverse lookup: the const-name a non-Int literal was minted under (e.g.
     * {@code "String!val_admin"}) → the source-level literal key ({@code "admin"}).
     * Used in {@link #check} to map a model's non-Int value back to the literal it
     * represents, populating {@link CheckResult#sortedCounterexample} (Phase 27
     * step 9 — counterexample rendering for non-Int parameters).
     */
    private final Map<String, String> literalKeyByConstName = [:]
    /** Phase 27 — arrays of arbitrary key/value sorts, keyed by {@code name + ':' + keySort + '->' + valSort}. */
    private final Map<String, ArrayExpr> sortedArrays = [:]

    /**
     * Phase 34 — assertion fingerprint, lazily hashed in {@link #check}. We keep the
     * {@link BoolExpr} handles (cheap — they're shared with the solver) rather than
     * computing {@code toString} eagerly on every {@code assertExpr}, since the encoder
     * may build dozens of intermediate constraints before any check fires.
     */
    private final List<BoolExpr> assertedExprs = new ArrayList<BoolExpr>()
    private final int timeoutMs

    // VERIFY_EXPLAIN — passive, opt-in capture for the post-proof ablation read-out. Populated only via
    // explainRegister (i.e. only when the flag is on); null otherwise, so OFF carries no state, no behaviour.
    private BoolExpr explainPreTerm
    private List<String> explainLabels
    private List<BoolExpr> explainTerms
    private List<String> explainStructLabels    // structural facts (class invariants, JVM bounds) — noted incrementally
    private List<BoolExpr> explainStructTerms
    private boolean explainGap   // a precondition existed but a conjunct fell outside the encodable fragment

    Z3Session(Context ctx, Solver solver, int timeoutMs) {
        this.ctx = ctx
        this.solver = solver
        this.timeoutMs = timeoutMs
    }

    /** Phase 337 — > 0 for an auxiliary session (see {@link #auxiliary}): its timeout. */
    private int auxTimeoutMs = 0
    /** Phase 383 — the budget the VC cache keys on (the backend's base, unscaled). */
    int keyTimeoutMs = -1

    /**
     * Phase 337 — mark this session as an auxiliary query that decides no obligation, only how a result is reported
     * (whether a repro meets the method's @Requires): a short timeout, no sliced retry on UNKNOWN, and an UNKNOWN
     * is not counted as an undecided verdict. The check itself is still counted.
     */
    void auxiliary(int ms) {
        auxTimeoutMs = ms   // the cache keys on this, unscaled
        // Phase 384 — scaled by the machine's load as the check's budget is (Phase 383): an auxiliary query picks the
        // failing call shown, and on a loaded machine its fixed budget picked a different one (P344's `f(2, 1)` became
        // `f(1, 2)` at a load average of ~600)
        int scaled = keyTimeoutMs > 0 && timeoutMs > keyTimeoutMs ? (int) (ms * ((double) timeoutMs / keyTimeoutMs)) : ms
        Params p = ctx.mkParams(); p.add('timeout', scaled); solver.setParameters(p)
    }

    @Override
    Object intVar(String name) {
        IntExpr cached = vars.get(name)
        if (cached != null) return cached
        IntExpr v = (IntExpr) ctx.mkIntConst(name)
        vars.put(name, v)
        v
    }

    // ---- Phase 27 — non-Int element sorts ---------------------------------------------------

    @Override
    Object intSort() {
        ctx.getIntSort()
    }

    @Override
    Object boolSort() {
        ctx.getBoolSort()
    }

    /**
     * Phase 47 — Z3's native String sort, cached on first request. Replaces the Phase-27
     * uninterpreted {@code String!Sort} so {@code str.prefixof}/{@code str.len}/{@code str.at}/
     * etc. fire through the seq theory directly. Sort identity (reference equality) is the
     * discriminator used elsewhere in this file to route String-handling separately from
     * uninterpreted sorts (Enums still use the uninterpreted path).
     */
    private Sort cachedStringSort
    private Sort stringSort() {
        if (cachedStringSort == null) {
            cachedStringSort = ctx.mkStringSort()
        }
        cachedStringSort
    }

    @Override
    Object declareSort(String name) {
        if (name == 'String') return stringSort()
        Sort cached = sorts.get(name)
        if (cached != null) return cached
        Sort s = ctx.mkUninterpretedSort(name)
        sorts.put(name, s)
        s
    }

    @Override
    Object varOfSort(String name, Object sort) {
        // Int parameters keep the existing intVar storage so model extraction (which iterates
        // `vars`) still pins their values for counterexamples.
        if (sort == ctx.getIntSort()) return intVar(name)
        Sort sortHandle = (Sort) sort
        // Phase 47 — Z3 native String sort goes through sortedVars too, but with a stable
        // 'String' tag rather than {@code sortHandle.getName()} (which may render as a long
        // {@code "Seq Char"}-shape symbol depending on Z3 version).
        String tag = (sort == stringSort()) ? 'String' : sortHandle.getName().toString()
        String key = name + ':' + tag
        Expr cached = sortedVars.get(key)
        if (cached != null) return cached
        Expr v = ctx.mkConst(name, sortHandle)
        sortedVars.put(key, v)
        v
    }

    @Override
    Object litOfSort(Object sort, String literalKey) {
        if (sort == ctx.getIntSort()) {
            // Int literals: parse the key as a long. The backend already exposes intLit for the
            // common case; this branch keeps the interface uniform when the caller doesn't know
            // statically whether the element sort is Int or uninterpreted.
            return ctx.mkInt(Long.parseLong(literalKey))
        }
        if (sort == stringSort()) {
            // Phase 47 — Z3 native string literal. {@code mkString} returns the canonical
            // interned form, so distinctness ({@code "a" != "b"}) is a theory consequence — no
            // pairwise-distinct cascade required. Length and per-position content
            // ({@code len("hello") == 5}, {@code at("hello", 0) == "h"}) are theory consequences
            // too — no mint-time pinning required. This replaces the Phase-27 (cascade) +
            // Phase-46b (length pin) + Phase-46e (char pin, capped at 64) machinery in one move.
            Expr lit = ctx.mkString(literalKey)
            // Phase 47g/47i — track minted literals for case-folding and reverse pinning (only when
            // the relevant functions are in play). {@link #pinCaseLiteral} / {@link #pinReverseLiteral}
            // compute and assert the upper/lower/reversed form at mint time so
            // {@code "Hello".toUpperCase() == "HELLO"} and {@code "abc".reverse() == "cba"} fold.
            if (stringLiteralKeys.add(literalKey)) {
                if (toUpperFn != null || toLowerFn != null) pinCaseLiteral(literalKey, lit)
                if (reverseFn != null) pinReverseLiteral(literalKey, lit)
            }
            return lit
        }
        Sort sortHandle = (Sort) sort
        String sortName = sortHandle.getName().toString()
        String key = sortName + ':' + literalKey
        Expr cached = sortedLits.get(key)
        if (cached != null) return cached
        // Mint a fresh constant whose displayed name encodes both sort and literal, so a
        // counterexample reading "String!val_admin" is traceable back to the source "admin".
        String constName = sortName + '!val_' + literalKey
        Expr v = ctx.mkConst(constName, sortHandle)
        sortedLits.put(key, v)
        literalKeyByConstName.put(constName, literalKey)   // reverse lookup for model rendering
        // Lazy pairwise-distinct: assert the new constant is distinct from every previously-minted
        // literal of this sort. Cumulative cost is O(n^2) per sort; fine for the dozens-of-literals
        // scale typical for set/map element domains in a single compilation unit.
        List<Expr> bucket = sortLiteralsBySort.get(sortName)
        if (bucket == null) {
            bucket = new ArrayList<Expr>()
            sortLiteralsBySort.put(sortName, bucket)
        }
        for (Expr prior : bucket) {
            solver.add((BoolExpr) ctx.mkNot(ctx.mkEq(v, prior)))
        }
        bucket.add(v)
        v
    }

    @Override
    Object arraySort(Object keySort, Object valSort) {
        ctx.mkArraySort((Sort) keySort, (Sort) valSort)
    }

    @Override
    Object arrayVarOfSort(String name, Object keySort, Object valSort) {
        // Int->Int arrays continue to use the existing storage so the counterexample model walk
        // (which iterates `arrays`) still pins their contents. Anything else lives in sortedArrays.
        if (keySort == ctx.getIntSort() && valSort == ctx.getIntSort()) return arrayVar(name)
        Sort k = (Sort) keySort
        Sort v = (Sort) valSort
        String key = name + ':' + k.getName() + '->' + v.getName()
        ArrayExpr cached = sortedArrays.get(key)
        if (cached != null) return cached
        ArrayExpr arr = (ArrayExpr) ctx.mkConst(name, ctx.mkArraySort(k, v))
        sortedArrays.put(key, arr)
        arr
    }

    @Override
    Object boolVar(String name) {
        BoolExpr cached = boolVars.get(name)
        if (cached != null) return cached
        BoolExpr v = (BoolExpr) ctx.mkBoolConst(name)
        boolVars.put(name, v)
        v
    }

    @Override
    Object uninterpretedFunc(String name, List<Object> intArgs) {
        String key = name + '/' + intArgs.size()
        FuncDecl fd = funcs.get(key)
        if (fd == null) {
            Sort[] domain = intArgs.collect { ctx.getIntSort() } as Sort[]
            fd = ctx.mkFuncDecl(name, domain, ctx.getIntSort())
            funcs.put(key, fd)
        }
        Expr[] a = intArgs.collect { (Expr) it } as Expr[]
        ctx.mkApp(fd, a)
    }

    // Phase B (carrier model) — a single-field immutable wrapper carrier modelled as a one-constructor Z3
    // datatype. The selector/constructor round-trips (`content(mk(x)) == x`, `mk(content(c)) == c`) are
    // datatype theorems Z3 derives for free — no manual axioms, no quantifier triggers.
    private final Map<String, DatatypeSort> wrapperSorts = [:]
    private final Map<String, FuncDecl> wrapperCtor = [:]
    private final Map<String, FuncDecl> wrapperSel = [:]

    @Override
    Object wrapperSort(String typeName, Object contentSort) {
        DatatypeSort cached = wrapperSorts.get(typeName)
        if (cached != null) return cached
        Constructor ctor = ctx.mkConstructor('mk$' + typeName, 'is$' + typeName,
            ['content$' + typeName] as String[], [(Sort) contentSort] as Sort[], [0] as int[])
        DatatypeSort dt = ctx.mkDatatypeSort(typeName, [ctor] as Constructor[])
        wrapperSorts.put(typeName, dt)
        wrapperCtor.put(typeName, dt.getConstructors()[0])
        wrapperSel.put(typeName, dt.getAccessors()[0][0])
        dt
    }

    @Override
    Object wrapperUnit(String typeName, Object contentSort, Object value) {
        wrapperSort(typeName, contentSort)
        ctx.mkApp(wrapperCtor.get(typeName), (Expr) value)
    }

    @Override
    Object wrapperContent(String typeName, Object contentSort, Object carrier) {
        wrapperSort(typeName, contentSort)
        ctx.mkApp(wrapperSel.get(typeName), (Expr) carrier)
    }

    // Phase M-A — general N-constructor algebraic datatypes (Some(v) | None, …). Decls are read back from the
    // DatatypeSort by index after creation (constructors[i], recognizers[i], accessors[i][j]).
    private final Map<String, DatatypeSort> dtSorts = [:]
    private final Map<String, Integer> dtCtorIdx = [:]    // 'type/ctor'        -> constructor index
    private final Map<String, Integer> dtFieldIdx = [:]   // 'type/ctor/field'  -> field index

    @Override
    Object datatypeSort(String typeName, List<Object[]> constructors) {
        DatatypeSort cached = dtSorts.get(typeName)
        if (cached != null) return cached
        Constructor[] ctors = new Constructor[constructors.size()]
        for (int i = 0; i < constructors.size(); i++) {
            Object[] c = constructors.get(i)
            String ctorName = (String) c[0]
            List<Object[]> fields = (List<Object[]>) c[1]
            int n = fields.size()
            String[] fieldNames = new String[n]
            Sort[] fieldSorts = new Sort[n]
            int[] sortRefs = new int[n]
            for (int j = 0; j < n; j++) {
                fieldNames[j] = (String) fields.get(j)[0]
                fieldSorts[j] = (Sort) fields.get(j)[1]
                sortRefs[j] = 0
                dtFieldIdx.put(typeName + '/' + ctorName + '/' + fieldNames[j], j)
            }
            ctors[i] = ctx.mkConstructor(ctorName, 'is$' + ctorName, fieldNames, fieldSorts, sortRefs)
            dtCtorIdx.put(typeName + '/' + ctorName, i)
        }
        DatatypeSort dt = ctx.mkDatatypeSort(typeName, ctors)
        dtSorts.put(typeName, dt)
        dt
    }

    @Override
    Object datatypeConstruct(String typeName, String ctorName, List<Object> args) {
        FuncDecl ctor = dtSorts.get(typeName).getConstructors()[dtCtorIdx.get(typeName + '/' + ctorName)]
        ctx.mkApp(ctor, args.collect { (Expr) it } as Expr[])
    }

    @Override
    Object datatypeSelect(String typeName, String ctorName, String fieldName, Object carrier) {
        int ci = dtCtorIdx.get(typeName + '/' + ctorName)
        int fi = dtFieldIdx.get(typeName + '/' + ctorName + '/' + fieldName)
        ctx.mkApp(dtSorts.get(typeName).getAccessors()[ci][fi], (Expr) carrier)
    }

    @Override
    Object datatypeRecognize(String typeName, String ctorName, Object carrier) {
        FuncDecl rec = dtSorts.get(typeName).getRecognizers()[dtCtorIdx.get(typeName + '/' + ctorName)]
        ctx.mkApp(rec, (Expr) carrier)
    }

    // Phase M-B — the distinguished `null` element per value sort (mint-once).
    private final Map<String, Expr> nullVals = [:]
    @Override
    Object nullValue(Object valueSort) {
        Sort sort = (Sort) valueSort
        String tag = (sort == stringSort()) ? 'String' : sort.getName().toString()
        Expr cached = nullVals.get(tag)
        if (cached != null) return cached
        Expr v = ctx.mkConst('null$' + tag, sort)
        nullVals.put(tag, v)
        v
    }

    @Override
    Object applyUF(String name, List<Object> args, Object rangeSort) {
        Expr[] a = args.collect { (Expr) it } as Expr[]
        Sort[] domain = a.collect { it.getSort() } as Sort[]
        Sort range = (Sort) rangeSort
        // Key by the full signature so a re-declaration always matches the cached decl's sorts.
        String key = name + '/' + domain.collect { it.toString() }.join(',') + '->' + range.toString()
        FuncDecl fd = funcs.get(key)
        if (fd == null) {
            fd = ctx.mkFuncDecl(name, domain, range)
            funcs.put(key, fd)
        }
        ctx.mkApp(fd, a)
    }

    @Override
    Object ite(Object cond, Object thenV, Object elseV) {
        ctx.mkITE((BoolExpr) cond, (Expr) thenV, (Expr) elseV)
    }

    @Override
    Object arrayVar(String name) {
        ArrayExpr cached = arrays.get(name)
        if (cached != null) return cached
        ArrayExpr v = (ArrayExpr) ctx.mkConst(name, ctx.mkArraySort(ctx.getIntSort(), ctx.getIntSort()))
        arrays.put(name, v)
        v
    }

    @Override
    Object constIntArray(Object value) {
        ctx.mkConstArray(ctx.getIntSort(), (Expr) value)
    }

    @Override
    Object constArray(Object domainSort, Object value) {
        ctx.mkConstArray((Sort) domainSort, (Expr) value)
    }

    // --- Bitwise / shift via 32-bit two's-complement bit-vectors (Java `int` width) ---
    private BitVecExpr toBV32(Object e) { ctx.mkInt2BV(32, (IntExpr) e) }          // int → 32-bit BV (mod 2^32)
    private Object fromBV(BitVecExpr b) { ctx.mkBV2Int(b, true) }                  // BV → signed Int
    private BitVecExpr maskShift(BitVecExpr s) {                                   // Java masks the shift count to 5 bits
        ctx.mkBVAND(s, (BitVecExpr) ctx.mkNumeral(31, ctx.mkBitVecSort(32)))
    }
    @Override Object bvAnd(Object a, Object b) { fromBV(ctx.mkBVAND(toBV32(a), toBV32(b))) }
    @Override Object bvOr(Object a, Object b)  { fromBV(ctx.mkBVOR(toBV32(a), toBV32(b))) }
    @Override Object bvXor(Object a, Object b) { fromBV(ctx.mkBVXOR(toBV32(a), toBV32(b))) }
    @Override Object bvShl(Object a, Object b) { fromBV(ctx.mkBVSHL(toBV32(a), maskShift(toBV32(b)))) }
    @Override Object bvShr(Object a, Object b) { fromBV(ctx.mkBVASHR(toBV32(a), maskShift(toBV32(b)))) }  // arithmetic >>
    @Override Object bvLShr(Object a, Object b) { fromBV(ctx.mkBVLSHR(toBV32(a), maskShift(toBV32(b)))) } // logical (zero-fill) >>>

    @Override Object select(Object arr, Object idx) { ctx.mkSelect((ArrayExpr) arr, (Expr) idx) }
    @Override Object store(Object arr, Object idx, Object val) { ctx.mkStore((ArrayExpr) arr, (Expr) idx, (Expr) val) }

    private FuncDecl countFn
    @Override
    Object count(Object arr, Object v) {
        if (countFn == null) {
            Sort arrSort = ctx.mkArraySort(ctx.getIntSort(), ctx.getIntSort())
            countFn = ctx.mkFuncDecl('count$', [arrSort, ctx.getIntSort()] as Sort[], ctx.getIntSort())
        }
        ctx.mkApp(countFn, (Expr) arr, (Expr) v)
    }

    private FuncDecl bcountFn
    @Override
    Object bcount(Object arr, Object v, Object lo, Object hi) {
        if (bcountFn == null) {
            Sort arrSort = ctx.mkArraySort(ctx.getIntSort(), ctx.getIntSort())
            bcountFn = ctx.mkFuncDecl('bcountArr$',
                [arrSort, ctx.getIntSort(), ctx.getIntSort(), ctx.getIntSort()] as Sort[],
                ctx.getIntSort())
        }
        ctx.mkApp(bcountFn, (Expr) arr, (Expr) v, (Expr) lo, (Expr) hi)
    }

    private FuncDecl sumFn
    @Override
    Object sum(Object arr, Object lo, Object hi) {
        if (sumFn == null) {
            Sort arrSort = ctx.mkArraySort(ctx.getIntSort(), ctx.getIntSort())
            sumFn = ctx.mkFuncDecl('sumArr$',
                [arrSort, ctx.getIntSort(), ctx.getIntSort()] as Sort[],
                ctx.getIntSort())
        }
        ctx.mkApp(sumFn, (Expr) arr, (Expr) lo, (Expr) hi)
    }

    // Phase 70 — Real-element aggregation (List<BigDecimal>): a Real-codomain sum over Array Int Real.
    @Override Object realSort() { ctx.getRealSort() }
    @Override boolean isReal(Object handle) { ((Expr) handle).getSort().equals(ctx.getRealSort()) }
    @Override boolean isInt(Object handle) { ((Expr) handle).getSort().equals(ctx.getIntSort()) }
    @Override boolean isSeq(Object handle) { ((Expr) handle).getSort().equals(stringSort()) }
    @Override boolean isBool(Object handle) { ((Expr) handle).getSort().equals(ctx.getBoolSort()) }
    @Override void displayAs(String name, Object term) { if (name != null && term != null) displayAliases[name] = (Expr) term }

    /** Phase 438 — the cached refutation this session's last check was answered with: it carries no model, and one
     *  is recovered (pinned to its counterexample) only when {@link #evalDisplay} needs it. */
    private CheckResult cachedRefutation

    /**
     * Phase 438 — a model for a refutation answered from the VC cache, agreeing with the cached counterexample on every
     * variable it pins (so a note read from it — a broken conjunct, a parameter's invariant — is about the failure shown,
     * not another one): the pins are asserted in a scope popped after the solve. Null when the solver can't give one.
     */
    private Model recoverModel() {
        CheckResult c = cachedRefutation
        cachedRefutation = null
        if (c?.counterexample == null) return null
        solver.push()
        try {
            c.counterexample.each { String k, Long v ->
                IntExpr iv = vars.get(k)
                BoolExpr bv = boolVars.get(k)
                if (iv != null) solver.add(ctx.mkEq(iv, ctx.mkInt(v)))
                else if (bv != null) solver.add(v == 1L ? bv : ctx.mkNot(bv))
            }
            long t0 = System.nanoTime()
            Status st = solver.check()
            Z3Backend.recordSolverCheck((long) ((System.nanoTime() - t0) / 1_000_000L), false)
            return st == Status.SATISFIABLE ? solver.getModel() : null
        } catch (Throwable ignored) {
            return null
        } finally {
            solver.pop()
        }
    }

    @Override String evalDisplay(Object handle) {
        if (lastModel == null && cachedRefutation != null) lastModel = recoverModel()
        if (lastModel == null || handle == null) return null
        try {
            Expr v = lastModel.evaluate((Expr) handle, true)
            if (v == null) return null
            if (v.isString()) return '"' + cleanZ3String(v.getString()) + '"'
            if (v instanceof IntNum) return Long.toString(clampInt64((IntNum) v))
            if (v.isTrue()) return 'true'    // Phase 433 — which part of a goal the model breaks
            if (v.isFalse()) return 'false'
            return null
        } catch (Throwable ignored) {
            return null
        }
    }

    /** Z3's {@code getString()} renders non-ASCII as literal {@code \\u{HHHH}} escapes, and {@code mkString}
     *  round-trips a supplementary character as a {@code [code-point, low-surrogate]} pair (or, on the raw,
     *  un-escaped path, a stray orphan surrogate). Canonicalise: decode escapes to code points, walk the rest by
     *  code point, and drop EVERY lone/orphan surrogate — so the same logical text (e.g. an emoji) always yields
     *  the identical Java String, whatever representation Z3's model happened to pick. Determinism matters: a
     *  counterexample string is compared against an expected literal, and a stray surrogate makes that brittle. */
    private static String cleanZ3String(String s) {
        if (s == null) return s
        StringBuilder out = new StringBuilder()
        int i = 0
        while (i < s.length()) {
            int cp
            int next
            if (s.charAt(i) == '\\' && i + 2 < s.length() && s.charAt(i + 1) == 'u' && s.charAt(i + 2) == '{') {
                int close = s.indexOf('}', i + 3)
                int parsed = -1
                if (close > i + 3) {
                    try { parsed = Integer.parseInt(s.substring(i + 3, close), 16) } catch (NumberFormatException ignored) { }
                }
                if (parsed >= 0) { cp = parsed; next = close + 1 }
                else { cp = (int) s.charAt(i); next = i + 1 }
            } else {
                cp = s.codePointAt(i); next = i + Character.charCount(cp)
            }
            if (cp < 0xD800 || cp > 0xDFFF) out.appendCodePoint(cp)   // drop lone/orphan surrogate artifacts
            i = next
        }
        out.toString()
    }
    private FuncDecl sumRealFn
    @Override
    Object sumReal(Object arr, Object lo, Object hi) {
        if (sumRealFn == null) {
            Sort arrSort = ctx.mkArraySort(ctx.getIntSort(), ctx.getRealSort())
            sumRealFn = ctx.mkFuncDecl('sumRealArr$',
                [arrSort, ctx.getIntSort(), ctx.getIntSort()] as Sort[],
                ctx.getRealSort())
        }
        ctx.mkApp(sumRealFn, (Expr) arr, (Expr) lo, (Expr) hi)
    }

    // Phase 73 — IEEE-754 floating point. Arithmetic rounds round-nearest-ties-to-even (the JVM default).
    private FPRMExpr rneMode
    private FPRMExpr rne() { if (rneMode == null) rneMode = ctx.mkFPRoundNearestTiesToEven(); rneMode }
    private FPSort fp(boolean isDouble) { isDouble ? ctx.mkFPSortDouble() : ctx.mkFPSortSingle() }
    @Override Object fpSort(boolean isDouble) { fp(isDouble) }
    @Override Object fpLit(double v, boolean isDouble) { ctx.mkFP(v, fp(isDouble)) }
    @Override Object fpVar(String name, boolean isDouble) {
        Expr v = ctx.mkConst(name, fp(isDouble))
        fpVars.putIfAbsent(name, v)   // Phase 440 — read back for the counterexample
        v
    }

    /** Phase 440 — the FP variables declared, by name, so a refutation can show their values. */
    private final Map<String, Expr> fpVars = new LinkedHashMap<String, Expr>()

    /**
     * Phase 440 — {@code v}'s model value as the Groovy literal that builds it: {@code 1.5d} / {@code 1.5f},
     * {@code -0.0d}, {@code Double.NaN}, {@code Float.NEGATIVE_INFINITY}. Exact: the value is read through
     * {@code fp.to_real}, a dyadic rational, and is representable in the variable's precision. Null when the model
     * leaves it open.
     */
    private String fpLiteral(Model m, Expr v) {
        boolean isDouble = ((FPSort) v.getSort()).getSBits() == 53
        String box = isDouble ? 'Double' : 'Float'
        String suffix = isDouble ? 'd' : 'f'
        Expr mv = m.evaluate(v, false)
        if (!(mv instanceof FPExpr) || !mv.isNumeral()) return null
        FPExpr fv = (FPExpr) mv
        if (m.evaluate(ctx.mkFPIsNaN(fv), true).isTrue()) return "${box}.NaN".toString()
        boolean neg = m.evaluate(ctx.mkFPIsNegative(fv), true).isTrue()
        if (m.evaluate(ctx.mkFPIsInfinite(fv), true).isTrue()) return "${box}.${neg ? 'NEGATIVE' : 'POSITIVE'}_INFINITY".toString()
        if (m.evaluate(ctx.mkFPIsZero(fv), true).isTrue()) return (neg ? '-0.0' : '0.0') + suffix
        Expr r = m.evaluate(ctx.mkFPToReal(fv), true)
        if (!(r instanceof RatNum)) return null
        java.math.BigDecimal exact = new java.math.BigDecimal(((RatNum) r).getBigIntNumerator())
            .divide(new java.math.BigDecimal(((RatNum) r).getBigIntDenominator()))   // a power of two: terminates
        (isDouble ? Double.toString(exact.doubleValue()) : Float.toString(exact.floatValue())) + suffix
    }
    @Override Object fpAdd(Object a, Object b) { ctx.mkFPAdd(rne(), (FPExpr) a, (FPExpr) b) }
    @Override Object fpSub(Object a, Object b) { ctx.mkFPSub(rne(), (FPExpr) a, (FPExpr) b) }
    @Override Object fpMul(Object a, Object b) { ctx.mkFPMul(rne(), (FPExpr) a, (FPExpr) b) }
    @Override Object fpDiv(Object a, Object b) { ctx.mkFPDiv(rne(), (FPExpr) a, (FPExpr) b) }
    @Override Object fpNeg(Object a) { ctx.mkFPNeg((FPExpr) a) }
    @Override Object fpSqrt(Object a) { ctx.mkFPSqrt(rne(), (FPExpr) a) }
    @Override Object fpAbs(Object a) { ctx.mkFPAbs((FPExpr) a) }
    @Override Object fpEq(Object a, Object b) { ctx.mkFPEq((FPExpr) a, (FPExpr) b) }
    @Override Object fpLt(Object a, Object b) { ctx.mkFPLt((FPExpr) a, (FPExpr) b) }
    @Override Object fpLeq(Object a, Object b) { ctx.mkFPLEq((FPExpr) a, (FPExpr) b) }
    @Override Object fpGt(Object a, Object b) { ctx.mkFPGt((FPExpr) a, (FPExpr) b) }
    @Override Object fpGeq(Object a, Object b) { ctx.mkFPGEq((FPExpr) a, (FPExpr) b) }
    @Override Object fpIsNaN(Object a) { ctx.mkFPIsNaN((FPExpr) a) }
    @Override Object fpIsInfinite(Object a) { ctx.mkFPIsInfinite((FPExpr) a) }
    @Override boolean isFp(Object handle) { ((Expr) handle).getSort() instanceof FPSort }

    private FuncDecl prodFn
    @Override
    Object prod(Object arr, Object lo, Object hi) {
        if (prodFn == null) {
            Sort arrSort = ctx.mkArraySort(ctx.getIntSort(), ctx.getIntSort())
            prodFn = ctx.mkFuncDecl('prodArr$',
                [arrSort, ctx.getIntSort(), ctx.getIntSort()] as Sort[],
                ctx.getIntSort())
        }
        ctx.mkApp(prodFn, (Expr) arr, (Expr) lo, (Expr) hi)
    }

    private FuncDecl powFn
    @Override
    Object pow(Object base, Object exp) {
        if (powFn == null) {
            powFn = ctx.mkFuncDecl('pow$', [ctx.getIntSort(), ctx.getIntSort()] as Sort[], ctx.getIntSort())
        }
        ctx.mkApp(powFn, (Expr) base, (Expr) exp)
    }

    private FuncDecl strConcatFn
    @Override
    Object strConcatRange(Object arr, Object lo, Object hi) {
        if (strConcatFn == null) {
            // Domain array is (Int -> String), matching arrayFor(List<String>); range is String.
            Sort arrSort = ctx.mkArraySort(ctx.getIntSort(), stringSort())
            strConcatFn = ctx.mkFuncDecl('strConcatArr$',
                [arrSort, ctx.getIntSort(), ctx.getIntSort()] as Sort[],
                stringSort())
        }
        ctx.mkApp(strConcatFn, (Expr) arr, (Expr) lo, (Expr) hi)
    }

    @Override
    Object setVar(String name) {
        ArrayExpr cached = sets.get(name)
        if (cached != null) return cached
        // A set is a characteristic array Int -> Int (1 = member, 0 = absent), sharing the
        // array sort so membership/add/remove reuse select/store and Z3's array theory.
        ArrayExpr v = (ArrayExpr) ctx.mkConst(name, ctx.mkArraySort(ctx.getIntSort(), ctx.getIntSort()))
        sets.put(name, v)
        v
    }

    /**
     * Per-element-sort cardinality functions (Phase 27). A {@code Set<Int>}'s {@code card$Int} and a
     * {@code Set<String>}'s {@code card$String!Sort} are distinct uninterpreted functions, since each
     * takes a differently-sorted array. Keyed by the element sort's string name.
     */
    private final Map<String, FuncDecl> cardFnsByElemSort = [:]
    @Override
    Object setCard(Object set) {
        ArrayExpr arr = (ArrayExpr) set
        Sort elemSort = arr.getSort().getDomain()
        String key = elemSort.getName().toString()
        FuncDecl fd = cardFnsByElemSort.get(key)
        if (fd == null) {
            Sort arrSort = ctx.mkArraySort(elemSort, ctx.getIntSort())
            fd = ctx.mkFuncDecl('card$' + key, [arrSort] as Sort[], ctx.getIntSort())
            cardFnsByElemSort.put(key, fd)
        }
        ctx.mkApp(fd, (Expr) set)
    }

    /** Per-element-sort bounded-count functions (Phase 27, parallel structure to {@link #cardFnsByElemSort}). */
    private final Map<String, FuncDecl> bcountFnsByElemSort = [:]
    @Override
    Object setCount(Object set, Object k) {
        ArrayExpr arr = (ArrayExpr) set
        Sort elemSort = arr.getSort().getDomain()
        String key = elemSort.getName().toString()
        FuncDecl fd = bcountFnsByElemSort.get(key)
        if (fd == null) {
            Sort arrSort = ctx.mkArraySort(elemSort, ctx.getIntSort())
            fd = ctx.mkFuncDecl('bcount$' + key, [arrSort, ctx.getIntSort()] as Sort[], ctx.getIntSort())
            bcountFnsByElemSort.put(key, fd)
        }
        ctx.mkApp(fd, (Expr) set, (Expr) k)
    }

    // Phase 47 — string operations are now Z3 native primitives via the seq theory, not
    // uninterpreted functions. The previous Phase-46a/b/e {@code startsWithFn} / {@code strLengthFn}
    // / {@code strCharAtFn} declarations are retired along with the Phase-46c session-level
    // axioms (non-negativity + prefix/suffix length bound); all three are theory consequences.

    @Override
    Object stringStartsWith(Object s, Object prefix) {
        // {@code (str.prefixof prefix s)} — is prefix a prefix of s? Argument order matters.
        ctx.mkPrefixOf((Expr) prefix, (Expr) s)
    }

    @Override
    Object stringEndsWith(Object s, Object suffix) {
        ctx.mkSuffixOf((Expr) suffix, (Expr) s)
    }

    @Override
    Object stringContainsSub(Object s, Object sub) {
        ctx.mkContains((Expr) s, (Expr) sub)
    }

    @Override
    Object stringLength(Object s) {
        ctx.mkLength((Expr) s)
    }

    @Override
    Object stringCharAt(Object s, Object i) {
        // Z3 native: {@code (char.to_int (seq.nth s i))} — extract the char at position {@code i}
        // (a single-character sequence is the seq theory's "char" view) and convert to its int
        // codepoint. The Phase-46e wrapper {@code charAt$} is retired; both literal-position
        // identities and cross-string facts now come from the seq theory directly.
        ctx.charToInt(ctx.mkNth((Expr) s, (Expr) i))
    }

    @Override
    Object stringConcat(Object a, Object b) {
        // {@code mkConcat} is overloaded: a 2-arg BitVec form and a varargs Seq form. Groovy's
        // static dispatch with two {@code Expr} args picks the BitVec one, which Z3 then
        // rejects at runtime with "operator applied to wrong sort". Passing an explicit
        // {@code SeqExpr[]} array forces the Seq varargs overload.
        SeqExpr[] args = [(SeqExpr) a, (SeqExpr) b] as SeqExpr[]
        ctx.mkConcat(args)
    }

    @Override
    Object stringSubstring(Object s, Object offset, Object length) {
        ctx.mkExtract((Expr) s, (Expr) offset, (Expr) length)
    }

    @Override
    Object stringReplace(Object s, Object oldSub, Object newSub) {
        ctx.mkReplace((Expr) s, (Expr) oldSub, (Expr) newSub)
    }

    @Override
    Object stringIndexOf(Object s, Object sub, Object fromIndex) {
        ctx.mkIndexOf((Expr) s, (Expr) sub, (Expr) fromIndex)
    }

    @Override
    Object stringInRegex(Object s, Object regex) {
        ctx.mkInRe((Expr) s, (com.microsoft.z3.ReExpr) regex)
    }

    @Override
    Object reToRe(Object stringExpr) {
        ctx.mkToRe((Expr) stringExpr)
    }

    @Override
    Object reUnion(Object a, Object b) {
        com.microsoft.z3.ReExpr[] args = [(com.microsoft.z3.ReExpr) a, (com.microsoft.z3.ReExpr) b] as com.microsoft.z3.ReExpr[]
        ctx.mkUnion(args)
    }

    @Override
    Object reConcat(Object a, Object b) {
        com.microsoft.z3.ReExpr[] args = [(com.microsoft.z3.ReExpr) a, (com.microsoft.z3.ReExpr) b] as com.microsoft.z3.ReExpr[]
        ctx.mkConcat(args)
    }

    @Override
    Object reStar(Object re) {
        ctx.mkStar((Expr) re)
    }

    @Override
    Object rePlus(Object re) {
        ctx.mkPlus((Expr) re)
    }

    @Override
    Object reOption(Object re) {
        ctx.mkOption((Expr) re)
    }

    @Override
    Object reRange(Object loChar, Object hiChar) {
        ctx.mkRange((Expr) loChar, (Expr) hiChar)
    }

    /** Phase 47c — the {@code re.allchar} regex ("any single character"). */
    private com.microsoft.z3.ReExpr cachedAllChar
    @Override
    Object reAllChar() {
        if (cachedAllChar == null) {
            com.microsoft.z3.ReSort reSort = ctx.mkReSort(stringSort())
            cachedAllChar = ctx.mkAllcharRe(reSort)
        }
        cachedAllChar
    }

    @Override
    Object reComplement(Object re) {
        ctx.mkComplement((Expr) re)
    }

    @Override
    Object reIntersect(Object a, Object b) {
        com.microsoft.z3.ReExpr[] args = [(com.microsoft.z3.ReExpr) a, (com.microsoft.z3.ReExpr) b] as com.microsoft.z3.ReExpr[]
        ctx.mkIntersect(args)
    }

    @Override
    Object reLoop(Object re, int lo, int hi) {
        ctx.mkLoop((Expr) re, lo, hi)
    }

    @Override
    Object reLoopAtLeast(Object re, int lo) {
        ctx.mkLoop((Expr) re, lo)
    }

    @Override
    Object stringFromInt(Object n) {
        // Java/Groovy-faithful: Integer.toString(-7) == "-7" == "-" ++ Integer.toString(7). Z3's
        // intToString is correct for non-negative inputs only (it returns "" for n < 0), so thread
        // the sign explicitly rather than reasoning over Z3's SMT-LIB semantics.
        ArithExpr nn = (ArithExpr) n
        BoolExpr nonneg = ctx.mkGe(nn, ctx.mkInt(0))
        Expr pos = ctx.intToString((Expr) nn)
        SeqExpr[] negParts = [(SeqExpr) ctx.mkString('-'),
                              (SeqExpr) ctx.intToString((Expr) ctx.mkUnaryMinus(nn))] as SeqExpr[]
        ctx.mkITE(nonneg, pos, ctx.mkConcat(negParts))
    }

    @Override
    Object parseIntFromString(Object s) {
        // Java/Groovy-faithful sign handling: parseInt("-7") == -7. Z3's stringToInt returns -1 for a
        // signed string, so strip a leading "-" and negate the magnitude. (Malformed-input
        // well-formedness is a separate, loud obligation — see parseIntValid.)
        Expr ss = (Expr) s
        BoolExpr neg = ctx.mkPrefixOf((Expr) ctx.mkString('-'), ss)
        Expr mag = ctx.mkExtract((Expr) ss, (Expr) ctx.mkInt(1),
            (Expr) ctx.mkSub((ArithExpr) ctx.mkLength(ss), ctx.mkInt(1)))   // substring(s, 1, len-1)
        Expr negVal = ctx.mkUnaryMinus((ArithExpr) ctx.stringToInt((Expr) mag))
        ctx.mkITE(neg, negVal, ctx.stringToInt((Expr) ss))
    }

    @Override
    Object parseIntValid(Object s) {
        // Well-formedness: Integer.parseInt(s) doesn't throw iff the sign-stripped magnitude is a
        // valid sequence of digits — equivalently Z3's stringToInt(magnitude) >= 0 (it returns -1 for
        // empty / non-digit / bare-"-" inputs). The loud obligation discharged at each parseInt site.
        Expr ss = (Expr) s
        BoolExpr neg = ctx.mkPrefixOf((Expr) ctx.mkString('-'), ss)
        Expr rest = ctx.mkExtract((Expr) ss, (Expr) ctx.mkInt(1),
            (Expr) ctx.mkSub((ArithExpr) ctx.mkLength(ss), ctx.mkInt(1)))
        Expr mag = ctx.mkITE(neg, rest, ss)
        ctx.mkGe((ArithExpr) ctx.stringToInt((Expr) mag), ctx.mkInt(0))
    }

    /**
     * Phase 47f — uninterpreted {@code replaceAll$} and {@code lastIndexOf$}, lazily declared
     * with weak universally-quantified axioms on first use. Z3 has no native primitive for
     * either; the uninterpreted form lets calls thread through proofs as opaque, with the
     * axioms providing the minimal facts that aren't a semantic gamble.
     */
    private FuncDecl replaceAllFn
    private FuncDecl lastIndexOfFn
    private boolean replaceAllAxiomsAsserted = false
    private boolean lastIndexOfAxiomsAsserted = false

    private FuncDecl ensureReplaceAllFn() {
        if (replaceAllFn != null) return replaceAllFn
        Sort strSort = stringSort()
        replaceAllFn = ctx.mkFuncDecl('replaceAll$',
            [strSort, strSort, strSort] as Sort[], strSort)
        replaceAllFn
    }

    private FuncDecl ensureLastIndexOfFn() {
        if (lastIndexOfFn != null) return lastIndexOfFn
        Sort strSort = stringSort()
        lastIndexOfFn = ctx.mkFuncDecl('lastIndexOf$',
            [strSort, strSort, ctx.getIntSort()] as Sort[], ctx.getIntSort())
        lastIndexOfFn
    }

    private void ensureReplaceAllAxioms() {
        if (replaceAllAxiomsAsserted) return
        replaceAllAxiomsAsserted = true
        FuncDecl fn = ensureReplaceAllFn()
        Sort strSort = stringSort()
        Expr s  = ctx.mkConst('q$raS', strSort)
        Expr od = ctx.mkConst('q$raO', strSort)
        Expr nw = ctx.mkConst('q$raN', strSort)
        Expr appl = ctx.mkApp(fn, s, od, nw)
        // Axiom: ¬contains(s, old) ⟹ replaceAll(s, old, new) == s. (When the target isn't
        // present, the result is the input — the only fact we're sure about without primitives.)
        BoolExpr noOccur = (BoolExpr) ctx.mkNot(ctx.mkContains((Expr) s, (Expr) od))
        BoolExpr noOp = ctx.mkImplies(noOccur, ctx.mkEq(appl, s))
        addAxiom(ctx.mkForall([s, od, nw] as Expr[], noOp, 1,
            [ctx.mkPattern(appl)] as Pattern[], (Expr[]) null,
            (com.microsoft.z3.Symbol) null, (com.microsoft.z3.Symbol) null))
        // Axiom: length(old) == length(new) ⟹ length(replaceAll(s, old, new)) == length(s).
        // (Single-character replace, the most common case.)
        Expr lenOld = ctx.mkLength((Expr) od)
        Expr lenNew = ctx.mkLength((Expr) nw)
        Expr lenS   = ctx.mkLength((Expr) s)
        Expr lenAppl = ctx.mkLength((Expr) appl)
        BoolExpr sameLen = ctx.mkImplies(
            ctx.mkEq(lenOld, lenNew),
            ctx.mkEq(lenAppl, lenS))
        addAxiom(ctx.mkForall([s, od, nw] as Expr[], sameLen, 1,
            [ctx.mkPattern(appl)] as Pattern[], (Expr[]) null,
            (com.microsoft.z3.Symbol) null, (com.microsoft.z3.Symbol) null))
    }

    private void ensureLastIndexOfAxioms() {
        if (lastIndexOfAxiomsAsserted) return
        lastIndexOfAxiomsAsserted = true
        FuncDecl fn = ensureLastIndexOfFn()
        Sort strSort = stringSort()
        Expr s    = ctx.mkConst('q$liS', strSort)
        Expr sub  = ctx.mkConst('q$liT', strSort)
        Expr from = ctx.mkIntConst('q$liF')
        Expr appl = ctx.mkApp(fn, s, sub, from)
        // Axiom: lastIndexOf(s, sub, from) >= -1.
        BoolExpr geMinus1 = ctx.mkGe((ArithExpr) appl, (ArithExpr) ctx.mkInt(-1))
        addAxiom(ctx.mkForall([s, sub, from] as Expr[], geMinus1, 1,
            [ctx.mkPattern(appl)] as Pattern[], (Expr[]) null,
            (com.microsoft.z3.Symbol) null, (com.microsoft.z3.Symbol) null))
        // Axiom: ¬contains(s, sub) ⟹ lastIndexOf(s, sub, from) == -1.
        BoolExpr noOccur = (BoolExpr) ctx.mkNot(ctx.mkContains((Expr) s, (Expr) sub))
        BoolExpr negOne = ctx.mkImplies(noOccur, ctx.mkEq(appl, ctx.mkInt(-1)))
        addAxiom(ctx.mkForall([s, sub, from] as Expr[], negOne, 1,
            [ctx.mkPattern(appl)] as Pattern[], (Expr[]) null,
            (com.microsoft.z3.Symbol) null, (com.microsoft.z3.Symbol) null))
    }

    /** Phase 47f — helper used by the axiom-emission paths above. Mirrors the pattern Phase
     *  46c used before native theory retired its axioms — kept local since other paths no
     *  longer need it. */
    private void addAxiom(Object ax) {
        BoolExpr be = (BoolExpr) ax
        solver.add(be)
        assertedExprs.add(be)
    }

    @Override
    Object stringReplaceAll(Object s, Object oldSub, Object newSub) {
        ensureReplaceAllAxioms()
        ctx.mkApp(replaceAllFn, (Expr) s, (Expr) oldSub, (Expr) newSub)
    }

    @Override
    Object stringLastIndexOf(Object s, Object sub, Object fromIndex) {
        ensureLastIndexOfAxioms()
        ctx.mkApp(lastIndexOfFn, (Expr) s, (Expr) sub, (Expr) fromIndex)
    }

    /**
     * Phase 47g — case-folding state. {@code toUpperFn}/{@code toLowerFn} are uninterpreted
     * declarations brought up on first use; {@code stringLiteralKeys} tracks every minted
     * String literal so we can pin its case forms on the spot, and re-pin retroactively when
     * the case ops are first referenced (rare for typical workloads). The pinning uses
     * {@link Locale#ROOT} — ASCII-faithful, no Turkish-locale {@code i}/{@code İ} surprise.
     */
    private FuncDecl toUpperFn
    private FuncDecl toLowerFn
    private boolean caseAxiomsAsserted = false
    private final Set<String> stringLiteralKeys = new LinkedHashSet<String>()

    private FuncDecl ensureToUpperFn() {
        if (toUpperFn != null) return toUpperFn
        toUpperFn = ctx.mkFuncDecl('toUpper$', [stringSort()] as Sort[], stringSort())
        // Newly declared — pin every literal that was minted before this point.
        pinExistingLiterals()
        toUpperFn
    }

    private FuncDecl ensureToLowerFn() {
        if (toLowerFn != null) return toLowerFn
        toLowerFn = ctx.mkFuncDecl('toLower$', [stringSort()] as Sort[], stringSort())
        pinExistingLiterals()
        toLowerFn
    }

    /** Phase 47g — pin case forms for every literal currently in the universe. */
    private void pinExistingLiterals() {
        // Snapshot to avoid concurrent-modification while pinCaseLiteral expands the set.
        List<String> snapshot = new ArrayList<String>(stringLiteralKeys)
        for (String key : snapshot) {
            pinCaseLiteral(key, ctx.mkString(key))
        }
    }

    /**
     * Phase 47g — assert {@code toUpper(lit) == mkString(upper(key))} and the toLower mirror.
     * Recursively pins the derived literals (the upper/lower forms themselves) so the case
     * universe is closed. {@link Locale#ROOT} is the case-folding contract — ASCII-faithful.
     */
    private void pinCaseLiteral(String key, Expr lit) {
        if (toUpperFn != null) {
            String upperKey = key.toUpperCase(java.util.Locale.ROOT)
            Expr upperLit = ctx.mkString(upperKey)
            BoolExpr pin = ctx.mkEq(ctx.mkApp(toUpperFn, lit), upperLit)
            solver.add(pin)
            assertedExprs.add(pin)
            if (stringLiteralKeys.add(upperKey)) {
                pinCaseLiteral(upperKey, upperLit)
            }
        }
        if (toLowerFn != null) {
            String lowerKey = key.toLowerCase(java.util.Locale.ROOT)
            Expr lowerLit = ctx.mkString(lowerKey)
            BoolExpr pin = ctx.mkEq(ctx.mkApp(toLowerFn, lit), lowerLit)
            solver.add(pin)
            assertedExprs.add(pin)
            if (stringLiteralKeys.add(lowerKey)) {
                pinCaseLiteral(lowerKey, lowerLit)
            }
        }
    }

    /**
     * Phase 47g — case-folding axioms. The natural set is length-preservation +
     * idempotence + cascade as universals, but each universal over a {@code (Seq Char) -> Seq Char}
     * uninterpreted function defeats Z3's model construction whenever the conjecture *negates*
     * a literal equation involving {@code toUpper}/{@code toLower}. Confirmed by a standalone
     * probe: {@code "Hello".toUpperCase() != "hello"} solves in 9ms with literal-pin only,
     * hangs for 60s+ (any timeout — not a slow-laptop issue) once even the length-preservation
     * universal is asserted. The unsat-direction (positive verification) is fast either way;
     * the sat-direction (refute) is where Z3 stalls trying to build a model that satisfies
     * the universal for the uninterpreted seq-to-seq function.
     *
     * <p>Resolution: no universals; rely on per-literal pinning at the mint site. Literal-only
     * cases work; symbolic length / idempotence / cascade claims aren't reachable. The
     * structural facts remain true mathematically. Future Z3 releases (or a different solver
     * tactic) may handle this better.
     */
    private void ensureCaseAxioms() {
        if (caseAxiomsAsserted) return
        caseAxiomsAsserted = true
        ensureToUpperFn()
        ensureToLowerFn()
    }

    @Override
    Object stringToUpper(Object s) {
        ensureCaseAxioms()
        ctx.mkApp(toUpperFn, (Expr) s)
    }

    @Override
    Object stringToLower(Object s) {
        ensureCaseAxioms()
        ctx.mkApp(toLowerFn, (Expr) s)
    }

    /**
     * Phase 47i — reverse state. {@code reverse$} is an uninterpreted {@code (String) -> String}
     * brought up on first use; like case-folding, it relies on per-literal pinning (no universals —
     * Phase 47g showed those defeat Z3's seq model construction). Pinning is bidirectional, so
     * literal involution and literal length follow for free.
     */
    private FuncDecl reverseFn

    private FuncDecl ensureReverseFn() {
        if (reverseFn != null) return reverseFn
        reverseFn = ctx.mkFuncDecl('reverse$', [stringSort()] as Sort[], stringSort())
        // No universals — confirmed by probe (matching Phase 47g): a triggered length-preservation +
        // involution universal over reverse$ *does* prove symbolic `s.reverse().reverse() == s` and
        // `s.reverse().length() == s.length()`, but poisons the refute direction — `"abc".reverse() ==
        // "abc"` (false) goes from a clean "cannot prove" to a solver timeout. Z3's seq model
        // construction stalls building a model that satisfies the universal over a Seq→Seq function.
        // Literal pinning only; symbolic algebraic identities stay out (sound under-approximation).
        List<String> snapshot = new ArrayList<String>(stringLiteralKeys)
        for (String key : snapshot) pinReverseLiteral(key, ctx.mkString(key))
        reverseFn
    }

    /**
     * Phase 47i — assert {@code reverse(lit) == mkString(rev(key))}. Recursively pins the reversed
     * literal too (so {@code reverse(reverse(lit)) == lit} is present); a palindrome key reverses to
     * itself and the recursion stops. Java {@code StringBuilder.reverse} is the contract.
     */
    private void pinReverseLiteral(String key, Expr lit) {
        if (reverseFn == null) return
        String revKey = new StringBuilder(key).reverse().toString()
        Expr revLit = ctx.mkString(revKey)
        BoolExpr pin = ctx.mkEq(ctx.mkApp(reverseFn, lit), revLit)
        solver.add(pin)
        assertedExprs.add(pin)
        if (stringLiteralKeys.add(revKey)) {
            pinReverseLiteral(revKey, revLit)
        }
    }

    @Override
    Object stringReverse(Object s) {
        ensureReverseFn()
        ctx.mkApp(reverseFn, (Expr) s)
    }

    /** Phase 427 — {@code trim$}, an uninterpreted {@code (String) -> String} defined at each application (no universals). */
    private FuncDecl trimFn
    private com.microsoft.z3.ReExpr trimPad, trimEdge
    private int trimCounter = 0

    @Override
    Object stringTrim(Object s) {
        if (trimFn == null) {
            trimFn = ctx.mkFuncDecl('trim$', [stringSort()] as Sort[], stringSort())
            com.microsoft.z3.ReSort reSort = ctx.mkReSort(stringSort())
            com.microsoft.z3.ReExpr pad = ctx.mkRange(ctx.mkString(String.valueOf((char) 0)), ctx.mkString(' '))
            trimPad = ctx.mkStar(pad)
            trimEdge = ctx.mkIntersect(ctx.mkAllcharRe(reSort), ctx.mkComplement(pad))   // one character above ' '
        }
        Object t = ctx.mkApp(trimFn, (Expr) s)
        int k = trimCounter++
        Object p = ctx.mkConst("trim\$pre#${k}".toString(), stringSort())
        Object q = ctx.mkConst("trim\$post#${k}".toString(), stringSort())
        Object allChars = ctx.mkFullRe(ctx.mkReSort(stringSort()))
        Object edged = reConcat(reConcat(trimEdge, allChars), trimEdge)
        Object shapes = reUnion(reUnion(reToRe(ctx.mkString('')), trimEdge), edged)
        BoolExpr split = ctx.mkAnd(
            (BoolExpr) eq(s, stringConcat(stringConcat(p, t), q)),
            (BoolExpr) stringInRegex(p, trimPad), (BoolExpr) stringInRegex(q, trimPad),
            (BoolExpr) stringInRegex(t, shapes))
        // and trimming it again changes nothing (true of every trim; Z3 doesn't find it from the split alone)
        BoolExpr again = (BoolExpr) eq(ctx.mkApp(trimFn, (Expr) t), t)
        // and a non-empty one's first and last characters are each above ' ' (implied by the shape; without it,
        // `!t.endsWith(" ")` times out)
        IntExpr len = ctx.mkLength((Expr) t)
        BoolExpr edges = ctx.mkImplies(ctx.mkGt(len, ctx.mkInt(0)), ctx.mkAnd(
            (BoolExpr) stringInRegex(ctx.mkAt((Expr) t, ctx.mkInt(0)), trimEdge),
            (BoolExpr) stringInRegex(ctx.mkAt((Expr) t, ctx.mkSub(len, ctx.mkInt(1))), trimEdge)))
        solver.add(split, again, edges)
        assertedExprs.add(split)
        assertedExprs.add(again)
        assertedExprs.add(edges)
        t
    }

    @Override Object boundIntVar(String name) { ctx.mkIntConst(name) }

    @Override
    Object forall(List<Object> bound, Object body, List<Object> triggers) {
        Expr[] b = bound.collect { (Expr) it } as Expr[]
        // weight 1, the given patterns, no no-patterns, no quantifier/skolem id.
        ctx.mkForall(b, (Expr) body, 1, patternsFor(triggers, b), (Expr[]) null, (com.microsoft.z3.Symbol) null, (com.microsoft.z3.Symbol) null)
    }

    @Override
    Object forallMultiPattern(List<Object> bound, Object body, List<Object> patternTerms) {
        Expr[] b = bound.collect { (Expr) it } as Expr[]
        Pattern[] pats = null
        if (patternTerms != null && !patternTerms.isEmpty()) {
            List<Expr> terms = new ArrayList<Expr>()
            for (Object t : patternTerms) {
                Expr e = (Expr) t
                if (containsForbiddenPattern(e)) { terms = null; break }   // can't form a valid pattern → auto
                terms.add(e)
            }
            // One multi-pattern covering all bound vars at once (the whole point — see SmtBackend doc).
            if (terms != null && !terms.isEmpty()) pats = [ctx.mkPattern(terms as Expr[])] as Pattern[]
        }
        ctx.mkForall(b, (Expr) body, 1, pats, (Expr[]) null, (com.microsoft.z3.Symbol) null, (com.microsoft.z3.Symbol) null)
    }

    @Override
    Object exists(List<Object> bound, Object body, List<Object> triggers) {
        Expr[] b = bound.collect { (Expr) it } as Expr[]
        ctx.mkExists(b, (Expr) body, 1, patternsFor(triggers, b), (Expr[]) null, (com.microsoft.z3.Symbol) null, (com.microsoft.z3.Symbol) null)
    }

    /**
     * One pattern per trigger term that actually mentions a bound variable. Seeing *any* such
     * {@code (select arr ·)} ground term lets Z3 instantiate — more robust for matrices with several
     * selects (sortedness uses {@code a[i]} and {@code a[i+1]}) than one conjunctive multi-pattern.
     * A trigger with no bound variable (e.g. the ground {@code a[k]} in {@code any { it == a[k] }})
     * is degenerate — Z3 rejects/ignores it — so it is dropped; null when none remain (auto-pattern).
     */
    private Pattern[] patternsFor(List<Object> triggers, Expr[] bound) {
        if (triggers == null || triggers.isEmpty()) return null
        List<Pattern> pats = new ArrayList<Pattern>()
        for (Object t : triggers) {
            Expr e = (Expr) t
            if (mentions(e, bound) && !containsForbiddenPattern(e)) {
                pats.add(ctx.mkPattern(e))
            }
        }
        pats.isEmpty() ? null : (pats as Pattern[])
    }

    /**
     * SMT-LIB rejects patterns that contain Boolean operators ({@code and}, {@code or},
     * {@code not}, {@code implies}), arithmetic, or {@code ite} at any position. After a
     * conditional list mutation (Phase 45c ITE-combine), the array binding is an
     * {@code ite}-expression — selecting from that array would produce a
     * {@code select(ite, …)} term that Z3 won't accept as a quantifier trigger. Walking the
     * term and skipping any such candidate keeps the rest of the trigger set valid; if
     * everything is filtered out, the caller falls back to auto-patterns.
     */
    private static boolean containsForbiddenPattern(Expr e) {
        containsForbiddenPattern(e, new HashSet<Integer>())
    }

    // A term is a DAG: an array after sixteen unrolled swaps shares each earlier store many times over, and a walk
    // without `seen` visited it as a tree, exponentially (a witness search never got out of it). A subterm already
    // walked found nothing, so it is skipped; Z3's AST id is unique per term within a context.
    private static boolean containsForbiddenPattern(Expr e, Set<Integer> seen) {
        if (e == null) return false
        if (e.isITE() || e.isAnd() || e.isOr() || e.isNot() || e.isImplies() ||
            e.isAdd() || e.isSub() || e.isMul() || e.isDiv() || e.isModulus()) {
            return true
        }
        if (e.isApp() && seen.add(e.getId())) {
            for (Expr a : e.getArgs()) {
                if (containsForbiddenPattern(a, seen)) return true
            }
        }
        false
    }

    /** True if {@code term} contains any of the {@code vars} as a subterm. */
    private static boolean mentions(Expr term, Expr[] vars) {
        mentions(term, vars, new HashSet<Integer>())
    }

    private static boolean mentions(Expr term, Expr[] vars, Set<Integer> seen) {
        for (Expr v : vars) {
            if (term.equals(v)) return true
        }
        if (term.isApp() && seen.add(term.getId())) {
            for (Expr a : term.getArgs()) {
                if (mentions(a, vars, seen)) return true
            }
        }
        false
    }

    @Override Object intLit(long n) { ctx.mkInt(n) }
    @Override Object plus(Object a, Object b)  { ctx.mkAdd((ArithExpr) a, (ArithExpr) b) }
    @Override Object minus(Object a, Object b) { ctx.mkSub((ArithExpr) a, (ArithExpr) b) }
    @Override Object times(Object a, Object b) { ctx.mkMul((ArithExpr) a, (ArithExpr) b) }
    @Override Object neg(Object a)             { ctx.mkUnaryMinus((ArithExpr) a) }
    @Override Object intDiv(Object a, Object b) { ctx.mkDiv((Expr) a, (Expr) b) }
    @Override Object intMod(Object a, Object b) { ctx.mkMod((Expr) a, (Expr) b) }
    @Override Object intRem(Object a, Object b) {
        // Groovy's % / .remainder: truncated, sign-of-dividend (-5 % 2 == -1). Z3's mkRem does NOT
        // follow the dividend's sign, so build it from the Euclidean mod (mkMod ∈ [0, |b|)):
        //   rem = (a >= 0 || mod == 0) ? mod : mod - |b|
        Expr mod = (Expr) ctx.mkMod((Expr) a, (Expr) b)
        Expr absb = ctx.mkITE(ctx.mkGe((ArithExpr) b, ctx.mkInt(0)), (Expr) b, ctx.mkUnaryMinus((ArithExpr) b))
        BoolExpr nonneg = ctx.mkOr(ctx.mkGe((ArithExpr) a, ctx.mkInt(0)), ctx.mkEq(mod, ctx.mkInt(0)))
        ctx.mkITE(nonneg, mod, ctx.mkSub((ArithExpr) mod, (ArithExpr) absb))
    }

    // Phase 61 — Real (exact rational) primitives for Groovy BigDecimal arithmetic.
    @Override Object realLit(String rational) { ctx.mkReal(rational) }
    @Override Object realVar(String name)     { ctx.mkRealConst(name) }
    @Override Object realDiv(Object a, Object b) { ctx.mkDiv((ArithExpr) a, (ArithExpr) b) }
    @Override Object intToReal(Object a)      { ctx.mkInt2Real((IntExpr) a) }
    @Override Object realToInt(Object a)      { ctx.mkReal2Int((RealExpr) a) }

    @Override Object eq(Object a, Object b) { ctx.mkEq((Expr) a, (Expr) b) }
    @Override Object ne(Object a, Object b) { ctx.mkNot(ctx.mkEq((Expr) a, (Expr) b)) }
    @Override Object lt(Object a, Object b) { ctx.mkLt((ArithExpr) a, (ArithExpr) b) }
    @Override Object le(Object a, Object b) { ctx.mkLe((ArithExpr) a, (ArithExpr) b) }
    @Override Object gt(Object a, Object b) { ctx.mkGt((ArithExpr) a, (ArithExpr) b) }
    @Override Object ge(Object a, Object b) { ctx.mkGe((ArithExpr) a, (ArithExpr) b) }

    @Override
    Object and(List<Object> xs) {
        if (xs.isEmpty()) return ctx.mkTrue()
        if (xs.size() == 1) return xs[0]
        BoolExpr[] arr = xs.collect { (BoolExpr) it } as BoolExpr[]
        ctx.mkAnd(arr)
    }

    @Override
    Object or(List<Object> xs) {
        if (xs.isEmpty()) return ctx.mkFalse()
        if (xs.size() == 1) return xs[0]
        BoolExpr[] arr = xs.collect { (BoolExpr) it } as BoolExpr[]
        ctx.mkOr(arr)
    }

    @Override Object not(Object x) { ctx.mkNot((BoolExpr) x) }
    @Override Object implies(Object a, Object b) { ctx.mkImplies((BoolExpr) a, (BoolExpr) b) }
    @Override Object boolLit(boolean b) { b ? ctx.mkTrue() : ctx.mkFalse() }

    /** Phase 473 — the definitions asserted ({@link #assertDefinition}): the defined constant's name, its value, and the
     *  assertion's AST id. */
    private final List<Object[]> definitions = new ArrayList<Object[]>()

    /** Phase 473 — the AST ids of the domain facts asserted ({@link #assertDomainFact}). */
    private final Set<Integer> domainIds = new HashSet<Integer>()

    @Override
    void assertDomainFact(Object boolExpr) {
        assertExpr(boolExpr)
        domainIds.add(assertedExprs.get(assertedExprs.size() - 1).getId())
    }

    @Override
    void assertDefinition(Object var, Object value) {
        assertExpr(eq(var, value))
        Expr v = (Expr) var
        if (v.isConst()) definitions.add([v.getFuncDecl().getName().toString(), value, assertedExprs.get(assertedExprs.size() - 1).getId()] as Object[])
    }

    /**
     * Phase 473 — does a refuted check depend on one of its unknown values (Phase 472's {@code unknown:} taints)? The
     * values a definition binds a local to pass to the local; any other assertion — a path condition, the obligation, an
     * axiom — mentioning one of them, or a local bound to one, is a dependence. With none, the unknown taints are dropped:
     * the failing call doesn't rest on the value (`int r = h(n); 100.intdiv(n)` fails on f(0), whatever h returns).
     */
    private void dropUnreachedUnknowns(CheckResult result) {
        Set<String> derived = new HashSet<String>()
        for (String t : result.taints) if (t.startsWith('unknown:')) derived.add(t.substring('unknown:'.length()))
        if (derived.isEmpty()) return
        boolean changed = true
        while (changed) {
            changed = false
            for (Object[] d : definitions) {
                if (!derived.contains((String) d[0]) && mentionsAny((Expr) d[1], derived)) { derived.add((String) d[0]); changed = true }
            }
        }
        Set<Integer> defIds = new HashSet<Integer>()
        for (Object[] d : definitions) defIds.add((Integer) d[2])
        for (BoolExpr a : solver.getAssertions()) {
            if (defIds.contains(a.getId()) || domainIds.contains(a.getId())) continue
            if (mentionsAny(a, derived)) return
        }
        result.taints.removeAll { String t -> t.startsWith('unknown:') }
    }

    /** Phase 473 — does {@code e} mention a constant named in {@code names} (through quantifier bodies too)? */
    private static boolean mentionsAny(Expr e, Set<String> names) {
        Deque<Expr> todo = new ArrayDeque<Expr>()
        Set<Integer> seen = new HashSet<Integer>()
        todo.push(e)
        while (!todo.isEmpty()) {
            Expr x = todo.pop()
            if (!seen.add(x.getId())) continue
            if (x.isQuantifier()) { todo.push(((Quantifier) x).getBody()); continue }
            if (!x.isApp()) continue
            if (x.isConst() && names.contains(x.getFuncDecl().getName().toString())) return true
            for (Expr a : x.getArgs()) todo.push(a)
        }
        false
    }

    @Override
    void assertExpr(Object boolExpr) {
        BoolExpr be = (BoolExpr) boolExpr
        if (!assertGuards.isEmpty()) {
            BoolExpr g = assertGuards.size() == 1 ? assertGuards.get(0) : ctx.mkAnd(assertGuards as BoolExpr[])
            be = ctx.mkImplies(g, be)
        }
        solver.add(be)
        assertedExprs.add(be)
    }

    /** Phase 324 — the active {@link SmtSession#pushAssertGuard} guards, innermost last. */
    private final List<BoolExpr> assertGuards = new ArrayList<BoolExpr>()

    @Override void pushAssertGuard(Object guard) { assertGuards.add((BoolExpr) guard) }

    @Override void popAssertGuard() { assertGuards.remove(assertGuards.size() - 1) }

    @Override
    void explainRegister(Object preTerm, List<String> labels, List<Object> clauseTerms) {
        explainPreTerm = (BoolExpr) preTerm
        explainLabels = labels
        explainTerms = new ArrayList<BoolExpr>()
        for (Object t : clauseTerms) explainTerms.add((BoolExpr) t)
    }

    @Override
    void explainNoteFact(String label, Object term) {
        if (explainStructTerms == null) { explainStructLabels = new ArrayList<String>(); explainStructTerms = new ArrayList<BoolExpr>() }
        explainStructLabels.add(label)
        explainStructTerms.add((BoolExpr) term)
    }

    @Override
    Map<String, Boolean> explainLoadBearing() {
        int nAuthored = (explainTerms == null) ? 0 : explainTerms.size()
        int nStruct = (explainStructTerms == null) ? 0 : explainStructTerms.size()
        if (nAuthored + nStruct == 0) return null
        // The droppable set is the authored conjuncts followed by the structural facts; everything else (the
        // negated goal, path facts, anything not noted) stays fixed. Authored conjuncts are sub-terms of the fused
        // precondition — not standalone in assertedExprs — so excluding the fused pre re-homes them; structural
        // facts ARE standalone, so we exclude each by identity and re-add it as droppable.
        List<BoolExpr> dropTerms = new ArrayList<BoolExpr>()
        List<String> dropLabels = new ArrayList<String>()
        for (int i = 0; i < nAuthored; i++) { dropTerms.add(explainTerms.get(i)); dropLabels.add(explainLabels.get(i)) }
        for (int i = 0; i < nStruct; i++) { dropTerms.add(explainStructTerms.get(i)); dropLabels.add(explainStructLabels.get(i)) }
        List<BoolExpr> base = new ArrayList<BoolExpr>()
        for (BoolExpr e : assertedExprs) {
            if (e.is(explainPreTerm)) continue
            boolean isDrop = false
            for (BoolExpr d : dropTerms) if (d.is(e)) { isDrop = true; break }
            if (!isDrop) base.add(e)
        }
        // Baseline (base + every droppable) must reproduce the proof — else we can't faithfully explain it, fail closed.
        List<BoolExpr> all = new ArrayList<BoolExpr>(base); all.addAll(dropTerms)
        if (!provesUnsat(all)) return null
        Map<String, Boolean> out = new LinkedHashMap<String, Boolean>()
        for (int k = 0; k < dropTerms.size(); k++) {
            List<BoolExpr> without = new ArrayList<BoolExpr>(base)
            for (int j = 0; j < dropTerms.size(); j++) if (j != k) without.add(dropTerms.get(j))
            boolean loadBearing = !provesUnsat(without)   // removing fact k broke the proof → load-bearing
            boolean authored = k < nAuthored
            if (authored || loadBearing) out.put(dropLabels.get(k), loadBearing)   // structural shown only when load-bearing
        }
        out
    }

    @Override
    void explainMarkGap() { explainGap = true }

    @Override
    boolean explainHadGap() { explainGap }

    /**
     * Phase 321 — Z3 copes with nonlinear integer arithmetic, and with quantified axioms, but rarely with both in one
     * query: a loop that floors {@code total * w / W} while also carrying {@code p == ws[0..<i].sum(0)} times out even
     * though the arithmetic needs little of the axioms and the sum needs none of the arithmetic. So an UNKNOWN query
     * that mixes the two is retried on two slices of its top-level conjuncts:
     * <ul>
     *   <li><b>ground</b>: the quantifier-free conjuncts, plus a few rounds of each top-level universal's instances at
     *       the ground terms its trigger matches there (the e-matching Z3 would do, done up front and bounded, so the
     *       slice is quantifier-free and the nonlinear solver gets it whole);</li>
     *   <li><b>linear</b>: the conjuncts with no nonlinear term, quantifiers kept.</li>
     * </ul>
     * Failing both, the negated goal {@code ¬(g1 ∧ … ∧ gn)} is split and each {@code gi} must discharge on one slice
     * or the other. A slice only drops hypotheses or adds instances of them (any substitution into a universal is
     * implied by it, so a poor match costs completeness, never soundness), so its UNSAT is an UNSAT of the whole
     * query; a slice's SAT means nothing (a dropped fact may rule the model out), so only VERIFIED ever comes back.
     * A retry is at most {@link #MAX_SLICE_CHECKS} checks of at most {@link #SLICE_TIMEOUT_MS} each.
     */
    private boolean mixedQuery() {
        Map<Integer, Boolean> quantMemo = new HashMap<Integer, Boolean>(), nlMemo = new HashMap<Integer, Boolean>()
        boolean anyQuant = false, anyNl = false
        for (BoolExpr e : assertedExprs) {
            if (!anyQuant && hasQuantifier(e, quantMemo)) anyQuant = true
            if (!anyNl && hasNonlinear(e, nlMemo)) anyNl = true
        }
        anyQuant && anyNl
    }

    private boolean nonlinearSliceProves() {
        sliceChecksLeft = MAX_SLICE_CHECKS
        List<BoolExpr> conj = new ArrayList<BoolExpr>()
        for (BoolExpr e : assertedExprs) flattenAnd(e, conj)
        Map<Integer, Boolean> quantMemo = new HashMap<Integer, Boolean>(), nlMemo = new HashMap<Integer, Boolean>()
        if (sliceUnsat(groundSlice(conj, quantMemo)) || sliceUnsat(conj.findAll { BoolExpr c -> !hasNonlinear(c, nlMemo) })) return true
        // Split the negated goal: the last assertion, when it is ¬(g1 ∧ … ∧ gn).
        BoolExpr last = assertedExprs.get(assertedExprs.size() - 1)
        if (!last.isNot() || !((BoolExpr) last.getArgs()[0]).isAnd()) return false
        List<BoolExpr> goals = new ArrayList<BoolExpr>()
        flattenAnd((BoolExpr) last.getArgs()[0], goals)
        if (goals.size() < 2 || goals.size() > 12) return false
        List<BoolExpr> hyps = new ArrayList<BoolExpr>()
        for (int k = 0; k < assertedExprs.size() - 1; k++) flattenAnd(assertedExprs.get(k), hyps)
        for (BoolExpr g : goals) {
            List<BoolExpr> q = new ArrayList<BoolExpr>(hyps); q.add(ctx.mkNot(g))
            List<BoolExpr> n = hyps.findAll { BoolExpr c -> !hasNonlinear(c, nlMemo) }; n.add(ctx.mkNot(g))
            boolean ok = (!hasQuantifier(g, quantMemo) && sliceUnsat(groundSlice(q, quantMemo))) ||
                         (!hasNonlinear(g, nlMemo) && sliceUnsat(n))
            if (!ok) return false
        }
        true
    }

    /** The quantifier-free conjuncts of {@code conj}, plus each top-level universal's single-trigger instances at the
     *  matching ground terms — {@link #GROUND_ROUNDS} rounds, capped. A quantifier under another connective is dropped. */
    private List<BoolExpr> groundSlice(List<BoolExpr> conj, Map<Integer, Boolean> quantMemo) {
        List<BoolExpr> out = new ArrayList<BoolExpr>()
        List<Quantifier> foralls = new ArrayList<Quantifier>()
        for (BoolExpr c : conj) {
            if (!hasQuantifier(c, quantMemo)) out.add(c)
            else if (c.isQuantifier() && ((Quantifier) c).isUniversal()) foralls.add((Quantifier) c)
        }
        Map<Integer, Expr> ground = new LinkedHashMap<Integer, Expr>()
        for (BoolExpr c : out) collectApps(c, ground)
        int budget = 400
        Set<String> seen = new HashSet<String>()
        // A few rounds: an instance's own terms can feed the next (a store law yields sum(a, 0, i+1), whose step
        // instance then exposes the new slot).
        for (int round = 0; round < GROUND_ROUNDS; round++) {
            List<BoolExpr> fresh = new ArrayList<BoolExpr>()
            List<Expr> terms0 = new ArrayList<Expr>(ground.values())
            for (Quantifier q : foralls) {
                int nb = q.getNumBound()
                for (Expr trig : sliceTriggers(q)) {
                    for (Expr t : terms0) {
                        if (!t.isApp() || t.getFuncDecl() != trig.getFuncDecl()) continue
                        Expr[] bind = new Expr[nb]
                        if (!matchPattern(trig, t, bind) || bind.any { it == null }) continue
                        if (!seen.add(System.identityHashCode(q) + ':' + t.getId())) continue
                        fresh.add((BoolExpr) q.getBody().substituteVars(bind))
                        if (--budget <= 0) { out.addAll(fresh); return out }
                    }
                }
            }
            if (fresh.isEmpty()) break
            out.addAll(fresh)
            for (BoolExpr f : fresh) collectApps(f, ground)
        }
        out
    }

    private static final int GROUND_ROUNDS = 3

    /** The single-term triggers to match {@code q} by: its own patterns, or — when it has none (a trigger that
     *  {@link #containsForbiddenPattern} turned away, say a sum over {@code store(a, i, x / W)}) — each uninterpreted
     *  application in its body that mentions every bound variable, as Z3's own auto-patterning would pick. */
    private static List<Expr> sliceTriggers(Quantifier q) {
        List<Expr> out = new ArrayList<Expr>()
        for (Pattern pat : q.getPatterns()) {
            Expr[] terms = pat.getTerms()
            if (terms.length == 1 && terms[0].isApp()) out.add(terms[0])
        }
        if (q.getNumPatterns() == 0) autoTriggers(q.getBody(), q.getNumBound(), out, new HashSet<Integer>())
        out
    }

    private static void autoTriggers(Expr e, int nb, List<Expr> out, Set<Integer> seen) {
        if (!e.isApp() || !seen.add(e.getId())) return
        if (e.getFuncDecl().getDeclKind() == Z3_decl_kind.Z3_OP_UNINTERPRETED && e.getNumArgs() > 0) {
            Set<Integer> vs = new HashSet<Integer>()
            varsOf(e, vs)
            if (vs.size() == nb) out.add(e)
        }
        for (Expr a : e.getArgs()) autoTriggers(a, nb, out, seen)
    }

    private static void varsOf(Expr e, Set<Integer> out) {
        if (e.isVar()) { out.add(e.getIndex()); return }
        if (e.isApp()) for (Expr a : e.getArgs()) varsOf(a, out)
    }

    private static boolean matchPattern(Expr pat, Expr t, Expr[] bind) {
        if (pat == t) return true   // a ground subterm (hash-consed); numerals aren't apps, so this is their only route
        if (pat.isVar()) {
            int idx = pat.getIndex()
            if (idx >= bind.length) return false
            if (bind[idx] == null) { bind[idx] = t; return true }
            return bind[idx] == t
        }
        if (!pat.isApp() || !t.isApp() || pat.getFuncDecl() != t.getFuncDecl()) return false
        Expr[] pa = pat.getArgs(), ta = t.getArgs()
        if (pa.length != ta.length) return false
        for (int k = 0; k < pa.length; k++) if (!matchPattern(pa[k], ta[k], bind)) return false
        true
    }

    private static void collectApps(Expr e, Map<Integer, Expr> out) {
        if (!e.isApp() || out.containsKey(e.getId())) return
        out.put(e.getId(), e)
        for (Expr a : e.getArgs()) collectApps(a, out)
    }

    /** Slice checks left in the current retry: a failed retry costs a bounded number of short checks. */
    private int sliceChecksLeft = 0
    private static final int MAX_SLICE_CHECKS = 8
    private static final int SLICE_TIMEOUT_MS = 1000

    /** Phase 383 — a slice's budget scales with the check's: half of it, at least {@link #SLICE_TIMEOUT_MS} (and never
     *  more than the check's). It was a fixed 1 s, so under CI's 8 s budget a loaded runner gave the slice no more room
     *  than a 2 s laptop run, and a proof only a slice finds (LemmaScript's `allocate`, its nonlinear invariant) failed
     *  `check` with "Could not decide" while every other check had four times the headroom. */
    private int sliceTimeoutMs() { Math.min(timeoutMs, Math.max(SLICE_TIMEOUT_MS, (int) (timeoutMs / 2))) }

    private boolean sliceUnsat(List<BoolExpr> terms) {
        if (sliceChecksLeft-- <= 0) return false
        long t0 = System.nanoTime()
        boolean unsat = provesUnsat(terms, sliceTimeoutMs())
        Z3Backend.recordSolverCheck((long) ((System.nanoTime() - t0) / 1_000_000L), false)
        unsat
    }

    private static void flattenAnd(BoolExpr e, List<BoolExpr> out) {
        if (e.isAnd()) { for (Expr a : e.getArgs()) flattenAnd((BoolExpr) a, out) }
        else out.add(e)
    }

    private static boolean hasQuantifier(Expr e, Map<Integer, Boolean> memo) {
        if (e.isQuantifier()) return true
        if (!e.isApp()) return false
        Boolean seen = memo.get(e.getId())
        if (seen != null) return seen
        boolean r = false
        for (Expr a : e.getArgs()) if (hasQuantifier(a, memo)) { r = true; break }
        memo.put(e.getId(), r)
        r
    }

    /** A product of two non-literal terms, or a div / mod / rem by a non-literal: outside linear arithmetic. */
    private static boolean hasNonlinear(Expr e, Map<Integer, Boolean> memo) {
        if (!e.isApp()) return false
        Boolean seen = memo.get(e.getId())
        if (seen != null) return seen
        Expr[] args = e.getArgs()
        boolean r = false
        if (e.isMul()) {
            int vars = 0
            for (Expr a : args) if (!a.isNumeral()) vars++
            r = vars >= 2
        } else if ((e.isIDiv() || e.isModulus() || e.isRemainder()) && args.length == 2) {
            r = !args[1].isNumeral()
        }
        if (!r) for (Expr a : args) if (hasNonlinear(a, memo)) { r = true; break }
        memo.put(e.getId(), r)
        r
    }

    /** A fresh, full-strength solver over {@code terms} — same timeout as the real proof, never the weaker
     *  {@code unsat_core} mode — where UNSAT means the goal still discharges. Used by the EXPLAIN ablation and the
     *  Phase 321 slices; it never touches {@code solver}. */
    private boolean provesUnsat(List<BoolExpr> terms, int timeout = timeoutMs) {
        Solver sub = ctx.mkSolver()
        Params p = ctx.mkParams(); p.add('timeout', timeout); sub.setParameters(p)
        for (BoolExpr t : terms) sub.add(t)
        sub.check() == Status.UNSATISFIABLE
    }

    // SMT {@code Int} is the unbounded mathematical integer, so a model can pin a counterexample
    // variable to a value outside {@code long} range — e.g. a 64-bit-overflow witness where Z3 picks
    // an operand past {@code Long.MAX_VALUE}. {@code IntNum.getInt64()} throws "Numeral is not an
    // int64" on those, which (uncaught) would silently drop the whole refute back to a clean compile.
    // The counterexample map is display-only, so saturate to the {@code long} boundary: the rendered
    // witness sits at the edge of the representable range, and the refute itself is preserved.
    private static long clampInt64(IntNum n) {
        BigInteger b = n.getBigInteger()
        if (b.compareTo(BigInteger.valueOf(Long.MAX_VALUE)) > 0) return Long.MAX_VALUE
        if (b.compareTo(BigInteger.valueOf(Long.MIN_VALUE)) < 0) return Long.MIN_VALUE
        return b.longValue()
    }

    /**
     * Phase 34 — canonical fingerprint of the asserted set. Sorted S-expression strings make the
     * key insensitive to assertion order (the solver result already is), and the timeout prefix
     * guards against a hard-VC UNKNOWN being reused under a different bound.
     */
    private String vcKey() {
        String t = auxTimeoutMs > 0 ? "a:${auxTimeoutMs}" : "t:${keyTimeoutMs >= 0 ? keyTimeoutMs : timeoutMs}"
        if (assertedExprs.isEmpty()) return "${t}\n<empty>"
        List<String> reprs = new ArrayList<String>(assertedExprs.size())
        for (BoolExpr e : assertedExprs) reprs.add(e.toString())
        Collections.sort(reprs)
        StringBuilder sb = new StringBuilder()
        sb.append(t).append('\n')
        for (String s : reprs) sb.append(s).append('\n')
        sb.toString()
    }

    @Override
    CheckResult check() {
        if (Reporter.DUMP_SMT) dumpSmt()
        String key = vcKey()
        CheckResult cached = Z3Backend.vcCache.get(key)
        CheckResult result
        // The cache keeps a pristine verdict and every caller gets its own copy: a caller renders its result in place
        // (shown() replaces the counterexample with its display form and sets the failing call), so handing out the
        // cached object let a second identical VC rebuild its repro from the first one's display map (Phase 332)
        if (cached != null) {
            Z3Backend.recordVCCacheHit()
            result = cached.copy()
            lastModel = null
            cachedRefutation = result.status == CheckResult.Status.REFUTED ? cached : null   // Phase 438 — a model on demand
        } else {
            Z3Backend.recordVCCacheMiss()
            cachedRefutation = null
            result = computeCheck()
            Z3Backend.vcCache.put(key, result.copy())
        }
        if (Reporter.DUMP_SMT) println("; groovy-verify/Z3 verdict: ${result.status}".toString())
        result.taints = new LinkedHashSet<String>(taints)   // Phase 406 — this session's, cached verdict or not
        if (result.status == CheckResult.Status.REFUTED) dropUnreachedUnknowns(result)   // Phase 473
        return result
    }

    /** VERIFY_DUMP_SMT — print the current asserted set as a self-contained SMT-LIB2 benchmark. groovy-verify
     *  asserts the *negated* goal under its assumptions, so {@code (check-sat)} returns {@code unsat} when the
     *  obligation holds and {@code sat} (with a counterexample model) when it's refuted. {@code Solver.toString()}
     *  already emits the declarations + assertions; we wrap it with a logic header and {@code (check-sat)}. */
    private void dumpSmt() {
        int n = ++Z3Backend.dumpCounter
        String body = solver.toString()
        StringBuilder sb = new StringBuilder()
        sb.append('\n; ==== groovy-verify SMT-LIB dump #').append(n).append(' ====\n')
        sb.append('; the exact query for this obligation (the NEGATED goal under its assumptions).\n')
        sb.append(';   (check-sat) -> unsat  =>  obligation HOLDS (verified)\n')
        sb.append(';   (check-sat) -> sat    =>  REFUTED (the model is the counterexample)\n')
        sb.append('; pipe to any solver, e.g.  cvc5 q.smt2  |  z3 q.smt2  |  yices-smt2 q.smt2\n')
        sb.append('(set-logic ALL)\n')
        sb.append(body)
        if (!body.endsWith('\n')) sb.append('\n')
        sb.append('(check-sat)')
        println sb.toString()
    }

    private CheckResult computeCheck() {
        // {@code Z3_TIMING=1} env var reports any check slower than 500ms — a forensic hook
        // for spotting solver hot spots without paying overhead in normal runs.
        long t0 = System.nanoTime()
        Status status = solver.check()
        long elapsedMs = (long)((System.nanoTime() - t0) / 1_000_000L)
        Z3Backend.recordSolverCheck(elapsedMs, false)
        if (System.getenv('Z3_TIMING') == '1' && elapsedMs > 500) {
            String rl = '?'
            try { for (com.microsoft.z3.Statistics.Entry en : solver.getStatistics().getEntries()) if (en.Key == 'rlimit count') rl = en.getValueString() } catch (Throwable ignored) { }
            System.err.println("[Z3] check ${status} in ${elapsedMs}ms rlimit=${rl}")
        }
        if (status == Status.UNSATISFIABLE) {
            return CheckResult.verified()
        }
        if (status == Status.UNKNOWN) {
            String reason = solver.getReasonUnknown()
            if (auxTimeoutMs > 0) return CheckResult.unknown(reason)
            // Phase 321 — a query mixing nonlinear arithmetic with quantified axioms gets a second, sliced, attempt.
            if (mixedQuery() && nonlinearSliceProves()) return CheckResult.verified()
            // Phase 384 — a refutation the sum axioms hide: a model found over small arrays, confirmed against the whole
            // query with its values pinned
            CheckResult witness = sumWitness()
            if (witness != null) return witness
            Z3Backend.recordSolverCheck(0L, true)
            return CheckResult.unknown(reason)
        }
        refutationFromModel(consistentMapModel(solver.getModel()))
    }

    /** Phase 485 — for each of {@code keySets} (a map's key-set, value or value-null array), the index terms the asserted
     *  query selects or stores at in it (through stores and branch merges): the keys it constrains there */
    private Map<ArrayExpr, Set<Expr>> keysMentioned(Collection<ArrayExpr> keySets) {
        Map<ArrayExpr, Set<Expr>> out = new HashMap<ArrayExpr, Set<Expr>>()
        Set<Expr> visited = new HashSet<Expr>()
        Deque<Expr> todo = new ArrayDeque<Expr>()
        for (BoolExpr a : solver.getAssertions()) todo.push(a)
        while (!todo.isEmpty()) {
            Expr e = todo.pop()
            if (!visited.add(e)) continue
            if (e.isQuantifier()) continue   // its indices are bound: the ground ones are outside
            if (!e.isApp()) continue
            if (e.isSelect() || e.isStore()) {
                Expr[] a = e.getArgs()
                for (ArrayExpr ks : keySets) {
                    if (rootedAt(a[0], ks)) {
                        Set<Expr> got = out.get(ks)
                        if (got == null) { got = new LinkedHashSet<Expr>(); out.put(ks, got) }
                        got.add(a[1])
                    }
                }
            }
            for (Expr x : e.getArgs()) todo.push(x)
        }
        out
    }

    /** Phase 485 — {@code e} is {@code keys}, or stores into it, or a branch merge of such */
    private static boolean rootedAt(Expr e, ArrayExpr keys) {
        if (e == keys) return true
        if (e.isStore()) return rootedAt(e.getArgs()[0], keys)
        if (e.isITE()) return rootedAt(e.getArgs()[1], keys) || rootedAt(e.getArgs()[2], keys)
        false
    }

    /** Phase 485 — {@code e}'s value when it is an integer numeral, else null */
    private static Long intValueOf(Object e) { e instanceof IntNum ? ((IntNum) e).getInt64() : null }

    /** Phase 485 — the entry-state maps this session declared any of (a key-set, values, value-null flags), by name */
    private Set<String> mapLogicals() {
        Set<String> out = new LinkedHashSet<String>()
        for (String k : sets.keySet() + arrays.keySet() + sortedArrays.keySet()) {
            String n = k.indexOf(':') >= 0 ? k.substring(0, k.indexOf(':')) : k
            for (String pre : ['map$keys$', 'map$vals$', 'map$vnull$']) {
                if (n.startsWith(pre) && n.substring(pre.length()) ==~ /[A-Za-z_][A-Za-z0-9_]*/) out.add(n.substring(pre.length()))
            }
        }
        out
    }

    /** Phase 485 — the entry-state key-sets of the maps this session declared ({@code map$keys$m}), by name */
    private Map<String, ArrayExpr> mapKeySets() {
        Map<String, ArrayExpr> out = new LinkedHashMap<String, ArrayExpr>()
        sets.each { String name, ArrayExpr arr -> if (name.startsWith('map$keys$')) out.put(name, arr) }
        sortedArrays.each { String key, ArrayExpr arr -> if (key.startsWith('map$keys$')) out.put(key.substring(0, key.indexOf(':')), arr) }
        out.findAll { String name, ArrayExpr arr -> name.substring('map$keys$'.length()) ==~ /[A-Za-z_][A-Za-z0-9_]*/ }
    }

    /** Phase 485 — the keys {@code m} puts in key-set {@code keys} (a member is exactly {@code select == 1}, Encoder.member),
     *  by their text; null when they aren't finitely many (a default of 1, an unreadable shape) or more than 16 */
    private static Map<String, Expr> presentKeys(Model m, ArrayExpr keys) {
        List<Expr[]> entries = new ArrayList<Expr[]>()
        Expr dflt = arrayEntries(m, m.evaluate(keys, true), entries)
        if (!(dflt instanceof IntNum) || ((IntNum) dflt).getInt64() == 1L) return null
        Map<String, Expr> present = new LinkedHashMap<String, Expr>()
        Set<String> seen = new HashSet<String>()
        for (Expr[] kv : entries) {   // the outermost store first: it wins
            if (!seen.add(kv[0].toString())) continue
            if (!(kv[1] instanceof IntNum)) return null
            if (((IntNum) kv[1]).getInt64() == 1L) present.put(kv[0].toString(), kv[0])
        }
        present.size() > 16 ? null : present
    }

    /**
     * Phase 485 — a model whose maps' sizes are their keys' count. A map's cardinality is uninterpreted at entry, so a
     * model can give {@code map$keys$m} the key "x" and {@code card} 0; the failing call shows its keys, so where they
     * disagree the query is re-solved with each such key-set pinned to its keys and its size to their count. The
     * original model when that isn't satisfiable (its maps then aren't shown).
     */
    private Model consistentMapModel(Model m) {
        List<BoolExpr> pins = new ArrayList<BoolExpr>()
        Map<String, ArrayExpr> keySets = mapKeySets()
        if (keySets.isEmpty()) return m
        List<ArrayExpr> read = new ArrayList<ArrayExpr>()
        keySets.each { String name, ArrayExpr keys ->
            read.add(keys)
            String logical = name.substring('map$keys$'.length())
            for (String a : ['map$vals$' + logical, 'map$vnull$' + logical]) { ArrayExpr x = namedArray(a); if (x != null) read.add(x) }
        }
        Map<ArrayExpr, Set<Expr>> mentioned = keysMentioned(read)
        keySets.each { String name, ArrayExpr keys ->
            String logical = name.substring('map$keys$'.length())
            FuncDecl card = cardFnsByElemSort.get(keys.getSort().getDomain().getName().toString())
            Map<String, Expr> present = presentKeys(m, keys)
            Long c = card == null ? null : intValueOf(m.evaluate(ctx.mkApp(card, keys), false))
            Set<String> asKeys = new HashSet<String>()
            for (Expr k : mentioned.get(keys) ?: Collections.<Expr> emptySet()) asKeys.add(m.evaluate(k, true).toString())
            boolean infinite = present == null
            if (infinite) {
                // every key but a few is a member (`m.get('x') != null` needs only "x"): the keys the query reads or
                // writes are the only ones it tells apart, so the map is those of them the model makes members
                present = new LinkedHashMap<String, Expr>()
                for (Expr k : mentioned.get(keys) ?: Collections.<Expr> emptySet()) {
                    Expr kv = m.evaluate(k, true)
                    if (intValueOf(m.evaluate((Expr) select(keys, kv), true)) == 1L) present.put(kv.toString(), kv)
                }
            }
            // a key the query reads only through the value array (`m.get(-1) == 2`, an arithmetic read) holds the value
            // it reads there: the encoding reads a map's value as present, so the call's map has it
            boolean added = false
            for (String a : ['map$vals$' + logical, 'map$vnull$' + logical]) {
                ArrayExpr x = namedArray(a)
                for (Expr k : x == null ? Collections.<Expr> emptySet() : (mentioned.get(x) ?: Collections.<Expr> emptySet())) {
                    Expr kv = m.evaluate(k, true)
                    if (!asKeys.contains(kv.toString()) && !present.containsKey(kv.toString())) { present.put(kv.toString(), kv); added = true }
                }
            }
            if (present.size() > 16) return
            if (!infinite && !added && (c == null || c == (long) present.size())) return
            Object set = constArray(keys.getSort().getDomain(), ctx.mkInt(0))
            for (Expr k : present.values()) set = store(set, k, ctx.mkInt(1))
            pins.add(ctx.mkEq(keys, (Expr) set))
            if (card != null) pins.add(ctx.mkEq(ctx.mkApp(card, keys), ctx.mkInt(present.size())))
        }
        if (pins.isEmpty()) return m
        long t0 = System.nanoTime()
        solver.push()
        try {
            for (BoolExpr p : pins) solver.add(p)
            if (solver.check() == Status.SATISFIABLE) return solver.getModel()
        } catch (Throwable ignored) {
        } finally {
            solver.pop()
            Z3Backend.recordSolverCheck((long) ((System.nanoTime() - t0) / 1_000_000L), false)
        }
        m
    }

    /** Phase 384 — the widest range a bounded sum witness unrolls: arrays of up to this many elements. */
    private static final int SUM_WITNESS_K = 3

    /**
     * Phase 384 — a counterexample the array-sum axioms keep the solver from building. A claim over {@code xs.sum()} that
     * is false is "Could not decide" rather than refuted: to say so the solver must model the sum function under its
     * quantified base/step axioms, and it times out (the ClearSplit fold without its hypothesis, `m4`'s
     * `v.sum() == 0` across `v = bump(v)`, a sum bound the elements don't give). So the query is retried without those
     * axioms, every sum term in it ranging over at most {@link #SUM_WITNESS_K} elements and defined as their plain
     * addition. A model of that is only a candidate (a sum inside a quantifier isn't defined there): the ORIGINAL query
     * is checked again with every declared constant pinned to the candidate's values, which, all concrete, the solver
     * decides; only a satisfiable answer is reported, as an ordinary refutation. Nothing here proves anything.
     */
    private CheckResult sumWitness() {
        if (sumFn == null) return null
        long t0 = System.nanoTime()
        try {
            List<BoolExpr> kept = new ArrayList<BoolExpr>()
            boolean dropped = false
            for (BoolExpr e : assertedExprs) {
                if (isSumAxiom(e)) dropped = true
                else kept.add(e)
            }
            if (!dropped) return null
            Set<Expr> sums = new LinkedHashSet<Expr>()
            for (BoolExpr e : kept) collectGroundSums(e, sums)
            if (sums.isEmpty()) return null
            Solver sub = ctx.mkSolver()
            Params p = ctx.mkParams(); p.add('timeout', sliceTimeoutMs()); sub.setParameters(p)
            for (BoolExpr e : kept) sub.add(e)
            for (Expr s : sums) {
                Expr[] a = s.getArgs()
                ArrayExpr arr = (ArrayExpr) a[0]
                ArithExpr lo = (ArithExpr) a[1], hi = (ArithExpr) a[2]
                sub.add(ctx.mkLe(ctx.mkSub(hi, lo), ctx.mkInt(SUM_WITNESS_K)))
                ArithExpr acc = ctx.mkInt(0)
                for (int i = 0; i < SUM_WITNESS_K; i++) {
                    ArithExpr idx = (ArithExpr) ctx.mkAdd(lo, ctx.mkInt(i))
                    acc = (ArithExpr) ctx.mkAdd(acc, (ArithExpr) ctx.mkITE(ctx.mkLt(idx, hi), ctx.mkSelect(arr, idx), ctx.mkInt(0)))
                }
                sub.add(ctx.mkEq(s, acc))
            }
            if (sub.check() != Status.SATISFIABLE) return null
            Model candidate = sub.getModel()
            // The candidate, with the sum function read as the TRUE sum of the array over [lo, hi), is a model of the
            // original query: the axioms define exactly that function, each sum term outside a quantifier was defined as
            // that very addition (its range at most K), and nothing else mentions the function. So when no sum sits
            // inside a kept quantifier, the candidate is the counterexample. Otherwise the original is checked again
            // with the candidate's values pinned.
            if (!kept.any { BoolExpr e -> sumUnderQuantifier(e, false) }) return refutationFromModel(candidate)
            solver.push()
            try {
                List<Expr> consts = new ArrayList<Expr>()
                consts.addAll(vars.values()); consts.addAll(boolVars.values()); consts.addAll(arrays.values())
                consts.addAll(sets.values()); consts.addAll(sortedVars.values()); consts.addAll(sortedArrays.values())
                for (Expr c : consts) {
                    Expr v = candidate.evaluate(c, true)
                    if (v != null) solver.add(ctx.mkEq(c, v))
                }
                if (solver.check() != Status.SATISFIABLE) return null
                return refutationFromModel(solver.getModel())
            } finally {
                solver.pop()
            }
        } catch (Throwable ignored) {
            return null
        } finally {
            Z3Backend.recordSolverCheck((long) ((System.nanoTime() - t0) / 1_000_000L), false)
        }
    }

    /** Phase 485 — the Int→Int or sorted array declared as {@code name}, or null */
    private ArrayExpr namedArray(String name) {
        ArrayExpr a = arrays.get(name)
        if (a != null) return a
        for (Map.Entry<String, ArrayExpr> e : sortedArrays.entrySet()) if (e.key.startsWith(name + ':')) return e.value
        null
    }

    /**
     * Phase 485 — the map {@code keys}/{@code vals}/{@code vnull} hold in {@code m}, as a Groovy literal ({@code [x: 'a',
     * y: null]}, {@code [:]}); null when the model doesn't give one: infinitely many keys, more than 16, a key or value
     * that isn't an Int or a String, or a size the model fixed apart from them (the cardinality is uninterpreted).
     */
    private String mapLiteral(Model m, ArrayExpr keys, ArrayExpr vals, ArrayExpr vnull, Map<String, Expr> readOnly) {
        Map<String, Expr> present = keys == null ? readOnly : presentKeys(m, keys)
        if (present == null || present.size() > 16) return null
        FuncDecl card = keys == null ? null : cardFnsByElemSort.get(keys.getSort().getDomain().getName().toString())
        if (card != null) {
            Expr c = m.evaluate(ctx.mkApp(card, keys), false)
            if (c instanceof IntNum && ((IntNum) c).getInt64() != (long) present.size()) return null
        }
        List<String> out = new ArrayList<String>()
        for (Expr k : present.values()) {
            String kt
            if (k instanceof IntNum) kt = ((IntNum) k).getInt64() < 0L ? "(${k})".toString() : k.toString()
            else if (k.isString()) {
                String ks = cleanZ3String(k.getString())
                kt = ks ==~ /[A-Za-z_][A-Za-z0-9_]*/ ? ks : VerifyChecker.groovyStringLiteral(ks)
            } else if ((kt = enumKeyText(m, k)) == null) return null   // Phase 518 — an enum's key, a null one too
            String vt
            Expr nul = vnull == null ? null : m.evaluate((Expr) select(vnull, k), true)
            if (nul instanceof IntNum && ((IntNum) nul).getInt64() == 1L) vt = 'null'
            else {
                if (vals == null) return null
                Expr v = m.evaluate((Expr) select(vals, k), true)
                if (v instanceof IntNum) vt = v.toString()
                else if (v.isString()) vt = VerifyChecker.groovyStringLiteral(cleanZ3String(v.getString()))
                else return null
            }
            out.add(kt + ': ' + vt)
        }
        out.isEmpty() ? '[:]' : '[' + out.join(', ') + ']'
    }

    /** Phase 518 — an enum-sorted key as a map literal spells it, {@code (L.A)}, by the minted literal the model equates it
     *  with; the sort's null literal (Encoder's, for a null enum) is {@code (null)}. Null when it equals none */
    private String enumKeyText(Model m, Expr k) {
        com.microsoft.z3.Sort ks = k.getSort()
        if (!(ks instanceof com.microsoft.z3.UninterpretedSort)) return null
        String sortName = ks.getName().toString()
        for (Map.Entry<String, Expr> entry : sortedLits.entrySet()) {
            Expr lit = entry.value
            if (lit.getSort() != ks) continue
            if (!m.evaluate(ctx.mkEq(k, lit), true).isTrue()) continue
            String key = entry.key.substring(entry.key.indexOf(':') + 1)
            return key == 'null' ? '(null)' : "(${sortName}.${key})".toString()
        }
        null
    }

    /** Phase 485 — an array value's explicit entries into {@code out} (index, value), outermost first; its default, or
     *  null for a shape it can't read (a lambda) */
    private static Expr arrayEntries(Model m, Expr e, List<Expr[]> out) {
        if (e.isStore()) {
            Expr[] a = e.getArgs()
            out.add([a[1], a[2]] as Expr[])
            return arrayEntries(m, a[0], out)
        }
        if (e.isConstantArray()) return e.getArgs()[0]
        if (e.isAsArray()) {
            FuncDecl f = e.getFuncDecl().getParameters()[0].getFuncDecl()
            com.microsoft.z3.FuncInterp fi = m.getFuncInterp(f)
            if (fi == null) return null
            for (com.microsoft.z3.FuncInterp.Entry en : fi.getEntries()) out.add([en.getArgs()[0], en.getValue()] as Expr[])
            return fi.getElse()
        }
        null
    }

    /** Phase 384 — the sum function's own base/step axioms (their bound variables are `sum$…`, Encoder.sumOf). */
    private static boolean isSumAxiom(BoolExpr e) {
        if (!e.isQuantifier()) return false
        com.microsoft.z3.Symbol[] names = ((com.microsoft.z3.Quantifier) e).getBoundVariableNames()
        names.length > 0 && names.every { com.microsoft.z3.Symbol n -> n.toString().startsWith('sum$') }
    }

    /** Phase 384 — does a sum application occur inside a quantifier in {@code e}? */
    private boolean sumUnderQuantifier(Expr e, boolean under) {
        if (e.isQuantifier()) return sumUnderQuantifier(((com.microsoft.z3.Quantifier) e).getBody(), true)
        if (e.isApp()) {
            if (under && e.getFuncDecl().equals(sumFn)) return true
            for (Expr a : e.getArgs()) if (sumUnderQuantifier(a, under)) return true
        }
        false
    }

    /** Phase 384 — the sum applications in {@code e} outside any quantifier (their arguments are then ground). */
    private void collectGroundSums(Expr e, Set<Expr> out) {
        if (e.isQuantifier()) return
        if (e.isApp()) {
            if (e.getFuncDecl().equals(sumFn)) out.add(e)
            for (Expr a : e.getArgs()) collectGroundSums(a, out)
        }
    }

    /** The longest sequence whose elements a model is read for: the longest a failing call renders (VerifyChecker's
     *  MAX_REPRO_SIZE). Phase 554 — it was 16, so a longer one's elements were never read, and the call filled them
     *  in: `getPositive([null, null, …])` (40 of them) for a run that fails on `xs[0] == 1`, under a precondition
     *  that no element is null. */
    static final long MODEL_ELEMENT_LIMIT = 1000L

    /** SATISFIABLE: extract counterexample for variables we declared, from {@code m}. */
    private CheckResult refutationFromModel(Model m) {
        lastModel = m    // Phase 126 — retain for post-check element evaluation (evalDisplay)
        Map<String, Long> ce = [:]
        vars.each { name, var ->
            Expr v = m.evaluate(var, false)
            if (v instanceof IntNum) {
                ce[name] = clampInt64((IntNum) v)
            }
        }
        // Boolean vars (e.g. the `recv?null` nullity flags) — recorded as 0/1 when the model
        // pins them, so the failing-call reconstruction (Phase 9) can render a null argument.
        boolVars.each { name, var ->
            Expr v = m.evaluate(var, false)
            if (v.isTrue()) ce[name] = 1L
            else if (v.isFalse()) ce[name] = 0L
        }
        // Phase 311 — source names whose value at the reported point is a hidden internal symbol (the state AFTER a
        // replay); shown under the source name, overriding that name's entry-state symbol.
        Map<String, String> aliasTexts = new LinkedHashMap<String, String>()   // Phase 551 — a String-sorted one's text
        displayAliases.each { String name, Expr t ->
            Expr v = m.evaluate(t, false)
            if (v instanceof IntNum) ce[name] = clampInt64((IntNum) v)
            else if (v.isTrue()) ce[name] = 1L
            else if (v.isFalse()) ce[name] = 0L
            else if (v.isString()) aliasTexts[name] = cleanZ3String(v.getString())
        }
        // Array contents the model committed to (Phase 9 slice 2): `recv[k]` for k in [0, size).
        // `model_completion = false` so only *constrained* elements are pinned — unconstrained ones
        // come back as the select term and are skipped, keeping the repro free of irrelevant values.
        arrays.each { String name, ArrayExpr arr ->
            Long szL = ce.get(name + '.size')
            // Phase 444 — an element-nullity array (`xs$nullElem`) runs over its sequence's elements
            if (szL == null && name.endsWith('$nullElem')) szL = ce.get(name.substring(0, name.length() - '$nullElem'.length()) + '.size')
            if (szL == null) return
            long sz = szL
            if (sz <= 0L || sz > MODEL_ELEMENT_LIMIT) return   // cap enumeration; huge/zero sizes stay size-filled
            for (int k = 0; k < sz; k++) {
                Expr ev = m.evaluate((Expr) select(arr, ctx.mkInt(k)), false)
                if (ev instanceof IntNum) ce[name + '[' + k + ']'] = clampInt64((IntNum) ev)
            }
        }
        // Phase 27 step 9 — non-Int parameter / variable values from the model. A String parameter
        // pinned to "admin" appears in the model as our minted constant `String!val_admin`; the
        // const-name reverse lookup recovers the literal key "admin". A model value that doesn't
        // match any of our minted constants (Z3 invented a fresh interpretation) is dropped — the
        // renderer falls back to the default {@code ""} / {@code null}.
        // Phase 27 step 9 — for each non-Int variable, check equality-under-model against every
        // interned literal of the same sort. Z3 may assign the variable a synthetic constant
        // (`String!val!1`) instead of one of our minted constants (`String!val_admin`); the
        // model still satisfies the constraint that they're equal, which equality-evaluation
        // recovers. Const-name string-matching alone misses these synthetic-name cases.
        Map<String, String> sce = new LinkedHashMap<String, String>(aliasTexts)
        sortedVars.each { String key, Expr var ->
            int vColon = key.indexOf(':')
            String name = vColon >= 0 ? key.substring(0, vColon) : key
            // Phase 47 — Z3 native strings expose the model value directly via
            // {@code getString()}; no reverse-lookup through {@code sortedLits} needed.
            if (var.getSort() == cachedStringSort) {
                Expr mv = m.evaluate(var, false)
                if (mv != null && mv.isString()) {
                    sce[name] = cleanZ3String(mv.getString())   // Phase 427 — the text, not Z3's `\u{1}` escapes
                }
                return  // continue
            }
            // Phase 543 — a record (an N-field datatype): its whole value, the constructor's int / boolean arguments in
            // order, under `name()` — what a failing call builds it from (a component the method never read included:
            // `r != s` constrains both records without reading one)
            if (var.getSort() instanceof com.microsoft.z3.DatatypeSort) {
                Expr whole = m.evaluate(var, true)
                com.microsoft.z3.DatatypeSort ds = (com.microsoft.z3.DatatypeSort) var.getSort()
                if (whole != null && whole.isApp() && ds.getNumConstructors() == 1 && whole.getFuncDecl() == ds.getConstructors()[0]) {
                    List<String> parts = new ArrayList<String>()
                    for (Expr a : whole.getArgs()) {
                        if (a instanceof IntNum) parts.add(String.valueOf(clampInt64((IntNum) a)))
                        else if (a.isTrue()) parts.add('true')
                        else if (a.isFalse()) parts.add('false')
                        else { parts = null; break }
                    }
                    if (parts != null) sce[name + '()'] = parts.join(', ')
                }
                return  // continue
            }
            // Uninterpreted sorts (Enum): equality-evaluate against every interned literal,
            // since Z3 may pin the var to a synthetic constant (e.g. {@code Color!val!1})
            // distinct from our minted ones but equal-by-model — getName-matching alone misses
            // that case.
            com.microsoft.z3.Sort varSort = var.getSort()
            Expr mv = m.evaluate(var, false)
            for (Map.Entry<String, Expr> entry : sortedLits.entrySet()) {
                Expr litExpr = entry.value
                if (litExpr.getSort() != varSort) continue
                Expr eqResult = m.evaluate(ctx.mkEq(mv, litExpr), true)
                if (eqResult.isTrue()) {
                    String litKey = entry.key
                    int colon = litKey.indexOf(':')
                    String literalKey = colon >= 0 ? litKey.substring(colon + 1) : litKey
                    sce[name] = literalKey
                    break
                }
            }
        }
        // Phase 443 — a String sequence's elements the model committed to (`xs[k]`, an Int->String array): a for-in
        // clause over the element refuted with `f([null])`, the element's value never read back
        sortedArrays.each { String key, ArrayExpr arr ->
            com.microsoft.z3.ArraySort srt = (com.microsoft.z3.ArraySort) arr.getSort()
            if (cachedStringSort == null || srt.getDomain() != ctx.getIntSort() || srt.getRange() != cachedStringSort) return
            String name = key.substring(0, key.indexOf(':'))
            Long szL = ce.get(name + '.size')
            if (szL == null || szL <= 0L || szL > MODEL_ELEMENT_LIMIT) return
            for (int k = 0; k < szL; k++) {
                Expr ev = m.evaluate((Expr) select(arr, ctx.mkInt(k)), false)
                if (ev != null && ev.isString()) sce[name + '[' + k + ']'] = cleanZ3String(ev.getString())
            }
        }
        fpVars.each { String name, Expr var ->   // Phase 440
            String lit = fpLiteral(m, var)
            if (lit != null) sce[name] = lit
        }
        // Phase 485 — a map's entries at entry (its key-set, values and value-null flags), as the literal that builds it
        Map<String, ArrayExpr> keySets = mapKeySets()
        Map<ArrayExpr, Set<Expr>> valueReads = null
        for (String logical : mapLogicals()) {   // an entry-state map, not a snapshot, havoc or shadow
            ArrayExpr keys = keySets.get('map$keys$' + logical)
            ArrayExpr vals = namedArray('map$vals$' + logical), vnull = namedArray('map$vnull$' + logical)
            Map<String, Expr> readOnly = null
            if (keys == null) {   // its key-set never read: the keys its values are read at
                if (valueReads == null) valueReads = keysMentioned([vals, vnull].findAll { it != null })
                readOnly = new LinkedHashMap<String, Expr>()
                for (ArrayExpr x : [vals, vnull]) {
                    if (x == null) continue
                    for (Expr k : valueReads.get(x) ?: Collections.<Expr> emptySet()) { Expr kv = m.evaluate(k, true); readOnly.put(kv.toString(), kv) }
                }
            }
            String lit = mapLiteral(m, keys, vals, vnull, readOnly)
            sce[logical + '{}'] = lit != null ? lit : '?'   // `?`: the model holds the map, but not as a literal
        }
        CheckResult r = CheckResult.refuted(ce)
        r.sortedCounterexample = sce
        r
    }

    @Override
    void close() {
        ctx.close()
    }
}
