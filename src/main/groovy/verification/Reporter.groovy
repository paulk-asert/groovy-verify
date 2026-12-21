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

/**
 * Formats {@link CheckResult}s into compiler messages. The format is
 * deliberately close to OpenJML's "The prover cannot establish ..."
 * style, with one extension: Dafny-style counterexamples appended
 * inline when the solver returns a refuting model.
 *
 * Example:
 *   "Cannot prove precondition of isqrt at this call site:
 *      required: x >= 0
 *      counterexample: n = -1"
 */
@CompileStatic
class Reporter {

    /** {@code VERIFY_REFUTATION} — transient tooling, like {@code VERIFY_VERBOSE}: when set to {@code assert} /
     *  {@code junit} / {@code spock}, a refuted obligation additionally emits a runnable repro test in that style
     *  (the counterexample as a failing test). {@code null} ⇒ default text output, unchanged. */
    static final String REFUTATION_FORMAT = System.getenv('VERIFY_REFUTATION')

    /** {@code VERIFY_SUGGEST} — transient tooling: when set to {@code contract}, a refuted *implicit* obligation
     *  (bounds / divide-by-zero / null / overflow) additionally suggests the {@code @Requires} that would discharge
     *  it (the Clousot/abduction angle). A human-reviewed hint, never auto-applied. {@code null} ⇒ off. */
    static final String SUGGEST_FORMAT = System.getenv('VERIFY_SUGGEST')

    /** Render the suggested precondition (VERIFY_SUGGEST). */
    static String formatSuggestion(String requiresText) {
        "    suggested fix: @Requires({ ${requiresText} })".toString()
    }

    /** {@code VERIFY_EXPLAIN} — transient tooling for interactive proof: when set, a *verified* implicit obligation
     *  additionally prints which authored {@code @Requires} clauses the proof actually leaned on (ablation read-out).
     *  Pure downstream read-out — never changes a verify/refute. {@code null} ⇒ off. */
    static final boolean EXPLAIN = System.getenv('VERIFY_EXPLAIN') != null

    /** {@code VERIFY_DUMP_SMT} — when set, every solver query is printed as a self-contained SMT-LIB2 benchmark you
     *  can pipe to any solver (cvc5 / z3 / yices) or inspect to debug the encoding. Pure output; no behaviour change. */
    static final boolean DUMP_SMT = System.getenv('VERIFY_DUMP_SMT') != null

    /** Print the load-bearing read-out for a discharged obligation (VERIFY_EXPLAIN). Each {@code facts} key is a
     *  pre-formatted label carrying its own kind ({@code @Requires …} authored clause, {@code @Invariant …} or
     *  {@code JVM bound …} structural fact); the value is whether dropping it breaks the proof. Authored clauses
     *  show both verdicts (the not-load-bearing ones are the hygiene signal); structural facts appear only when
     *  load-bearing (a *hidden dependency* worth surfacing — a non-load-bearing JVM bound is just noise you can't
     *  act on, so the map already omits it). A {@code null} / empty map means nothing was attributable. */
    static void emitExplain(String obligation, Map<String, Boolean> facts, boolean hadGap) {
        if (facts == null || facts.isEmpty()) {
            println(hadGap
                ? "  explain ✓ ${obligation} — no explanation (a precondition clause is outside the captured fragment)"
                : "  explain ✓ ${obligation} — discharged without an authored @Requires (an inline guard / invariant / path fact carries it)")
            return
        }
        println "  explain ✓ ${obligation}"
        facts.each { String label, Boolean lb ->
            if (!lb) println "      not load-bearing: ${label}"             // only authored clauses reach here
            else if (label.startsWith('@Requires')) println "      load-bearing:     ${label}"
            else println "      also leaned on:   ${label}"                 // a structural fact (invariant / JVM bound)
        }
        if (hadGap) println "      (note: a precondition clause is outside the captured fragment — not attributed)"
    }

    /** Render a reconstructed failing {@code invocation} as a repro test in the requested style. {@code exception}
     *  is the runtime exception the call throws, or {@code null} for a verify-only obligation (e.g. integer
     *  overflow, which wraps silently and throws nothing — so the repro is documentary, not a failing test). */
    static String formatRepro(String invocation, String exception, String name) {
        if (exception == null) {
            return "    repro: ${invocation}   // verify-only — throws no exception at runtime (it wraps, or reads null)".toString()
        }
        switch (REFUTATION_FORMAT) {
            case 'junit':
                return "    repro (JUnit):\n        @Test void ${name}() { assertThrows(${exception}.class, () -> ${invocation}); }".toString()
            case 'spock':
                return "    repro (Spock):\n        def '${name}'() { when: ${invocation}; then: thrown(${exception}) }".toString()
            default:   // 'assert' (and any other value) — the smallest runnable form
                return "    repro (assert): groovy.test.GroovyAssert.shouldFail(${exception}) { ${invocation} }".toString()
        }
    }

    static String formatPreconditionFailure(String calleeName,
                                            String contractText,
                                            CheckResult result) {
        StringBuilder sb = new StringBuilder()
        switch (result.status) {
            case CheckResult.Status.REFUTED:
                sb.append("Cannot prove precondition of ").append(calleeName)
                  .append(" at this call site")
                if (contractText) {
                    sb.append("\n    required: ").append(contractText)
                }
                appendModel(sb, result)
                break

            case CheckResult.Status.UNKNOWN:
                sb.append("Could not decide precondition of ").append(calleeName)
                  .append(" at this call site (solver: ").append(result.reason).append(")")
                if (contractText) {
                    sb.append("\n    required: ").append(contractText)
                }
                break

            default:
                // VERIFIED isn't a failure; this method shouldn't be called.
                sb.append("Precondition verified — no error to report")
        }
        sb.toString()
    }

    static String formatPostconditionFailure(String methodName,
                                             String contractText,
                                             CheckResult result) {
        StringBuilder sb = new StringBuilder()
        switch (result.status) {
            case CheckResult.Status.REFUTED:
                sb.append("Cannot prove postcondition of ").append(methodName)
                  .append(" holds on this return path")
                if (contractText) {
                    sb.append("\n    ensured: ").append(contractText)
                }
                appendModel(sb, result)
                break

            case CheckResult.Status.UNKNOWN:
                sb.append("Could not decide postcondition of ").append(methodName)
                  .append(" (solver: ").append(result.reason).append(")")
                if (contractText) {
                    sb.append("\n    ensured: ").append(contractText)
                }
                break

            default:
                sb.append("Postcondition verified — no error to report")
        }
        sb.toString()
    }

    /**
     * Phase 130 — a monoid/semigroup law a {@code @Reducer}/{@code @Associative} combiner *asserts* but that
     * groovy-verify could not prove. Derived automatically from the annotation + the combiner's equation, so the
     * wording names the law and the combiner rather than a synthetic method.
     */
    /** Phase 292 slice 2 — a literal burst past a stash bound; each policy's outcome as measured. */
    static String formatStashOverflow(String methodName, String actor, Object trigger, int cap, String policy,
                                      int line, int ordinal, int oldestLine) {
        String lit = trigger instanceof String ? "'${trigger}'" : String.valueOf(trigger)
        int m100 = ordinal % 100, m10 = ordinal % 10
        String nth = ordinal + (m100 >= 11 && m100 <= 13 ? 'th' : m10 == 1 ? 'st' : m10 == 2 ? 'nd' : m10 == 3 ? 'rd' : 'th')
        String outcome =
            policy == 'FAIL' ? "its stash() throws IllegalStateException (stash full), so the handler fails on it — a " +
                "sendAndGet reply is bound to that error and onError fires; the message is never processed" :
            policy == 'DROP_OLDEST' ? "stashing it evicts the OLDEST stashed message (line ${oldestLine}), whose " +
                "sendAndGet reply is failed with IllegalStateException; that message is never processed" :
            policy == 'REJECT' ? "it is rejected rather than stashed — its sendAndGet reply is failed with " +
                "IllegalStateException; the message is never processed" :
            "the StashOverflow.${policy} policy decides what is lost"
        ("Stash overflow in '${methodName}': actor '${actor}' stashes every message until ${lit}, and the send at line " +
            "${line} is the ${nth} stashed before it — past the stash bound of ${cap} with StashOverflow.${policy}: " +
            "${outcome}. Raise the bound above the burst, or send ${lit} sooner.").toString()
    }

    /** Phase 292 — stash conservation: an actor that stashes, none of whose behaviours ever calls unstashAll(). */
    static String formatStashNeverReplayed(String where, String actor, int stashLine) {
        ("Stashed messages are never replayed: actor '${actor}' in ${where} stashes (line ${stashLine}) but " +
            "none of its behaviours calls unstashAll(). A stashed message comes back only through unstashAll(), so it " +
            "never reaches a handler again, and at stop() it is rejected: a sendAndGet reply fails with " +
            "IllegalStateException, a send is discarded. Call ctx.unstashAll() on the phase transition that can " +
            "handle it, usually right after ctx.become(...)").toString()
    }

    /** Phase 297 — a phase the actor can be in when its own timer fires THROWS on the scheduled message. */
    static String formatTimerRejected(String where, String actor, String msg, boolean repeats, int line, String phase) {
        ("Scheduled message rejected by its own actor: '${actor}' in ${where} schedules '${msg}' for itself " +
            "(line ${line}${repeats ? ', repeating' : ''}), but a timer fires into whichever behaviour is current AT " +
            "THAT MOMENT, not the one that armed it — and phase '${phase}', reachable from there, throws on '${msg}'. " +
            "Arm the timeout in the phase that can handle it, give '${phase}' a branch for '${msg}', or hold the " +
            "Cancellable and cancel it on the transition — this one's is discarded.").toString()
    }

    /** Phase 297 — a repeating timer whose message a reachable phase stashes: the stash grows with the clock. */
    static String formatTimerStashUnbounded(String where, String actor, String msg, int line, String phase) {
        ("Unbounded stash from the actor's own timer: '${actor}' in ${where} repeats '${msg}' " +
            "(scheduleAtFixedRate, line ${line}) and phase '${phase}', reachable from there, stashes it. A repeat " +
            "goes on firing across every become, so this stash grows with elapsed time rather than with anything a " +
            "peer does — nothing has to happen for it to run out of heap (measured: 40 messages in 600ms for a 20ms " +
            "period). Handle '${msg}' in '${phase}', bound the stash with withStashBound, or keep the Cancellable " +
            "this one discards and cancel the repeat.").toString()
    }

    /** Phase 291 — {@code VERIFY_TRUST=deny}: a fact the compile assumed without proof, surfaced as an error. */
    static String formatTrustDenied(String fact) {
        "Trusted without proof (VERIFY_TRUST=deny): ${fact}. Prove it, or unset VERIFY_TRUST to accept it as an assumption.".toString()
    }

    /** Phase 291 — a {@code VERIFY_TRUST} value that does not parse: loud, since a typo must not read as "strict". */
    static String formatTrustSettingInvalid(String raw) {
        ("VERIFY_TRUST value '${raw}' is not recognised: expected report or deny, optionally narrowed to kinds " +
            "(deny:carrier) and combined with ';' (deny:carrier;report) — kinds: throwsif, spec, carrier").toString()
    }

    static String formatReducerLawFailure(String combinerName, String law, String lawText, CheckResult result) {
        formatReducerLawFailure('@Reducer', combinerName, law, lawText, result)
    }

    /** {@code kind} is {@code @Reducer} for an annotated method, {@code Monoid}/{@code Semigroup} for a carrier
     *  value built from a lambda (Phase 291). */
    static String formatReducerLawFailure(String kind, String combinerName, String law, String lawText, CheckResult result) {
        StringBuilder sb = new StringBuilder()
        switch (result.status) {
            case CheckResult.Status.REFUTED:
                sb.append("Cannot prove ").append(kind).append(' ').append(law).append(" for combiner ").append(combinerName)
                if (lawText) sb.append("\n    law: ").append(lawText)
                // a carrier value's lemma is synthetic end to end — its `fails on:` call would name no real method
                appendModel(sb, result, kind == '@Reducer')
                break
            case CheckResult.Status.UNKNOWN:
                sb.append("Could not decide ").append(kind).append(' ').append(law).append(" for combiner ").append(combinerName)
                  .append(" (solver: ").append(result.reason).append(")")
                if (lawText) sb.append("\n    law: ").append(lawText)
                break
            default:
                sb.append(kind).append(' ').append(law).append(" verified — no error to report")
        }
        sb.toString()
    }

    /**
     * Phase 136 — a monad/functor law a {@code @Monadic} carrier *asserts* but that groovy-verify could not
     * prove, derived automatically from the annotation. Names the law and the carrier.
     */
    static String formatMonadicLawFailure(String carrierName, String law, String lawText, CheckResult result) {
        StringBuilder sb = new StringBuilder()
        switch (result.status) {
            case CheckResult.Status.REFUTED:
                sb.append("Cannot prove @Monadic ").append(law).append(" for carrier ").append(carrierName)
                if (lawText) sb.append("\n    law: ").append(lawText)
                appendModel(sb, result)
                break
            case CheckResult.Status.UNKNOWN:
                sb.append("Could not decide @Monadic ").append(law).append(" for carrier ").append(carrierName)
                  .append(" (solver: ").append(result.reason).append(")")
                if (lawText) sb.append("\n    law: ").append(lawText)
                break
            default:
                sb.append("@Monadic ").append(law).append(" verified — no error to report")
        }
        sb.toString()
    }

    /** Phase 71 — a self-contradictory @Requires: it can never hold, so the contract is never checked. */
    static String formatVacuousPrecondition(String methodName, String requiresText) {
        StringBuilder sb = new StringBuilder()
        sb.append("Vacuous precondition of ").append(methodName)
          .append(" — its @Requires can never be satisfied, so the method's contract is never actually checked")
        if (requiresText) sb.append("\n    requires: ").append(requiresText)
        sb.toString()
    }

    /**
     * Phase 62 — the solver couldn't decide the postcondition, but bounded property-based testing of
     * the executable contract found a concrete input on which it fails. Reported as a genuine
     * refutation (with a runnable repro), distinguished from a proof by the "by testing" wording.
     */
    static String formatPostconditionRefutedByTesting(String methodName, String contractText, String failingCall) {
        StringBuilder sb = new StringBuilder()
        sb.append("Postcondition of ").append(methodName)
          .append(" fails (solver could not decide; counterexample found by bounded testing)")
        if (contractText) sb.append("\n    ensured: ").append(contractText)
        sb.append("\n    fails on: ").append(failingCall)
        sb.toString()
    }

    /** Phase 541 — a feasible exit path that doesn't meet a pack's exit obligation ({@code EncodingPack.exitObligation}). */
    static String formatExitObligationUnmet(String methodName, String owed, String pack, CheckResult result) {
        StringBuilder sb = new StringBuilder()
        switch (result.status) {
            case CheckResult.Status.REFUTED:
                sb.append(methodName).append(" may return without ").append(owed).append(" (").append(pack).append(" pack)")
                appendModel(sb, result)
                break
            case CheckResult.Status.UNKNOWN:
                sb.append("Could not decide whether ").append(methodName).append(" may return without ").append(owed)
                  .append(" (").append(pack).append(" pack; solver: ").append(result.reason).append(")")
                break
            default:
                sb.append("Exit obligation met — no error to report")
        }
        sb.toString()
    }

    static String formatClassInvariantViolation(String methodName,
                                                String invariantText,
                                                CheckResult result) {
        StringBuilder sb = new StringBuilder()
        switch (result.status) {
            case CheckResult.Status.REFUTED:
                sb.append("Cannot prove class invariant of ").append(methodName)
                  .append(" holds at method exit")
                if (invariantText) {
                    sb.append("\n    invariant: ").append(invariantText)
                }
                appendModel(sb, result)
                break

            case CheckResult.Status.UNKNOWN:
                sb.append("Could not decide class invariant of ").append(methodName)
                  .append(" (solver: ").append(result.reason).append(")")
                if (invariantText) {
                    sb.append("\n    invariant: ").append(invariantText)
                }
                break

            default:
                sb.append("Class invariant verified — no error to report")
        }
        sb.toString()
    }

    /** Phase 433 — an object parameter written through doesn't meet its class's invariant at the method's exit. */
    static String formatParamInvariantViolation(String methodName, String paramName, String className,
                                                String invariantText, CheckResult result) {
        StringBuilder sb = new StringBuilder()
        if (result.status == CheckResult.Status.UNKNOWN) {
            sb.append("Could not decide class invariant of ").append(className).append(" for '").append(paramName)
              .append("' at exit of ").append(methodName).append(" (solver: ").append(result.reason).append(")")
            if (invariantText) sb.append("\n    invariant: ").append(invariantText)
            return sb.toString()
        }
        sb.append("Cannot prove class invariant of ").append(className).append(" holds for '").append(paramName)
          .append("' at exit of ").append(methodName).append(", after a write through it")
        if (invariantText) sb.append("\n    invariant: ").append(invariantText)
        appendModel(sb, result)
        sb.toString()
    }

    static String formatClassInvariantSkipped(String methodName, String invariantText) {
        "Skipped class invariant for ${methodName} (invariant '${invariantText}' is outside fragment). " +
        "The clause is not assumed at entry nor proved at exit; other obligations on the method " +
        "still apply."
    }

    /** Phase 120 — a behavioral-subtyping (Liskov) violation: an override's contract is not substitutable for
     *  the method it overrides (a strengthened precondition or a weakened postcondition). */
    static String formatLspViolation(String methodName, String kind, String detail, CheckResult result) {
        StringBuilder sb = new StringBuilder()
        sb.append("Liskov substitution violation in override '").append(methodName)
          .append("': its ").append(kind).append(" is not behaviourally compatible with the overridden method")
        if (detail) sb.append("\n    rule: ").append(detail)
        appendModel(sb, result)
        sb.toString()
    }

    static String formatModifiesViolation(String methodName, String location, Collection<String> declared) {
        "Method '${methodName}' writes '${location}', which is not in its @Modifies clause ${new TreeSet<>(declared)}. " +
        "A method may modify only the locations it declares (@Modifies({ [] }) means none)."
    }

    /** Phase 348 — a declared frame the body's writes can't be checked against: loud, since callers trust it. The
     *  {@code offenders} are what the partial (assignment/mutator) visitor could still see outside the clause. */
    static String formatModifiesUnchecked(String methodName, String reason, Collection<String> declared, List<String> offenders) {
        StringBuilder sb = new StringBuilder()
        sb.append("Cannot check the @Modifies clause ${new TreeSet<>(declared)} of '${methodName}': its body's writes can't be bounded")
        if (reason) sb.append(" — ").append(reason)
        sb.append(". Callers trust the declared frame, so make the body one whose writes can be read off it " +
                  "(declare @Modifies on the callee it uses, or rewrite the construct).")
        if (offenders) {
            sb.append(" The partial check already sees it write ")
              .append(new TreeSet<>(offenders).collect { "'${it}'" }.join(', ')).append(', outside the clause.')
        }
        sb.toString()
    }

    // ---- Dimensional analysis (Phase 131) ----

    /** Phase 213 — an @ThrowsIf direction refuted, with the concrete witness input. */
    static String formatThrowsIfRefuted(String methodName, String detail, String cex) {
        "Cannot prove @ThrowsIf contract of ${methodName}: ${detail}" +
            (cex ? "\n    counterexample: ${cex}" : '')
    }

    /** Phase 213 — an @ThrowsIf contract outside the checkable fragment: loud skip. */
    static String formatThrowsIfSkipped(String methodName, String reason) {
        "Skipped @ThrowsIf verification for ${methodName} (${reason}). The contract is outside the " +
        "checked fragment (a condition over unmodified parameters; a body of guards, throws, and " +
        "returns). The method is allowed to proceed unchecked."
    }

    /** Phase 212 — a {@code shouldFail} claim refuted: the block provably does NOT behave as claimed. */
    static String formatShouldFailRefuted(String detail) {
        "Cannot prove shouldFail claim: ${detail}"
    }

    /** Phase 212 — a {@code shouldFail} block outside the closed-witness fragment: loud skip. */
    static String formatShouldFailSkipped(String reason) {
        "Skipped shouldFail claim (${reason}). The block is outside the closed-witness fragment " +
        "(a same-class call with constant arguments, or direct if/throw/return statements over " +
        "constants). The claim is allowed to proceed unchecked — groovy-test still checks it at runtime."
    }

    /** Phase 361 — why the encoder refused a read (keyed by the read's text, e.g. {@code b.n}), so a skip whose
     *  construct contains it can say why; reset per method by the checker. */
    static final ThreadLocal<Map<String, String>> READ_NOTES = ThreadLocal.withInitial { (Map<String, String>) new LinkedHashMap<String, String>() }

    static String withReadNote(String reason) {
        if (reason == null) return reason
        Map.Entry<String, String> n = READ_NOTES.get().entrySet().find { reason.contains(it.key) }
        n != null ? "${reason}: ${n.value}" : reason
    }

    static String formatPostconditionSkipped(String methodName, String reason) {
        reason = withReadNote(reason)
        "Skipped verification of postcondition for ${methodName} (${reason}). " +
        "The body uses a construct or value outside the verifier's supported " +
        "fragment (see FRAGMENT.md). The method is allowed to proceed unchecked."
    }

    /**
     * Phase 452 — the postcondition skipped at a recursive call, the method having no @Decreases: the generic skip blamed
     * the return expression ("outside fragment"), which was fine — the missing measure was the reason.
     */
    static String formatRecursionNeedsDecreases(String methodName) {
        "Skipped verification of postcondition for ${methodName} (it calls itself, and a recursive call's @Ensures is " +
        "assumed only when a @Decreases measure shows the recursion ends). Add one: an int expression over the " +
        "parameters that each recursive call makes smaller and that never goes below zero, such as " +
        "@Decreases({ n }) for a call on n - 1. The method is allowed to proceed unchecked."
    }

    // ---- Parallel interference (Phase 240) ----

    /**
     * Phase 240 — the PAR disjointness side condition refuted: an async task and a concurrent
     * accessor touch the same captured state inside the task's fork-to-join window, so the value
     * the task computes is not sequentially determined. This is a genuine race in the code (the
     * RacyGather shape), not a modelling limit — which is why it is an error, not a skip: without
     * the check the safe-value model would resolve the task's reads against whichever binding is
     * in scope at the read-out site and *prove* a scheduler-dependent value.
     */
    static String formatParInterference(String methodName, String var, String detail) {
        "Parallel interference in '${methodName}': ${detail}. Between its fork and its join an " +
        "async task runs concurrently with the enclosing body, so '${var}' may be observed in " +
        "either state and the task's value is not sequentially determined. Keep the captured " +
        "state disjoint (move the conflicting access before the fork or after the join), or " +
        "declare the interference discipline with @Rely/@Guarantee/@UnderRely."
    }

    // ---- Channel linearity (Phase 241) ----

    /**
     * Phase 241 — the point-to-point channel discipline refuted: two concurrent processes on the
     * same channel end (send/send or receive/receive), a send into a pipeline-derived channel, or
     * a subscriber joining a broadcast while a sender is live. An error, not a skip: the conflict
     * is a race in the code — without the check, the one-element scalar model proved a
     * scheduler-dependent value (flatten-order for racing senders, duplicate delivery for racing
     * receivers).
     */
    static String formatChannelLinearity(String methodName, String chan, String detail) {
        "Channel linearity violation in '${methodName}': ${detail}. A point-to-point channel has " +
        "one live process per end — one sender, one receiver (FIFO per-element reasoning depends " +
        "on it). Make the conflicting uses sequential, give each producer its own channel, or use " +
        "a BroadcastChannel (subscribing before any sender starts) for one-to-many delivery."
    }

    /** Phase 241/247 — a channel used beyond the bounded-FIFO model: a loud skip, with the channel
     *  and the reason named (the rewrite would otherwise prove an order- or count-dependent value). */
    static String formatChannelModelSkipped(String methodName, String chan, String reason) {
        "Skipped channel verification for ${methodName} (channel '${chan}' ${reason}). The channel " +
        "model carries a bounded FIFO per channel — a statically known sequence of one-shot sends " +
        "from one process, matched in order by one-shot receives (or one drain / pipeline stage) " +
        "from one process. The method is allowed to proceed unchecked."
    }

    // ---- Selection starvation (Phase 256) ----

    /** Phase 256 — under ChannelSelect's priority (the lowest ready index wins), a branch behind an always-ready
     *  one may never be taken: a liveness hazard, named. */
    static String formatSelectionStarvation(String methodName, String starved, String ahead, int altLine, int producerLine) {
        formatSelectionStarvation(methodName, starved, ahead, altLine, producerLine, false)
    }

    /** Phase 257 — {@code freshFair}: the ALT is `fair()` but on a fresh instance each iteration, so the rotation
     *  state is lost and the policy is priority in effect. */
    static String formatSelectionStarvation(String methodName, String starved, String ahead, int altLine, int producerLine, boolean freshFair) {
        "Selection starvation hazard in '${methodName}': branch '${starved}' of the ALT at line ${altLine} may starve — " +
        "branch '${ahead}' precedes it and its producer (the while (true) at line ${producerLine}) never blocks, so it is " +
        "always ready, and " + (freshFair ?
            "fair() on a fresh ChannelSelect instance each iteration keeps no rotation state, so the lowest ready index is taken every time. Hoist the instance before the loop (val alt = ChannelSelect.from(…).fair()) and reuse it." :
            "ChannelSelect takes the lowest ready index. Put the branch that must not starve first, bound the producer, or select with a held fair() instance (Groovy 6.0.0-beta-4+, GROOVY-12320) for a rotating priority.")
    }

    // ---- Channel contracts (Phase 242) ----

    /** Phase 242 — a channel element constraint outside the checkable vocabulary: loud skip, so the
     *  author knows it is neither checked at sends nor assumed at receives. */
    static String formatChannelConstraintSkipped(String methodName, String chan, String annotation) {
        "Skipped channel-contract constraint ${annotation} on '${chan}' in ${methodName}. The channel " +
        "contract fragment is numeric bounds on an int/long element (@Positive, @PositiveOrZero, " +
        "@Negative, @NegativeOrZero, @Min, @Max; @NotNull is a no-op there). This constraint is " +
        "neither checked at sends nor assumed at receives."
    }

    // ---- Network well-formedness (Phase 243) ----

    /**
     * Phase 243 — the wait-for order of a one-shot channel network is not well-founded: a circular
     * wait among receives, sends, and joins (a guaranteed deadlock at this action grain), or a
     * receive no send can ever satisfy. The same well-foundedness argument as @Decreases and the
     * dining-philosophers resource hierarchy, applied to the network's blocking structure.
     */
    static String formatNetworkDeadlock(String methodName, String detail) {
        formatNetworkDeadlock(methodName, detail, false)
    }

    /**
     * Phase 272 — the remedy has to match the knot. For the buffered cases the cure is to get a send in
     * front of a blocking receive; for a RENDEZVOUS send-send cycle that advice is exactly backwards (both
     * processes already write first — that IS the bug), so the rendezvous form names the real fixes.
     */
    /**
     * Phase 285 — the mistake a shared reply end invites, and the one the books leave implicit: relating
     * what you took from it to what you sent. With many readers competing, any client may take any reply.
     */
    static String formatSharedReplyCorrelation(String methodName, String reply, String chan, String sent) {
        "Correlated claim on a shared reply end in '${methodName}': this assertion relates '${reply}', taken " +
        "from '${chan}' — whose receive end is declared @SharedReceive — to '${sent}', which this same " +
        "process sent. With a shared reply end every client competes for every reply, so nothing ties the " +
        "value you received to the request you sent; the claim can hold only by luck. Give each client its " +
        "own reply channel (the request-reply shape this gallery certifies), or carry a client id in the " +
        "message and have the client check it before believing the answer."
    }

    /**
     * Phase 282 — CREW: a write under the READ lock. `@WithReadLock` exists to let several threads read at
     * once, so a write taken under it races every concurrent reader — the one mistake the concurrent-read /
     * exclusive-write discipline is there to prevent, and the one the annotation cannot prevent by itself.
     */
    static String formatReadLockWrite(String methodName, String field) {
        "Write under a read lock in '${methodName}': it assigns the field '${field}' while holding only " +
        "@WithReadLock, which by design lets other threads read concurrently — so this write races every " +
        "one of them. Concurrent-read / exclusive-write means writes take @WithWriteLock; move the " +
        "assignment into a @WithWriteLock method, or make this one @WithWriteLock if it is really a writer."
    }

    /** Phase 282 — CREW read and write halves taken on DIFFERENT locks: no mutual exclusion between them. */
    static String formatLockFieldMismatch(String className, String readLock, String writeLock) {
        "Read and write locks differ in '${className}': @WithReadLock uses '${readLock}' and @WithWriteLock " +
        "uses '${writeLock}', so a reader and a writer hold unrelated locks and exclude nothing. Concurrent-" +
        "read / exclusive-write needs BOTH halves on one ReentrantReadWriteLock — name the same field in " +
        "both annotations, or leave both unnamed to share the generated one."
    }

    /** Phase 278 — a process that gave up its party and then used the barrier anyway. */
    static String formatBarrierResigned(String methodName, String barrier, String op, int line) {
        String what = op == 'sync' ? 'syncs on' : 'resigns from'
        "Barrier discipline violated in '${methodName}': this process ${what} '${barrier}' (line ${line}) " +
        "after having resigned from it, and it has no party to arrive with — the runtime raises rather " +
        "than waiting. A resigned process must register() again before it syncs; the enroll / sync / " +
        "resign pairing is what keeps a party out of the rounds it is not taking part in."
    }

    /** Phase 278 — enrolment that moves at runtime: the party set of a round is not static, so the count
     *  and deadlock-freedom claims are withheld rather than made on the constructor's number. */
    static String formatBarrierDynamic(String methodName, String barrier) {
        "Skipped barrier certificate for '${barrier}' in ${methodName} (its enrolment changes at runtime: " +
        "register() / arriveAndDeregister()). The party set of a round is then a runtime value, so neither " +
        "the party count nor deadlock-freedom is certified for this barrier. The enrolment DISCIPLINE — no " +
        "sync by a process that has resigned — is still checked."
    }

    /**
     * Phase 283 — a knot closed by a barrier AND a channel together, which is the shape a real barrier
     * network deadlocks in: the parties agree on a phase while also exchanging messages, and the two
     * orderings disagree. Named separately because neither single-medium remedy is the whole answer.
     */
    static String formatMixedDeadlock(String methodName, String detail) {
        "Process-network deadlock in '${methodName}': ${detail}. A barrier releases only when every party " +
        "has arrived, so a process waiting on a message before it syncs holds the whole phase up — and the " +
        "process that would send that message is itself waiting for the phase. Put the communication and " +
        "the synchronisation in the same order in every party: sync then exchange, or exchange then sync, " +
        "but not one of each."
    }

    /** Phase 277 — a barrier knot: the remedy is an ordering one, not a channel one. */
    static String formatBarrierDeadlock(String methodName, String detail) {
        "Process-network deadlock in '${methodName}': ${detail}. A barrier releases only when every party " +
        "has arrived, so two processes that sync the same barriers in different orders each wait for the " +
        "other to reach the one it is holding. Sync the barriers in the same order in every process, or " +
        "use one barrier where the phases really are one phase."
    }

    static String formatNetworkDeadlock(String methodName, String detail, boolean rendezvous) {
        "Process-network deadlock in '${methodName}': ${detail}. A one-shot channel network is " +
        "deadlock-free exactly when its wait-for order is well-founded; this one blocks forever. " +
        (rendezvous
            ? "On a rendezvous channel (created with capacity 0) a send blocks until its receive, so two " +
              "processes that both write before they read wait on each other. Let one side receive before " +
              "it sends, give the channel a buffer, or break the cycle in the client-server graph — a " +
              "server must not be a client of a server that is its own client."
            : "Move the send before the blocking receive, fork the producer before awaiting its " +
              "consumer, or let a concurrent task serve the channel.")
    }

    /**
     * Phase 277 — a barrier no one can pass: fewer processes arrive at it than it was constructed for, so
     * it never advances and every party that did arrive waits forever. The static half of JCSP's enrolment
     * discipline (`java.util.concurrent.Phaser` being that Barrier under another name).
     */
    /** Phase 314 — a barrier / channel a parallel-collection callback blocks on (GROOVY-12457). */
    static String formatParallelCallbackSkipped(String methodName, String medium, boolean barrier, String op,
                                                int line, String via, int viaLine) {
        String what = barrier ? "barrier certificate for '${medium}'" : "network well-formedness check for '${medium}'"
        String use = op == 'iterate' ? 'its iteration' : "its ${op}()"
        String where = viaLine == line ? "${via} on the same line" : "${via} at line ${viaLine}"
        "Skipped ${what} in ${methodName} (${use} at line ${line} is inside ${where}). " +
        "Parallel-collection callbacks run as tasks on a ForkJoin pool, not as processes of their own: how many " +
        "run at once depends on the pool's size and the element count, and a callback that blocks can hold its " +
        "worker while the sibling it waits for stays queued (GROOVY-12457). The call also blocks its caller " +
        "until every callback has returned. Neither deadlock-freedom nor ${barrier ? 'the party count' : 'liveness'} " +
        "is certified. For callbacks that wait on each other, fork them as processes with async { }, or run the " +
        "call inside ParallelScope.withPool(n) with n at least the number of concurrent blockers."
    }

    static String formatBarrierParties(String methodName, String barrier, int declared, int arriving) {
        "Barrier '${barrier}' in '${methodName}' can never advance: it is constructed for ${declared} " +
        "part${declared == 1 ? 'y' : 'ies'} but only ${arriving} process${arriving == 1 ? '' : 'es'} " +
        "arrive${arriving == 1 ? 's' : ''} at it. A barrier releases when every enrolled party has " +
        "arrived, so the ones that do arrive block forever. Construct it for the number of processes that " +
        "sync on it, or have the missing parties arrive (register()/arriveAndDeregister() adjust the " +
        "count at runtime, which this certificate does not model)."
    }

    /** Phase 315 — a barrier op that may run zero times or many: the per-process count is unknown. */
    static String formatBarrierNotOneShot(String methodName, String barrier, String op, int line) {
        "Skipped barrier certificate for '${barrier}' in ${methodName} (its ${op}() at line ${line} is not " +
        "one-shot — inside an if / loop / catch / closure). The certificate counts each process's syncs, and " +
        "every round needs every party, so a sync that may run zero times or many leaves the count unknown: " +
        "neither the party count nor deadlock-freedom is certified for this method's network."
    }

    /** Phase 315 — more syncing processes than parties: who meets in which round is decided at runtime. */
    static String formatBarrierSurplus(String methodName, String barrier, int declared, int syncing) {
        "Skipped barrier certificate for '${barrier}' in ${methodName} (${syncing} processes sync on it, but it " +
        "is constructed for ${declared} part${declared == 1 ? 'y' : 'ies'}). A round releases as soon as " +
        "${declared} have arrived, so which processes meet in which round is decided at runtime, and one may be " +
        "left waiting with no partner still to come. Neither the party count nor deadlock-freedom is certified " +
        "for this method's network. Construct the barrier for every process that syncs on it."
    }

    /** Phase 315 — one-shot arrivals that are not a whole number of rounds: the last round never fills. */
    static String formatBarrierArrivals(String methodName, String barrier, int parties, int syncing, int arrivals) {
        "Barrier '${barrier}' in '${methodName}' always leaves a process waiting: it is constructed for ${parties} " +
        "part${parties == 1 ? 'y' : 'ies'}, and the ${syncing} processes that sync on it arrive ${arrivals} times " +
        "in all — not a whole number of rounds of ${parties}, so whatever the schedule, the last round never " +
        "fills. Construct the barrier for every process that syncs on it."
    }

    /** Phase 315 — exactly N processes with unequal sync counts: the round after the fewest never fills. */
    static String formatBarrierRoundShort(String methodName, String barrier, int parties, String more, int moreCount,
                                          String fewer, int fewerCount, int line) {
        "Barrier '${barrier}' in '${methodName}' can never complete round ${fewerCount + 1}: its ${parties} " +
        "part${parties == 1 ? 'y is' : 'ies are'} the ${parties} process${parties == 1 ? '' : 'es'} that sync on it, " +
        "and ${more} syncs ${moreCount} time${moreCount == 1 ? '' : 's'} but ${fewer} only ${fewerCount}. A " +
        "process that has finished never arrives again (finishing does not deregister it), so the sync at line " +
        "${line} waits forever. Give every process the same number of syncs, or have the one that finishes " +
        "early resign with arriveAndDeregister()."
    }

    /** Phase 289 — a burst into a bounded BLOCK mailbox whose handler cannot drain: a wait-for cycle. */
    static String formatActorMailboxDeadlock(String methodName, String actor, int capacity, int sendLine,
                                             int nth, String gate, int waitLine, int feedLine) {
        "Actor mailbox deadlock in '${methodName}': the send to '${actor}' (line ${sendLine}) is the " +
        "${nth}${nth % 10 == 1 && nth != 11 ? 'st' : nth % 10 == 2 && nth != 12 ? 'nd' : nth % 10 == 3 && nth != 13 ? 'rd' : 'th'} " +
        "to a mailbox bounded at ${capacity} with Overflow.BLOCK — one message is being handled and " +
        "${capacity} wait${capacity == 1 ? 's' : ''} behind it, so this send parks the sending thread until " +
        "the handler takes another. The handler cannot: it is waiting for the receive on '${gate}' " +
        "(line ${waitLine}), which this method sends only at line ${feedLine}, after the send that blocks. " +
        "Unlike a buffered AsyncChannel — where a send is queued and never blocks whatever the capacity — a " +
        "BLOCK mailbox makes the sender wait, so filling one before feeding its handler is a circular wait. " +
        "Feed '${gate}' before the burst, raise the bound above the burst, or choose a non-blocking overflow " +
        "policy and handle the loss."
    }

    /** Phase 289 — a claim on a reply that the overflow policy may have thrown away. */
    static String formatActorMailboxLossy(String methodName, String actor, int capacity, String policy,
                                          int sendLine, String replyVar) {
        "Reply from a full bounded mailbox in '${methodName}': '${replyVar}' is the Awaitable of a " +
        "sendAndGet to '${actor}' (line ${sendLine}) whose mailbox is bounded at ${capacity} with " +
        "Overflow.${policy}, and this send is past that bound. Under ${policy} the message is " +
        (policy == 'FAIL' ? 'rejected at the sender' : 'dropped silently') + ", and the reply is completed " +
        "with an IllegalStateException rather than a value — so the caller is not stranded, but nothing " +
        "ties this Awaitable to an answer, and a claim about its value can hold only by luck. Await it " +
        "defensively, keep the burst within the bound, or use Overflow.BLOCK so the send waits instead of " +
        "being discarded."
    }

    /** Phase 289 — a bounded mailbox the model cannot read: loud skip, no claim either way. */
    /** Phase 300 — a field-held actor outlives the call, so this method's sends are not the whole count. */
    static String formatActorSendsNotWhole(String methodName, String actor, String why) {
        ("Skipped actor send certificate for '${actor}' in ${methodName} (${why}). An actor held in a field " +
            "outlives the call, so a bound is only checkable against this method's sends when nothing else can " +
            "add to them or drain them: make the field private and send to it from one method, or move the actor " +
            "into the method that bursts.").toString()
    }

    static String formatActorMailboxSkipped(String methodName, String actor, String why) {
        "Skipped actor mailbox certificate for '${actor}' in ${methodName} (${why}). The mailbox model " +
        "needs a literal capacity and a literal ActorOptions.Overflow constant to say whether a send " +
        "blocks; without them neither deadlock-freedom nor loss is certified for this actor."
    }

    /** Phase 243 — the network is outside the certificate's scope: loud skip, no claim either way. */
    /** Phase 266 — the @DeliveredWithin(n, from, to) multi-hop bound claim. */
    static String formatDeliveredWithin(String methodName, String detail) {
        "Cannot certify @DeliveredWithin in ${methodName}: ${detail}. @DeliveredWithin(value = n, from = 'c', " +
        "to = 'd') claims the pipeline's SERVICE bound: once an element is next in line at every hop, it travels " +
        "from c to d within n service steps — one per plain stage, the branch count per held fair() ALT " +
        "(Phase 265's arithmetic). Queueing behind earlier elements is not part of the claim."
    }

    /** Phase 265 — the @ServedWithin(n) bound claim, refuted with the selection policy's own reason. */
    static String formatServedWithin(String methodName, String detail) {
        "Cannot certify @ServedWithin in ${methodName}: ${detail}. @ServedWithin(n) claims every ready branch " +
        "of the method's ALT is served within n selects — starvation-freedom in the large, the quantitative half " +
        "of the 'eventually' that weak fairness gives. Only a rotation gives a bound: a HELD fair() select over " +
        "k branches takes every ready branch within k selects (Groovy 6.0.0-beta-4+, GROOVY-12320)."
    }

    /** Phase 263 — a process does not follow its role's projection of the method's @Protocol. */
    static String formatProtocolViolation(String methodName, String role, String detail) {
        "Protocol violation in ${methodName}${role == null ? '' : " (role '" + role + "')"}: ${detail}. The @Protocol is the " +
        "global type of the method's channel network; each process — the main body, each async arm — is bound to a role " +
        "by the channel ends it uses and must follow the role's projection in order, from its first channel op to its last."
    }

    /** Phase 263 — the @Protocol itself cannot be read or projected. */
    static String formatProtocolSkipped(String methodName, String reason) {
        "Skipped protocol check for ${methodName} (${reason}). A @Protocol is a sequence of `label: from -> to` messages " +
        "(the label is the channel), `loop { … }`, `choice at role { … } or { … }` (every branch beginning with a " +
        "message from that role, and told apart by the others through their first message to them), and " +
        "`par { … } and { … }` (independent sub-sessions, channels disjoint, interleaved)."
    }

    /** Phase 259 — a verification ghost (`c.taken`) used where it names nothing. */
    static String formatGhostMisuse(String ghost, String reason) {
        "Verification ghost '${ghost}' names nothing here: ${reason}. `c.taken` is the list of elements the " +
        "enclosing loop has taken from channel c so far — a stream it receives from a cycle partner, or a " +
        "branch of its ALT — and `c.sent` the list its process has sent on a stream it produces, for that " +
        "loop's @Invariant."
    }

    static String formatNetworkSkipped(String methodName, String reason) {
        "Skipped network well-formedness check for ${methodName} (${reason}). The deadlock-freedom " +
        "certificate covers one-shot networks of unconditional sends and receives on local " +
        "channels; outside that the network is neither certified nor refuted."
    }

    // ---- Information flow (Phase L1) ----

    /**
     * A noninterference (no-leak) refutation: the security level of a returned value exceeds the result's
     * declared classification, so high information could flow to a low observer. The obligation is the lattice
     * order {@code leq(ΓE(return), L(result))}.
     */
    static String formatInformationLeak(String methodName, String returnText, String outLevel,
                                        CheckResult result) {
        implicit("Possible information leak: '${returnText}' may carry data above the result's '${outLevel}' classification",
            "leq(level(${returnText}), ${outLevel})",
            "Could not decide information-flow obligation for ${methodName}", result)
    }

    /**
     * An interprocedural noninterference refutation: an argument's security level exceeds the classification of
     * the sink parameter it flows into. The "a secret reaches a public sink (a query/log/response argument)" shape.
     */
    static String formatSinkLeak(String methodName, String argText, String callee, String paramName,
                                 String paramLevel, CheckResult result) {
        implicit("Possible information leak: '${argText}' may carry data above the '${paramLevel}' classification of parameter '${paramName}' of ${callee}",
            "leq(level(${argText}), ${paramLevel})",
            "Could not decide information-flow obligation for ${methodName}", result)
    }

    /**
     * A §III-A secure-update refutation: assigning a control variable would leave a variable it controls holding
     * data above its new, lower classification — "flip the flag public while it still holds a secret".
     */
    static String formatSecureUpdate(String methodName, String controlVar, String controlled, CheckResult result) {
        implicit("Possible information leak: updating control variable '${controlVar}' would leave '${controlled}' holding data above its new classification",
            "leq(level(${controlled}), L(${controlled})[${controlVar} := …])",
            "Could not decide secure-update obligation for ${methodName}", result)
    }

    /**
     * A rely/guarantee compatibility lemma that does not hold — the {@code @Rely}/{@code @Guarantee} conditions
     * are not well-formed or not compatible (so the per-thread proofs would not compose, Smith §IV).
     */
    static String formatRelyGuaranteeFailure(String law, CheckResult result) {
        implicit("Rely/guarantee compatibility does not hold: ${law}",
            law,
            "Could not decide rely/guarantee compatibility: ${law}", result)
    }

    // ---- Guarantee conformance (Phase 244) ----

    /**
     * Phase 244 — a body method does not honour the guarantee it declares: the method's own-step
     * transition (env step excluded) violates the {@code @Guarantee(role)} predicate. This is the
     * obligation that makes the peers' rely assumptions justified — the §VII lemma chain closes
     * only if each thread actually does what its guarantee says.
     */
    static String formatGuaranteeConformanceFailure(String methodName, String predName, String role,
                                                    CheckResult result) {
        implicit("Guarantee conformance does not hold: '${methodName}' violates its declared " +
                 "guarantee '${predName}' (${role})",
            "${predName}(old-state, new-state) at every exit of ${methodName}",
            "Could not decide guarantee conformance of '${methodName}' against '${predName}' (${role})",
            result)
    }

    /** Phase 244 — a conformance declaration outside the checkable shape: loud skip. */
    static String formatGuaranteeConformanceSkipped(String methodName, String reason) {
        "Skipped guarantee-conformance check for ${methodName} (${reason}). A checkable declaration " +
        "is @Guarantee('Role') on an instance method of a class whose @Guarantee('Role') predicate's " +
        "post-state parameters name its fields. The declaration is neither checked nor assumed."
    }

    /** Phase 244 — a rely assumed via @UnderRely with no peer @Guarantee predicate to justify it. */
    static String formatUnbackedRely(String className, String relyName, String role, String methodName) {
        "Unbacked rely in '${className}': '${methodName}' assumes the rely '${relyName}' (${role}) " +
        "via @UnderRely, but no other role declares a @Guarantee predicate — nothing in the class " +
        "justifies the assumption. Declare the peer's @Guarantee: the existing lemmas then check it " +
        "implies this rely, and @Guarantee-annotated methods are checked to honour it."
    }

    /** An information-flow obligation the verifier cannot model (unlabelled source, no lattice, …) — skipped loudly. */
    static String formatLeakSkipped(String methodName, String reason) {
        "Skipped information-flow check for ${methodName} (${reason}). " +
        "The source draws on a value or construct outside the supported fragment " +
        "(labelled parameters, straight-line returns over a same-class security lattice). " +
        "The method is allowed to proceed unchecked."
    }

    static String formatSkipped(String calleeName, String reason) {
        "Skipped verification of precondition for ${calleeName} (${reason}). " +
        "The contract or one of the actual arguments is outside the verifier's " +
        "supported fragment (see FRAGMENT.md). The call is allowed to proceed unchecked."
    }

    // ---- User assertions (Dafny-style compile-time `assert`) ----

    /** A user {@code assert P} the verifier could not prove holds at that point (or refuted with a counterexample). */
    static String formatAssertion(String assertText, CheckResult result) {
        formatAssertion(assertText, result, false)
    }

    /**
     * As above; when {@code suggestRequires} (the assertion is over a method parameter — usually a caller
     * precondition written as a runtime check), append a hint to lift it to {@code @Requires}, which documents
     * it and is discharged at every call site.
     */
    static String formatAssertion(String assertText, CheckResult result, boolean suggestRequires) {
        StringBuilder sb = new StringBuilder()
        switch (result.status) {
            case CheckResult.Status.REFUTED:
                sb.append("Assertion may not hold: ").append(assertText)
                appendModel(sb, result)               // the head already names the predicate — no redundant obligation line
                break
            case CheckResult.Status.UNKNOWN:
                sb.append("Could not decide assertion: ").append(assertText)
                  .append(" (solver: ").append(result.reason).append(")")
                break
            default:
                return "Verified — no error to report"
        }
        if (suggestRequires) {
            sb.append("\n    hint: if this is a caller precondition, declare it as ")
              .append("@Requires({ ").append(assertText).append(" }) — it is then documented and checked at every call site.")
        }
        sb.toString()
    }

    // ---- Implicit safety obligations (array bounds, division, null deref) ----

    /** Phase 527/528 — a contract's own evaluation would throw where it is reached: a primitive array's
     *  {@code max()}/{@code min()} on an empty array, an array's subscript out of bounds, a division by zero. */
    static String formatContractMayThrow(String what, String methodName, String siteText, String why, String obligation,
                                         CheckResult result) {
        implicit("The ${what} of ${methodName} may throw rather than hold or fail: ${why}",
            obligation,
            "Could not decide whether ${siteText} in the ${what} of ${methodName} can be evaluated without throwing", result)
    }

    static String formatIndexBounds(String indexText, String sizeTerm, CheckResult result, boolean listSubscript = false,
                                    boolean insert = false) {
        // Refuted heads mirror the exception a developer would actually hit (Phase 9). The general
        // IndexOutOfBoundsException covers both arrays (AIOOBE) and lists without inferring which.
        // Phase 369 — but a LIST subscript `xs[i]` doesn't throw past the end: it reads null there (and a negative
        // index counts from the end), which the verifier doesn't model, so the head says what would happen
        String head = listSubscript ?
            "List index may be outside [0, size): there the subscript reads null (or, when negative, counts from the end) rather than throwing, which the verifier doesn't model" :
            "Possible IndexOutOfBoundsException: index may be out of bounds"
        implicit(head,
            "0 <= ${indexText} && ${indexText} ${insert ? '<=' : '<'} ${sizeTerm}",   // Phase 499 — an insertion's may be the end
            "Could not decide array index bounds", result)
    }

    /** Phase 410 — {@code t} as an operand in an obligation: parenthesised unless it reads as one already (a name, a
     *  number, a call or index on one — `a.intdiv(b)`, `a[0]` — `-` before any of these, or text that is one
     *  bracketed group), so `(low + high)` isn't shown as `((low + high))`, nor `n` as `(n)`. */
    static String operand(String t) {
        String s = t?.trim()
        if (!s) return "(${t})"
        String u = s.startsWith('-') ? s.substring(1) : s
        def head = u =~ /^[\w.$]+/
        String rest = head.find() ? u.substring(head.end()) : u
        if (rest.isEmpty() || oneGroup(rest)) return s
        "(${s})"
    }

    /** Phase 412 — {@code t} without the one pair of brackets the AST's text puts round an operation:
     *  `(h.arr != null)` is shown `h.arr != null` */
    static String ungrouped(String t) {
        String s = t?.trim()
        s != null && s.startsWith('(') && oneGroup(s) ? s.substring(1, s.length() - 1) : t
    }

    /** true when {@code s} is one bracketed group: its opening `(` or `[` closes at its last character */
    private static boolean oneGroup(String s) {
        if (!s.startsWith('(') && !s.startsWith('[')) return false
        int depth = 0
        for (int i = 0; i < s.length(); i++) {
            char c = s.charAt(i)
            if (c == '(' as char || c == '[' as char) depth++
            else if (c == ')' as char || c == ']' as char) { depth--; if (depth == 0 && i < s.length() - 1) return false }
        }
        depth == 0
    }

    static String formatDivisionByZero(String divisorText, CheckResult result) {
        implicit("Possible ArithmeticException: Division by zero",
            "${operand(divisorText)} != 0",
            "Could not decide divisor non-zero", result)
    }

    static String formatModulusNotPositive(String divisorText, CheckResult result) {
        // Groovy's a.mod(b) delegates to BigInteger.mod, which requires a positive modulus.
        implicit("Possible ArithmeticException: BigInteger: modulus not positive",
            "${operand(divisorText)} > 0",
            "Could not decide modulus positive", result)
    }

    /** Phase 370 — a spec'd call whose @ThrowsIf condition may hold: it throws there. */
    static String formatSpecThrow(String exception, String call, String condText, String obligation, CheckResult result) {
        implicit("Possible ${exception}: ${call} throws when ${condText}",
            obligation, "Could not decide ${call} returns normally", result)
    }

    static String formatNumberFormat(String argText, CheckResult result) {
        // Integer.parseInt(s) throws NumberFormatException unless s is a valid integer numeral.
        implicit("Possible NumberFormatException: not a valid integer",
            "${argText} is a valid integer numeral",
            "Could not decide parse-input well-formed", result)
    }

    static String formatNullDereference(String receiver, String method, CheckResult result) {
        // Groovy's own NPE message for a null receiver: "Cannot invoke method size() on null object".
        String invoked = method ? "method ${method}()" : "a method"
        implicit("Possible NullPointerException: Cannot invoke ${invoked} on null object",
            "${receiver} != null",
            "Could not decide receiver non-null", result)
    }

    /** Phase 422 — a safe call's null value used where a null throws (`xs?.size() + 1`: "Cannot execute null+1"). */
    static String formatNullSafeUse(String receiver, String callText, CheckResult result) {
        implicit("Possible NullPointerException: ${callText} is null when ${receiver} is, and a null throws where it's used",
            "${receiver} != null",
            "Could not decide receiver non-null", result)
    }

    /** Phase 486 — a map's value unboxed where it's used (`m.get('x') + 1`, `int v = m['x']`), null for a missing key or a
     *  null put (Phase 488 — or a list's null element, {@code why}): what that null throws there */
    static String formatNullUnboxed(String read, String exception, String how, CheckResult result,
                                    String why = 'for a missing key or a null value') {
        implicit("Possible ${exception}: ${read} is null ${why}, and ${how}",
            "${read} != null",
            "Could not decide value non-null", result)
    }

    /** Phase 415 — Groovy's message for a property read on null: "Cannot get property 'length' on null object". */
    static String formatNullPropertyRead(String receiver, String property, CheckResult result, boolean set = false) {
        implicit("Possible NullPointerException: Cannot ${set ? 'set' : 'get'} property '${property}' on null object",
            "${receiver} != null",
            "Could not decide receiver non-null", result)
    }

    /**
     * Phase 44 — refuted-overflow head mirrors the Java exception a developer would see if they
     * had a runtime overflow check (e.g. via {@code Math.addExact}/{@code multiplyExact}). The
     * obligation echoes the {@code INT_MIN..INT_MAX} range the result must satisfy.
     */
    static String formatOverflow(String exprText, String op, int width, CheckResult result) {
        String kindWord =
            (op == '+')   ? "addition" :
            (op == '-')   ? "subtraction" :
            (op == '*')   ? "multiplication" :
            (op == 'neg') ? "negation" :
            (op == 'div') ? "division" :
            (op == 'shl') ? "left shift" :                                         // Phase 368
            op?.startsWith('narrow:') ? "narrowing cast to ${op.substring(7)}" :     // Phase 368
                            "arithmetic"
        // Phase 44c — the bound follows the operation's promoted width (32-bit int, 64-bit long).
        String typeName = width == 64 ? 'Long' : 'Integer'
        if (op?.startsWith('narrow:')) {
            String to = op.substring(7)
            typeName = to in ['int', 'Integer'] ? 'Integer' : to in ['short', 'Short'] ? 'Short' : to in ['byte', 'Byte'] ? 'Byte' : 'Character'
            exprText = exprText.replaceFirst(/^\(\w+\)\s*/, '')   // the cast's operand is what must fit
        }
        // Phase 410 — the AST's text already brackets an operation (`(low + high)`) and a negation's operand
        // (`-(n)`): show each as written, `(low + high)` and `-n`, not `((low + high))` and `(-(n))`
        def neg = exprText =~ /^-\((.*)\)$/
        if (op == 'neg' && neg.matches() && operand((String) neg.group(1)) == neg.group(1)) exprText = '-' + neg.group(1)
        String e = operand(exprText)
        // Division's failure case is the specific pair MIN_VALUE / -1, not a general result-out-of-range —
        // phrase the obligation accordingly so the diagnostic reads true.
        String obligation = (op == 'div') ?
            "!(${e} is ${typeName}.MIN_VALUE / -1)" :
            "${typeName}.MIN_VALUE <= ${e} && ${e} <= ${typeName}.MAX_VALUE"
        implicit("Possible ArithmeticException: ${kindWord} overflows ${width}-bit signed range",
            obligation,
            "Could not decide ${kindWord} stays in ${width}-bit range", result)
    }

    /** Phase 449 — a checker pass stopped on an internal error: what it checks is unchecked (it was dropped silently). */
    static String formatPassAborted(String pass, String owner, String reason) {
        "Skipped ${pass} of ${owner} (an internal error: ${reason}). What it checks may not all have been checked; " +
        "the code is allowed to proceed unchecked."
    }

    /** Phase 447 — the implicit-obligation pass stopped on an internal error: what it hadn't reached is unchecked. */
    static String formatObligationsAborted(String methodName, String reason) {
        "Skipped the implicit safety checks of ${methodName} (an internal error: ${reason}). Its assertions, null " +
        "dereferences and bounds may not all have been checked; the method is allowed to proceed unchecked."
    }

    static String formatImplicitSkipped(String kind, String reason) {
        "Skipped ${kind} safety check (${reason}). The expression is outside the " +
        "verifier's supported fragment (see FRAGMENT.md). The access is allowed to proceed unchecked."
    }

    private static String implicit(String refutedHead, String obligation,
                                   String unknownHead, CheckResult result) {
        StringBuilder sb = new StringBuilder()
        switch (result.status) {
            case CheckResult.Status.REFUTED:
                sb.append(refutedHead)
                sb.append("\n    obligation: ").append(obligation)
                appendModel(sb, result)
                break
            case CheckResult.Status.UNKNOWN:
                sb.append(unknownHead).append(" (solver: ").append(result.reason).append(")")
                sb.append("\n    obligation: ").append(obligation)
                break
            default:
                sb.append("Verified — no error to report")
        }
        sb.toString()
    }

    static String formatLoopEstablishment(String methodName, String invariantText, CheckResult result) {
        formatLoopEstablishment(methodName, invariantText, result, false)
    }

    /** Phase 88 — a do-while establishes its invariant *after* the mandatory first iteration, not at
     *  loop entry, so the diagnostic says so (the invariant may well hold on entry yet fail post-body). */
    static String formatLoopEstablishment(String methodName, String invariantText, CheckResult result, boolean doWhile) {
        String where = doWhile ? "holds after the do-while's first iteration" : "holds on entry"
        loopFailure("Cannot prove loop invariant ${where} in ${methodName}",
            "invariant", invariantText,
            "Could not decide loop-invariant establishment in ${methodName}", result)
    }

    /** Phase 345 — a range for-in whose bounds may run backwards: Groovy iterates {@code 0..<n} downwards when
     *  {@code n < 0} (and {@code 0..n} when {@code n < 0}, so {@code 0..-1} is {@code [0, -1]}). */
    static String formatRangeBackwards(String methodName, String boundText, CheckResult result) {
        loopFailure("Cannot prove the for-in range runs forwards in ${methodName} (Groovy iterates a range whose " +
            "upper bound is below its lower one backwards)",
            "needs", boundText,
            "Could not decide that the for-in range runs forwards in ${methodName}", result)
    }

    static String formatLoopPreservation(String methodName, String invariantText, CheckResult result) {
        loopFailure("Cannot prove loop invariant is preserved by the loop body in ${methodName}",
            "invariant", invariantText,
            "Could not decide loop-invariant preservation in ${methodName}", result)
    }

    /** Phase 65 — a for-in invariant clause over the loop variable that fails for some element. */
    static String formatLoopPerElement(String methodName, String invariantText, CheckResult result) {
        loopFailure("Cannot prove loop invariant holds for every element in ${methodName}",
            "invariant", invariantText,
            "Could not decide per-element loop invariant in ${methodName}", result)
    }

    static String formatLoopProgress(String methodName, String variantText, CheckResult result) {
        loopFailure("Cannot prove loop variant decreases and stays >= 0 in ${methodName}",
            "variant", variantText,
            "Could not decide loop termination in ${methodName}", result)
    }

    static String formatTerminationFailure(String methodName, String measureText, CheckResult result) {
        loopFailure("Cannot prove recursion measure decreases and stays >= 0 at this recursive call in ${methodName}",
            "measure", measureText,
            "Could not decide recursion termination in ${methodName}", result)
    }

    static String formatTerminationSkipped(String methodName, String measureText) {
        "Skipped recursion termination for ${methodName}: measure (${measureText}) is outside the " +
        "verifier's supported fragment, so the inductive hypothesis at this recursive call is not justified."
    }

    /** Phase 503 — a write the model doesn't take into a receiver's field its class invariant reads. */
    static String formatInvariantUnchecked(String cls, String recv, String write, String why) {
        "Skipped the class invariant check of ${cls} for '${recv}' after '${write}' (${why}). The write may break the " +
        "invariant, and nothing proves it holds: the method proceeds unchecked."
    }

    /** Phase 497 — a method whose checks read a field a parameter or local of the same name shadows. */
    static String formatShadowedField(String field, String shadower, String methodName, String where) {
        "Skipped verification of ${methodName}: field '${field}' is shadowed by a ${shadower} of ${methodName}, and ${where} " +
        "uses the field. A shadowed field isn't yet told apart from its shadow, so the method proceeds unchecked; " +
        "rename the ${shadower} to have it verified."
    }

    /** Phase 549 — a method that declares `_` again while an earlier `_` is in scope, and reads it. */
    static String formatRedeclaredUnderscore(String methodName, String where) {
        "Skipped verification of ${methodName}: '_' is declared again ${where}, and '_' is read. The two aren't yet told " +
        "apart, so the method proceeds unchecked; give the one that is read another name to have it verified."
    }

    static String formatLoopSkipped(String methodName, String reason) {
        "Skipped loop verification for ${methodName} (${reason}). " +
        "The loop or its surrounding code uses a construct outside the verifier's " +
        "supported fragment (see FRAGMENT.md). The method proceeds unchecked."
    }

    private static String loopFailure(String refutedHead, String label, String contractText,
                                      String unknownHead, CheckResult result) {
        StringBuilder sb = new StringBuilder()
        switch (result.status) {
            case CheckResult.Status.REFUTED:
                sb.append(refutedHead)
                if (contractText) sb.append("\n    ").append(label).append(": ").append(contractText)
                appendModel(sb, result)
                break
            case CheckResult.Status.UNKNOWN:
                sb.append(unknownHead).append(" (solver: ").append(result.reason).append(")")
                if (contractText) sb.append("\n    ").append(label).append(": ").append(contractText)
                break
            default:
                sb.append("Verified — no error to report")
        }
        sb.toString()
    }

    /** Append the counterexample and, when reconstructed, the runnable failing call (Phase 9). */
    private static void appendModel(StringBuilder sb, CheckResult result) {
        appendModel(sb, result, true)
    }

    private static void appendModel(StringBuilder sb, CheckResult result, boolean withCall) {
        if (result.counterexample || result.textValues) {
            sb.append("\n    counterexample: ").append(formatModel(result.counterexample, result.booleanKeys, result.textValues))
        }
        // Phase 126 — model-derived element notes (e.g. the offending array slot) on their own lines.
        if (result.notes) {
            for (String note : result.notes) sb.append("\n    ").append(note)
        }
        // The bare `fails on:` call IS the default ("message") repro. When a richer repro format is selected
        // (assert/junit/spock), the checker's withRepro renders the call inside that form instead — so suppress
        // this line then, rather than printing the call twice.
        boolean richFormat = REFUTATION_FORMAT != null && REFUTATION_FORMAT != 'message'
        if (withCall && result.failingCall && !richFormat) {
            sb.append("\n    fails on: ").append(result.failingCall)
        }
    }

    private static String formatModel(Map<String, Long> ce, Set<String> booleanKeys, Map<String, String> textValues) {
        if (!ce && !textValues) return "(solver gave no values)"
        ((ce ?: [:]).entrySet()
          .collect { "${shownKey(it.key)} = ${booleanKeys?.contains(it.key) ? it.value != 0L : it.value}".toString() } +   // Phase 430
         (textValues ?: [:]).collect { k, v -> "${shownKey(k)} = ${v}".toString() })                                       // Phase 440
          .sort { String x, String y -> naturalOrder(x, y) }
          .join(", ")
    }

    /** Text order, except that a run of digits compares as a number, so {@code a[2]} comes before {@code a[10]}. */
    static int naturalOrder(String x, String y) {
        int i = 0, j = 0
        while (i < x.length() && j < y.length()) {
            char cx = x.charAt(i), cy = y.charAt(j)
            if (Character.isDigit(cx) && Character.isDigit(cy)) {
                int ei = i, ej = j
                while (ei < x.length() && Character.isDigit(x.charAt(ei))) ei++
                while (ej < y.length() && Character.isDigit(y.charAt(ej))) ej++
                String nx = x.substring(i, ei).replaceFirst(/^0+(?=.)/, ''), ny = y.substring(j, ej).replaceFirst(/^0+(?=.)/, '')
                int c = nx.length() != ny.length() ? Integer.compare(nx.length(), ny.length()) : nx.compareTo(ny)
                if (c != 0) return c
                i = ei; j = ej
            } else {
                if (cx != cy) return Character.compare(cx, cy)
                i++; j++
            }
        }
        int c = Integer.compare(x.length() - i, y.length() - j)
        c != 0 ? c : x.compareTo(y)
    }

    /** Phase 498 — a field's entry value its shadowing parameter's copy overwrites ({@code this$count}) as the source
     *  spells the field, {@code this.count}. */
    private static String shownKey(String key) { key.startsWith('this$') ? 'this.' + key.substring(5) : key }
}
