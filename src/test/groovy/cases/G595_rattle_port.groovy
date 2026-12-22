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

/** 'Rattle port' — examples from Anthropic's Rattle (github.com/anthropics/rattle, Apache-2.0) ported to Groovy
 *  contracts. Shared import header and wrappers come from {@link CaseDsl}. */
class G595_rattle_port {

    /** The one-line capability description for this group — harvested into catalog.json (see Harvester). */
    static final String DESCRIPTION = 'Rattle\'s example programs ported to Groovy contracts — bowling_night\'s scorer (Rattle proves it safe with no contract, yet it panics on a sheet short of its bonus roll: here the index is an obligation, and a padded sheet proves both the indexing and score <= 300; and the exact score, against a recursive @Pure function of the frames left, which rejects a scorer returning 0 and one misreading a spare\'s bonus), and the first step of Dekker\'s lock as atomic steps over an invariant (at most one visit; checking before raising the flag refutes).'

    static final List<Map> CASES = [
        // ---------- tests/first_programs/bowling_night ----------
        // Rattle's `score` indexes rolls[i + 2] for a strike or spare's bonus. Its "Pin Pushers" sheet ends on a spare
        // with no bonus roll, so the Rust-dialect program panics, which Rattle's safety-only verdict allows. The rolls are
        // padded to 21, the most ten frames can read; each roll is 0..10 pins, so no frame scores more than 30.
        [group: 'Rattle port', name: 'bowling score', ok: true,
         src: tc('''class Bowling {
                        /** Scores ten frames of rolls, padded with zeros to 21. */
                        @Requires({ rolls.length >= 21 && (0..<rolls.length).every { rolls[it] >= 0 && rolls[it] <= 10 } })
                        @Ensures({ result >= 0 && result <= 300 })
                        static int score(int[] rolls) {
                            int total = 0
                            int i = 0
                            int frame = 0
                            @Invariant({ 0 <= frame && frame <= 10 && frame <= i && i <= 2 * frame })
                            @Invariant({ 0 <= total && total <= 30 * frame })
                            @Decreases({ 10 - frame })
                            while (frame < 10) {
                                if (rolls[i] == 10) {
                                    total = total + 10 + rolls[i + 1] + rolls[i + 2]
                                    i = i + 1
                                } else if (rolls[i] + rolls[i + 1] == 10) {
                                    total = total + 10 + rolls[i + 2]
                                    i = i + 2
                                } else {
                                    total = total + rolls[i] + rolls[i + 1]
                                    i = i + 2
                                }
                                frame = frame + 1
                            }
                            return total
                        }
                    }''')],
        // Rattle's own bug: 20 rolls are enough for ten open frames, but a tenth-frame spare or strike reads a 21st for
        // its bonus. Pin Pushers' tenth frame is a spare whose bonus roll isn't there. Only the bonus reads are flagged,
        // each with a sheet of legal rolls that ends on a strike or a spare.
        [group: 'Rattle port', name: 'bowling score reads past a short sheet',
         expect: ['IndexOutOfBounds', '(i + 2) < rolls.length', 'fails on: score(['],
         src: tc('''class Bowling {
                        @Requires({ rolls.length >= 20 && (0..<rolls.length).every { rolls[it] >= 0 && rolls[it] <= 10 } })
                        static int score(int[] rolls) {
                            int total = 0
                            int i = 0
                            int frame = 0
                            @Invariant({ 0 <= frame && frame <= 10 && frame <= i && i <= 2 * frame })
                            @Decreases({ 10 - frame })
                            while (frame < 10) {
                                if (rolls[i] == 10) {
                                    total = total + 10 + rolls[i + 1] + rolls[i + 2]
                                    i = i + 1
                                } else if (rolls[i] + rolls[i + 1] == 10) {
                                    total = total + 10 + rolls[i + 2]
                                    i = i + 2
                                } else {
                                    total = total + rolls[i] + rolls[i + 1]
                                    i = i + 2
                                }
                                frame = frame + 1
                            }
                            return total
                        }
                    }''')],
        // Teeth: the cap per frame is 30, and a strike's 10 + 10 + 10 reaches it, so a cap of 29 per frame isn't kept.
        [group: 'Rattle port', name: 'bowling score refutes a 290 cap', expect: 'Cannot prove loop invariant is preserved',
         src: tc('''class Bowling {
                        @Requires({ rolls.length >= 21 && (0..<rolls.length).every { rolls[it] >= 0 && rolls[it] <= 10 } })
                        @Ensures({ result >= 0 && result <= 290 })
                        static int score(int[] rolls) {
                            int total = 0
                            int i = 0
                            int frame = 0
                            @Invariant({ 0 <= frame && frame <= 10 && frame <= i && i <= 2 * frame })
                            @Invariant({ 0 <= total && total <= 29 * frame })
                            @Decreases({ 10 - frame })
                            while (frame < 10) {
                                if (rolls[i] == 10) {
                                    total = total + 10 + rolls[i + 1] + rolls[i + 2]
                                    i = i + 1
                                } else if (rolls[i] + rolls[i + 1] == 10) {
                                    total = total + 10 + rolls[i + 2]
                                    i = i + 2
                                } else {
                                    total = total + rolls[i] + rolls[i + 1]
                                    i = i + 2
                                }
                                frame = frame + 1
                            }
                            return total
                        }
                    }''')],

        // The exact score (Phase 558). Rattle's `exact` crate states `result ≡ specs.game rolls.now`, the game written
        // as a recursive function over the frames left. Here that function is `frames`, an ordinary @Pure method with its
        // own contract: its @Requires keeps its reads on the sheet, its @Decreases ends the recursion. The scorer's loop
        // invariant says the total so far plus what the frames left score is the game. Before Phase 558 a contracted
        // function was no contract vocabulary, and both contracts were skipped as outside the fragment.
        [group: 'Rattle port', name: 'bowling score is exact', ok: true,
         src: tc('''class Bowling {
                        /** What the next `left` frames score, if the first of them starts at roll i. */
                        @Pure
                        @Requires({ 0 <= left && left <= 10 && 0 <= i && i + 2 * left + 1 <= rolls.length })
                        @Ensures({ result == (left == 0 ? 0 :
                            rolls[i] == 10 ? 10 + rolls[i + 1] + rolls[i + 2] + frames(left - 1, rolls, i + 1) :
                            rolls[i] + rolls[i + 1] == 10 ? 10 + rolls[i + 2] + frames(left - 1, rolls, i + 2) :
                            rolls[i] + rolls[i + 1] + frames(left - 1, rolls, i + 2)) })
                        @Decreases({ left })
                        static int frames(int left, int[] rolls, int i) {
                            if (left == 0) return 0
                            if (rolls[i] == 10) return 10 + rolls[i + 1] + rolls[i + 2] + frames(left - 1, rolls, i + 1)
                            if (rolls[i] + rolls[i + 1] == 10) return 10 + rolls[i + 2] + frames(left - 1, rolls, i + 2)
                            return rolls[i] + rolls[i + 1] + frames(left - 1, rolls, i + 2)
                        }

                        @Requires({ rolls.length >= 21 && (0..<rolls.length).every { rolls[it] >= 0 && rolls[it] <= 10 } })
                        @Ensures({ result == frames(10, rolls, 0) })
                        static int score(int[] rolls) {
                            int total = 0
                            int i = 0
                            int frame = 0
                            @Invariant({ 0 <= frame && frame <= 10 && frame <= i && i <= 2 * frame })
                            @Invariant({ total + frames(10 - frame, rolls, i) == frames(10, rolls, 0) })
                            @Decreases({ 10 - frame })
                            while (frame < 10) {
                                if (rolls[i] == 10) {
                                    total = total + 10 + rolls[i + 1] + rolls[i + 2]
                                    i = i + 1
                                } else if (rolls[i] + rolls[i + 1] == 10) {
                                    total = total + 10 + rolls[i + 2]
                                    i = i + 2
                                } else {
                                    total = total + rolls[i] + rolls[i + 1]
                                    i = i + 2
                                }
                                frame = frame + 1
                            }
                            return total
                        }
                    }''')],
        // Rattle's `zeroexact`: the same contract over a scorer that returns 0. The 300 cap admits it; the exact score doesn't.
        [group: 'Rattle port', name: 'bowling score is exact: a scorer returning 0 refutes', expect: 'Cannot prove postcondition of score',
         src: tc('''class Bowling {
                        /** What the next `left` frames score, if the first of them starts at roll i. */
                        @Pure
                        @Requires({ 0 <= left && left <= 10 && 0 <= i && i + 2 * left + 1 <= rolls.length })
                        @Ensures({ result == (left == 0 ? 0 :
                            rolls[i] == 10 ? 10 + rolls[i + 1] + rolls[i + 2] + frames(left - 1, rolls, i + 1) :
                            rolls[i] + rolls[i + 1] == 10 ? 10 + rolls[i + 2] + frames(left - 1, rolls, i + 2) :
                            rolls[i] + rolls[i + 1] + frames(left - 1, rolls, i + 2)) })
                        @Decreases({ left })
                        static int frames(int left, int[] rolls, int i) {
                            if (left == 0) return 0
                            if (rolls[i] == 10) return 10 + rolls[i + 1] + rolls[i + 2] + frames(left - 1, rolls, i + 1)
                            if (rolls[i] + rolls[i + 1] == 10) return 10 + rolls[i + 2] + frames(left - 1, rolls, i + 2)
                            return rolls[i] + rolls[i + 1] + frames(left - 1, rolls, i + 2)
                        }

                        @Requires({ rolls.length >= 21 && (0..<rolls.length).every { rolls[it] >= 0 && rolls[it] <= 10 } })
                        @Ensures({ result == frames(10, rolls, 0) })
                        static int score(int[] rolls) {
                            return 0
                        }
                    }''')],
        // Rattle's `sparebug`: a spare's bonus read from its own second roll, not the roll after. The invariant isn't kept.
        // A sheet that shows it takes the solver 1 to 2 seconds of its 2: refuted with the sheet, or undecided, never proved.
        [group: 'Rattle port', name: 'bowling score is exact: a wrong spare bonus is rejected',
         expectAny: ['Cannot prove loop invariant is preserved', 'Could not decide loop-invariant preservation'],
         src: tc('''class Bowling {
                        /** What the next `left` frames score, if the first of them starts at roll i. */
                        @Pure
                        @Requires({ 0 <= left && left <= 10 && 0 <= i && i + 2 * left + 1 <= rolls.length })
                        @Ensures({ result == (left == 0 ? 0 :
                            rolls[i] == 10 ? 10 + rolls[i + 1] + rolls[i + 2] + frames(left - 1, rolls, i + 1) :
                            rolls[i] + rolls[i + 1] == 10 ? 10 + rolls[i + 2] + frames(left - 1, rolls, i + 2) :
                            rolls[i] + rolls[i + 1] + frames(left - 1, rolls, i + 2)) })
                        @Decreases({ left })
                        static int frames(int left, int[] rolls, int i) {
                            if (left == 0) return 0
                            if (rolls[i] == 10) return 10 + rolls[i + 1] + rolls[i + 2] + frames(left - 1, rolls, i + 1)
                            if (rolls[i] + rolls[i + 1] == 10) return 10 + rolls[i + 2] + frames(left - 1, rolls, i + 2)
                            return rolls[i] + rolls[i + 1] + frames(left - 1, rolls, i + 2)
                        }

                        @Requires({ rolls.length >= 21 && (0..<rolls.length).every { rolls[it] >= 0 && rolls[it] <= 10 } })
                        @Ensures({ result == frames(10, rolls, 0) })
                        static int score(int[] rolls) {
                            int total = 0
                            int i = 0
                            int frame = 0
                            @Invariant({ 0 <= frame && frame <= 10 && frame <= i && i <= 2 * frame })
                            @Invariant({ total + frames(10 - frame, rolls, i) == frames(10, rolls, 0) })
                            @Decreases({ 10 - frame })
                            while (frame < 10) {
                                if (rolls[i] == 10) {
                                    total = total + 10 + rolls[i + 1] + rolls[i + 2]
                                    i = i + 1
                                } else if (rolls[i] + rolls[i + 1] == 10) {
                                    total = total + 10 + rolls[i + 1]
                                    i = i + 2
                                } else {
                                    total = total + rolls[i] + rolls[i + 1]
                                    i = i + 2
                                }
                                frame = frame + 1
                            }
                            return total
                        }
                    }''')],
        // ---------- tests/programs/dekker ----------
        // The first step of Dekker's lock: each of two threads raises its own flag, then visits only if the other's is
        // down. Rattle proves the real threads (SeqCst atomics) leave visits <= 1. groovy-verify doesn't check mutual
        // exclusion over real threads, so this is the protocol as atomic steps over an invariant, in the style of the
        // P170 ticket lock. A thread's pc is 0 before raising its flag, 1 with it raised, 2 after visiting and 3 after
        // seeing the other's flag up and leaving. The model is sequentially consistent, so Rattle's failing variant,
        // release and acquire only, has no counterpart here.
        [group: 'Rattle port', name: 'dekker step: at most one visit', ok: true,
         src: tc('''class Dekker {
                        static boolean valid(int pcA, int pcB, int flagA, int flagB, int visits) {
                            0 <= pcA && pcA <= 3 && 0 <= pcB && pcB <= 3 &&
                            (flagA == 1) == (pcA >= 1) && (flagB == 1) == (pcB >= 1) &&
                            visits == (pcA == 2 ? 1 : 0) + (pcB == 2 ? 1 : 0) &&
                            !(pcA == 2 && pcB == 2)
                        }
                        @Requires({ valid(pcA, pcB, flagA, flagB, visits) })
                        @Ensures({ visits <= 1 })
                        static void atMostOneVisit(int pcA, int pcB, int flagA, int flagB, int visits) {}

                        // A raises its flag (B's steps are symmetric).
                        @Requires({ valid(pcA, pcB, flagA, flagB, visits) && pcA == 0 &&
                                    pcA2 == 1 && flagA2 == 1 && pcB2 == pcB && flagB2 == flagB && visits2 == visits })
                        @Ensures({ valid(pcA2, pcB2, flagA2, flagB2, visits2) })
                        static void raiseA(int pcA, int pcB, int flagA, int flagB, int visits,
                                           int pcA2, int pcB2, int flagA2, int flagB2, int visits2) {}

                        // A reads B's flag: down, it visits; up, it leaves.
                        @Requires({ valid(pcA, pcB, flagA, flagB, visits) && pcA == 1 &&
                                    pcB2 == pcB && flagA2 == flagA && flagB2 == flagB &&
                                    (flagB == 0 ? (pcA2 == 2 && visits2 == visits + 1) : (pcA2 == 3 && visits2 == visits)) })
                        @Ensures({ valid(pcA2, pcB2, flagA2, flagB2, visits2) })
                        static void checkA(int pcA, int pcB, int flagA, int flagB, int visits,
                                           int pcA2, int pcB2, int flagA2, int flagB2, int visits2) {}

                        @Requires({ valid(pcA, pcB, flagA, flagB, visits) && pcB == 0 &&
                                    pcB2 == 1 && flagB2 == 1 && pcA2 == pcA && flagA2 == flagA && visits2 == visits })
                        @Ensures({ valid(pcA2, pcB2, flagA2, flagB2, visits2) })
                        static void raiseB(int pcA, int pcB, int flagA, int flagB, int visits,
                                           int pcA2, int pcB2, int flagA2, int flagB2, int visits2) {}

                        @Requires({ valid(pcA, pcB, flagA, flagB, visits) && pcB == 1 &&
                                    pcA2 == pcA && flagA2 == flagA && flagB2 == flagB &&
                                    (flagA == 0 ? (pcB2 == 2 && visits2 == visits + 1) : (pcB2 == 3 && visits2 == visits)) })
                        @Ensures({ valid(pcA2, pcB2, flagA2, flagB2, visits2) })
                        static void checkB(int pcA, int pcB, int flagA, int flagB, int visits,
                                           int pcA2, int pcB2, int flagA2, int flagB2, int visits2) {}

                        // Both start with flags down and no visit.
                        @Ensures({ valid(0, 0, 0, 0, 0) })
                        static void initial() {}
                    }''')],
        // Teeth: read the other's flag BEFORE raising your own. pc 1 now means "saw it down, flag still lowered", and
        // the raise-and-visit step no longer looks again, so both threads can visit. The visit step can't keep valid.
        [group: 'Rattle port', name: 'dekker step: checking before raising refutes', expect: 'Cannot prove postcondition',
         src: tc('''class DekkerLate {
                        static boolean valid(int pcA, int pcB, int flagA, int flagB, int visits) {
                            0 <= pcA && pcA <= 3 && 0 <= pcB && pcB <= 3 &&
                            (flagA == 1) == (pcA == 2) && (flagB == 1) == (pcB == 2) &&
                            visits == (pcA == 2 ? 1 : 0) + (pcB == 2 ? 1 : 0) &&
                            !(pcA == 2 && pcB == 2)
                        }
                        // A, having seen B's flag down at pc 1, raises its own and visits without looking again.
                        @Requires({ valid(pcA, pcB, flagA, flagB, visits) && pcA == 1 &&
                                    pcA2 == 2 && flagA2 == 1 && pcB2 == pcB && flagB2 == flagB && visits2 == visits + 1 })
                        @Ensures({ valid(pcA2, pcB2, flagA2, flagB2, visits2) })
                        static void raiseAndVisitA(int pcA, int pcB, int flagA, int flagB, int visits,
                                                   int pcA2, int pcB2, int flagA2, int flagB2, int visits2) {}
                    }''')],
        // The interleaving behind that refutation, step by step: both read the other's flag while it is still down, then
        // both raise their own and visit.
        [group: 'Rattle port', name: 'dekker step: checking before raising lets both visit', expect: 'Cannot prove postcondition',
         src: tc('''class DekkerLateRun {
                        @Ensures({ result <= 1 })
                        static int run() {
                            int flagA = 0
                            int flagB = 0
                            int visits = 0
                            boolean aSawDown = flagB == 0      // A checks
                            boolean bSawDown = flagA == 0      // B checks
                            if (bSawDown) { flagB = 1; visits = visits + 1 }   // B raises and visits
                            if (aSawDown) { flagA = 1; visits = visits + 1 }   // A raises and visits
                            return visits
                        }
                    }''')],
    ]
}
