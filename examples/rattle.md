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


# Rattle examples

[Rattle](https://github.com/anthropics/rattle) is a Rust-like language from Anthropic whose `requires` and
`ensures` contracts are proved in AnTT, its own dependently typed proof assistant, all the way down to the bytes of
an x86 executable. That is a much deeper guarantee than this project gives, and most of Rattle has no Groovy
counterpart: a verified compiler backend, a formal model of x86 and Linux, separation logic for `unsafe` code. Its
small example programs port well, though, and two of them say something about where the two approaches differ.

Each Groovy block is linked to a test case that runs on every build. The Rust originals are shown for comparison
and are © Anthropic PBC, used under Rattle's Apache 2.0 licence.

## Bowling: safe, and still panics

Rattle's [first programs](https://github.com/anthropics/rattle/tree/main/rattle/tests/first_programs) are ordinary
Rust, with one line added to put them in Rattle's Rust dialect. Each gets a verdict with no contract and no
proof written by hand, and the verdict says only that the program is *safe*: it may panic, run forever or print
anything. Six of them do end in a panic. One is `bowling_night`, which scores a night of ten-pin bowling:

```rust
fn score(rolls: &[u32]) -> Scorecard {
    let mut card = Scorecard::default();
    let mut i = 0;
    for _ in 0..10 {
        let frame = match (rolls[i], rolls[i + 1]) {
            (10, _) => Frame::Strike,
            (a, b) if a + b == 10 => Frame::Spare(a),
            (a, b) => Frame::Open(a, b),
        };
        card.total += match frame {
            Frame::Strike => 10 + rolls[i + 1] + rolls[i + 2],
            Frame::Spare(_) => 10 + rolls[i + 2],
            Frame::Open(a, b) => a + b,
        };
        i += if frame == Frame::Strike { 1 } else { 2 };
        card.frames.push(frame);
    }
    card
}
```

The last team's sheet, "Pin Pushers", ends on a spare, and the bonus roll that a spare scores isn't on the sheet.
`rolls[i + 2]` reads past the end, and the program aborts. A panic is safe in Rattle's sense, so the verdict
stands.

groovy-verify has no safety-only mode: every index is an obligation. The port pads the sheet with zeros to 21
rolls, the most that ten frames can read, and states that each roll knocks down between 0 and 10 pins. With that,
every index proves, and so does the fact every bowler knows, that no game scores more than 300:

<!-- doclint:case rattle-port/bowling-score -->
```groovy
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
```

The first invariant carries the indexing: a frame uses at most two rolls, so `i` stays at or below `2 * frame`,
which is 18 at the start of the last frame, and `rolls[i + 2]` is at most `rolls[20]`. The second carries the
score: a strike scores at most 10 + 10 + 10, a spare at most 10 + 10, and an open frame at most 20, so each frame
adds at most 30. A cap of 29 a frame, aiming at 290, is refuted: a strike followed by two
more scores the full 30.

Rattle's own sheet is shorter. Twenty rolls are enough for ten open frames, so give the scorer exactly that:

<!-- doclint:case rattle-port/bowling-score-reads-past-a-short-sheet -->
```groovy
@Requires({ rolls.length >= 20 && (0..<rolls.length).every { rolls[it] >= 0 && rolls[it] <= 10 } })
```

Only the two bonus reads are flagged, one for a strike and one for a spare, and each comes with a sheet you can
run: twenty legal rolls whose tenth frame needs the 21st. That is the Pin Pushers bug:

<!-- doclint:diagnostic rattle-port/bowling-score-reads-past-a-short-sheet -->
```
[Static type checking] - Possible IndexOutOfBoundsException: index may be out of bounds
    obligation: 0 <= (i + 2) && (i + 2) < rolls.length
    counterexample: rolls.length = 20, rolls[0] = …
    fails on: score([…] as int[])
```

Padding to 21 is a cruder precondition than "a complete game". The precise one depends on what the earlier frames
were, which a contract over the array alone can't state simply. The padded form is what a scorer reading a fixed
sheet would actually use.

## Bowling: the exact score

"At most 300" is a weak contract: a scorer that returns 0 meets it. Rattle's stronger one says what the score *is*.
Its specification is a function in AnTT, recursive over the frames left to play, and the contract is
`result ≡ specs.game rolls.now`. Here the specification is an ordinary Groovy method, with a contract of its own:

<!-- doclint:case rattle-port/bowling-score-is-exact -->
```groovy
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
```

`frames` is proved like any other method: its `@Requires` keeps every read on the sheet, its `@Decreases` ends the
recursion, and its `@Ensures` restates the body as one expression. Because it is `@Pure`, it is also vocabulary for
other contracts. The scorer's second invariant is the one Rattle's proof carries, word for word: the total so far,
plus what the frames still to play score, is the game. One iteration peels one frame off `frames(10 - frame, rolls, i)`,
and at `frame == 10` nothing is left, so `total` is the game.

A function with a precondition means something only where the precondition holds, so that is the only place the
verifier knows anything about it: `frames(left, rolls, i)` equals its body when its `@Requires` is met, and is an
unknown number otherwise. A call written in an `@Invariant` is checked against that precondition too, at an
arbitrary iteration, under the invariants written before it. Here the first invariant's `i <= 2 * frame` is what
keeps `frames(10 - frame, rolls, i)` on a sheet of 21.

Rattle's two broken variants are rejected here as well. A scorer whose body is `return 0`, which the 300 cap accepts,
comes back with a sheet it gets wrong:

<!-- doclint:diagnostic rattle-port/bowling-score-is-exact-a-scorer-returning-0-refutes -->
```
[Static type checking] - Cannot prove postcondition of score holds on this return path
    ensured: (result == this.frames(10, rolls, 0))
    counterexample: rolls…
    fails on: score([…] as int[])
```

A spare that takes its bonus from its own second roll, `rolls[i + 1]`, instead of the roll after, doesn't keep the
second invariant. Finding a sheet that shows it takes the solver between one and two seconds of its two-second
budget, so the report is either the failing sheet or "could not decide"; it is never a proof.

With groovy-contracts' runtime checks on, the same class scores Rattle's four sheets, padded, as 167, 300, 133 and
110, the values Rattle's proof computes from its specification.

What differs is what stands behind the claim. Rattle's `exact` verdict covers the machine code that runs.
groovy-verify's covers the Groovy source, over mathematical integers unless `@CheckOverflow` is on, and trusts the
compiler and the JVM below it.

## Dekker's lock, the first step

Rattle's [`dekker`](https://github.com/anthropics/rattle/tree/main/rattle/tests/programs/dekker) program runs the
first step of Dekker's mutual-exclusion lock on two real threads. Each raises its own flag, then visits only if the
other's flag is down:

```rust
/// With only release and acquire, both threads could read 0, and so race.
#[total]
fn try_to_visit(own: &Flag, other: &Flag, visits: &Visits, ticket: Ticket)
    requires { ticket ≡ specs.ticket_for own.now other.now visits.now }
{
    let Ticket {} = ticket;
    own.0.store(1, Ordering::SeqCst);
    if other.0.load(Ordering::SeqCst) == 0 {
        unsafe { *visits.0.get() += 1 };
    }
}
```

Its `main` claims that, once both threads are joined, there has been at most one visit. Rattle proves that about
the threads themselves, under its model of x86 memory.

groovy-verify doesn't prove mutual exclusion over real threads (see [Concurrency](concurrency.md)). What ports is
the protocol, written the way Leino models a lock in *Modeling Concurrency in Dafny* and the way
[the ticket lock](dafny.md) is ported: an invariant over the whole system, and one lemma for each atomic step,
saying that the step keeps it. A thread's `pc` is 0 before it raises its flag, 1 with the flag raised, 2 after
visiting, and 3 after seeing the other's flag up and leaving:

<!-- doclint:case rattle-port/dekker-step-at-most-one-visit -->
```groovy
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
```

B's two steps are the mirror image, and a last lemma shows that the starting state, both flags down and no
visit, is `valid`. The proof of `checkA` is the whole argument: if B's flag is down, B hasn't raised it, so B
hasn't visited either, and when it does look it will see A's flag up.

Rattle checks that a broken version fails. Its broken version weakens the memory ordering to release and
acquire, which lets both threads read the other's flag as 0. This model is sequentially consistent, so that
version has no counterpart here. The broken version that does port swaps the two steps, so a thread reads the
other's flag *before* raising its own. The visit step can then no longer keep the invariant, and in case that
looks like an invariant that's merely too weak, the interleaving that breaks it is a case too:

<!-- doclint:case rattle-port/dekker-step-checking-before-raising-lets-both-visit -->
```groovy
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
```

<!-- doclint:diagnostic rattle-port/dekker-step-checking-before-raising-lets-both-visit -->
```
[Static type checking] - Cannot prove postcondition of run holds on this return path
    ensured: (result <= 1)
    fails on: run()
```

What this doesn't say: it proves a model of the protocol, not Groovy code running on threads, and nothing checks
that the model matches the code. The step is also only Dekker's first: a thread that sees the other's flag up
just leaves, where the full lock would back off and retry.
