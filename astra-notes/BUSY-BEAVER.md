# Busy Beaver candidates from proof search and changing answers

[Research directions](DIRECTIONS.md) · [Induction and consistency](RANK-REFLECTION.md)

The [higher PX contest](HIGHER-BUSY-BEAVER.md) now has executable programs and internal proofs of the recurrence and iteration arguments. Its beeping game counts serial rounds of a PX schedule. The [1,182-state binary entrant](BINARY-BUSY-BEAVER.md) uses the time and size conventions below.

The [provability experiments](PROVABLE-BUSY-BEAVER.md) compile a ZFC contradiction search and a direct search for a proof of a numerical upper bound. The latter can use a finite counterexample even when the target theory has no compiler correctness proof.

## A five-state example

In [Beeping Booping Busy Beaver](https://wiki.bbchallenge.org/wiki/Beeping_Busy_Beaver#Beeping_Booping_Busy_Beavers), count the beeps strictly between successive boops. The score is the step completing the **first** interval whose count occurs infinitely often. I use [the one-beep, one-boop convention](https://github.com/calr3/bbbb/blob/main/lean/Bbbb/Defs.lean), counting the initial transition as step 1.

Change the unused continuation of the [Marxen–Buntrock five-state winner](https://wiki.bbchallenge.org/wiki/BB(5)_champion). Replace its halt at E reading 0 by `0RB`. Mark E0 as the boop and B1 as the beep.

```text
1RB1LC_1RC1RB_1RD0LE_1LA1LD_0RB0LA
```

The [standalone verifier](../examples/Shared/BusyBeaver/booping.mjs) checks the following finite facts by direct simulation.

* The first boop is transition 47,176,870. Just before it, the state is E, the whole tape left of the head is blank and the ten cells starting at the head read `0010010010`.
* Starting there, 985 transitions execute exactly one boop at the start and 399 beeps. The head never reads beyond the tenth cell on the right, counting the starting cell.
* The head ends 45 places to the left with exactly the same state, blank left side and ten-cell prefix.

Determinism now repeats this segment forever. Every cell the segment can inspect agrees with the previous starting configuration after translation. Data farther right is irrelevant. Every completed interval therefore outputs 399. The second boop gives a score of **47,177,855**. If every non-boop transition beeps instead, each interval outputs 984 with the same score.

```sh
node examples/Shared/BusyBeaver/booping.mjs
```

This is a lower-bound witness and an example of how to repurpose a known machine. It makes no claim of novelty or optimality. The finite replay is JavaScript and the extension to all time is a mathematical argument. No PX or Agda verification is claimed.

## Getting the last finite beep as a recurring output

Let $B(n)$ be **Beeping Busy Beaver** for binary $n$-state machines with one designated beep state. This is the maximum last visit time among machines visiting the state only finitely often. Use time 1 for the initial configuration and zero for no visits. The [variant definitions](https://wiki.bbchallenge.org/wiki/Beeping_Busy_Beaver) distinguish this from marking a single transition.

Here is a reduction from that problem to the beeping-booping game. It needs only a list of the guests in order of most recent visit, together with their last visit times. It never has to decide which guests will visit again.

* Take all the $n$-state machines with every choice of beep state. Simulate one step of each per round, breaking ties in fixed order. Each guest starts with timestamp zero.
* When a guest beeps, **output the timestamp of the guest immediately behind it in the list**, using zero if it is last. Then update the beeper's timestamp to the current round and move it to the front.
* A machine printing this stream starts with a boop. It prints $v$ by executing $v$ beeps followed by one boop. The guest events are simulated data, separate from the output instructions.

**Claim.** The unique number output infinitely often is $B(n)$.

**Proof.** Reason externally and classically. Split the finite family into guests that beep infinitely often and the rest. There is at least one infinite beeper since the list includes a permanent loop in the beep state. After the last finite beep, wait until every infinite beeper has beeped again. The infinite beepers now occupy the front of the list. The remaining suffix is frozen, with timestamp $B(n)$ at its head, or zero if it is empty.

The last guest in the active prefix stays last until it next beeps. It eventually does. At that event the output is $B(n)$. This repeats indefinitely. Every other output comes from an active neighbour. Even the **least** active timestamp tends to infinity, because finitely many active guests each beep infinitely often. Hence no other fixed value recurs infinitely often. The proof never uses a bound on the gaps between beeps.

This is closely related to the [PX work on changing reports](PX-GENERAL.md). The sorted list lets an observable event expose a boundary we cannot decide. The split into finite and infinite beepers is a premise of this external argument that would need care in constructive PX.

### Small experiment

[`neighbour.mjs`](../examples/Shared/BusyBeaver/neighbour.mjs) simulates $9^4=6,561$ two-state tables with two possible state markings each. Each slot has eight ordinary instructions and one halt. The two markings can share one tape and head, since exactly one marking fires at each configuration. The script visits tables in increasing base-nine order, with slots A0, A1, B0, B1 from least to most significant. Among ordinary instructions, bits 0, 1, 2 select the written bit, rightward move and next state B respectively.

```sh
node examples/Shared/BusyBeaver/neighbour.mjs
```

| Rounds | Occurrences of 6 | Smallest other output |
| --- | ---: | ---: |
| 1–256 | 5,647 | 0 |
| 257–512 | 65 | 241 |
| 513–768 | 60 | 497 |
| 769–1,024 | 40 | 757 |

The known [two-state value is 6](https://wiki.bbchallenge.org/wiki/Beeping_Busy_Beaver#Beep_states). The table illustrates why selecting the most frequent value would be a poor strategy. This finite simulation alone cannot establish infinite recurrence.

### Iterating without an oracle

Suppose a stream has exactly one infinitely recurring value $t$. Keep a separate simulation for each distinct value $x$ observed. On each occurrence of $x$, give the simulation for $x$ **one step**. When it emits $y$, output an injective encoding of $(x,y)$ at least as large as $y$. A fixed wrong $x$ receives finitely many steps. Keeping the tag prevents the infinitely many possible wrong branches from collectively repeating one spurious answer. The true branch receives infinitely many steps.

Apply this to the guest construction. On each $x>0$, advance a copy for $x$-state guests. The unique recurrent output now encodes $(B(n),B(B(n)))$. Use a dummy branch for zero. This is a method of composition even though the true input $B(n)$ is never identified.

One can let the first output $x$ request **$x-1$ more iterations**. For each branch, retain the complete sequence of intermediate answers as a tag. Give a zero appearing on a spurious path a fixed dummy continuation. On the genuine path, every argument is positive and the depth is finite. By induction on that depth, only the genuine transcript recurs infinitely often. Use a self-delimiting tuple encoding whose numerical value exceeds its last component. In the one-beep, one-boop model the unary output itself then takes more than $B^{B(n)}(n)$ steps, where superscripts denote iteration.

The [compiled PX version](BINARY-BUSY-BEAVER.md) uses a tree catalogue to generate its own starting budget. It forces strict growth so that tags can be dropped and performs $x$ more iterations. [Alon Yuval's Lean development](https://github.com/hollygerbil/BBB-lean/blob/main/SUMMARY.md) gives a useful comparison at the preceding level. It proves that state-based Beeping Busy Beaver beats ordinary Busy Beaver iterated $BB(n)$ times starting at $n$, for $n\ge84$. Its state budget does not carry over to this construction.

## Two ways to use PX directly

**An exact last-change experiment.** Fix a finite bit encoding of closed PX programs and a length limit $n$. For each program $c$ in the finite list, form the [switched order](../theories/Shared/Difference/Reflection/switch.px). At round $s\ge1$ compare $s$ with $s-1$. By the definition of the comparison, $s <_c s-1$ precisely when $c$ has returned by depth $s$. Beep on the first reversal for each program, counting each program once. Initial quotations can be handled by a separate depth-zero trial.

The last discovery round is the maximum of the least successful evaluation depths for that finite family, taking zero for the empty maximum. This is a PX analogue of Busy Beaver for application depth. It uses [`evalAt`](../self/meaning.px), which spends depth only on application. A Turing-machine step count needs its own cost argument. In particular, re-encoding a program as a comparison does not increase the underlying discovery depth.

**An ordinary halting candidate from reflection.** The search for a contradiction runs forever under consistency, so it cannot itself supply a halting lower bound. Use the other direction of reflection. Take the base evaluation fragment $E$ and a fixed bit encoding of proof bundles, including the citation table, all names and any program data.

```text
D(n):
    best = n
    for each bundle of at most n bits:
        if the E checker accepts a closed proof that f is total from Nat to Nat:
            best = max(best, run f on n)
    return best + 1
```

Restrict the test to a fixed syntactic template asserting that the encoded program returns a numeral on each numeral. Checking must terminate on malformed bundles as well. [PX already proves soundness of the fragment](../theories/Base/Incompleteness/reflecting.px). An implementation would need to specialize the truth theorem to that template and connect the bit enumeration to the checker. Plain consistency without an appropriate soundness argument would not justify running every accepted program.

For a fixed $E$-provably total $f$ with a proof bundle of length $k$, we have $D(n)>f(n)$ for every $n\ge k$. Once the driver is proved total, one can feed its answer back as the next proof budget a large finite number of times. Force the final answer into unary to obtain a physical runtime lower bound on a blank binary tape. For the budget of an actual machine we must still exhibit the proof that fits, lower-bound its output on that particular input, and count the states of the driver including decoding. Eventual dominance cannot supply that comparison by itself.

There is close prior work. Maxilism's [358-state ZFC construction](https://github.com/maxilism/busy-beaver-research/blob/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/zfc-358-cdag-milestone/PROOF.md) describes an iterated proof-based diagonal function under an arithmetic soundness assumption. The [320-state Calculus of Constructions machine](https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bb-x-2/coc-320-milestone/README.md) uses 269 states to write the input and 51 to evaluate it. These are the authors' reported bounds. A useful first competition for PX would be to minimize the combined representation of a fragment, its evaluator and a proof generator while retaining a concrete verified lower bound. The existing checker is a reference specification and has no measured binary state count.
