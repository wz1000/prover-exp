# The numerical difference hierarchy inside PX

[Project catalogue](RESULTS.md) · [Two blocks in PX](PX-BLOCKS.md) · [The mathematical argument](DIFFERENCE.md) · [Separate Agda construction](OMEGA.md)

[`uniform_forward`](../theories/Shared/Difference/forward.px) and [`uniform_reverse`](../theories/Shared/Difference/reverse.px) are object-language theorems in base PX. They quantify over PX programs and assert successful evaluations of two specific compiler programs. The kernel checks the proofs with Markov's principle disabled. No extension to the kernel or to the evaluator is needed.

## What the compilers take and return

* A **name** `e` is any tree. At numerical input `i` it may return a batch `xs`. Its point $W_e$ consists of everything occurring in some successful batch. [`sameName(d,e)`](../theories/Shared/Difference/observations.px) means equality of these sets in both directions. An input can diverge, be stuck, return duplicates or end a batch with an improper tail. Only positive occurrences count.
* An **index test** `p` takes `[e,i]`. A successful numerical result is a rank. [`indexCorrect(p,d,t)`](../theories/Shared/Difference/interface.px) requires the right answer on every `e` with $W_e=W_d$. Each witnessed least rank must have parity `t`. If there is no hit, `t` must be `Even`.
* A **bound** consists of an atom stock `u` and a height `k`. [`shortPrograms u k`](../theories/Shared/Difference/catalog.px) starts with the leaves of `u`, repeatedly retains the previous list and adjoins all pairs. `boundedName(u,k,d)` means that some entry describes $W_d$. It need not be `d`. The count of forks of a description gives a sufficient height. Counting height alone over unrestricted PX atoms would fail to give a finite list.
* A **family of opens** `g` takes `u` and `k`, producing a partial program `h`. A ticket is any binary tree over `S` and `Z`. If `h seed` returns `r :: xs`, with `r` numerical, the event at rank `r` requires every member of `xs` to belong to the point. [`classifies`](../theories/Shared/Difference/interface.px) uses the same least-rank and no-hit rules. `familyCorrect(g,d,t)` requires a correct output on every slice containing the point.

[The shared statements](../theories/Shared/Difference/interface.px) let the two compilers load independently. In abbreviated form the proved implications are

```text
∀ p. ∃ g. applies(forward, p, g) ∧
           ∀ d t. bit(t) → indexCorrect(p,d,t) → familyCorrect(g,d,t)

∀ g. ∃ p. applies(backward, g, p) ∧
           ∀ d t. familyCorrect(g,d,t) → indexCorrect(p,d,t)
```

The program returned is uniform across points and answers. Neither compiler receives a correct answer, a witness of boundedness or an oracle for which programs name the same point. The two implications concern classification. A round trip may change ranks and the time at which they appear.

## How the forward proof works

1. [Scan](../theories/Shared/Difference/scan.px) runs the partial index test at all $i<s$ to evaluation depth $s$. Every finite minimum is real. Each genuine report eventually bounds all the minima. [Tracker](../theories/Shared/Difference/tracker.px) starts at `Default` and then emits `parity n :: n` at a finite minimum. Changes strictly decrease the numerical cost. A constant tail in this trace entails a witnessed least rank or absence of any hit according to its value.
2. [Observations](../theories/Shared/Difference/observations.px) approximates any candidate by running each $i\le s$ to depth $s$. Every approximation returns. Every reported datum is genuine and persists in all sufficiently late approximations. The extra input $i=s$ is harmless here. The scan of the *test* is strictly earlier so the initial output is always the default.
3. [Switching](../theories/Shared/Difference/switching.px) constructs an actual self-referential program for each triple $(a,i,j)$. Its own code enters the test. It copies the current approximation of $a$ at the default, $i$ at even ranks and $j$ at odd ranks. [History](../theories/Shared/Difference/history.px) concatenates precisely the batches strictly before a proposed stage.
4. [Trace](../theories/Shared/Difference/trace.px) proves the crucial implication by induction on later stages. Once a safe prefix selects a valid source, its next batch stays safe. A strict drop would give a cheaper safe record. If none exists, the program emits exactly the right point, including observations made long before the switch. Correctness on that program forces the selected bit.
5. [Cell](../theories/Shared/Difference/cell.px) accepts **any** finite stage with a finite reading. Repeated records do no harm. A compatible minimum is unbeaten. If the initial source is valid, silence forces `Even`. This gives the no-hit argument under double negation.
6. [Gates](../theories/Shared/Difference/gate.px) pair independent tickets, add costs, join demands and combine votes. [Voting](../theories/Shared/Difference/voting.px) proves that improving either side strictly improves the sum. Thus a least combined hit has two least components. The proof never has to find a minimum. [Rows and tables](../theories/Shared/Difference/table.px) fold these gates as AND over columns and OR over rows. At an odd point the row of a correct candidate must be odd. At an even point every row has an even entry in the correct column.
7. [Slice](../theories/Shared/Difference/slice.px) lets the ticket pick an initial candidate. If there is no hit and the answer should be odd, choose the valid initial source in the proof. Each cell then has double-negated availability. The finite gate folds combine these into a contradiction. [Scoring](../theories/Shared/Difference/score.px) implements $2\sum n_{ij}+b$ where $b$ is the table vote. A decrease of the sum beats either vote. [Omega](../theories/Shared/Difference/omega.px) transfers both outcomes from a bounded witness to any name of the same point.

## How the reverse proof works

The program `backward g` receives `[e,r]`. It uses `e` as stock and the computed fork count of `e` as height. This is a valid slice even when no smaller bound is known. It runs the family on that slice and [searches for a ticket and a common observation stage](../theories/Shared/Difference/pullback.px). The predicate tests the exact rank `r` and checks all the demands against one finite approximation of `e`. Dovetailing prevents an unresponsive ticket from blocking other ones. [Finite coverage](../theories/Shared/Difference/demands.px) follows by taking common upper bounds of the stages at which individual observations persist.

The reverse test reports `r` exactly when that rank is covered on the selected slice. This holds rank by rank, before taking a minimum. Failure to find a witness may run forever. The eventual return of a failed search is never used.

## Running a small example

[The worked example](../examples/Shared/Difference/omega.px) has a name that loops at input zero. At stage two the approximation contains both later copies of `Found`. Its test reports 3, then 2, then 1. The tracker starts at the default, then shows odd, even and odd.

On the one-element slice with candidate `A`, the constant rank-1 reporter yields rank 3 with empty demands. On a singleton list containing a program that emits `Necessary`, the stage-2 ticket yields rank 4 and two earlier copies of that observation. Both copies were generated at stage 1 because the source approximation revisits input 0. The probe accepts the result at rank 4 and rejects it at rank 3.

```sh
cabal run -v0 prover-exp -- --no-markov examples/Shared/Difference/omega.px
cabal run -v0 prover-exp -- --no-markov --statements theories/Shared/Difference/forward.px
cabal run -v0 prover-exp -- --no-markov --statements theories/Shared/Difference/reverse.px
cabal test -v0 spec --test-option=-p --test-option='/difference hierarchy/' --test-show-details=direct
```

## Replaying with a memory limit

The commands above check proofs with the Haskell kernel. With `--recheck`, [the PX checker](../self/check.px) also evaluates the encoded proof of each theorem in the named file, including its citations. The driver compares its verdict with the kernel sequent. A successful replay tests the concrete proof and its dependencies. The general soundness and implementation agreement questions are separate.

Both entry files passed this replay with Markov disabled before the generalization of the cost gates. Measurements from that sequential run on Linux with GHC 9.10.3 include loading and checking the imports.

| Entry file | Proofs replayed | Peak resident memory | Elapsed time |
| --- | ---: | ---: | ---: |
| `forward.px` | 2 | 659 MiB | 5 min 32 s |
| `reverse.px` | 7 | 455 MiB | 23 min 52 s |

The evaluator computes application depths as it goes. For quoted and variable arguments it can release the caller environment while evaluating the function. A failed lookup still takes effect only when evaluation reaches the argument. The encoder builds the list of citations lazily, and the driver releases the full import context before replay.

To reproduce these limits on Linux, enable runtime options when building the executable, then run the two commands sequentially.

```sh
cabal build -j1 exe:prover-exp --ghc-options=-rtsopts
px=$(cabal list-bin exe:prover-exp)
prlimit --as=1073741824 -- "$px" --no-markov --recheck self/check.px \
  theories/Shared/Difference/forward.px +RTS --copying-gc -c -M640m -A4m -F1.2 -s
prlimit --as=1073741824 -- "$px" --no-markov --recheck self/check.px \
  theories/Shared/Difference/reverse.px +RTS --copying-gc -c -M640m -A4m -F1.2 -s
```

The process has a 1 GiB address-space ceiling and the runtime has a 640 MiB heap limit. These settings apply only to the individual runs. A larger heap can reduce collection time. The total bytes allocated reported by `-s` include recycled storage across the entire run. Peak resident memory measures a different quantity. The reverse file has seven theorems, several of which replay the same citations, so allow time for repeated checks.

## Scope

This is a theorem about PX names, PX index tests and finite positive observations at numerical $D_\omega$. Correctness is conditional on a least hit or absence of hits. The proof supplies no selector deciding these alternatives. Nothing here requires that a stage bound the work of the whole search. The raw program may be partial and bounded simulations recover the successful applications.

The Agda construction uses a separate language of tree programs and finite rounds. PX uses partial evaluation on a finite-alphabet space of tickets. It can search that space using its verified dovetailer. The PX construction gives a direct account of self-application, delays, divergence and atom stocks. The finite gate proof also isolates the reason an additive score suffices. The [two-block extension](PX-BLOCKS.md) proves both uniform translations at $\omega\cdot2$ and abstracts the gate proof over a cost system. The [general PX compiler](PX-GENERAL.md) accepts a finite list of executable block descriptions and proves correctness starting from a raw reporter. The [Agda theorem](DIFFERENCE.md) for general blocks starts from traces. An interpretation over arbitrary noncomputable names or a transport theorem between the two numberings would require additional arguments.

These are existence and correctness results. Repeatedly adjoining all pairs causes extremely fast growth even at modest bounds. The reverse search also enumerates increasingly large trees. Use tiny bounds for concrete runs.
