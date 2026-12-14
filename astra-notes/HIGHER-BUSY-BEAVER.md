# A PX Busy Beaver that chooses its own iteration count

[Binary-machine experiments](BUSY-BEAVER.md) · [Results catalogue](RESULTS.md) · [PX proofs](../theories/Shared/BusyBeaver/)

A program can use a number it will never know it has found. Have it print guesses, with exactly one value that keeps coming back. Each guess starts or advances a computation of its own. Keep the guess attached to the output. This lets one finite program use the correct value as both **data** and **the number of further computations to perform**.

For the two PX contests defined below, the [fixed entrant](../examples/Shared/BusyBeaver/entry.px) gives

$$
H_A(n) > B_A^{\,B_A(n)}(n) \qquad (n\ge 306).
$$

The superscript denotes iteration. For example, if the first score at budget $n$ were 3, the entrant's recurring number would encode the list $[3,B_A(3),B_A(B_A(3))]$ and exceed its last member. No call to the program returns $B_A(n)$ on demand.

**Evidence.** The programs and the implication from existence of the scores to the bound are proved in base PX. The existence argument below uses ordinary classical mathematics. The explicit threshold combines a Haskell measurement of a closed PX tree with the height argument below. The number 306 counts tree height. A [separate PX program](BINARY-BUSY-BEAVER.md) compiles to a 1,182-state binary entrant. Its proof is external.

## The two contests

Fix the ordered list $A$ of 20 atoms in [entry.px](../examples/Shared/BusyBeaver/entry.px). Budget $n$ admits all trees over those atoms of height at most $n$. Atoms have height zero. Pairing adds one to the maximum of the two heights. There are finitely many trees at each budget.

**Beeping score $B_A(n)$.** Each guest is raw PX code $c$. At local stage $s$ the guest rings exactly if

$$
\operatorname{Eval}(s,[s],c,\mathsf{True}).
$$

The stage is available as variable zero. It is also the budget for nested applications. The [bounded self-interpreter](../self/meaning.px) returns on every code, including malformed trees. Giving a guest a fresh trial at each stage lets it ring at isolated times, at infinitely many times, or never.

The [schedule](../theories/Shared/BusyBeaver/schedule.px) produces one event label at each global round $r$. Decode $r$ as $(a,s)$ by the [diagonal grid](../theories/Shared/Difference/General/grid.px). The inverse is

$$
P(a,s)=(a+s)(a+s+1)/2+a .
$$

* Column zero emits `Seed` at $s=n+1$ and `Clock` otherwise.
* Column $i+1$ emits `Bell :: i` when guest $i$ rings at stage $s$. A silent or absent guest gives `Clock`.

The score is the greatest **global round** of any label's final appearance. In particular the seed guarantees $B_A(n)>n$. The [guest bound](../theories/Shared/BusyBeaver/bounds.px) also shows that a guest's last successful local stage is at most the score. This distinction matters. Changing the grid can change the numerical score.

**Recurring score $H_A(n)$.** Each admitted tree $f$ is tried as a closure on the numeral $n$. It qualifies if it returns a total numerical stream $g$ with exactly one infinitely recurring value $r$. A stream is a program taking a stage to an output. The score of this entrant is $r$. Take the maximum over qualifying entrants, with zero for an empty contest. The [PX definition of a champion](../theories/Shared/BusyBeaver/champion.px) requires an actual qualifying witness, available throughout the claimed range.

This higher game scores the recurring number itself. In a unary beeping-booping implementation a completed interval of size $r$ already costs at least $r$ transitions. With a unique recurrent number, even the **first** interval earning the score must incur that cost. The [binary construction](BINARY-BUSY-BEAVER.md) pays for its own input and printer. It simulates binary guests directly.

## How one program plays the lower contest

Write $p(i)$ for the scheduled label. The [definition used inside PX](../theories/Shared/BusyBeaver/beeps.px) says that $t$ is a latest final event when

1. $p(t)$ never occurs again.
2. For every $j>t$, the label $p(j)$ occurs arbitrarily late.

The second condition gives positive witnesses. Classically it is precisely what maximality of the final event gives. The program never asks whether either condition holds for all time.

For each proposed $t$ keep a challenge $j_t$, initially $t+1$. At round $r=P(t,s)$ test three finite facts.

* No $i$ with $t<i<r$ has $p(i)=p(t)$.
* $s>j_t$.
* $p(s)=p(j_t)$.

On success output $t$ and advance $j_t$ by one. Otherwise output $r$ and keep the challenge. Other challenges stay put. The PX function `challenge` reconstructs the relevant counter from the finite prefix. The changing fallback $r$ can contribute only one appearance of any given number.

**Why the true candidate wins repeatedly.** Start at any deadline $b$ with pending challenge $j$. The guest at $j$ recurs, so choose $s>j$ at least $b$ with $p(s)=p(j)$. The corresponding round $P(t,s)$ is at least $s$. Either a success has already occurred since $b$, or the same challenge is waiting and passes at this round.

**Why a recurring output must be correct.** Past its own round, every occurrence of $t$ must be a success. A repeat of $p(t)$ would eventually disable that candidate permanently. The counter increases without bound, and passing each challenge supplies an actual later occurrence of the label at that position. Following these witnesses reaches any desired deadline. This is the constructive step from one repeat to arbitrarily late repeats.

[Challenges](../theories/Shared/BusyBeaver/challenges.px) and [last](../theories/Shared/BusyBeaver/last.px) prove both implications for **any total stream of labels**. There is no finite-alphabet assumption in the transformation. It also works on streams with no latest final event, in which case no fixed number recurs in its output.

## How a stream calls another stream

Suppose $p$ is a stream and $f(x)$ produces another stream. On input $i$, set

$$
x=p(i),\qquad m=\#\{j<i:p(j)=x\},\qquad q(i)=(x,f(x)(m)).
$$

The count is taken strictly before the current input. On the occurrences of $x$, the child sees exactly stages $0,1,2,\ldots$ up to the number of visits it gets. [Visits](../theories/Shared/BusyBeaver/visits.px) proves coverage by induction on the prefix, then on the requested stage. [Composition](../theories/Shared/BusyBeaver/composition.px) proves

$$
(x,y)\text{ recurs in }q
\quad\Longleftrightarrow\quad
x\text{ recurs in }p\ \land\ y\text{ recurs in }f(x).
$$

The parent must be total and $f(x)$ must return a child. Total children for every observed value ensure totality of the composite. For the reverse implication from recurring pairs to recurring child outputs, simply finding a late pair is insufficient. First find the visit that reaches the requested child stage. Then take a pair at or beyond **that visit** and use monotonicity of the count.

The tag $x$ matters. A parent can print a new wrong value at every odd stage and the same right value at every even stage. If every wrong child prints 7 at its first stage, erasing the tag can make 7 recur even if the right child never prints it.

## Iteration, coding and the size bound

[Trips](../theories/Shared/BusyBeaver/journeys.px) applies that construction repeatedly. On seeing first answer $a>0$, request $a-1$ additional rounds starting at $a$. A proposed zero gets an empty continuation. Every single branch has finite depth. The program handles arbitrary first guesses without committing to any one of them.

[Encoding](../theories/Shared/BusyBeaver/encoding.px) assigns the empty list zero and a nonempty list the number $1+P(x,\operatorname{code}(xs))$ for head $x$ and tail $xs$. The two coordinates never exceed the grid address. The code therefore exceeds **every** entry. Decoding recovers the exact list, so coding preserves recurrence in both directions. [Scores](../theories/Shared/BusyBeaver/scores.px) proves that the amplified program is again a numerical stream producer and preserves the property of having a unique recurring answer at every input. The operation can be applied again.

[Higher](../theories/Shared/BusyBeaver/higher.px) plugs the beeping contest into this construction. It proves total numerical output independently of whether the lower scores exist. Under `allBudgetsScore` it proves that removing $a=B_A(n)$ elements from the list beginning with $n$ leaves exactly the singleton $[y]$, and every adjacent pair is an actual beeping-score step. Thus $y=B_A^a(n)$. The recurring printout exceeds $y$.

[Champion](../theories/Shared/BusyBeaver/champion.px) proves the eventual comparison with **any** maximizing competitor. Two details turn that implication into the displayed numerical bound.

* **Existence, externally.** The [slot decoder](../theories/Shared/BusyBeaver/guests.px) gives stock entry $u$ index $P(0,u)$ and a pair of indices $l,r$ index $P(l+1,r)$. Each pair requires one unit of height from the budget. Induction on the tree gives a stable slot from its height onward. Conversely the decoder can only succeed on these finitely many codes at fixed height. The schedule therefore has finitely many labels, even though it tries infinitely many indices. Classically each label occurring at all has a final occurrence or occurs arbitrarily late. The seed makes the first group nonempty. Taking its latest event gives `allBudgetsScore`. At budgets containing our entrant, the finite higher contest also has a maximum. This reasoning gives no algorithm to classify the guests.
* **Size, externally checked.** [TheorySpec](../test/TheorySpec.hs) traverses the closed value `higherBeaver entryStock`. It has height **306**, **25,089** forks without sharing, and exactly the same **20** distinct atoms as the supplied ordered stock. This includes the data for that stock, the simulator and the printer. The competition supplies the input $n$ to every entrant. No separate proof certificate is charged. The PX theorem quantifies over an eventual threshold. Its specialization to 306 uses the tree measurement and the preceding slot argument.

## Run the small instances

From the repository root, use

```sh
cabal run -v0 prover-exp -- --no-markov examples/Shared/BusyBeaver/amplification.px
cabal run -v0 prover-exp -- --no-markov examples/Shared/BusyBeaver/higher.px
cabal run -v0 prover-exp -- --no-markov theories/Shared/BusyBeaver/champion.px
cabal run -v0 prover-exp -- --no-markov --recheck self/check.px theories/Shared/BusyBeaver/composition.px
cabal test spec --test-options='--num-threads=1 -p "/higher beavers/"'
```

The focused tests check all 100 theorem declarations in the 13 new theory files with no open hypotheses and no Markov rule. The separate replay through `self/check.px` covers the eight composition proofs.

The [first example](../examples/Shared/BusyBeaver/amplification.px) has transcripts $[0],[2,0],[2,0]$ and codes $1,9,9$. The [second](../examples/Shared/BusyBeaver/higher.px) includes a one-shot guest. It also samples the empty stock at budget zero. Its seed is at round 1. Challenges then succeed at rounds 11, 16 and 22, each reporting 1. On these rounds the amplified program prints 3, the code of $[1]$. The full contest at height 306 is far beyond a practical simulation.

The next cost question is whether a small online machine can maintain the pending challenges or the [recency list](BUSY-BEAVER.md#getting-the-last-finite-beep-as-a-recurring-output) while sharing the guest simulations. The PX proof deliberately recomputes prefixes. It supplies a specification for that machine and a bound to aim for.
