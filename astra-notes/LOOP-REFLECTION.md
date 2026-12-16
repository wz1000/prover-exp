# Computing the winner without enumerating the programs

[First-order PX program](../examples/Shared/BusyBeaver/loopclock.px) ·
[Internal comparison with Climb](../theories/Shared/BusyBeaver/loopgain.px) ·
[Internal growth bound](../theories/Shared/BusyBeaver/loopbound.px) ·
[68-state binary implementation](REFLECTION-CLOCK.md) ·
[Competing leaves and the two-shape theorem](CHOICE-LOOPS.md) ·
[Busy Beaver constructions](BUSY-BEAVER-GUIDE.md)

There is a small language in which the best program of a given height
has a predictable shape. The shape stays optimal even when one
program's answer changes another's iteration count. This lets us use
the winner of a search as a new primitive and repeat the construction,
without any of these searches at run time.

PX proves the equality of the answers, including an instance that
starts with a real totality certificate. With successor as the guest
we can go further. A single first-order recursion on unary counters
computes the full diagonal.

## One proof rule for programs

Fix a unary PX program $p$ that is nondecreasing on naturals, returns
a natural on every natural, and satisfies $p(n)>n$. A program in the
new language is a binary tree. All leaves mean $p$. For two programs
$a,b$ the only constructor means

$$
  \langle a,b\rangle(x)=1+b^r(r),\qquad r=a(x).
$$

To justify the constructor, apply the totality proof of $a$ once.
Then apply the totality proof of $b$ by ordinary induction on $r$.
The program tree doubles as the derivation tree. The theorem about
this rule is proved in [ordinary PX](../theories/Shared/BusyBeaver/loops.px).
There is no new kernel rule.

For example, with $p(x)=x+1$ and $t=\langle p,p\rangle$, these are all
shapes through height two.

| Program | Result at 0 |
| --- | ---: |
| $p$ | 1 |
| $t$ | 3 |
| $\langle t,p\rangle$ | 7 |
| $\langle p,t\rangle$ | 6 |
| $\langle t,t\rangle$ | 46 |

The orientation matters. On the final row $t(0)=3$, then
$3\mapsto9\mapsto21\mapsto45$ before the last increment.

## Why the complete tree wins

Define $B_{p,h}$ by a counter instead of building a tree.

$$
  B_{p,0}=p,\qquad
  B_{p,h+1}(x)=1+B_{p,h}^{\,r}(r),\quad r=B_{p,h}(x).
$$

The [catalogue proof](../theories/Shared/BusyBeaver/loopcatalog.px)
works on the lists that `shortPrograms` actually computes. It proves
two statements together.

1. Every listed program is bounded by $B_{p,h}$.
2. Some listed program attains the bound simultaneously on all inputs.

At height zero every listed program is a leaf. Each round retains the
old entries and adds exactly their pairwise combinations. If $w$ was
a winner, $\langle w,w\rangle$ is available. It dominates old entries
by its first call. It dominates all combinations by comparing their
left results and then their right iterations.

The hard step is that the two executions can disagree on **both**
the value and the remaining count. The internal relation compares
$a(n)$ with $b(m)$ for *all* $n\le m$. It includes the evaluation proof
for continuing with any further iterations. Induction on the shorter
count handles the common part. Extra iterations increase the longer
side. This is why an arbitrary total guest needs some preparation.

For any stock $u$ and input $x$, [the race proof](../theories/Shared/BusyBeaver/looprace.px)
identifies the actual `trials` result with $B_{p,h}(x)$. Duplicated
leaves from the alphabet do not matter. The existing `challengeAt`
takes $h=x$ and adds one. Hence its answer is exactly

$$
  J(p)(x)=1+B_{p,x}(x).
$$

For one leaf there are $1,2,5,26,677,458330,\ldots$ distinct shapes
through successive heights. The counter stores only the height.
Equality concerns returned numerals. The exhaustive and specialized
evaluators can take very different numbers of steps.

## Reflecting the new language

Put $p_0=p$, $p_{i+1}=J(p_i)$ and $L_p(n)=p_{n+1}(n)$.
Each $p_i$ is again a valid leaf. A fixed height-$h$ tree over $p_i$
is beaten by $p_{i+1}$ whenever the tree is in the catalogue.
The [tower proof](../theories/Shared/BusyBeaver/looptower.px) shows
that higher stages preserve the gain.

In particular, for **every** fixed stage $i$ and tree $t$, the limit
$L_p$ strictly exceeds the result of $t$ on all sufficiently large
numerals. An explicit sufficient threshold is the larger of $i$ and
the fork count of $t$. Use the tree itself as its stock. The compact
program is independent of this choice. The limit is also a valid leaf.

Thus even allowing a description to name *any fixed earlier stage*
gives a strict increase in numerical expressiveness when we add
the limit. This rules out eventual agreement, including by a different
description. It doesn't assign a proof-theoretic ordinal to PX.

There are two independent implementations of the stage progression.

* `searchStage` makes a leaf that literally calls `challengeAt` over
  the preceding language. Its subcalls enumerate catalogues again.
* `loopStage` makes a leaf that computes the complete winner by height.
  It never calls a catalogue.

The [interpreter comparison](../theories/Shared/BusyBeaver/loopcompiler.px)
proves they agree at every stage and at the diagonal, even with
different implementations of the initial leaf that agree on numerals.

## Bringing in a PX certificate

A proof of totality does not imply monotonicity or numerical output.
Given any certified guest $f$, let $s$ read a numeral or score a
nonnumeral as zero. Prepare a leaf by recording

$$
 R_f(-1)=0,\qquad R_f(n)=1+\max(R_f(n-1),s(f(n))).
$$

The $-1$ case denotes the initializer. All executable inputs are
natural. [PX proves](../theories/Shared/BusyBeaver/loopseed.px) that
$R_f$ rises and strictly beats every numerical answer at that input.
The proof needs only termination on numerals.

The [Base theorem](../theories/Base/BusyBeaver/certifiedloops.px)
uses a true, well-formed hypothesis $H$ and an actual ticket for
$H\Rightarrow\mathrm{Tot}(f)$ accepted by `checkBase` at selector zero.

| Execution | Guest calls | Higher levels |
| --- | --- | --- |
| `checkedLoops` | Check the ticket through `underHypothesis` whenever the leaf needs an answer. | Enumerate all loop trees again at each level. |
| `compiledLoops` | Call $f$ directly. | Run the height counters. |

PX proves that on every numeral these return the same numeral and
beat the guest whenever its output is numerical. The complete ticket
is absent from the compiled program. On input zero with the
[add-two certificate](../examples/Shared/BusyBeaver/twosteps.px) the
two answers are 4. Replacing the proof by `Nil` drops the checked
answer to 2. Removing a check requires the license premise.

The [application to the existing progression](../theories/Base/BusyBeaver/loopladder.px)
takes the actual new program $q$ from stage $i+1$ of
[Climb](COMPRESSED-CLIMB.md). The theorem exhibits a license for
$q$ there and proves that stage $i$ has none for that code. Applied
to $q$, the compiled limit still beats every numerical guest of
stage $i$ whose ticket fits, and strictly beats $q$ itself.

The distinction between the two searches matters. **One PX guest
is fixed in advance.** The optimizer removes the proof of that
guest and every catalogue in the loop hierarchy above it. If $q$
runs its own general proof search, that computation remains inside
$q$. General PX proof trees have no known complete-tree maximum.

## The small first-order program

For successor as the guest, $R_f(n)=n+2$. Write
$C(i,h,x)=B_{p_i,h}(x)$ with that starting leaf. The
[whole algorithm](../examples/Shared/BusyBeaver/loopclock.px) reduces to

$$
\begin{aligned}
 C(0,0,x)&=x+2,\\
 C(i+1,0,x)&=1+C(i,x,x),\\
 C(i,h+1,x)&=1+C(i,h,-)^r(r),\qquad r=C(i,h,x),\\
 \mathrm{clock}(n)&=1+C(n,n,n).
\end{aligned}
$$

The second equation is the reflection step. At height zero, decrease
the stage and make the current argument the new height. The other
recursive case decreases the height at the same stage. The iteration
count is a separate natural number. No closure, ordinal comparison,
proof ticket or syntax tree needs to be built in this implementation.

[PX proves](../theories/Shared/BusyBeaver/loopclockproof.px) exact
agreement for all counts, heights and stages, and identifies the
diagonal with the exhaustive version on every input.

### Comparison with Climb

The [internal comparison](../theories/Shared/BusyBeaver/loopgain.px)
identifies $C(0,h,x)$ exactly with the old reduced recurrence $Q_h(x)$.
Write $D(x)=Q_x(x)$, local to this section. The old entry computes
$D^r(r)$ with $r=D(4)$. The first new jump is $p_1(x)=1+D(x)$.

At every $n\ge1$, a single fork with two leaves at stage 1 is already
affordable. It computes $1+p_1^s(s)$ with $s=p_1(n)$. The limit beats
that fork. Consequently

$$
  \mathrm{clock}(n)>D^{D(n)}(D(n)).
$$

The final theorem specializes to 4 and the actual `coreEntry Nil`.
This compares **PX output values**. The [binary simulation](REFLECTION-CLOCK.md)
turns the new answer into a lower bound on the running time of a
68-state machine. An [external scan count](REFLECTION-CLOCK.md#comparison-with-our-65-state-machine)
shows that it also outlasts our 65-state binary implementation.

### Fast-growing lower bound

The [checked hierarchy](../theories/Shared/BusyBeaver/loopbound.px)
uses ordinals $\omega i+h$ below $\omega^2$, represented by the
pair $i,h$. Its conventions are

$$
\begin{aligned}
 F_0(n)&=n+1,\\
 F_{\alpha+1}(n)&=F_\alpha^{n+1}(n),\\
 F_{\omega(i+1)}(n)&=F_{\omega i+n}(n),\\
 F_{\omega^2}(n)&=F_{\omega n}(n).
\end{aligned}
$$

The finite successor takes $n+1$ iterations. Both limit sequences use
$n$. These equations fix the meaning at small arguments independently
of conventions in other experiments.

The proof inducts first on $i$ and then on $h$. A fork supplies at
least $n+1$ iterations and begins at a larger input. A jump covers
the next limit by putting $n$ into the height register. PX proves

$$
  \mathrm{clock}(n)>F_{\omega^2}(n),\qquad
  \mathrm{clock}(n)>F_{\omega n+n}(n)
$$

for all $n$. The second inequality uses a more detailed index than
the first. There is no binary runtime comparison with the 111-state
machine.

### How much faster can it be?

The following upper bound is a **paper proof**. With the same
conventions, for $n\ge2$,

$$
  F_{\omega^2}(n)<\mathrm{clock}(n)<F_{\omega^2}(n+1).
$$

Put $A_{i,h}=F_{\omega i+h}$. These functions strictly increase in
their argument, exceed it and are nondecreasing in $h$ at fixed $i$.
For the last property just take the first iteration at a successor.
For strict increase, induct on $i$, then $h$. At the start of a new
block, $A_{i+1,0}(x)=A_{i,x}(x)$ increases by both comparisons in
the preceding block. Also $A_{i,h}(x)\ge F_h(x)$ by induction on $h$,
starting with $A_{i,0}(x)\ge x+1$.

We prove $C(i,h,x)<A_{i,2h+1}(x)$ for all $x\ge2$, by the same
nested induction.

* At the start, $x+2<2x+1=F_1(x)$.
* For a fork, let $a=A_{i,2h+1}$, $r=C(i,h,x)$ and
  $v=A_{i,2h+2}(x)=a^{x+1}(x)$. We have $v>r$. The inductive bound
  applies throughout the iteration because the inputs increase.
  Thus $C(i,h+1,x)\le1+a^r(r)<a^{v+1}(v)$. The strict inequality
  uses the larger starting value and at least one extra iteration.
  Two calls of $A_{i,2h+2}$ at $x$ already give this last quantity.
* For a new block put $u=A_{i+1,0}(x)=A_{i,x}(x)$. Since $x\ge2$,
  $u\ge F_2(x)>2x+1$. Therefore
  $A_{i+1,0}(u)=A_{i,u}(u)>A_{i,2x+1}(x)\ge1+C(i,x,x)$.
  The right side is $C(i+1,0,x)$, and two calls again suffice.

Finally $\mathrm{clock}(n)=C(n+1,0,n)<A_{n+1,1}(n)$, which is below
$A_{n+1,n+1}(n+1)=F_{\omega^2}(n+1)$. This locates the numerical
output of the successor instance. A different guest can contribute
its own growth.

## What would make the next step interesting?

The proof uses a largest leaf and a constructor that preserves
pointwise bounds even as iteration counts change. One way to enlarge
the fragment is to allow a choice of certified leaves from a finite
library. If a member is a pointwise maximum, the same proof should
carry through. For incomparable leaves, allowing a fresh choice at
each call can give a different answer from choosing one program once
and repeating it. A useful next theorem would characterize when a
finite set of candidates suffices to keep the maximum exact.

## Reproduction

Run from the repository root. The Base proofs load the self-checker
and its soundness proof. Use one worker.

```sh
cabal run -v0 prover-exp -- theories/Shared/BusyBeaver/loopbound.px
cabal run -v0 prover-exp -- theories/Base/BusyBeaver/loopladder.px
cabal test spec --test-option=--num-threads=1 --test-option=-p \
  --test-option='/BusyBeaver\/loop/||/BusyBeaver\/certifiedloops/||/loop /'
```

The [tests](../test/TheorySpec.hs) also replay the small examples,
compare two alphabets, exercise both counter reductions and check the
actual add-two ticket and its invalid variant. The search equivalence,
termination, diagonal escape and lower bounds are internal PX
derivations. The upper bound and concrete replays are external.
