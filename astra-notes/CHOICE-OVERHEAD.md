# One more input covers a whole tree of competitions

[Exact search](CHOICE-LOOPS.md) ·
[Loop reflection](LOOP-REFLECTION.md) ·
[Branching PX programs](../theories/Shared/BusyBeaver/choicebranch.px) ·
[Busy Beaver guide](BUSY-BEAVER-GUIDE.md)

Imagine certifying a library of programs, letting two compete,
then making the result compete with a third program. Both sides
of every competition can themselves be built this way. Evaluating
the definition literally calls searches from inside other searches.

PX proves a uniform replacement. At each competition replace the
two rivals by one fixed composition, then run a height counter.
For a finite tree $T$ of these competitions, write $E_T$ for the
exhaustive evaluator and $K_T$ for the counter. With recorded
guests, PX proves

$$
 E_T(n)\ \le\ K_T(n)\ <\ E_T(n+1).
$$

The input shift is **one for the entire tree**, independent of
depth, shape and number of leaves. The counter can run different
programs from the search at the leaves, provided they agree on
numerals. In particular, a checked wrapper can be replaced by the
guest it certifies.

The inequality compares returned numbers. It gives no bound on
time, space, or binary machine size. In particular $K_T(n)$ may be
much larger than $E_T(n)$.

## One mixed search

Each leaf is total on naturals, is nondecreasing, and returns a
number strictly greater than its input. Write

$$
 (A\star B)(x)=1+B^r(r),\qquad r=A(x).
$$

A program is a binary tree of such forks. Choose it once before
evaluation. Every repetition uses the same right subtree. Write
$M_h(x)$ for the maximum over trees of height at most $h$ with
leaves from the given stock. For one fixed seed $D$, write
$C_0(D)=D$ and $C_{h+1}(D)=C_h(D)\star C_h(D)$.

For two competing labels take $D=A\star B$. The first theorem is

$$
 M_h(x) < C_h(D)(x) \le M_{h+1}(x).
$$

Here is the case $A(x)=x+1$, $B(x)=x+2$, using the identity and
successor guests with the [recording operation](LOOP-REFLECTION.md#bringing-in-a-px-certificate).

| Input | $M_0$ | $D$ | $M_1$ |
| ---: | ---: | ---: | ---: |
| 0 | 2 | 4 | 7 |
| 1 | 3 | 7 | 10 |
| 2 | 4 | 10 | 13 |
| 3 | 5 | 13 | 16 |

The proof does not require the same label to win twice.

1. $D$ beats $A$ because every repetition advances and the fork
   adds one. It beats $B$ because $r>x$ and $r\ge1$, so even the
   first repetition reaches $B(x)$.
2. Suppose a fixed tree $w$ strictly beats every entry. Then
   $w\star w$ beats every old entry and every new $a\star b$.
   The left call gives a strictly larger count and initial value.
   Compare the common prefix of the two right iterations using
   monotonicity. At least one extra call remains.
3. The tree witnessing the upper bound starts as $A\star B$ and
   doubles with each round. It really belongs to the larger catalogue
   and realizes the counter on **all inputs**.

[The order proof](../theories/Shared/BusyBeaver/choicecover.px)
works with actual calls and their continuation laws. The
[counter proof](../theories/Shared/BusyBeaver/choicecounter.px)
relates `runChoice` to `runLoops` for arbitrary repeat counts.
It then proves the inequalities for `mixedScore`, which runs
`trials` on the output of `shortPrograms`. Thus the maximum
exists and is attained even when the optimizer never identifies
a winning label.

## A flat stock of many labels

PX proves that any non-leaf tree strictly beats every label in it.
It also proves that a lead over one list, witnessed by a member of
another list, survives any equal number of growth rounds on both
lists. These are `every_nontrivial_stock_beats_all_its_labels` and
`a_counter_preserves_any_initial_head_start`.

The following count and sharpness argument are **external**. With
$d\ge2$ labels, put one copy of each into a balanced tree $D$ of
height $k=\lceil\log_2 d\rceil$. Fill any unused slots by repeating
a label. The same argument gives

$$
 M_h(x)<C_h(D)(x)\le M_{h+k}(x).
$$

This is sharp in the worst case for a **single fixed tree over the
original labels**. Here is a family where every tree omitting a label
loses even arbitrarily far out. Keep each function in the form
$f_i(x)=x+1+c_i(x)$, with nonnegative nondecreasing offsets.
Initially all offsets are zero.

At round $s$ choose label $i=s\bmod d$ and an input $N$ beyond
all previous traces. Temporarily continue all offsets constantly.
Run all trees of height at most $s$ missing $i$ on $N$. There
are finitely many, and every run terminates. Increase $c_i$ from
$N$ onwards enough to beat every one of their answers at $N$.
They never call $i$, so their traces stay valid. Choose the next
input larger than $N$, all arguments just queried and all answers
just obtained. Future changes preserve the inequalities.

The construction is effective. To compute a function at $x$, stop
as soon as the next change lies beyond $x$. Each function is strictly
increasing and is the record of $f_i(x)-1$. Every fixed tree omitting
$i$ is defeated at infinitely many rounds for $i$. A tree covering
even the height-zero competition must therefore have at least $d$
leaves. This argument leaves open shorter descriptions using other
operations or choosing the tree at run time.

## Repeated reflection after one mixed search

Let $P(x)=1+M_x(x)$, $Q(x)=1+C_x(D)(x)$, and let $J(f)(x)=1+C_x(f)(x)$.
The [mixed-jump proof](../theories/Shared/BusyBeaver/choiceshift.px)
gives $P(x)<Q(x)\le P(x+1)$. Weak monotonicity of the original
programs suffices. If both labels are $f(x)=\max(2,x+1)$, the upper
inequality is an equality at zero.

The key to [the reflection proof](../theories/Shared/BusyBeaver/loopshift.px)
is that one more height can absorb one more input. Indeed,

$$
 Q(x)\le P(x+1)\le P(P(x))<C_1(P)(x).
$$

The last inequality uses $P(x)\ge1$ repetitions and a final
increment. Doubling the two strict bounds repeatedly gives

$$
 C_h(P)(x)<C_h(Q)(x)<C_{h+1}(P)(x).
$$

Now set $h=x$. This restores the original invariant for $J(P)$
and $J(Q)$, with the upper inequality even strict. PX checks the
result for every stage, with `searchStage` literally enumerating
trees on the left and `loopStage` computing counters on the right.
It checks the diagonal limit too. At $x+1$ the upper computation
is allowed one more stage, which only increases its score.

[The implementation proof](../theories/Shared/BusyBeaver/choicepair.px)
replaces the two labels by one call of the left program and a counted
loop of the right program. Its `pairedLeaf` needs neither label
dispatch nor tree enumeration. [The Base instance](../theories/Base/BusyBeaver/certifiedpair.px)
allows different true hypotheses and independent tickets for the two
guests. The search calls `underHypothesis` through each guest's wrapper.
The compiled term contains just their recorded programs, the paired
leaf and the counters. The theorem assumes the two licenses. Any
search performed **inside** an original guest still runs.

## A new mixed search at every branch

Here a tree $T$ describes a hierarchy of competitions. It has a
different role from the little program trees enumerated within
one competition. A leaf selects a total guest by name and records
its scores. An internal node combines the two functions delivered
by its children.

| At a node with children $L,R$ | Program at input $n$ |
| --- | --- |
| `branchingSearch` | $1+M_n(E_L,E_R)(n)$ |
| `branchingCounter` | $1+C_n(K_L\star K_R)(n)$ |

An earlier stage can now occur on either side of the next contest.
The input estimate from the previous section has its strict inequality
on the wrong side for a direct induction. Use instead

$$
 p(n)\le q(n)<p(n+1).
$$

Here $p$ denotes the exhaustive child and $q$ its replacement.
At a leaf the two answers coincide, and recording adds at least
one over the previous record. This establishes the strict upper
inequality even for a constant guest.

For another such pair $a,b$, put $U=p\star a$ and $V=q\star b$.
The [interleaving proof](../theories/Shared/BusyBeaver/loopinterleave.px)
shows $C_h(U)(n)\le C_h(V)(n)<C_h(U)(n+1)$.
For the forward comparison use the weak order of both children.
For the reverse comparison the first calls give $q(n)<p(n+1)$.
This strict gap allows the corresponding right calls to use
$b(x)<a(y)$ whenever $x<y$. It survives every common iteration and
the longer side still has extra calls. The same reasoning works
when both children are doubled.

The [branching proof](../theories/Shared/BusyBeaver/choicebranch.px)
uses the first theorem at height $n$ twice, once at each input.
Writing $M_h$ for the competition between $p$ and $a$,

$$
 M_n(n)<C_n(U)(n)\le C_n(V)(n)<C_n(U)(n+1)\le M_{n+1}(n+1).
$$

Adding one proves the invariant for the parent. Structural induction
gives `one_input_covers_an_arbitrary_tree_of_competitions`.
The hypothesis `matchingLibraries` requires a program at each atomic
label in both libraries, totality on numerals for the compiled guest,
and agreement of its answers with the search guest. The tree can have
any finite shape, fixed for the three compared evaluations.

### How much can the answer change?

Use an identity guest at every leaf. Its record is successor.
The [executable checks](../test/TheorySpec.hs) include the left-hand
chain below.

| Hierarchy | Search at 0 | Counter at 0 |
| --- | ---: | ---: |
| $A$ | 1 | 1 |
| $(A,B)$ | 2 | 4 |
| $((A,B),C)$ | 3 | 10 |
| $(((A,B),C),D)$ | 4 | 22 |

With $A,(B,C)$ instead, the answers are 3 and 257. The first call
returns 1, so the right subtree runs once **at 1**. For two leaves
the paired seed is $D(x)=2x+3$. At 1 the counter for that pair
returns $2+D^5(5)=255$. The parent adds the fork increment and the
jump increment.

### A link back to the two-rank clock

If every leaf uses the same total guest with record $p$,
[PX proves](../theories/Shared/BusyBeaver/choicedepth.px) that
**the exhaustive answer depends only on the height**
of the hierarchy. At height $d$ it is $J^d(p)$. Induct on the
tree. One child has height $d-1$ and its answer dominates the
other child's on every input, since a jump beats its seed.
The complete tree over that winning child attains the mixed
maximum. This gives exactly one more jump.

Among all shapes of height at most $d$, the complete hierarchy
[maximizes the counter](../theories/Shared/BusyBeaver/branchmaximum.px).
Each child counter is bounded by the complete
one at height $d-1$ by induction and monotonicity of the fork and
jump. For a shorter child, first extend it by joining it to a copy
of itself, which increases its answers. If $K_d$ denotes this
largest counter, then

$$
 K_0=p,\qquad K_{d+1}(x)=1+C_{x+1}(K_d)(x).
$$

Indeed, the first fork just gives the complete counter a head start
of one height. Repeated subtrees can share a single stage index.
For $p(x)=x+2$ this changes only the reset rule of the [reflection
clock](REFLECTION-CLOCK.md), from height $x$ to height $x+1$.
At depth $n+1$ the exhaustive value on $n$ is the original
$\mathrm{clock}(n)$. The stronger reset gives a value strictly
between $\mathrm{clock}(n)$ and $\mathrm{clock}(n+1)$, since
the upper computation at $n+1$ can also afford one more stage.
[PX checks this strict comparison](../theories/Shared/BusyBeaver/branchclockproof.px)
and [a stronger lower bound](../theories/Shared/BusyBeaver/branchbound.px).
The [branching clock](BRANCH-CLOCK.md) implements the new reset
in 61 states at input 4 and 68 states at input 8.

For a fixed **number of leaves**, the complete hierarchy may exceed
the available budget. Which grouping at a given height gives the
largest counter under that additional constraint?

## Rechecking

```sh
cabal run -v0 prover-exp -- theories/Shared/BusyBeaver/branchbound.px
cabal run -v0 prover-exp -- theories/Base/BusyBeaver/certifiedpair.px
```

All the PX modules above are Shared except the license application
in Base. The Base import loads the self-checker soundness proof.
The isolated regression test took 228 seconds with one worker and
5,453 MiB of total memory reported by GHC with
`+RTS -A12m -M7200m -F1.5 -s`. The results require no new kernel
rules, Markov's principle or Agda postulates. A state count for
compiling a general competition with different guests remains open.
