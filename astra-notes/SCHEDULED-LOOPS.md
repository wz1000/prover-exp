# When greedy evaluation gives a legal winner

[Competing leaves](CHOICE-LOOPS.md) ·
[PX schedule theorem](../theories/Shared/BusyBeaver/choiceschedule.px) ·
[PX lower bound](../theories/Shared/BusyBeaver/choiceminimum.px)

There is a class of loop languages where the best instruction keeps
changing forever, yet two fixed programs suffice at every height.
A counter can compute their maximum without deciding which instruction
to call. PX proves agreement with exhaustive search, constructs an
attaining tree and proves that no single tree suffices even if we
discard an arbitrary initial segment of the inputs.

The indices below count numerical inputs and tree heights. One
program means one fixed labelled tree. Its right child has to stay
fixed throughout a repetition.

## A condition on the leaves alone

Let $g_a(n)$ be the result of leaf $a$. Assume the leaves are total,
nondecreasing on the naturals and strictly advance their argument.
Put $p(n)=\max_a g_a(n)$ and let $q(n)$ pick an attaining label.
The maximum of finitely many such maps still has all three properties.

The fork rule is

$$
 (ab)(n) = 1 + b^r(r),\qquad r=a(n).
$$

The [earlier counterexample](CHOICE-LOOPS.md#what-the-program-is-allowed-to-do)
shows what can go wrong with replacing the leaves by $p$. It can
silently change the label between two calls of the same right child.

Here is a sufficient condition to justify the replacement. Find a
schedule $s$ such that

$$
 \boxed{\displaystyle q(p(n)+h)=s(h) \quad\text{for every }n,h.}
$$

So the best label on a shifted answer may depend on the shift, but
it must be independent of which input produced that answer. Only
leaf values occur in the test. We need no information about the
execution times of the leaves. Ties may be resolved to make the
condition hold.

The fixed stage and diagonal in the [earlier two-tree example](CHOICE-LOOPS.md#two-shapes-from-the-structure-of-totality-proofs)
satisfy this condition with a constant schedule. Every winning leaf
answer has already passed the crossover point. The alternating
budgets below give a nonconstant schedule.

### The generated program

For any starting label $a$ build

$$
 T_{0,a}=a,\qquad T_{h+1,a}=T_{h,a}\,T_{h,s(h)} .
$$

The two children are joined by the fork rule. The generated trees
at one height differ only at the leftmost leaf. Choose $a=q(n)$ once,
before running the program.

To compute just the score, run the ordinary [height counter](../theories/Shared/BusyBeaver/loops.px)
with leaf $p$,

$$
 C_0(n)=p(n),\qquad
 C_{h+1}(n)=1+C_h^r(r),\qquad r=C_h(n).
$$

This computation needs neither $s$ nor $q$ when $p$ is available
directly. The two functions describe why the answer is legal.
`scheduledTree` is a separate PX generator for the explicit witness.

### Why the same right tree works

The invariant is that every $C_h(n)$ has the form $p(v)+h$ for
some $v$. Think of $v$ as the input at the very last leaf call.
At height zero this is immediate. At a fork the left answer $r$
is positive, so there is a last right call. Its result has the
old form, and the fork adds one.

Every input to the right child at height $h+1$ therefore has the
form $p(v)+h$. This includes the first one, $r$. The schedule says
that $T_{h,s(h)}$ wins at **all** of them. Thus the legal right tree
can keep up with the scalar evaluator throughout the repetition.

To bound competitors, first maximize the left answer. Increasing
the initial argument and count cannot hurt a fixed right program.
At a single step the common winner bounds any competitor. The
[repetition proof](../theories/Shared/BusyBeaver/choicepower.px)
handles the possibility that the losing program now runs from a
different argument. Use monotonicity to run that same program from
the larger argument, then apply the induction hypothesis there.
The proof never assumes that the competitor's smaller answers have
the special form.

[PX proves](../theories/Shared/BusyBeaver/choiceschedule.px) equality
between the returned numerals of `runLoops` on the scalar maximum,
`runChoice` on the generated tree and `trials` on the whole catalogue.
It also proves membership of the tree and optimality against every
entry. The catalogue includes programs shorter than the budget.

## What schedules can occur?

Suppose two winning leaf scores differ by $d$, say
$p(m)=p(n)+d$. Then

$$
 s(h+d)=q(p(n)+h+d)=q(p(m)+h)=s(h).
$$

[PX proves](../theories/Shared/BusyBeaver/choiceperiod.px) that every
such gap is a period of the schedule. In particular, if any two
winning scores are consecutive, $s$ must be constant and the same
label must be selected on every input from $p(0)$ onwards.

There is an exact arithmetic test for the schedule condition, as a
paper corollary. Let $D$ be the greatest common divisor of all
positive differences $p(n)-p(0)$. There is a positive difference
because $p$ strictly advances every argument. A schedule exists for
the chosen selector $q$ **if and only if** $q$ has period $D$ on
the inputs starting at $p(0)$.

* For necessity, the positive difference of two unequal periods is
  again a period. Use the smaller period to compare the two shifts
  at a common input. The Euclidean algorithm gives the gcd of any
  finite collection of periods. Successive gcds stabilize since
  they can decrease only finitely often. Now $q(p(0)+h)=s(h)$.
* For sufficiency, every $p(n)$ is at least $p(0)$ and differs from
  it by a multiple of $D$. Take $s(h)=q(p(0)+h)$.

This characterizes this particular compilation rule. It is neither
a decision procedure for arbitrary PX programs nor a necessary
condition for every possible way to compress a search.

## Why one program can be impossible

There is a lower bound independent of the schedule hypothesis.
[Every winning tree starts with an optimal leaf](../theories/Shared/BusyBeaver/choiceleft.px).

Suppose a left child returns $x<r$ at some input where $r$ is
available. Keeping its right child $b$ unchanged gives

$$
 b^x(x)\le b^x(r)<b^r(r).
$$

Monotonicity gives the first inequality. The extra calls strictly
advance the result, even for a map with plateaus. A winner must
therefore have an optimal left child. Also, a retained shorter tree
cannot win at the next height, since using it as a left child
improves it. Repeat down the left edge.

The two directions give an exact count under the schedule condition.
Fix any set of inputs. The smallest family of height-bounded trees
covering the maxima there has the same size as the smallest set of
labels covering the leaf maxima there. Projection onto first leaves
gives the lower bound. [PX proves the converse construction](../theories/Shared/BusyBeaver/choicelift.px)
even for ties. Use $T_{h,a}$ for each label in the set. Any label
tied with $q(n)$ gives exactly the same first answer, so the same
remaining tree still works. The cardinality statement is a paper
corollary of these two PX maps.

## Alternating proof budgets

Take any PX program $f$ that terminates on numerals. Record its
answers using the [existing running record](../theories/Shared/BusyBeaver/loopseed.px),

$$
 R(-1)=0,\qquad R(i)=1+\max(R(i-1),\operatorname{numeric}(f(i))).
$$

The initializer uses a formal $-1$. The implementation starts at zero.
Nonnumerical answers score zero. The record strictly increases even
if the guest's answers decrease.

At input $n$ make two budgets available, $n$ and $n+1$. One row
always takes the odd budget from the pair, the other takes the even
budget. Name each row by the parity of the **input on which it
wins**. Use the existing [even score encoding](../theories/Shared/Difference/score.px)
to pay twice the record.

| Input | Row `Even` | Row `Odd` | Winner |
| --- | ---: | ---: | --- |
| $n$ even | $2R(n+1)$ | $2R(n)$ | `Even` |
| $n$ odd | $2R(n)$ | $2R(n+1)$ | `Odd` |

Either row advances strictly beyond its input and is nondecreasing.
The largest budget in one pair is the smallest in the next.
The [PX budget proof](../theories/Shared/BusyBeaver/choicebudget.px)
also proves the strict improvement for an extra step. Consequently

$$
 p(n)=2R(n+1),\qquad q(n)=n\bmod 2,\qquad s(h)=h\bmod 2.
$$

Doubling is a deliberate choice of output representation. It ensures
that every winning leaf answer is even. Every fork then contributes
one to the shift. Merely splitting a sequence of proofs into even
and odd subsequences would not ensure this property.

Write the labels as $E,O$. The generator gives the following minimum
families at the first three heights.

| Height | Even input | Odd input |
| ---: | --- | --- |
| 0 | $E$ | $O$ |
| 1 | $EE$ | $OE$ |
| 2 | $(EE)(OE)$ | $(OE)(OE)$ |

The height-two right child always starts on an odd argument and
returns an odd answer. It is safe to run $OE$ again every time.
The next level has an even argument for its right child.

[PX proves sufficiency](../theories/Shared/BusyBeaver/choicealternating.px)
for every $f$ terminating on numbers. [PX also proves necessity](../theories/Shared/BusyBeaver/choiceminimum.px).
For every height and every cutoff, some two consecutive inputs above
or at that cutoff have disjoint sets of maximizing trees. Each needs
a different first leaf, even allowing arbitrary ties further down.

With $f(n)=n+1$ the record is $n+2$ and the scalar leaf computes
$2n+6$. At height one, starting on zero gives $r=6$ and then

$$
 6\longmapsto18\longmapsto42\longmapsto90\longmapsto186
 \longmapsto378\longmapsto762.
$$

The fork returns **763**. The [evaluator tests](../test/TheorySpec.hs)
compare all three implementations and check the generated trees
through height five without attempting to run their enormous scores.

## Putting the proof progression in the budget

In [Base PX](../theories/Base/BusyBeaver/alternatingladder.px), fix
a stock $u$ and take the proof progression built by `climbFrom`.
Write $H_i$ for its hypothesis at stage $i$ and $Q_i$ for its
distinguished program. The new guest is the diagonal

$$
 f_u(i)=Q_{i+1}(i).
$$

On budget $i$ it constructs the next stage and runs the program
newly licensed there. PX proves that it runs on every numeral.
No assumption of monotonicity on this diagonal is needed.

For this guest the two budget rows use the record of actual successive
proof stages. At input $n$ the winning leaf includes the record through
$n+1$, so it has seen the program from stage $n+2$. Both rows already
include $Q_{n+1}(n)$. For every outer height $h$, PX proves

* $Q_{n+1}$ has a selector-zero license under $H_{n+1}$ and none
  under $H_n$.
* The scalar counter equals the scheduled program and the full race.
* Its result strictly exceeds $Q_{n+1}(n)$ and every numerical
  answer at $n$ from an $H_n$-licensed guest whose whole proof packet
  fits the height-$n$ catalogue over $u$.

The input controls how far up the proof progression we go. The
outer height controls how many levels of loops we allow. They are
independent parameters. The program generating $Q_i$ still pays
for whatever search $Q_i$ does. The theorem removes the **outer**
catalogue. It says nothing about an optimal binary Turing machine
state count or the provability of the counter's own totality under
$H_n$.

## Any prescribed finite number of winners

This generalization is a paper corollary. The PX instance above uses
two labels. For $d\ge 2$, offer the budgets

$$
 n,n+1,\ldots,n+d-1 .
$$

Row $a$ takes the unique budget $i$ in this range with
$i\equiv a-1\pmod d$. Pay $d R(i)$. That budget is nondecreasing
as the window moves. All rows strictly advance their argument.
The largest budget wins uniquely, so

$$
 p(n)=d R(n+d-1),\quad q(n)=n\bmod d,\quad s(h)=h\bmod d.
$$

Every label is forced on arbitrarily large inputs. Exactly $d$
fixed programs suffice and are required at every height, even on
any final segment of the natural numbers. This gives every finite
width alongside the [unbounded example](CHOICE-LOOPS.md#why-totality-and-monotonicity-alone-cannot-give-a-small-list).

## Rechecking

```sh
cabal run -v0 prover-exp -- theories/Shared/BusyBeaver/choiceschedule.px
cabal run -v0 prover-exp -- theories/Shared/BusyBeaver/choiceperiod.px
cabal run -v0 prover-exp -- theories/Shared/BusyBeaver/choicelift.px
cabal run -v0 prover-exp -- theories/Shared/BusyBeaver/choiceminimum.px
cabal run -v0 prover-exp -- theories/Base/BusyBeaver/alternatingladder.px
```

Only the last check needs the Base reflection development.
The shared proofs are independent of Markov's principle.
