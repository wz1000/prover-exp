# From a PX theorem to a Busy Beaver candidate

[The 111-state machine](MATRIX-MACHINE.md) ·
[Exact loop reflection in PX](LOOP-REFLECTION.md) ·
[Competing loop programs](CHOICE-LOOPS.md) ·
[Alternating proof budgets](SCHEDULED-LOOPS.md) ·
[The single-call bound](MATRIX-MACHINE.md#can-the-lower-bound-be-written-as-one-fast-growing-call) ·
[Saved comparison tables](CHAMPIONS.md)

The design question is how much of the reason a program terminates
has to travel with it. An ordinal or a type derivation used only in
the proof costs zero machine states. If the program *reads* proofs
to decide what to run, the machine has to pay for that decision.

For ordinary binary $BB(s)$ we want one table $M$, starting on blank
tape, such that

$$
 \#\mathrm{states}(M)\le s,\quad M\text{ halts},\quad
 \mathrm{steps}(M)>L.
$$

Count the transition into the external halt. These three statements
imply $BB(s)>L$ by padding. The proof can be arbitrarily long.
Even a proof that a program returns a huge integer needs a cost
argument. Writing $m$ ones on blank tape costs at least $m$ steps.
Returning a short expression denoting $m$ gives no such guarantee.
The matrix machine counts actual deletions instead.

## Where the long runs come from

**Iteration** gives a numerical benchmark. In the matrix convention
$F_0(x)=x+1$ and $F_{a+1}(x)=F_a^{x+1}(x)$. For example $F_2(2)$
runs $F_1$ three times, $2\to5\to11\to23$. At a limit index replace
it by a lower index chosen using the input. A large answer can now
buy both a large number of calls and a more powerful routine to call.
The [early finite PX examples](RANK-DESCENT.md) use lower-case $f$
with $x$ calls per successor. The two conventions even disagree on
$f_1(x)=2x$ versus $F_1(x)=2x+1$.

**Transfinite induction** justifies recursion that appears to be growing.
Take the [one-row rewrite](MATRIX-PROGRESSION.md#reading-a-forest-as-one-row)
$(0,1,1)\to(0,1,0,1,0,1)$ at input 2. The list doubles in length.
Reading it as depths in a forest, the rank goes from $\omega^2$ to
$\omega\cdot3$. If each step decreases a well-founded rank there
can be no infinite run. Proving enough steps occur requires a second
argument. A program that discards the entire forest at once would
also satisfy descent.

**Self-application** matters when a program can consume code. A quine
reproduces its own text. The useful operation here is to check another
program's totality proof, run it and beat its score. On a separate
input branch, running the guest on its own ticket rules out
self-certification. The binary matrix controller does neither. It
builds a new matrix using the last output.

## Which machines inspired which decisions?

These are summaries of the linked analyses. We have direct local
comparisons for the 33-state table and use the short BM4 field
operations in our controller. The other authors' results are reported
with their own conventions.

For the matrix rows let $B_h$ consist of a column of $h$ zeros
and a column of $h$ ones. With $\Lambda=\lim(\mathrm{BMS})$,
$D(x)=F_\Lambda(x)=F_{B_{x+1}}(x)$ picks a different height for each
input. The next level $G(x)=F_{\Lambda+1}(x)=D^{x+1}(x)$ picks a
fresh height on every iteration, including iterations within one call.

| Binary states | What the machine does | Design lesson |
| ---: | --- | --- |
| [5](https://www.sligocki.com/2024/09/20/collatz-coincidence.html) | For the Marxen–Buntrock machine, Michel's configuration $M(n)$ goes from $3k$ to $5k+6$, from $3k+1$ to $5k+9$, and halts from $3k+2$. Starting at 0 gives $6,16,34,\ldots,12284$ before halt. | This one residue trajectory suffices. No general Collatz conjecture enters. |
| [33](SEVEN-PASSES.md) | The table credited to 67 repeatedly deletes the last zero or copies and shifts a block starting at the nearest smaller predecessor. A Veblen rank decreases. A sweep turns the final width into a new maximal chain. | Reuse the output as program text. Our version spends a smaller first seed to get seven passes in place of six. |
| [65](https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb64-65/README.md) | hzyhhzy's table implements a fixed-copy matrix descent. Counting deletions yields a runtime above $D(7)$, with $D=F_{\lim(\mathrm{BMS})}$. | A fixed number of copies per cut suffices even though the function used in the comparison has variable inputs. |
| [141](https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/adaptive-one-y-141-milestones/PROOF.md) | Maxilism's adaptive machine accumulates blank space during deletion. It uses the result to increase matrix height and set a budget for further passes. | This realizes the extra iteration at the level of the whole matrix system. The author's bound is $G(D(7))$ for $G=F_{\Lambda+1}$. |
| [208](https://github.com/hzyhhzy/busy-beaver-results/blob/a133094e9efe2045c8634bf8036f9b0b4273fa3e/bb208/README.md) | The free-return program saves a table, a level and a map. It can return to the saved table with a translated copy of the current one. The machine iterates an accelerated version 256 times. | The proof relates the resulting call trees to finite-order arithmetic. The [machine](https://github.com/hzyhhzy/busy-beaver-results/blob/a133094e9efe2045c8634bf8036f9b0b4273fa3e/bb208/machine.md) uses 133 binary grammar rules and 75 further states with shared startup and evaluation. |
| [334](https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bb-x-2/cc-omega-334-milestone/README.md) | A compressed writer supplies a program that generates bounded-depth $CC_\omega$ derivations. It normalizes typed terms, counts tree leaves and uses this number as a new budget. | Strong normalization justifies the work. The evaluator fits in 51 states, but the writer costs 283. See the [encoding and cost proof](https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bb-x-2/cc-omega-334-milestone/PROOF.md). |

The [33-state comparison](SEVEN-PASSES.md#comparing-the-actual-runs)
bounds the old runtime from above and the new one from below. The
extra pass wins even after paying for the weaker start. That is stronger
evidence than comparing two published lower bounds. The separate
[detour experiments](CHAMPION-DETOURS.md) add steps by returning to the
same tape and head after a longer route.

## A program with an internal termination proof

In [descent.px](../examples/Shared/BusyBeaver/descent.px) the blank
entry is just

```px
def beaverFour = fun z -> let n = [z,z,z,z] in growRank [[[[n]]]] n n
```

`growRank` takes a rank tree, a repetition count and an argument.
An empty rank increments. Otherwise it cuts the rank at the current
argument $x$, runs the lower routine $x$ times starting at $x$, and
continues with the remaining repetitions.

* [PX descent](../theories/Shared/Ordinals/rankdescent.px) assigns the
  tree a Veblen witness. A cut is the projection of some smaller
  witness. It need not be uniquely determined. Even duplicating a
  summand to satisfy a normal form restriction can be invisible in
  the projection. No ordinal comparison runs on tape.
* [PX totality](../theories/Shared/Ordinals/rankgrowth.px) uses transfinite
  induction for a single application and ordinary induction for the
  finite repetition count. The induction premise is discharged at
  height four.
* [PX growth](../theories/Shared/BusyBeaver/ranklower.px) bounds the
  answer from below by induction on evaluation depth, using the
  length retained or generated by a cut. On input $n\ge1$ a closed
  program with $n+3925$ forks scores at least $f_{n+2}(n)$ in the
  PX output game. At four, this gives 3,929 forks and $f_6(4)$.
* The [compiler](../machine/Compiler.hs) gives **560 working states**
  for the blank entry. The source proof establishes the numerical
  result. A general proof relating emitted transitions to PX evaluation
  remains open.

The [generated-height variants](RANK-DESCENT.md#two-different-ways-to-feed-a-result-back)
compile to 573 and 601 states. Generating a new tower from an answer
is cheap here. Justifying induction at every generated height is the
missing part of the uniform PX proof.

## What the reflective program gains

Here is an entire [guest program and certificate](../examples/Shared/BusyBeaver/twosteps.px).

```px
def twoSteps = fun x -> S :: S :: x

theorem two_steps_under_the_empty_plan :
  Nil = Nil -> forall x. exists k y. Eval k Nil (App (Quote twoSteps) (Quote x)) y
proof
  intro hyp x exists 1 (S :: S :: x) evaluate
qed
```

The hypothesis is trivial. Given any tree, exhibit evaluation depth 1
and the answer with two successor tags prepended. The kernel checks
the evaluation. On a numeral the result is $x+2$. On other trees the
function still returns. Depth here is an evaluator parameter. The
binary running time has different units.

The [finite progression](COMPRESSED-CLIMB.md) starts with
$P_0(n)=n+1$ and $H_0$ the equality of Nil with itself.
At stage $i$ the checker accepts a ticket containing $f$ and a proof
of $H_i\Rightarrow\mathrm{Tot}(f)$, restricted to the evaluation
fragment at selector zero. On a numeral $n$ the program enumerates
trees of height at most $n$ over a fixed collection of atoms. Rejected
tickets and nonnumerical answers score zero. An accepted program runs
to completion. Set

$$
 C_i(n)=1+\max\{n,P_i(n),\text{scores of all fitting tickets at }n\},
 \qquad r=C_i(n),\qquad P_{i+1}(n)=C_i^r(r).
$$

Each fresh call can afford a larger search. The next hypothesis is
$H_{i+1}=H_i\land\mathrm{Tot}(P_{i+1})$. There are two reasons this
is sound and interesting.

1. The surrounding PX theory proves that the restricted checker
   accepts only true totality claims under true hypotheses. The
   catalogue is finite, so its maximum exists. Induction proves the
   next hypothesis true. No timeout or halting oracle is needed.
2. On a nonnumeral ticket $t$, the new program runs the certified
   guest on $t$ and beats any numerical result. If stage $i$ certified
   this very program, applying it to that ticket would give a number
   larger than itself. Stage $i+1$ can certify it by projecting the
   new conjunct. This step separates program codes. The
   [eventual dominance result](COMPRESSED-CLIMB.md#the-price-of-the-original-proof-is-enough)
   separately uses a growing stage index to separate numerical behavior.

For the [transfinite version](MATRIX-PROGRESSION.md) an expansion
$a[i]$ picks a child. A proof at $a$ may use the totality of children
in a finite plan. A numerical call at $a$ always has the child program
at input $n+1$ as a competitor when $a[n]$ exists. The same rule
controls what can be assumed and what must be beaten.

| Result | Evidence |
| --- | --- |
| Sound children justify the parent. The parent inherits the child's proofs and can certify the child's program. | [Internal PX](../theories/Base/BusyBeaver/localstep.px) and [certificate transformations](../theories/Base/BusyBeaver/nodeclaims.px). |
| Strict increase through the Cantor forests and their two-row top, and a numerical bound beating Hardy at $\varepsilon_0$. | [Internal PX](../theories/Base/BusyBeaver/forestchain.px) and [growth proof](../theories/Base/BusyBeaver/forest.px). |
| The same bounds and strict inclusions for the actual raw matrix nodes through $B_2$. | [Internal PX](../theories/Base/BusyBeaver/matrixchain.px) and [raw growth proof](../theories/Base/BusyBeaver/matrixgrowth.px). |
| With comprehension, all nodes reached from $B_3$ are sound and total. The positive staircases form a strict chain starting at $B_2$ and bounded by $B_3$. | [Labelled forest induction](LABELLED-FORESTS.md) and [PX certificate comparisons](../theories/Base/BusyBeaver/thirdchain.px). The program at $B_3$ on $j>0$ beats its selected staircase on $j+1$. |
| At $\Lambda$, soundness of all positive-height seeds implies soundness and strict extension. | [Internal PX implication](../theories/Base/BusyBeaver/matrix.px). The universal premise is open internally. |
| All these matrix passes terminate and the fast-growing comparisons hold at $\Lambda$. | External arguments using [Hunter's well-ordering theorem](https://arxiv.org/abs/2307.04606) and the linked counting results. No end-to-end Agda or PX proof. |

The [guest above makes a measurable difference](MATRIX-PROGRESSION.md#a-measurable-contribution-from-a-proof).
The encoded ticket has height 126. At the empty matrix it beats the
reserved $x+1$ once it fits. Even starting at 7 the first return
makes a later budget exceed 126. With the guest's atoms available, an
external induction gives a strictly larger final answer than the
version without proof search. How much of that advantage survives
a binary state budget is open.

## What is actually on the tape?

### Compiling source

[Compiler.hs](../machine/Compiler.hs) handles a first-order fragment
with fully applied calls, recursion, bindings, equality and case
analysis on leaves and pairs. It lowers the code to stack operations.
The tree `[[],[]]` has preorder word `10100`, using 1 for a fork and
0 for a leaf. [Binary.hs](../machine/Binary.hs) interleaves three bit
stacks, with a live row encoded as `1abc`, and writes unary return
addresses on the other side of the origin. A self tail call can jump.
A unique return site needs no address. The program is in the control
states. We have no general compiler for all of the reflective PX code.

### Specializing a recurrence

* **61 or 68 states**. The [branching clock](BRANCH-CLOCK.md)
  computes the largest compiled answer among all competition trees
  of depth at most $n+1$ with successor at every leaf. Copying $x+1$
  ones gives it an extra height on each stage change. At input 4 it
  outlasts the original 68-state reflection clock in 61 states. At
  input 8 it runs for more than $F_{\omega^2}(8)$ steps in 68 states.
* **65 states**. [Climb](COMPRESSED-CLIMB.md#what-remains-on-a-binary-tape)
  keeps the predecessor, removes all other competitors and uses a
  convenient successor offset. Now $Q_0(x)=x+2$ and
  $Q_{i+1}(x)=1+Q_i^b(b)$ with $b=Q_i(x)$. For instance
  $Q_1(0)=1+Q_0^2(2)=7$. Its tape stores pending calls, a rank and a
  counter. PX proves $Q_k(n)\le1+P_i(m)$ when $k\le i$ and $n\le m$.
  This handles changes in both the next program and its next argument.
  The resulting machine is [much weaker than the published 65-state matrix machine](COMPRESSED-CLIMB.md#comparison-with-the-records).
* **68 states**. The [reflection clock](REFLECTION-CLOCK.md) resets
  an inner height to the current argument when the stage drops.
  The tape computes the exact recorded-successor instance of the PX
  loop limit at 4. Its final population exceeds $F_{\omega^2}(4)$.
  The comparison is internal to PX and the tape simulation is a
  paper proof with executable boundary checks.
* **98 states**. [Regrowth](RANK-DESCENT.md#binary-representation)
  represents a forest by parentheses, increments the counter on
  every rewrite and converts the first answer into a new tower.
  PX proves the two-stage program total. Tape correspondence is
  tested on small examples.
* **99 states**. The [depth clock](DEPTH-CLOCK.md) iterates the
  operation that makes a new progression of programs. Its first
  answer $Y$ selects reflection depth $2Y$ for the second run.
  For $G=F_{\omega^\omega}$ its [binary table](DEPTH-TAPE.md)
  takes between $G^2(6)$ and $G^3(6)$ steps on a blank tape.
* **111 states**. [Matrix](MATRIX-MACHINE.md) keeps the two uses of
  the first large answer in the [PX matrix program](MATRIX-PROGRESSION.md#what-survives-compression).
  Within a pass it replaces the entire stack of calls with a fixed-copy
  matrix rewrite. The PX output at 12 and the binary running time
  share a lower bound. We have no equality or ordering between them.

The last table adapts [hzyhhzy's field operations](https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb68/README.md)
and stores a parent pointer as a unary distance. A null
field has three ones. A parent $d$ slots back costs $d+5$ ones.
Deleting a field enlarges a gap. The machine recycles that space
into the width register $W$. A unary fuel register $P$ bounds the
number of passes. The first small pass produces $W=64,P=4$, so
$x=W/4-4=12$. The next pass uses a matrix of height $2x+6=30$.

The [counting argument](MATRIX-MACHINE.md#a-uniform-estimate-for-a-single-pass)
shows a pass costs more than $D(x)$ steps and, on return, supplies
a new $x'>D(x)$. Call the first large return $y$. Fuel is now zero.
A one-time refill with $4(y+4)+1$ allows $y+5$ more passes. Fuel falls
by four and the pass at one halts. Thus the final pass costs more than
$D^{y+5}(y)>G(D(12))$. The machine needs no representation of $\Lambda$
as an ordinal constant and no interpreter for the formula.

The [blank replay](../test/MatrixSpec.hs) checks every bit at the
fourteenth positive cut of the height-30 pass, 1,171,235,980 transitions
from blank. The state count and this checkpoint are reproducible.
The argument for the rest of the run uses the tape invariants and
the external descent and counting results.

One binary state has two instruction slots. Two phases can share it
if they require disjoint reads or if their instructions agree on every
common read after assigning target states. The [packing certificate](MATRIX-MACHINE.md#reproduction)
combines 169 phases into 111 states. A set of 111 pairwise incompatible
phases proves optimality for this way of merging the given phases.
Going below 100 requires changing the algorithm, encoding or allowed
implementation of a phase.

## Other questions these experiments answer

* [Exact small values](ORDINARY-VALUES.md). PX proves both upper and
  lower bounds at two and three states by checking a search through
  partial tables. The step maxima are 6 and 21.
* [Recurrent signals](BINARY-BUSY-BEAVER.md). A 1,182-state machine
  runs forever, using recency of signals to make the right answer recur.
  The scoring rule allows nonhalting behavior.
* [Provability](PROVABLE-BUSY-BEAVER.md). The 2,305-state contradiction
  search and 3,382-state ceiling search are designed to run forever
  under the stated assumptions. The latter would outlast a numerical
  bound if it ever found a proof of one. These experiments target
  limits on proofs of upper bounds.

The [first-order loop clock](LOOP-REFLECTION.md) removes every layer
of search in a restricted language. PX proves exact agreement with
the exhaustive evaluator and a strict gain over Climb's reduced PX
program. The [original table](REFLECTION-CLOCK.md#packing-and-reproduction)
and [both branching tables](BRANCH-CLOCK.md#packing-and-reproduction)
include the blank-tape writer.

When a leaf can call either a fixed stage or the diagonal limit,
[two trees suffice](CHOICE-LOOPS.md#two-shapes-from-the-structure-of-totality-proofs)
for the exact maximum. They differ only at the leftmost leaf. The
ordering of stages matters. For two arbitrary advancing monotone
leaves every complete labelling can be necessary.

[Allow one more input](CHOICE-OVERHEAD.md) and the situation changes.
PX proves that each node of a finite tree of competing recorded
guests can be replaced by one composition and a height counter.
One input unit covers the whole tree. The corresponding Base theorem
removes the checks for two independently licensed guests through
every subsequent loop stage and the diagonal limit.

[Lifting a progression](DEPTH-CLOCK.md#one-constructor-used-at-two-types)
makes the reflection depth itself programmable. PX proves that
all the nested searches can be removed at once and that one
first-order stack interpreter works at every depth.

[Promotion towers](PROMOTION-TOWERS.md) make the order of the
operation programmable as well. A PX logical relation at level zero
handles every finite order. The resulting programs beat benchmarks
at $\varepsilon_0$, $\varepsilon_\omega$ and
$\varepsilon_{\omega^\omega}$ with the indicated fundamental
sequences. The [Veblen clock](VEBLEN-CLOCK.md) repeats this
construction over families. The first diagonal has benchmark index
$\varphi_\omega(0)$. Making the limit into an operation that can
be repeated gives [blocks of jumps](VEBLEN-CLOCK.md#whole-blocks-of-jumps)
and a second diagonal at $\varphi_{\omega^2}(0)$. A
[series of varying blocks](RANK-SERIES.md) lets the clock iterate
the operation that lengthens a block. The resulting benchmark index
is $\varphi_{\Theta}(0)$ with $\Theta=\omega^{\omega^{\omega^\omega}}$.
[Rank towers](RANK-TOWERS.md) represent the full predicate on
these blocks at level one and promote the operations at all
finite orders. Their diagonal reaches $\varphi_{\varepsilon_\omega}(0)$.
The [Gamma clock](GAMMA-CLOCK.md) turns induction along a Veblen
order into a rank extension. Each fixed height has a proof schema.
Its diagonal reaches $\Gamma_0$ externally. A [uniform PX proof](../theories/Shared/BusyBeaver/gammauniform.px)
now gives the comparison assuming a table naming the level-one
predicates. The corresponding binary state counts remain open.

[Class comprehension](COMPREHENSION.md) takes a separate approach to
strengthening the termination proofs. A new explicit premise lets PX
construct the accessible parts of an entire sequence of graphs, even
when edges depend on negative answers at earlier stages. The kernel
and the running programs have no oracle for these answers.

The [schedule theorem](SCHEDULED-LOOPS.md) removes the need for a
permanent leader in another family. Two alternating budgets each
win on arbitrarily large inputs. PX proves that exactly two fixed
trees suffice at every height and that one scalar counter computes
their maximum.

The design problem is to keep a consequence of reflection that
pays for its states. A concrete [next test](COMPRESSED-CLIMB.md#keeping-one-more-proof-on-the-tape)
is to specialize one family of certified competitors into tape operations,
prove the comparison for different input sizes and charge for the
initial writer as well as the loop. The relevant baseline is the same
machine budget spent entirely on ordinal descent.
