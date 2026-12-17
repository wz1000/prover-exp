# One expansion rule for numbers and proofs

[Finite stages and the binary machine](COMPRESSED-CLIMB.md) ·
[The PX runner](../theories/Base/BusyBeaver/branching.px) ·
[Raw BM4](../theories/Shared/Ordinals/matrices.px)

Suppose a program takes a notation $a$ and a number $i$ and either stops
or supplies a child $a[i]$. Give every notation a program $P_a$ and a
collection $T_a$ of programs certified total. The same child has two jobs.

* **As a computation**, $P_{a[n]}(n+1)$ is a competitor that $P_a(n)$
  must beat.
* **As a proof**, the assertion that $P_{a[i]}$ halts on every tree is
  available at $a$. Each proof can use finitely many such assertions,
  including assertions from further down the branches it selects.

For example, at $\omega$ the children are $1,2,3,\ldots$. On input 2
the computation calls $P_3(3)$. A proof at $\omega$ can choose branch
99 and use the totality of $P_{100}$. That proof may be too large to
enter the numerical competition at 2. The theory has no such cutoff.

At the full limit there is a further effect. Write
$D(x)=F_{\lim(\mathrm{BMS})}(x)$. Every time the program returns to
the limit it uses its new number to pick the **height** of the next
matrix. An external argument below puts the answer above
$F_{\lim(\mathrm{BMS})+1}(D(x))$. Even the reduced stack program
clears this bound. A concrete certificate then gives a strict increase
over that reduced program at input 7 when its atoms are available.

## How far this goes

| Claim | Status |
| --- | --- |
| Sound children suffice for a sound parent. Each parent certifies the child program and inherits all the child's certificates. A sound child cannot certify its own program. | [Internal PX](../theories/Base/BusyBeaver/localstep.px), for any expansion program, with the hypotheses just stated. |
| For the Cantor forests and one top element $B_2$, every node is sound. Whenever $b<a$, $T_b\subsetneq T_a$. | [Internal PX](../theories/Base/BusyBeaver/forestchain.px). No descent premise left over. |
| On every numeral, $P_a(n)>H_a(n)$ for $a<\varepsilon_0$ and `forestEntry u n` $>H_{\varepsilon_0}(n+1)$. | [Internal PX](../theories/Base/BusyBeaver/forest.px), for every stock $u$. Both sides return numerals. |
| Every raw cut through $B_2$ agrees with the forest cut, including removal of zero rows. | [Internal PX](../theories/Shared/Ordinals/twoseed.px) for every numeral copy count and every canonical forest. |
| The raw programs at $B_1,B_2$ and all represented forests are total on trees. Their certificate sets grow strictly in forest order. The $B_2$ program beats $H_{\varepsilon_0}(n+1)$. | [Base PX soundness](../theories/Base/BusyBeaver/matrixsound.px), [strictness](../theories/Base/BusyBeaver/matrixchain.px) and [growth](../theories/Base/BusyBeaver/matrixgrowth.px) for every stock. No table premise. |
| With classical comprehension, $B_3$ and all descendants are accessible. Every node there is sound and total, and strictly extends each child. | [PX induction](../theories/Shared/Comprehension/Grafts/thirdseed.px) and [Base node proof](../theories/Base/BusyBeaver/thirdmatrix.px). The full limit still needs the seeds at heights four and above. |
| For arbitrary heights, `matrixEntry` starts at the limit, with branch 7 selecting $B_8$. The limit issues certificates for every seed. Soundness of the seeds implies soundness and strictness at the limit. | [Internal PX](../theories/Base/BusyBeaver/matrix.px). The implication has an explicit premise. |
| Soundness throughout BM4, fast-growing bounds and the extra iteration at the limit. | External arguments below. These results have no Agda proof or full PX proof here. |

Here $T_a$ records **which program trees have totality certificates**.
The separating witness for $T_b\subsetneq T_a$ is the actual closure
$P_b$. The claim concerns the code of a program. It leaves open whether
another code for the same numerical function has a certificate.
The strict inclusions give an ordered chain of distinct theories in this sense.
It does not calculate the proof-theoretic ordinal of any of them.

## What a cut does

Use [Rachel Hunter's definition of BM4](https://arxiv.org/pdf/2307.04606#page=1),
with the original block and $i$ additional copies. Write a matrix
in ordinary left-to-right order on paper. The PX representation is a
list of columns, **last column first**, each column starting at row zero.
All entries and copy counts are unary numerals. A request `a :: i`
returns `[b]` for one child, or `Nil` for the terminal case. Thus
`[Nil]` means a real step to the empty forest or matrix. This distinction
prevents a loop at the empty matrix.

For the last column $C$, find its closest earlier column with a smaller
entry in row zero. That is its parent in that row. In each later row
search only among the preceding row's strict ancestors. Take the
highest row $r$ with a parent, and call that parent $R$. Drop $C$.
If there was no parent the cut is finished. Otherwise copy the block
from $R$ to the column immediately before $C$.

In copy $j$, entry $m<r$ of a column $D$ increases by
$j(C_m-R_m)$ precisely when $D=R$ or $R$ is an $m$-ancestor of $D$.
Ancestry is row specific. The PX test with columns
$(0,0,0),(1,0,0),(2,0,0),(2,1,1)$ copies the middle two.
In copy one they become $(2,1,0),(3,0,0)$. The second column of that
copy increases in row zero alone. Finally remove trailing zero rows,
keeping the columns even if no rows remain.

[`matrixProfiles`](../theories/Shared/Ordinals/matrices.px) computes the
ancestor lists once per column and row. A column is identified by the
prefix ending there. Repeated equal columns therefore have distinct
identities. `expandPadded` performs the copying and `matrixCut` trims
the rows. The intended domain is rectangular matrices over numerals.
There is no claim about ragged lists or about indefinite descent from
an arbitrary rectangle.

### Reading a forest as one row

A canonical forest `[a₁,…,aₖ]` denotes
$\omega^{a_1}+\cdots+\omega^{a_k}$, in nonincreasing exponent order,
with the empty forest denoting zero. Write the depths of the nodes in
preorder, starting at zero. This is the one-row representation.
The rightmost node is a leaf. At depth zero it is deleted. Otherwise
the block from its parent up to that leaf is exactly the parent's
subtree with its final leaf removed. Repeat that block $i+1$ times.
For example, at $i=2$,

$$
  (0,1,1)\longmapsto(0,1,0,1,0,1),
  \qquad \omega^2\longmapsto\omega\cdot3.
$$

This explains [`forestCut`](../theories/Shared/Ordinals/forest.px).
The projector `lowered a k` uses $k$ copies in total. Hence a BM4 cut
at $i$ uses `lowered a (S :: i)`. Following the final subtree inwards
until the leaf or its parent is exactly the recursion on the last
exponent in `lowered`. This correspondence is for canonical forests,
with harmless zero padding when every depth is zero.

For the two-column seed $B_h=(0^h,1^h)$, the expansion of $B_2$ at
$i$ gives depths $0,1,\ldots,i$. Set $w_0=0$ and
$w_{j+1}=\omega^{w_j}$. The depths describe $w_{i+1}$.
`ForestLimit` names this seed. The internal bridge proves that
`spineColumns` on the tower returned by `forestCut` gives exactly the
columns returned by `expandPadded` on the two-row seed. For $i=2$
the ordinal is $\omega^\omega$.

### Why the raw program agrees at every subsequent step

The [representation](../theories/Shared/Ordinals/forestmatrix.px)
maps the special top to $B_2$. Elsewhere it prints the forest depths
in reverse order, then applies the raw program's height and trimming
operations. The [descent theorem](../theories/Shared/Ordinals/twoseed.px)
compares the two programs at a represented pair $(a,z)$. For **every**
numeral $n$, either both programs return no child, or they return
children $(b,w)$ in the same relation with $b<a$. Any sequence of
copy counts is allowed, including choices based on previous results.

There are three points where matching the actual code matters.

1. A final leaf at depth $h+1$ must find the parent at depth $h$.
   Every intervening column has depth at least $h+1$. The
   [block proof](../theories/Shared/Ordinals/oneblock.px) maintains
   both the parent search and the copying operation as we print
   a subtree. An intervening column cannot have the same prefix
   identifier as the parent because their depths already differ.
2. The raw rule adds $n$ copies of a block that is still present.
   The [copy proof](../theories/Shared/Ordinals/onecopies.px)
   shows this equals printing $n+1$ identical trees. The
   [structural induction](../theories/Shared/Ordinals/onecut.px)
   follows the last subtree. A successor leaves a single exposed
   leaf for the enclosing parent to handle. A limit has already
   copied a block deeper inside.
3. A matrix of one row of zeros becomes a list of empty columns.
   Each remaining root still takes one step to delete. The
   [trimming proof](../theories/Shared/Ordinals/onetrim.px)
   preserves those steps, even when the copy count was zero and
   the first child of $B_2$ is just one empty column.

This covers $B_1$ as the forest for $\omega$ and every descendant of
$B_2$. It does not cover every rectangular matrix. For example,
$B_3[2]$ has chronological columns $(0,0),(1,1),(2,2)$.
Its next copy can change depths. The unchanged-subtree lemma above
no longer describes that operation.

### Why one row is insufficient

Write $D_j$ for the two-row staircase with chronological columns
$(0,0),(1,1),\ldots,(j,j)$. The [third-seed proof](../theories/Shared/Ordinals/threeseed.px)
computes $B_3[j]=D_j$ for **every** positive $j$. Its branch at
zero is a single empty column, already covered by the forest proof.
Thus in the [table argument](../theories/Shared/Comprehension/stairs.px),
accessibility of $B_3$ is equivalent to accessibility of every
positive staircase. The [labelled forest proof](LABELLED-FORESTS.md)
now establishes both sides under classical comprehension.

The [first obstruction](../theories/Shared/Ordinals/stairrank.px)
uses two actual cuts of $D_2$. The columns below are in chronological
order.

| Matrix | First row | Second row |
| --- | --- | --- |
| $D_2$ | 0, 1, 2 | 0, 1, 2 |
| $D_2[1]$ | 0, 1, 2 | 0, 1, 1 |
| $D_2[2]$ | 0, 1, 2, 3 | 0, 1, 1, 1 |

The first cut leaves the entire first row unchanged. PX proves that
no irreflexive comparison program on first rows can therefore rank
even these staircase cuts. The second cut gives a strict increase
in the projected forest order. Its spine gains a node. These failures
explain why a ranking for height three must retain more information.

What if we read the second row first? Three further cuts at copy
count one take $D_2$ to $Q$ below. The same PX file checks every
step and proves the corresponding two obstructions for the second row.

| Matrix | First row | Second row |
| --- | --- | --- |
| $Q$ | 0, 1, 2, 3 | 0, 1, 0, 0 |
| $Q[1]$ | 0, 1, 2, 2 | 0, 1, 0, 0 |
| $Q[2]$ | 0, 1, 2, 2, 2 | 0, 1, 0, 0, 0 |

Thus neither row by itself can give a strict ranking. Even a
lexicographic pair of the two ordinary forest ordinals fails in
both orders. Whichever row comes first can strictly increase.

### How the third seed works

Use the first row as depths and the second as labels on the same
forest. At a cut with a second-row parent labelled $b$, every skipped
ancestor has label greater than $b$. An ordinary depth cut makes
parallel copies. A second-row cut nests copies into the hole left
by the last leaf. The [unconditional simulation](../theories/Shared/Ordinals/Labelled/cut.px)
and [trimming proof](../theories/Shared/Ordinals/Labelled/trim.px)
check these statements against the PX evaluator.

The [accessibility argument](LABELLED-FORESTS.md#how-the-circular-looking-call-is-discharged)
uses a series of classes $W_d$. While constructing $W_{b+1}$, we
can insert a tree rooted at $b$ if it belongs to $W_b$. Each copy
gives exactly the evidence needed to insert the next. This permits
arbitrarily many copies with the existing comprehension premise.

The [consequence for certificates](LABELLED-FORESTS.md#the-certificate-hierarchy)
is an infinite strict chain from $D_1=B_2$ through the positive
staircases, all strictly below $B_3$. For every positive $j$,
the program at $B_3$ also beats the program at $D_j$ on input $j+1$
when started on $j$. At the [next open seed](LABELLED-FORESTS.md#a-reachable-obstruction-at-the-fourth-seed),
$B_4$, identical labels in the same block can change differently
when copied. The [three-row proof](THREE-ROWS.md) computes these
changes throughout a subtree using one bit per branch. Every lower
cut projects to the two-row argument before trimming. The open
case is closure of accessibility under one more repainted copy.

## Finite assumptions at an infinite stage

Fix a cut program $c$ and a stock tree $u$. The common frame is
`s = makeNode :: c :: u`. Evaluating `nodeProgram s a` builds $P_a$,
a closure storing the frame and **one** index. It reconstructs its
children on demand. There is no enumeration of earlier axioms at a
limit.

Let $E$ denote the PX base checker restricted by selector zero.
[`assembleClaims`](../theories/Base/BusyBeaver/branching.px) interprets
a finite tree $t$ as a hypothesis $H_a(t)$.

* A leaf gives $H_*=(\mathrm{Nil}=\mathrm{Nil})$.
* For `i :: rest` with numeral $i$ and child $b=a[i]$, use
  $H_b(\mathrm{rest})\land\mathrm{Tot}(P_b)$. If the branch ends, use $H_*$.
* With a nonnumerical head, conjoin the plans of both subtrees at $a$.
  To combine arbitrary plans $t,r$, use `(Nil :: t) :: r`. Its left
  plan adds the harmless conjunct $H_*$.

A program $f$ belongs to $T_a$ exactly when there are $t,ps,d$ such
that `checkBase [ps,d]` accepts a closed derivation of

$$
 E\vdash H_a(t)\Rightarrow\mathrm{Tot}(f)
$$

and `selectLevel` admits that bundle at zero. Here
$\mathrm{Tot}(f)$ means that $f$ returns a value on **every tree**.
The executable ticket is `Nil :: t :: f :: ps :: d`. The stock bounds
which tickets can enter a finite race. It never bounds this existential
definition of $T_a$.

### Why the extension is strict

The [proof transformations](../theories/Base/BusyBeaver/nodeclaims.px)
operate on PX proof trees. Given a child ticket, prepend its branch
number to the plan. Inside the new implication project the left
conjunct and apply the old proof. Projecting the right conjunct instead
gives a certificate for $P_b$ itself. This second construction works
even before we know that $P_b$ is total. **Issuing a certificate and
establishing its truth are separate steps.**

The [walk theorem](THREE-ROWS.md#proofs-travel-farther-than-soundness)
sharpens this. For a nonempty successful path from $a$ to $b$,
soundness at $b$ alone gives $T_b\subsetneq T_a$. The proof preserves
scope as it travels up through intermediate hypotheses. The
[cycle test](THREE-ROWS.md#what-a-cycle-would-do) goes further.
Any accepted self-ticket is a divergent input, even without a
global termination hypothesis for the trials.

On a nonnumeral $x$, $P_b$ races the one ticket $x$ on input $x$ and
returns a numeral strictly above any numerical answer. Suppose $x$
were a valid certificate at $b$ for $P_b$. Its outer `Nil` makes it a
nonnumeral. Soundness of the trials supplies a terminating numerical
answer. Acceptance and determinism would make that answer strictly
larger than itself. This argument also covers tickets too large, or
with too many atoms, to occur in any of the chosen numerical searches.

For distinct ordered forests, [reachability](../theories/Shared/Ordinals/forestpaths.px)
supplies a **single** copy count with which repeated cuts reach the
lower forest. A count above its fork count suffices. For the top
element first choose a tower above the target. [Composition](../theories/Shared/BusyBeaver/pathlifting.px)
transports the lower witness and every lower certificate up this path.
The checker, selector, level comparison and builder remain variables
during induction. The [last specialization](../theories/Base/BusyBeaver/forestchain.px)
plugs in their actual code. This keeps the induction from repeatedly
processing large quoted programs.

### Where well-foundedness enters

Write $S(a)$ for the conjunction of two facts.

1. Every finite plan at $a$ produces a well-scoped true hypothesis.
2. Every trial at $a$ returns on every tree, including malformed tickets.

The [local theorem](../theories/Base/BusyBeaver/localstep.px) proves
$S(a)$ assuming that each numerical cut ends or selects a child satisfying
$S$. The proof uses induction on the plan for conjunctions. A branch
gets its hypothesis and a total program from its child. The existing
[reflection proof](../theories/Base/BusyBeaver/progression.px)
justifies running any program certified under this true hypothesis.
The reserved direct call uses the child's totality. The stock catalogues
and all subsequent iterations are finite. In particular $S(a)$ entails
$\mathrm{Tot}(P_a)$.

For an order presented inside PX, the
[general induction proof](../theories/Base/BusyBeaver/nodetotal.px)
uses `anOrder`, `inductionAlong` and `expandsBy`. A subtle point is
the property used for induction. Totality on numerals would leave out
the diagonal input. [`allinputs.px`](../theories/Shared/Ordinals/allinputs.px)
turns $\forall x.\exists y.\ P_a(x)\downarrow y$ into a family of
level-zero propositions using a bounded evaluation witness and an
intersection over trees. For the forest order, [`forestlimit.px`](../theories/Shared/Ordinals/forestlimit.px)
supplies all the premises by extending the Cantor induction proof
with a greatest element. The ambient PX proof uses more reasoning
than the selector-zero proofs it checks. No kernel rule or axiom has
been added.

### Transporting the proofs to the raw programs

The [matrix soundness proof](../theories/Base/BusyBeaver/matrixsound.px)
applies forest induction to the program that computes the matrix for
$a$ and then builds its **raw** node. At each inductive step it checks
finite plans by induction on the plan tree. Every numerical branch
either stops or reaches a raw child at a smaller forest, whose
totality the induction hypothesis supplies. Hence every plan is
true and every trial returns. This proof does not assume that a
certificate for the forest implementation also works for the raw
one. The two implementations can have different program codes and
different successful tickets.

[Strict inclusion](../theories/Base/BusyBeaver/matrixchain.px)
uses the same simulation on each edge of a finite path. The forest
reachability theorem supplies such a path to any smaller forest.
In particular $T_{B_2}$ strictly contains every represented Cantor
stage. Even $T_\Lambda$ strictly contains $T_{B_2}$, since branch
one selects $B_2$. This last separation needs soundness of the child
alone. It gives no guarantee that every claim at $\Lambda$ is true.

## Growth, with and without a formal proof

Let $C_a(n)$ be the first numerical race. It returns one more than the
maximum of $n$ and all numerical answers in the height-$n$ catalogue
over the atoms of `Nil :: u`. The reserved ticket `Nil` is always
there. At a terminal index it returns $n+1$. Otherwise it calls
$P_{a[n]}(n+1)$. The rest of the numerical computation is

$$
 r=C_a(n),\qquad P_a(n)=C_a^r(r)=C_a^{r+1}(n).
$$

The [internal comparison](../theories/Base/BusyBeaver/nodegrowth.px)
proves $P_a(n)>n$ and $P_a(n)>P_{a[n]}(n+1)$ whenever there is a child.
It also beats the answer of every numerical guest whose **whole**
ticket fits at $n$. Later iterations can use larger catalogues.
No monotonicity assumption on guests is needed.

### The internal Hardy bound

[`forestgrowth.px`](../theories/Shared/BusyBeaver/forestgrowth.px)
proves the comparison for *any* family with the two local inequalities.
Follow the chosen child, increasing the numerical argument at each cut,
until the forest is empty. This is the existing `regrow` computation.
Each strict inequality is oriented toward the starting node. The
[regrowth theorem](../theories/Shared/BusyBeaver/regrowth.px) compares
the final count to [Hardy's recursion](../theories/Shared/Ordinals/hardy.px),
which increments only at successors. At the seed we get

$$
 P_{B_2}(n)>P_{w_{n+1}}(n+1)>H_{w_{n+1}}(n+1)
     = H_{\varepsilon_0}(n+1).
$$

The [raw comparison](../theories/Base/BusyBeaver/matrixgrowth.px)
proves the same inequality for the matrix program by matching its
chosen child at each step. This uses only the first race at each node.
Even if the stock is too small to express any interesting competing
proof, the bound holds.
It therefore measures the direct call's contribution. It does not
isolate a growth advantage from proof search.

### A stronger external bound using the repeated races

For the forest presentation, use the following fast hierarchy with
the BM4 copy and iteration conventions. Here $L_k(a)$ denotes
`lowered a k`.

$$
 F_0(n)=n+1,\qquad F_{b+1}(n)=F_b^{n+1}(n),\qquad
 F_\lambda(n)=F_{L_{n+1}(\lambda)}(n).
$$

Put $F_{B_2}(n)=F_{w_{n+1}}(n)$. Then **$P_a(n)>F_a(n)$** for every
forest index including $B_2$. This is a paper deduction from the
program and the checked reachability lemmas. It uses more of the
program than the internal Hardy proof.

1. All $F_a$ exceed their argument by induction on $a$. At a fixed
   argument $x$, taking an $L_{x+1}$ step can only decrease or preserve
   the value of $F$. At a successor the first iteration gives the value at the
   predecessor. At a limit this is the defining equation.
2. Each $F_a$ is increasing in its argument. At successors use induction
   for the iterated function and its strict growth. For a limit compare
   adjacent inputs $n,n+1$. By
   [`a_limit_at_n_is_reached_from_it_at_the_next`](../theories/Shared/Ordinals/hardygrowth.px)
   with parameter $n+1$, $L_{n+1}(a)$ is reachable from $L_{n+2}(a)$
   by steps at $n+2$. Apply step 1 at input $n+1$, then use induction
   on $L_{n+1}(a)$. The corresponding tower lemma covers $B_2$.
3. Induct on $a$ again. At zero, $C_0(n)>n+1$. At a limit, the direct
   call already beats $F_{a[n]}(n+1)$ by induction and hence
   $F_{a[n]}(n)$. At a successor, for every $x$,
   $C_{b+1}(x)>P_b(x+1)>F_b(x)$. Iterating this pointwise comparison
   uses monotonicity of **$F_b$ alone**. Since $r>n$, the $r+1$ calls
   suffice to beat $F_b^{n+1}(n)$.

## The full matrix program

[`matrixStep`](../theories/Shared/Ordinals/matrixlimit.px) uses
`matrixCut` on actual matrices. It adds one formal index $\Lambda$,
named `MatrixLimit`, with $\Lambda[n]=B_{n+1}$. This is the
[short BM4 convention used in the binary constructions](https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb68/README.md).
The family here is built from `matrixStep` throughout. Its closures
are different from the forest closures, including at $B_2$.

### External justification of totality

First identify the raw program with the mathematical cut rule on the
seed closure. For a rectangular input, induction on the number of
columns gives correct profiles for every earlier column. Within the
newest column, induction on the row gives exactly the list of eligible
candidates, nearest first. The first smaller entry is the parent and
the stored path for that entry gives all further ancestors. If no
parent exists the next candidate list is empty. Thus `highestParent`
selects exactly the cut row and root. For every lower row the root
is an ancestor of the last column, so the subtraction in the copying
rule never underflows. `matrixBlock` visits precisely the columns back
to the root. `matrixCopies` prepends copy $i$ to the answer for $i-1$
in reversed storage. `matrixHeight` retains through the last nonzero
row. Each of these traversals is finite. These are external invariants
of the PX code. The checked examples and the uniform seed bridge cover
parts of this identification.

Now apply [Hunter, Theorem 2.7](https://arxiv.org/pdf/2307.04606#page=8)
to the closure of the finite seeds. The empty matrix is terminal in
our interface. Every nonempty cut is strict. Deletion shortens the
matrix. When at least one copy is appended, the first replacement
column differs from the deleted column at the cut row, where it has
the smaller parent value. Zero padding makes this comparison independent
of trimming. Thus well-founded induction applies to $S(a)$, with the
local PX theorem as its inductive step, interpreted in the intended
tree semantics. This argument uses the soundness of the ambient PX
reasoning. It needs no algorithm deciding the full BM4 order.

Finally [`soundness_of_all_seeds_suffices_for_the_limit`](../theories/Base/BusyBeaver/matrix.px)
gives $S(\Lambda)$ and strict inclusion of every positive-height seed
stage in $T_\Lambda$. This proves totality externally for
`matrixEntry u n`. The use of Hunter's theorem is external. In
[bare Base PX](../theories/Base/BusyBeaver/matrixremaining.px) the
remaining sufficient premises are soundness of the positive
staircases and soundness at every height from four onwards.
[Adding the comprehension premise](../theories/Base/BusyBeaver/thirdmatrix.px)
discharges the staircase premise.

### An extra fast-growing step at the limit

Use the same $F_0$ and successor rule as above. A final zero column is
a successor. Its predecessor deletes that column. At a limit use
$F_A(x)=F_{A[x]}(x)$. Write $D(x)=F_\Lambda(x)=F_{B_{x+1}}(x)$.
All the following inequalities refer to numerical values.

**Prefix comparison.** If $A$ is a prefix of $B$ and both are in the
seed closure, then $F_A(x)\le F_B(x)$. Ignore padded zero rows when
comparing prefixes. First, all functions exceed their input by
well-founded induction. Next induct on $B$ for the prefix claim.
For a proper prefix, deleting the final column retains $A$. At a
successor, the first iteration suffices by induction. At a limit the
expansion retains everything preceding the deleted column and then
appends copies. Hence the smaller index $B[x]$ still extends $A$.
This also works at input zero.

**Input comparison.** For $x<y$, $B[x]$ is a prefix of $B[y]$ since
the copy rule for each block is independent of how many later copies
will be made. At a limit,

$$
 F_B(x)=F_{B[x]}(x)<F_{B[x]}(y)\le F_{B[y]}(y)=F_B(y).
$$

The strict inequality is induction on the index. At a successor, iterate
the increasing predecessor function and use that it exceeds its input.
Moreover $B_{h+1}[y]$ extends $B_h$ when $h,y\ge1$. Its first two
columns after trimming are $0^h,1^h$. It follows that $D$ is strictly
increasing too, by comparing $D(x)$ and $D(x+1)$.

**The numerical race.** The same argument as for the forests now
proves $P_B(x)>F_B(x)$ at every BM4 index. At $\Lambda$ the first
race gives

$$
 C_\Lambda(x)>P_{B_{x+1}}(x+1)>F_{B_{x+1}}(x+1)>D(x).
$$

Crucially, the next race is still at $\Lambda$. Its new input selects
a new seed. With $r=C_\Lambda(n)>D(n)$ we get

$$
 \begin{aligned}
 P_\Lambda(n)&=C_\Lambda^r(r)>D^r(r)\\
              &>D^{D(n)+1}(D(n))=F_{\Lambda+1}(D(n)).
 \end{aligned}
$$

Here $\Lambda+1$ denotes one ordinary successor iteration beyond the
chosen diagonal. In particular `matrixEntry u 7` has an external
lower bound above $F_{\Lambda+1}(7)$, for **every** stock. The
[65-state construction](https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb64-65/README.md)
reports a running time above $D(7)$. Comparing lower bounds cannot
order actual running times. No state count or tape implementation
of `matrixEntry` follows from this argument.

## What survives compression

[`matrixcore.px`](../theories/Shared/BusyBeaver/matrixcore.px) is a
single stack loop plus the expansion routine. It drops the catalogue
and keeps only the reserved call. In mathematical notation write

$$
 E_\varnothing(x)=x+2,\qquad E_A(x)=1+R_{A[x]}(x+1)
 \quad(A\ne\varnothing),\qquad
 R_A(x)=E_A^{s}(s),\quad s=E_A(x).
$$

This definition also applies to $A=\Lambda$. A frame `a :: k` runs
$k$ races at $a$, `a :: Again` takes its count from the returning value,
and `S` increments that value. To call a child, save the remaining
parent races and queue one child race, its `Again`, and the increment.
The code keeps the pending return to $\Lambda$ even after it has
materialized a concrete matrix.

PX checks the individual transitions, the presence of the return to
the limit, and $R_\varnothing(0)=6$. The following reasoning about
**complete runs** is external.

* For any remaining stack, a repetition frame has the same effect as
  replacing the argument by $E_A^k(x)$ before running that stack.
  Induct on the index, then the finite count. The child frames yield
  $R_{A[x]}(x+1)$ by the outer induction hypothesis. The increment and
  the remaining count give the inner step. At the empty matrix the
  direct transition adds two. Thus the initial two frames compute $R$.
* $R_A(x)>x$, $R_A$ increases in its input, and $R_B(x)\ge R_A(x)$
  when $A$ is a prefix of $B$. Prove these together by well-founded
  induction. For $B\ne\varnothing$, $B[x]$ retains every proper prefix
  of $B$. Hence even $E_B(x)$ exceeds each proper prefix's answer at
  $x$. For $x<y$, apply the induction hypotheses to the prefix
  $B[x]$ of $B[y]$ and the inputs $x+1,y+1$ to see that $E_B$ increases.
  Iteration preserves this property. For $\Lambda$ use that
  $B_{h+1}[y]$ extends $B_h$ for $h,y\ge1$ to compare adjacent races.
* Consequently $R_A(x)\le P_A(x)$ for any stock. By induction the
  reserved call gives $E_A(x)\le C_A(x)$. Compare successive iterates
  by monotonicity of $E_A$, allowing the full race additional iterations.
  With stock `Nil` there is equality on numerals. The only available
  atom in a ticket is `Nil`. Every successful rule in
  [`checkGiven`](../self/check.px), including a citation, requires a
  different outer tag. This observation concerns the numerical search.
  The certificate relation still quantifies over all proof trees.
* The proof of the fast-growing lower bound used just the reserved call
  and the iteration rule. It gives
  $R_\Lambda(n)>F_{\Lambda+1}(D(n))$ as well.

### A measurable contribution from a proof

There is a stock for which $P_\Lambda(7)>R_\Lambda(7)$, even though
the fast-growing bound holds for both programs. This strict comparison
is a paper argument with a checked ticket.

The [two-step example](../examples/Shared/BusyBeaver/twosteps.px)
prepends two successor tags to any tree. Its PX proof establishes
totality from the empty plan's hypothesis. [The test](../test/TheorySpec.hs)
encodes that proof, checks the exact implication with `checkBase`,
verifies selector zero and measures **126** as the height of the full
ticket, including the two leading `Nil` tags. Use the ticket itself
as the stock $u$, or any stock containing its atoms.

For $x\ge126$, the ticket is among the height-$x$ trees. At the empty
matrix, the reserved call returns $x+1$ and this certified guest returns
$x+2$. Thus $C_\varnothing(x)\ge x+3>E_\varnothing(x)$. Induct up
the cut relation. At a nonempty index the reserved call uses the
child's full program at $x+1$, carrying strictness up to the first race.
Since $E_A$ is strictly increasing, iterating gives
$P_A(x)>R_A(x)$ at every index, including $\Lambda$, for all $x\ge126$.

The initial input 7 need not pay that price. Already
$s=E_\Lambda(7)>D(7)\ge F_{B_1}(7)=F_8(7)\ge F_2(7)=2047$.
Here $B_1[7]$ is eight zero columns. Also $r=C_\Lambda(7)\ge s$.
The first renewed race satisfies
$C_\Lambda(r)>E_\Lambda(r)\ge E_\Lambda(s)$. The remaining iterations
preserve the strict inequality. Consequently, writing the stock as a
superscript,

$$
 P^u_\Lambda(7)>R_\Lambda(7)=P^{\mathrm{Nil}}_\Lambda(7)
      > F_{\Lambda+1}(D(7)).
$$

This isolates an actual increase due to a checked proof. It does not
show a different asymptotic growth class. Nor does it charge the richer
stock to a binary description. Both questions matter for compression.

The [111-state matrix machine](MATRIX-MACHINE.md) now implements
both uses of the first answer at the limit. Its external bound is
above $F_{\Lambda+1}(D(12))$. It encodes unbounded heights and
parent links on tape, replacing all inner races with fixed-index
descent. The exact stack program, including restoration of suspended
matrices, remains unpriced. The [65-state PX machine](COMPRESSED-CLIMB.md)
implements the earlier finite recurrence.

## Reproduction

The following targets check the PX proofs and the examples with one
test worker. The second group loads the base checker and its
soundness development and takes several minutes. The [third-seed
checks](LABELLED-FORESTS.md#rechecking) include the new Base proofs
and fourth-seed examples. The [fourth-seed checks](THREE-ROWS.md#rechecking)
also replay the new certificate comparisons.

```sh
cabal test spec --test-option=--num-threads=1 --test-option=-p \
  --test-option='/Ordinals\/allinputs.px/||/Ordinals\/forest/||/Ordinals\/matri/||/Ordinals\/one/||/Ordinals\/twoseed/||/Ordinals\/threeseed/||/Ordinals\/stairrank/||/class comprehension/||/BusyBeaver\/matrixcore.px/||/BusyBeaver\/forestgrowth.px/||/raw BM4/||/raw matrix descent/||/matrix seed cuts/||/a level-zero ticket/'
cabal test spec --test-option=--num-threads=1 --test-option=-p \
  --test-option='/Base\/BusyBeaver\/node/||/Base\/BusyBeaver\/forest/||/Base\/BusyBeaver\/matrix/||/two-row seed certifies/'
```

[`TheorySpec`](../test/TheorySpec.hs) compares the two expansion
programs on the 197 forest shapes through six nodes at four copy
counts. It also checks heights one through eight at counts zero through
seven. A separate test builds the actual implication proof projecting
the totality of the first child. That ticket gives 1 at the seed and
0 at the child on the tree `Nil`. It checks the individual trial.
Enumerating a whole numerical race can be prohibitive even at small
inputs.
