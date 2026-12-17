# The fourth seed and one more copy

Write $E_j$ for the columns $(0,0,0),(1,1,1),\ldots,(j,j,j)$
in chronological order. PX stores them newest first. The fourth
seed $B_4$ starts with $(0,0,0,0),(1,1,1,1)$. Its branch at zero
leaves one empty column. [Every positive branch](../theories/Shared/Ordinals/Triple/stairs.px)
$j$ gives $E_j$. In particular $E_1=B_3$.

[Safe Agda with excluded middle proves accessibility of $E_2$](BINARY-FORESTS.md)
and of every forest with binary top labels. PX checks the exact
first cut and the reduction to accessibility of its children.
An internal PX proof for $E_2$ and a uniform proof for all positive
$E_j$ remain open. A stronger target is induction on every forest
printed in three rows. PX now reduces that stronger target to a
closure property of **one class**. The extra operation appends
one prescribed copy to an already accessible prefix. It may
change the labels used to find parents in the next move.

| Result | What the PX proof assumes |
| --- | --- |
| [Whole-subtree copying](../theories/Shared/Ordinals/Triple/select.px) and [trimming](../theories/Shared/Ordinals/Triple/trim.px) | A printed three-row forest, a third-row selection and a numeral copy count |
| [Projection of lower cuts](../theories/Shared/Ordinals/Triple/projection.px) | Any list of triples of numerals |
| [Induction on three-row forests is equivalent to repaint closure](../theories/Shared/Comprehension/Grafts/accessible.px) | A classical comprehension table |
| [Accessibility of $B_4$ is equivalent to that of all the positive $E_j$](../theories/Shared/Comprehension/Grafts/fourthseed.px) | The same table |
| [Strict certificate inclusion above $B_3$](../theories/Base/BusyBeaver/fourthchain.px) at $B_4$ and every $E_j$ with $j\geq2$ | Existence of a classical comprehension table |
| [Totality at $B_4$ and along all its successful walks](../theories/Base/BusyBeaver/fourthmatrix.px) | The table and accessibility of those diagonals |

These are internal PX proofs. The table has the same
[Agda interpretation with a classical parameter](COMPREHENSION.md)
as in the [third-seed argument](LABELLED-FORESTS.md). The matrix
proofs use no change to the kernel. The table alone has not been
shown to imply repaint closure or fourth-seed accessibility.

## What changes inside a copy

Read a triple $(d,c,a)$ as depth $d$ with two labels $(c,a)$.
For a printed forest the first row lists depths in preorder. An ancestor search
takes the nearest entry strictly below the query, then follows
that entry's stored chain. Row two searches the first-row chain.
Row three searches the second-row chain. The highest row with a
parent determines the block to copy.

Suppose the last leaf $(e,m,t)$ selects $(h,b,z)$ in the third
row. A profile names a column by the entire prefix ending there.
[Locating the root](../theories/Shared/Ordinals/Triple/locate.px)
recovers an actual subtree using that name. The proof passes the
request up the path until a name matches. If a name has not yet
occurred, a third-row search confined to those candidates cannot
return it. This excludes a spurious selection outside the tree.

Delete the tip. The block starts at the selected root and contains
all its surviving descendants. For copy $i=1,\ldots,n$ of the
**original** block use the following rule.

* Add $i(e-h)$ to every depth.
* Add $i(m-b)$ to the root's middle label. Start its children
  with a bit set to true. At each descendant, set the bit to
  `parentActive && b < c`. Add $i(m-b)$ to $c$ exactly when
  the new bit is true. Siblings inherit their parent's bit.
* Keep every third label.

The [reachable example](../theories/Shared/Ordinals/Triple/example.px)
has a block $(0,0,0),(1,1,1),(2,0,0)$ and removed tip $(1,1,1)$.
PX proves that copy $i$ contributes

$$
  (i,i,0),\quad(i+1,i+1,1),\quad(i+2,0,0).
$$

The root and grandchild both started with labels $(0,0)$. Of
those two, only the root rises in the middle row. This computes the [earlier obstruction](LABELLED-FORESTS.md#a-reachable-obstruction-at-the-fourth-seed)
for every numeral count.

## Why copies can be iterated

The [executable tree traversal](../theories/Shared/Ordinals/Triple/forests.px)
uses a bit and two offsets. The proof against
[`matrixBlock`](../theories/Shared/Ordinals/matrices.px) must also
justify all the searches after reattaching the copy.

1. Two paths need agree only as far as the two selected roots.
   The copied root can have a new parent. [`matchingBlock`](../theories/Shared/Ordinals/Triple/block.px)
   checks the third labels on corresponding second-row chains up
   to those roots, or accepts identical tails. Equality of the
   entire chains would fail even in the small example.
2. For a query at most $b$ on an active path, the search exits
   the block. [`lowExits`](../theories/Shared/Ordinals/Triple/exits.px)
   records that the two outside searches return the same chain.
   Larger queries on that path are translated by the offset.
   This is the [local comparison lemma](LABELLED-FORESTS.md#what-the-next-parent-search-sees).
   The [forest traversal](../theories/Shared/Ordinals/Triple/sweep.px)
   threads the result through children and restores the shallow
   paths when it returns to a sibling.
3. The fact that the original tip selected this root proves that
   its insertion path is active. Thus the exit condition holds
   again at the next insertion point. [`redrawCopies`](../theories/Shared/Ordinals/Triple/repeat.px)
   agrees with `matrixCopies` for arbitrary counts. A separate
   [hole argument](../theories/Shared/Ordinals/Triple/fill.px) shows
   that the resulting columns still print a forest. Equalities of
   the lists alone would leave that obligation open.

Trimming either keeps the padded result, prints an ordinary labelled
forest in one or two rows, or leaves empty columns. The last two
cases already have induction proofs.

## Where the old induction still works

Let $\pi$ drop the third row, and let $R_n(z)$ denote the result
of `expandPadded` **before** trimming. For every list of numeric
triples PX proves the following disjunction.

* The highest parent is in the third row.
* For every numeral $n$, both expansions return, and
  $\pi R_n(z)=R_n(\pi z)$.

[Paired searches](../theories/Shared/Ordinals/Triple/mirrors.px)
return corresponding roots in the first two rows. A profile stores
the full prefix as its identifier, so the two executions never
need to use equal identifiers. Each [pair of candidates](../theories/Shared/Ordinals/Triple/anchors.px)
carries evidence that copying back to those roots gives matching
blocks. When a deeper column arrives, the old roots still lie on
the relevant paths. At a depth cut neither block changes its
entries. At a middle cut both shift the depths by the same amount.
The proof for count zero [also covers third-row selections](../theories/Shared/Ordinals/Triple/erase.px).

For a named class $A$, form a class of two-row forests $g$ by
asking that **every** three-row matrix projecting to the printout
of $g$ belong to $A$. PX [constructs this class](../theories/Shared/Comprehension/Grafts/overlays.px)
and proves [both directions of the correspondence](../theories/Shared/Ordinals/Triple/shadow.px).
The backward direction reads the third labels out of the result,
working through a sum from right to left.

Suppose $A$ is progressive. This means $A(z)$ follows whenever
every numeral branch of `matrixStep` returns either no child or a
child in $A$. Apply the existing graft induction to the class of
two-row forests just defined. At a possible counterexample $z$,
write $y=\pi z$. For each $n$ the induction hypothesis gives
$A(x)$ for **any** choice of third labels on $R_n(y)$. These
expansions are themselves printed two-row forests. A silent graft
that just removes a trailing empty summand would already give
$A(z)$. The proof packages the available hypotheses as
[`readyBelow`](../theories/Shared/Comprehension/Grafts/reduction.px).

For a lower cut this discharges the entire step. For a high cut it
discharges the case $n=0$. The rest of the argument reduces to
the following rule.

## The remaining rule

Fix $z$ with a third-row parent. Assume `readyBelow` at $\pi z$.
Write $p_i=R_i(z)$. We need

$$
   A(p_i) \quad\Longrightarrow\quad A(p_{i+1}).
$$

The two matrices are successive *alternatives for the same cut*.
The rule does not follow by taking a child of $p_i$. PX
[exhibits the extra block](../theories/Shared/Comprehension/Grafts/repaint.px)
as one traversal of the selected subtree with the offsets at $i+1$.
Both $p_i$ and $p_{i+1}$ still have all three rows, including
padding. Ordinary induction on $i$ and the trimming lemma now give
$A(z)$. Conversely, a class containing all printed three-row
forests satisfies this rule, since every $p_{i+1}$ is such a forest.

The [stronger equivalence](../theories/Shared/Comprehension/Grafts/accessible.px)
fixes $A$ to the accessible part of the matrix graph, with every
possible incoming edge tag. Closure for this one class is equivalent
to induction for *every* progressive named class on printed
three-row matrices. The reverse implication uses progress of
accessibility. The forward implication uses induction on accessible
vertices with a guard for being a printed three-row matrix.

There is a subtlety in that guard. A partial step program could
have no outgoing edges simply because it fails to return. The
[local argument](../theories/Shared/Comprehension/Grafts/children.px)
uses the table to decide whether a given branch returns a child in
$A$. If it did not, the simulation of the projected cut would have
to stay silent. [Graft induction](../theories/Shared/Comprehension/Grafts/silent.px)
on the class of forests omitting one fixed printout rules this out.
In the high case the explicit repaint computation supplies the child.

## Why the first two rows cannot finish the proof

For every $j\geq 2$, $E_j[1]$ replaces the last column
$(j,j,j)$ by $(j,j,j-1)$. It keeps every earlier column. PX
[checks that the two matrices differ and have identical projections](../theories/Shared/Ordinals/Triple/zero.px)
after trimming. A strictly decreasing rank computed from the
projection alone cannot certify these steps. For example,

$$
  (0,0,0)\ (1,1,1)\ (2,2,2)
  \quad\longrightarrow\quad
  (0,0,0)\ (1,1,1)\ (2,2,1).
$$

For the same reason the universal quantifier over third labels
in `readyBelow` is useful only after a genuine lower move. An
attempt to require all labellings of the new projection after
this high move would include the very starting state.

## What would settle the general case

A proof strategy is to fix a selected root and let $C$ be the erased
subtree with its tip hole. Define the context $C_i$ by repainting
$C$ at offset $i$. Then, in chronological order, a high expansion
is the old prefix followed by

$$
 C_0[C_1[\cdots C_n[\varnothing]\cdots]].
$$

The old two-row proof uses a supplied tree at a smaller label.
Here the **third** label of each supplied root is the same $z<t$.
The difficulty is deciding which surrounding nodes that smaller
label must pass. Only nodes on the second-row chain participate.
A middle label can make the search skip nodes on the depth path.

A promising experiment is to put a condition on a hole, quantified
over its insertion sites. Require agreement of the outside searches
at and below $b$, and matching third labels up to the selected
roots for translated higher queries. These are precisely the
conditions already preserved by placing a copy. The missing lemma
would let accessibility of an erased prefix justify placement of
a shifted subtree under this condition. It has to be stable under
subsequent cuts *inside* the inserted copy, including cuts which
choose a different root. The simulation alone gives no such
accessibility transfer.

For a binary top row, the [shifted-root lemma](BINARY-FORESTS.md#the-induction-and-its-missing-step)
provides this transfer in Agda. Its key restriction is that
a root raised in a high cut has top zero. At the next diagonal
a raised root can have top one.

For a quick test of a proposed induction rule, use the two equal
labels in the reachable example and the one-copy diagonal above.
The first rules out uniform relabelling of nodes. The second rules
out treating the underlying two-row forest as strictly smaller.
A separate route to $B_4$ is to restrict the argument to descendants
of the positive diagonals. A counterexample among arbitrary labelled
forests would not by itself settle that narrower problem.

## Proofs travel farther than soundness

Fix a stock. Let $P_z$ be the program at matrix $z$ and $T_z$
the set of programs for which the checker accepts some totality
ticket there. A ticket consists of a finite plan, program, table
and proof. The stock limits a finite numerical race. It does not
limit which tickets exist.

Suppose a nonempty sequence of successful cuts takes $z$ to $w$.
To prove $T_w\subsetneq T_z$ it is enough that the **endpoint**
$w$ has sound plans and total trials. The earlier stepwise proof
could ask for soundness at each intermediate matrix. The
[walk proof](../theories/Base/BusyBeaver/walkproofs.px) carries a
weaker invariant.

* A ticket at $w$ has a well-scoped hypothesis $H$ by soundness
  there. Prepend the incoming branch to the plan. Its hypothesis
  becomes $H\land\mathrm{Tot}(P_w)$. Projecting the left conjunct
  recovers the old proof. [Weakening](../theories/Base/BusyBeaver/progression.px)
  only needs the scope check on $H$.
* The new hypothesis is again well scoped. Repeat this operation
  up the whole walk. It is immaterial to this syntactic construction
  whether any intermediate program is total.
* At the last edge start instead with the empty plan and project
  the **right** conjunct. This certifies $P_w$, and the same
  transport carries that certificate to $z$. Totality of the trials
  at $w$ gives $P_w\notin T_w$ by the usual diagonal argument.

The [path induction](../theories/Shared/BusyBeaver/walktransport.px)
treats the checker, selector, level test, plan builder and node frame
as parameters. The Base proof instantiates them once.

Under `comprehension()` we already have soundness at $B_3$. The
cut $B_4[1]=B_3$ and the zero cuts $E_{j+1}[0]=E_j$ for $j\geq1$
therefore give

$$
 T_{B_3}\subsetneq T_{B_4},\qquad
 T_{B_3}\subsetneq T_{E_j}\quad(j\geq2).
$$

Neither conclusion assumes fourth-seed accessibility. More
generally [one accessible diagonal](../theories/Base/BusyBeaver/fourthchain.px)
suffices for strict inclusion of its certificates in those of
every longer diagonal. The [second diagonal proof](BINARY-FORESTS.md)
separates what we can now conclude by external induction from the
remaining premise inside PX.

For a [numerical bound](../theories/Base/BusyBeaver/fourthmatrix.px)
the truth of the plans matters. Given accessibility of every positive
diagonal in a classical table, PX proves soundness, all-input
termination and strict extension of each child along every successful
walk from $B_4$. For each positive $j$ both sides return numerals and

$$
   P_{B_4}(j)>P_{E_j}(j+1).
$$

The inequality uses the direct child call in the parent's race.
It gives no state count for a binary machine.

### What a cycle would do

The [self-ticket theorem](../theories/Base/BusyBeaver/selfticket.px)
needs no table. Suppose a node actually certifies its own program.
Use the ticket itself as the input $x$. Its leading `Nil` ensures
$x$ is a nonnumeral. If the node returned $v$ on $x$, the accepted
ticket would run that same program on $x$ as a guest and obtain $v$.
The singleton race would return a numeral $r$, strictly greater
than $v$ if $v$ is numeric. Determinism gives $v=r$, so $v$ is
numeric and strictly less than itself. The ticket is a specific
divergent input. This argument needs no totality assumption about
the other trials.

A nonempty matrix walk back to its starting point would supply
such a ticket by transport. For an actual example, `sameNode` is
a separate cut program returning its own index as its only child.
Take the plan `[0]`, empty citation table and proof
`ImpI H (AndE2 (Assume H))`, where
$H=(\mathrm{Nil}=\mathrm{Nil})\land\mathrm{Tot}(P_z)$.
The checker accepts a valid **implication** at level zero.
Treating its hypothesis as true is precisely what fails.

## Rechecking

Run from the repository root. The first group replays the new
ordinal and comprehension proofs together with their dependencies.
The second reuses checked imports and rebuilds the local Base
derivations. It checks the exact comprehension premise of the two
comparisons with $B_3$ and runs the self-loop ticket through
`checkBase` and `selectLevel`. It never evaluates the divergent
guest.

```sh
cabal build -j1 --ghc-options=-rtsopts spec
spec=$(cabal list-bin spec)
"$spec" --num-threads=1 -p '/class comprehension/||/theories.ordinals/||/the Agda transcription/' +RTS -M3250m -A12m -F1.4 -RTS
"$spec" --num-threads=1 -p '/Base\/BusyBeaver\/progression.px/||/matrixremaining/||/thirdmatrix/||/thirdchain/||/stairzero/||/stairpath/||/third seed nodes replay/||/walkproofs/||/matrix walk certificates/||/fourthmatrix/||/fourthchain/||/fourth seed comparisons/||/walktransport/||/selfticket/||/self-loop ticket/' +RTS -M6500m -A16m -F1.25 -RTS
```

With one test worker the shared group passed 284 tests in 237 s
and the Base group passed 15 in 392 s. The RTS reported 3035 MiB
and 5364 MiB total memory in use respectively. The existing Agda
development also checks with `agda --safe Everything.agda` from
`agda/`. That command includes the binary forest development and its
agreement examples. The PX derivations are checked separately.
