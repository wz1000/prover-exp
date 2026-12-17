# The third matrix seed

The two columns of $B_3$ are $(0,0,0),(1,1,1)$. At any positive
copy count $j$ the first cut produces the staircase
$(0,0),(1,1),\ldots,(j,j)$. The difficult part is what happens after
that. For either row, some cuts leave it unchanged and others make
its forest ordinal grow. The [counterexamples](MATRIX-PROGRESSION.md#why-one-row-is-insufficient)
rule out several easy rankings.

[PX proves induction](../theories/Shared/Comprehension/Grafts/matrices.px)
at this seed for every named class in a classical comprehension table.
The [recursion theorem](../theories/Shared/Comprehension/Grafts/thirdseed.px)
takes `comprehension()` as its only foundational premise. The same
proof covers **every** forest with natural-number labels printed as
one or two rows, even if it never occurs below the seed. The depth
row must come from preorder. Arbitrary rectangular arrays need not
have this property.

## Read a column as a tree node

Read the depths in the first row as the shape of a plane forest. Put
the number in the second row on the corresponding node. Write $b[G]$
for a root labelled $b$ with children $G$, and $X+Y$ for concatenation.
For instance the staircase at 2 is $0[1[2[]]]$. At copy count two it
becomes $0[1[1[1[]]]]$. The first row grew from $0,1,2$ to $0,1,2,3$.

The [BM4 rule](https://arxiv.org/pdf/2307.04606#page=4) looks up the
second-row parent of the last leaf by following its first-row
ancestors. A leaf with label $a$ selects the nearest ancestor labelled
$b<a$. Every skipped label $c$ satisfies $b<a\leq c$. This strict
inequality is precisely what the proof will use. The connection with
[open forests](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/FORESTS.md)
is that the first row gives a tree and higher rows restrict which
ancestors it can refer to. For two surviving rows we can use the
labels directly and dispense with a separate pointer representation.

Remove the leaf from the selected subtree and call the result $B$.
Let $C[-]$ be the original subtree with a hole at that leaf, so
$C[\varnothing]=B$. A cut with $n$ extra copies gives

$$
  B_0=B,\qquad B_{i+1}=C[B_i],\qquad \text{result}=B_n .
$$

In the example $B=1[]$ and $C[X]=1[X]$. A less degenerate example
has $C[X]=1[0[]+4[X]]$ and a removed leaf labelled 3. The label 4
is skipped. Each copy retains the earlier sibling $0[]$ and adds two
levels of depth. If there is **no** second-row parent, the ordinary
depth parent instead gives $n+1$ adjacent copies of its erased
subtree. A root leaf with no parent just disappears.

## How the circular-looking call is discharged

The [graft evaluator](../theories/Shared/Ordinals/Labelled/grafts.px) checks
a finite instruction tree. It permits more moves than BM4. This makes
the induction independent of the particular choice of parent and
copy count. It has internal moves and moves with one supplied tree.
An internal move can delete a tree, work on the last summand, move
under a root, or make parallel copies after a child move. To supply
$a[H]$ externally, every label on the path through which it is
inserted must exceed $a$, including the label it replaces.

The last internal rule, `Next`, is the interesting one. Suppose an
instruction already takes $b[G]$ to $b[H]$ internally. Suppose a
second instruction moves $G$ to $G'$ using $b[H]$ as its external
tree. Then the combined instruction takes $b[G]$ to $b[G']$
internally. The first premise is a proper subinstruction. Iterating
this rule constructs the nested copies above.

For each natural number $d$, let $W_d$ be the accessible part of
the following graph. Internal moves are always allowed. An external
move supplying $a[H]$ requires both $a<d$ and $a[H]\in W_a$.
The [query](../theories/Shared/Comprehension/Grafts/stages.px) has
just one history lookup. Its stage is strictly smaller even on
malformed input. The earlier [graph recursion theorem](../theories/Shared/Comprehension/graphseries.px)
constructs all $W_d$ in a **single class**. The incoming instruction
and supplied tree travel on the destination vertex. The
[induction proof](../theories/Shared/Comprehension/Grafts/induction.px)
shows the vertex's accessibility is independent of this incoming data.

Three lemmas do the work.

1. **Sums.** Given $X\in W_d$, use induction on $Y\in W_d$ to show
   $X+Y\in W_d$. A move exposes $X$ or works on $Y$. This also gives
   any finite number of parallel copies.
2. **Changing stage.** If all outer roots of $F$ have labels at most
   $b$, then $F\in W_b$ implies $F\in W_d$ for any $d$. Every move
   preserves the [outer bound](../theories/Shared/Ordinals/Labelled/bounds.px).
   Any external move at $d$ must already pass an outer root, hence
   requests a label strictly below $b$. It was available at $b$.
   Induction on $W_b$ now proves the [transfer](../theories/Shared/Comprehension/Grafts/closure.px).
   There is no bound on labels deeper inside the forest.
3. **Adding a root.** Prove $G\in W_{b+1}\Rightarrow b[G]\in W_b$
   by [induction on $G$ in that graph](../theories/Shared/Comprehension/Grafts/root.px).
   An external replacement at the root uses transfer. A move inside
   $G$ uses the induction hypothesis. For `Next`, induction on the
   finite instruction already gives $b[H]\in W_b$. At stage $b+1$
   this **licenses the supplied tree**. Consequently $G'$ is an
   immediate successor of the original $G$ at that stage. The same
   induction hypothesis gives $b[G']\in W_b$. This works for every
   finite nesting depth.

Structural induction now puts every labelled forest in every stage.
At stage zero no external move is permitted. This gives
[internal graft induction](../theories/Shared/Comprehension/Grafts/forests.px).
The labels index proofs of accessibility. They need not decrease
along the matrix computation, and this argument assigns no ordinal
notation to a matrix.

## Checking the actual program

There are two separate proof obligations. The argument above proves
induction for the auxiliary moves. The [simulation](../theories/Shared/Ordinals/Labelled/cut.px)
is a PX theorem about the original `expandPadded` program, with no
comprehension premise.

* [Profiles](../theories/Shared/Ordinals/Labelled/paths.px) keep the
  shallower ancestor lists unchanged across earlier siblings.
  The [block traversal](../theories/Shared/Ordinals/Labelled/block.px)
  proves that the selected root occurs on the stored path of each
  deeper column. Distinct depths distinguish the prefix identifiers.
* For a root at depth $d$ and last leaf at depth $e$, let
  $\delta=e-d$. The [arithmetic](../theories/Shared/Ordinals/Labelled/shifts.px)
  verifies `matrixDifference` and `addCopies`. The
  [hole lemma](../theories/Shared/Ordinals/Labelled/holes.px) identifies
  adding the outermost copy with starting the remaining copies at
  $d+\delta$. The [raw loop](../theories/Shared/Ordinals/Labelled/copies.px)
  appends them in the opposite order of construction, adding copy
  $i$ at depth $d+i\delta$. The two printouts agree.
* The [parent search](../theories/Shared/Ordinals/Labelled/parent.px)
  passes an unresolved leaf up through every skipped label. At the
  top an unresolved second-row request is impossible. A sum ending
  in an empty forest can shed that summand without changing its
  printout. This silent move is essential when a previous deletion
  left an empty right argument. Its induction hypothesis already
  gives the goal for the same matrix.
* [Trimming](../theories/Shared/Ordinals/Labelled/trim.px) either keeps
  both rows, projects to the depths of the very same forest, or
  leaves a list of empty columns. These last matrices take one
  deletion per column. A step to the empty matrix still counts.

The induction rule for a named property $A$ works as follows. At an
arbitrary matrix $z$, assume that for **every** numeral $n$ the call
`matrixStep` on $(z,n)$ returns either `Nil` or a singleton $[w]$ with
$A(w)$. If this suffices to prove $A(z)$, then $A(B_3)$ follows.
Requiring a result here matters. A partial program
could have no outgoing edges simply by failing to return.

## The certificate hierarchy

Let $P_z$ denote the existing Busy Beaver program at raw matrix $z$,
for a fixed finite stock tree. Let $T_z$ be the set of program trees
for which its proof plans certify all-input termination. The proof
about $P_z$ needs more than termination of the process of taking cuts.
A plan can combine branches and use claims about grandchildren.

The [visit program](../theories/Shared/Comprehension/Grafts/visits.px)
packages the needed induction hypothesis in one arithmetic class.
Give it a finite path, an input $x$, and a matrix $z$. When it reaches
the end of the path it runs the requested program at the current
matrix on $x$. A terminal cut or a malformed choice ends the visit
harmlessly. Taking paths of length zero tests the program at $z$
itself. Prefixing arbitrary paths by a valid step gives all tests
for the selected child. This proves the property is hereditary.

For the [Base node proof](../theories/Base/BusyBeaver/thirdmatrix.px)
instantiate the program by $P_z$. Assume all visits to every child
return. Induction on the finite plan now gives truth and well-formedness
of every assembled hypothesis. Each totality claim follows from
the empty visit to the corresponding child. A longer plan uses
heredity. This proves all trials at the current node return, hence
$P_z$ is total. Induction on matrices discharges the assumption on
children. The conclusion holds for every stock, every input tree and
every endpoint of a successful [matrix walk](../theories/Shared/Comprehension/Grafts/walks.px)
from $B_3$.

Put $D_j=(0,0)(1,1)\cdots(j,j)$ for $j\geq 1$. The [zero-copy rule](../theories/Shared/Ordinals/stairzero.px)
gives $D_{j+1}[0]=D_j$. As $D_1=B_2$ and $B_3[j]=D_j$, we get

$$
 T_{B_2}=T_{D_1}\subsetneq T_{D_2}\subsetneq T_{D_3}
 \subsetneq\cdots\subsetneq T_{B_3}\subsetneq T_\Lambda .
$$

The [strict chain theorem](../theories/Base/BusyBeaver/thirdchain.px)
compares every pair $D_i,D_j$ with $1\leq i<j$. A sound child cannot
certify its own program, and the parent certifies it. The parent also
inherits each of the child's certificates. The last inclusion only
needs soundness at $B_3$ because $\Lambda[2]=B_3$. The direct inclusion
$T_{B_2}\subsetneq T_{B_3}$ already follows without comprehension
from the earlier two-row result. No equality with a union of theories
is asserted.

The numerical result uses the actual challenge at input $j$. For
every positive $j$ both computations return numerals and

$$
   P_{B_3}(j) > P_{D_j}(j+1).
$$

This compares the selected child at the next input. It gives no
eventual comparison between arbitrary codes from different stages.
There is no new binary machine or state-count claim here.

## Boundary

The kernel checks PX proofs. The existing [Agda model of the table](COMPREHENSION.md)
takes an explicit classical parameter. This result neither derives
the table from bare PX nor reproduces the matrix proof in Agda.
The full limit still requires a uniform argument for $B_{n+4}$.
At $B_4$ the first cut leaves three rows. Copying at the highest row
can change the second-row labels themselves. A single constant label
on each copied node no longer suffices to state the simulation.

### A reachable obstruction at the fourth seed

Start at $B_4$ and use the copy counts
$(2,1,1,0,1,1,0,1,1,1,1,1,0)$. The [checked walk](../theories/Shared/Ordinals/fourlabels.px)
ends at the chronological columns

$$
  (0,0,0)\ (1,1,1)\ (2,0,0)\ (1,1,1).
$$

One more cut with count 1 drops the last column and appends

$$
  (1,1,0)\ (2,2,1)\ (3,0,0).
$$

Erase the depth coordinate. The two copies of the label $(0,0)$
have become $(1,0)$ and $(0,0)$. Even a program chosen specifically
for this block cannot relabel each node from its old label alone.
Depth or ancestor information can distinguish the nodes.

The [local positive result](../theories/Shared/Ordinals/rise.px)
is a one-bit update for the **second** row. Fix a selected root
with second entry $b$. Start with the bit on at that root. At a
descendant with second entry $c$ use

$$
  \mathrm{here}=\mathrm{parentActive}\ \land\ (b<c).
$$

In the example the root has $b=0$. Its child has $c=1$, so the
child rises. The next node has $c=0$ and stays put in that row.
The bit belongs to the current branch. Returning to a sibling
restores the parent's bit.

PX proves an invariant for searches on a path. Looking up a test
label $a$ returns a parent chain containing the selected root
precisely when the bit is on and $b<a$. To extend the path by $c$,
the new search either picks $c$ and inherits its stored chain,
or skips it and uses the previous search. In the first case
$b<c<a$ suffices. In the second case $b<a\le c$ implies $b<c$.
The proof assumes the selected prefix identifier is absent from
earlier searches and that later identifiers differ from it. It
connects this test to the second-row call of `ascendingRows` given
the computed gap and shifted value.

### What the next parent search sees

There is a stronger [search invariant](../theories/Shared/Ordinals/copysearch.px).
Suppose the increment for this copy is $m=i\cdot g$ and the root
has second entry $b$. At a path with bit $h$, translate a query
for $a$ to $a+m$ if $h$ is on and $a>b$. Otherwise leave it alone.
Now extend both paths with the original and copied profiles of a
node labelled $c$. The node itself uses the old bit. A query below
it uses the new bit $h'=h\land(b<c)$.

The search in the copy makes **the same comparison** as the old
search. If both entries rise, adding $m$ preserves strict order.
If only the node rises, $a\le b<c$, so neither search can take
that node. If the node stays put, the query also stays put.
Crucially, if the search skips the node, $c\ge a$. In that case
the translation of $a$ is identical with either bit. This lets us
pass the query up to the previous path.

The [concrete invariant](../theories/Shared/Ordinals/copytops.px)
compares the third-row entries on the returned second-row ancestor
chains. It succeeds on identical tails, or follows matching third
entries until the two selected roots. Their own parents may differ.
To start it, searches for $a\le b$ must already agree outside the
block. Inserting profiles with second entry at least $b$ at the
copy site preserves this condition. The extension theorem uses the
actual row update and parent search. It needs fresh identifiers for
the two new profiles relative to their respective roots.

In the [checked example](../theories/Shared/Ordinals/fourpaths.px)
write $r$ for the old root and $r'$ for its copy. The child originally
had second-row ancestors $[r]$. Its copy has $[r',r]$. The next
search, in the third row at label 1, returns $[r]$ and $[r']$
respectively. Requiring equal lengths would already lose this case.

The [three-row proof](THREE-ROWS.md) now propagates these rules
through a complete subtree and across any number of copies. It
allows the copied root to have a different parent. It also reduces
induction on three-row forests to [one remaining closure rule](THREE-ROWS.md#the-remaining-rule).
Proving that rule for accessibility is open.

## Rechecking

Run the two groups separately to limit peak memory. The first
group replays the labelled forest and ancestry proofs in bundles.
The second loads the Base dependencies through the kernel, checks
the exact premise and rebuilds the new proofs in declaration order
using checked imports.
Replaying the entire Base dependency graph a second time exceeded
the 5550 MiB heap limit. With checked imports, a single-worker run
of the six Base group tests took 299 seconds. The RTS reported
3.53 GiB maximum residency and 5192 MiB total memory in use.
Of that time, 0.10 seconds went to replaying the new derivations.

```sh
cabal build -j1 --ghc-options=-rtsopts spec
spec=$(cabal list-bin spec)
"$spec" --num-threads=1 -p '/class comprehension/||/theories.ordinals/||/the Agda transcription/' +RTS -M3350m -A12m -F1.4 -RTS
"$spec" --num-threads=1 -p '/matrixremaining/||/thirdmatrix/||/thirdchain/||/stairzero/||/stairpath/||/third seed nodes replay/' +RTS -M5550m -A12m -F1.4 -RTS
```
