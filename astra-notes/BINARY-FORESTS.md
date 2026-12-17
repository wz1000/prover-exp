# Why the second diagonal terminates

Write a column as $(d,c,t)$, with depth $d$, middle label $c$
and top label $t$. In chronological order the starting matrix is

$$
 E_2 = (0,0,0)\ (1,1,1)\ (2,2,2).
$$

**Choose any natural number at every cut. Every descent ends.**
The choices may depend on the whole history. There is no finite
bound on the length of all descents from this one matrix. At the
first step one can make an arbitrarily long chain and then use
zero copies to delete one column at a time.

[`accessible`](../agda/Shared/Ordinals/Binary/Matrix.agda) proves
`Classical → Acc Branch diagonal` in safe Agda. Here `Branch y x`
means that one cut of $x$ yields $y$, including trimming.
`Acc` gives the induction principle that justifies recursively
calling a program on *any* of these children. The one parameter
is $(P : \mathrm{Set})\to\mathrm{Dec}\ P$, the same type as
[the model's excluded middle](../agda/Shared/Comprehension/Names.agda).
The proof needs neither a matrix well-ordering axiom nor an
assigned ordinal for $E_2$.

## The two proof boundaries

| Statement | Checked where |
| --- | --- |
| For every numeral $n$, the PX program `matrixStep` at $E_2$ returns the chain $C_n$ below. | [PX](../theories/Shared/Ordinals/Triple/binary.px), without a table |
| For each classical table, membership of $E_2$ in its accessible part is equivalent to membership of all $C_n$. This suffices for recursion following the cuts. | [PX](../theories/Shared/Comprehension/Grafts/second.px) |
| Every forest with arbitrary natural middle labels and top labels in $\{0,1\}$ is accessible. So is $E_2$. | [Agda](../agda/Shared/Ordinals/Binary/Diagonal.agda), with excluded middle |
| The profile implementation and the direct ancestor scan give identical expansions on **all** lists of numeric triples. Trimming trailing zero rows preserves descent. | [Agda expansion](../agda/Shared/Ordinals/Binary/Expansion.agda) and [trimming](../agda/Shared/Ordinals/Binary/Matrix.agda), constructively |

PX and Agda both store the newest column first. In reading order,
their first-cut theorems give

$$
 E_2[n] = C_n =
 (0,0,0)\ (1,1,1)\ (2,2,1)\ \cdots\ (n+1,n+1,1).
$$

At $n=0$ this is $E_1=B_3$. The copy count can grow without bound,
but the third entry of the copied column is always 1. All further
cuts preserve this binary alphabet. A top entry can be copied or
deleted, and trimming can remove the entire row.

The Agda implementation operates on numbers and lists. The PX
implementation evaluates code on trees. Their correspondence uses
the translation described below and [executable agreement
tests](../agda/Shared/Agreement/Matrix.agda). There is no checked
universal theorem relating the two evaluators for this particular
program. The derivation of `chainsAccessible(t)` inside PX
remains open.

## How the search constrains a copy

In a preorder forest the first path is the list of depth ancestors.
The second path starts with the tip's middle label $m$. Scan the
depth ancestors from nearest to farthest, keeping strict decreases
of the running minimum. A tip with top 1 selects the first zero on
this **second path**, when one exists. The closest zero on the
depth path may be skipped.

For instance, erase the depth coordinate from a chain and read it
from root to tip.

$$
 (0,0)\quad (1,1)\quad (3,0)\quad (2,1).
$$

The running middle minimum starts at 2. It skips 3, falls to 1,
then to 0. The chosen zero is the root. A proof that disallows
crossing *any* intervening zero would fail here.

[`Relay`](../agda/Shared/Ordinals/Binary/Forest.agda) keeps the useful
part of this search. An insertion from a root of middle label $b$
passes only middle labels strictly greater than $b$. A high insertion
also carries a witness $r$, initially the middle label of the tip.

* A 1 can relay $r$ or replace it by its own middle label.
* A 0 at label $c$ can relay $r$ only if $r\le c$.

The actual scan always has such a witness, as
[`high-search`](../agda/Shared/Ordinals/Binary/Search.agda) proves.
The rules deliberately allow more choices than the actual scan.

## The induction and its missing step

Use $b^i[G]$ for a root labelled $(b,i)$ with child forest $G$.
As in the [two-row argument](LABELLED-FORESTS.md), define $W_d$ by
accessibility in a graph. Internal moves are free. A move supplied
from outside needs a tree $a^i[H]\in W_a$ with $a<d$. This is an
ordinary recursion on $d$.

An internal move may erase a root, expose a preceding sibling, work
in the last summand or make parallel copies after a child move.
The nesting rule has two premises.

1. A smaller instruction takes $b^i[G]$ to $b^i[H]$ internally.
2. Supply $b^i[H]$ to an insertion in $G$, obtaining $G'$.

Then $b^i[G]$ can move to $b^i[G']$. Prove
$G\in W_{b+1}\Rightarrow b^i[G]\in W_b$ by induction on the
accessibility of $G$. Induction on the smaller instruction already
gives $b^i[H]\in W_b$, which licenses the second premise as a step
at $b+1$. Sums and parallel repetition preserve accessibility.
A forest with outer labels at most $b$ can move from $W_b$ to any
$W_d$ since every insertion already has to pass an outer root.

The new case is an external high insertion **at** a root.
Write $L_{b,k}$ for adding $k$ to a node's middle label if every
middle label from the start of its branch through that node exceeds
$b$. The first failure freezes that entire subtree. What we need is

$$
 b^0[G]\in W_b,\quad m=k+b>b
 \quad\Longrightarrow\quad m^0[L_{b,k}G]\in W_m .
$$

[`raise-root`](../agda/Shared/Ordinals/Binary/Simulation.agda)
proves exactly this. Once it holds, [`root-safe` and
`all-forests`](../agda/Shared/Ordinals/Binary/Simulation.agda)
finish the structural induction.

## Why a smaller tree needs its own clock

A fixed relabelling fails even after the first forest has been
painted correctly. Start with $b^0[(b+1)^0[]]$ and do a middle
copy. It can yield $b^0[b^0[]]$. Doing the same under the raised
root gives $m^0[m^0[]]$. Reapplying $L_{b,k}$ to the old child
would leave the new $b$ unchanged. Moreover, at stage $m$ an
external grant from $b\le a<m$ can now replace the inner $m$.
At stage $b$ that grant was unavailable.

The [simulation relation](../agda/Shared/Ordinals/Binary/Shift.agda)
allows a zero at the boundary $b$ to be moved **or** left fixed.
Every active one is strictly above the boundary. A frozen forest
has outer labels at most $b$. An extra case represents a whole
inserted forest of outer labels strictly below $m$ by a
well-founded tree of remaining moves. In the code this is a
`stone`. These trees occur only in the proof.

Why keep a tree of moves? A move inside the foreign forest can
trigger parallel copies of its enclosing root. Simply waiting for
the foreign forest to finish would lose these branches. Each
parallel copy can instead inherit the smaller tree of remaining
moves, and continue independently.

There are three cases for an external insertion.

* In a frozen part the source is below $b$. The same grant was
  already available. Its witness can be chosen at most $b$.
* An ordinary insertion in an active part supplies a tree from
  $W_a$ for $a<m$. Stage transfer puts it in $W_m$. The old side
  replaces the corresponding root by a `stone`. Any further move
  in that forest can spend a branch of this tree.
* A high insertion starting in the active part has a witness
  strictly greater than $m$, since its target has top 1. While
  it remains active, a 1 can only renew it with another label
  strictly greater than $m$. A zero at $m$ cannot relay such a
  witness. The case is impossible at the outside boundary.

For internal insertions, a source at or above $m$ cannot descend
into a frozen or represented forest. On the active path the
middle differences are unchanged. [`exchange` and
`unplug`](../agda/Shared/Ordinals/Binary/Shift.agda) commute a
second repaint with the simulation and reconstruct the old
insertion. [`pull`](../agda/Shared/Ordinals/Binary/Simulation.agda)
applies this to both premises of the nesting instruction.

## Where classical reasoning enters

Allowing a root to turn into *any* well-founded tree introduces
more than countably many possible moves. Taking the supremum of
all those ranks and calling it countable would be a mistake.

Instead [`reflect`](../agda/Shared/Ordinals/Binary/Support.agda)
shows that accessibility follows if it holds for every countable
list of permitted intermediate results. If accessibility failed,
excluded middle in Agda would supply an inaccessible successor
at every inaccessible vertex. Iterate that function. Record all
the results used by the resulting bad run, indexed by the step
number and an address in its finite instruction. Restricting to
that list preserves the bad run.

Now fix a list. For a given accessible foreign tree, [`pack`](../agda/Shared/Ordinals/Binary/Support.agda)
uses accessibility recursion to assign it a countably branching
tree. At each index, use excluded middle to decide whether the
listed forest is a successor. Recurse on actual successors and
put a terminal marker elsewhere. This gives a branch for every
step of the restricted simulation. The old proof of accessibility
works for every such list, so reflection removes the restriction.
There is no need for a single rank bounding all possible lists.

This also locates a difficulty in a PX port. A countably branching
well-founded tree can be described by a set of finite addresses.
The Agda proof quantifies over forests containing arbitrary such
trees, then takes accessibility on that space. The existing PX
graph construction takes accessibility on *finite trees* with
classes as parameters. A port needs a way to code the relevant
restricted runs and their budgets and prove the reflection step
for the named classes. Merely quantifying over numerals as rank
bounds would lose the transfinite case.

## From the forest back to the program

[`Columns`](../agda/Shared/Ordinals/Binary/Columns.agda) computes
a cut on a newest-first list of triples. Its search scans raw
columns. Its copy loop stops at the depth of the selected root.
[`Blocks`](../agda/Shared/Ordinals/Binary/Blocks.agda) relates a
loop copying the original block to a recurrence on a hole $B$.
If $k$ is the middle difference and $b$ the selected label,
the child forests are

$
  G_0=B[\varnothing],\qquad
  G_{n+1}=B[(k+b)^i[L_{b,k}G_n]] .
$

A middle copy has $k=0$. A high copy has $k>0$ and $i=0$.
Induction starting at an arbitrary copy index shows that each
nesting adds the depth difference to the next root and adds
$k$ precisely on the active branches. This is why printing the
recurrence gives the same columns as applying the successive
offsets to the original block.

[`Search`](../agda/Shared/Ordinals/Binary/Search.agda)
locates the final leaf. It climbs back to the selected ancestor,
remembering the siblings and enclosing nodes needed to rebuild
the hole. An empty right summand may require an internal step
that leaves the printout unchanged. Induction on the enlarged
move system pays for that step too.

The implementation in [`matrices.px`](../theories/Shared/Ordinals/matrices.px)
stores profiles. [`Profiles`](../agda/Shared/Ordinals/Binary/Profiles.agda)
uses the length of the earlier prefix as its identifier. PX uses
the entire prefix ending in the column. All comparisons are within
one input, where both tests identify exactly the same position.
There are three useful equalities.

1. Selecting a profile and following its stored path agrees with
   rescanning for successive strict decreases.
2. Every intervening column is deeper than the selected root and
   has it on its depth path. Searching back by identifier stops at
   the same column as searching by depth.
3. The middle path contains that identifier precisely when the
   column and every intervening **ancestor** have middle labels
   strictly above the selected label. Off-path siblings play no role.

[`agrees`](../agda/Shared/Ordinals/Binary/Expansion.agda) combines
these with equality of the two copy loops. A depth cut uses
offsets $(0,0)$, a middle cut $(\Delta d,0)$, and a high cut
$(\Delta d,\Delta c)$.

[`Matrix`](../agda/Shared/Ordinals/Binary/Matrix.agda) represents
columns of length zero through three. Missing entries are zero
when building the profiles. A missing row cannot select a parent
since no entry is below zero. `height-decreases-weakly` shows
that a missing row cannot return, and `pad-edge` embeds every
trimmed step into the padded relation. In particular a *blank
column* remains a column. A matrix with one blank column takes
one more step to the empty matrix.

## What this gives a PX program

[`Recursion`](../agda/Shared/Ordinals/Binary/Recursion.agda)
encodes a matrix as a PX tree and uses the Agda model of PX
evaluation. There are three useful interfaces.

* `recursive-call` takes a PX program $f$ and the local proof
  that it returns on a matrix whenever it returns on the actual
  children. It gives `Certified (terminatesAt f (encode diagonal))`.
  This is the existence of a finite proof accepted by the
  [ordinary transcribed checker](../agda/Shared/Evaluation/Certificate.agda)
  for this call.
* `certify-descent` lets the local proof refer to a PX cut program
  $c$. Its premise `Refines c` says every successful singleton
  answer on a rectangular input of height at most three represents
  a real child. The local proof has to cover the case where $c$
  gives no answer. This matches the premise of
  [`followsCuts`](../theories/Shared/Comprehension/matrices.px).
* `at-diagonal` takes the stronger progress rule used for
  [table membership](../theories/Shared/Comprehension/Grafts/matrices.px).
  This time the implementation must also return an answer at each
  copy count. `Computes c` states the complete one-step requirement.
  It implies `Refines c` by determinism.

For the concrete PX `matrixStep` the remaining formal correspondence
is `Computes` for its compiled closure. The mathematical argument is
that case analysis over the numeric columns computes the profile
search, prefix comparison, offsets, copying and trimming above.
Every list recursion is on an earlier prefix or a shorter path,
and the numerical recursions consume a numeral. The checked
equalities between the two Agda algorithms start after this
translation.

For the Busy Beaver application fix a stock $u$. Write $T_z$
for the set of programs with accepted totality tickets at $z$
and $P_z$ for the node program. The
[Base derivation](../theories/Base/BusyBeaver/secondmatrix.px)
takes `visitsChains(u)` as its direct premise. This asks that the
visit program return on every input along every finite path
starting at any $C_n$. It suffices for all of the following.

* The plans at $E_2$ are sound. Its node program and those reached
  along successful walks are total and strictly extend each child.
* $T_{C_n}\subsetneq T_{E_2}$ for every $n$, hence in particular
  $T_{B_3}\subsetneq T_{E_2}$. Also
  $T_{E_2}\subsetneq T_{E_j}$ for $j\geq3$, and
  $T_{E_2}\subsetneq T_{B_4}$. The latter two conclusions use
  [transport from a sound endpoint](THREE-ROWS.md#proofs-travel-farther-than-soundness).
* Both programs return numerals and $P_{E_2}(n)>P_{C_n}(n+1)$.
  The count $n$ is the actual input in the parent's race. No
  numerical comparison with an arbitrary larger diagonal follows.

There are two ways to read the premise. Inside PX a classical
table and `chainsAccessible(t)` imply the required visits. In the
standard interpretation one can use external induction directly.
For a nonempty matrix, every numeral gives a child and induction
gives its visits. For the empty matrix every cut returns `Nil`.
[`matrix_node_visits_are_progressive`](../theories/Base/BusyBeaver/thirdmatrix.px)
gives termination at the current node, and
[`extending_the_visits`](../theories/Shared/Comprehension/Grafts/visits.px)
then gives all its visits. This argument uses the identification of
the concrete step with the mathematical one described above. In
particular it provides no internal proof of the table premise or
uniform PX certificate for the full progression.

## Why the next diagonal is different

At $E_3[1]$ the chronological triples are
$(0,0,0),(1,1,1),(2,2,2),(3,3,2)$. The next high cut skips
$(2,2,2)$ and chooses $(1,1,1)$. A positive count therefore
lifts a root of top 1. A future high request from a tip of top 1 can
pass this root even with a large middle witness. It is looking
for a **zero**. The argument ruling out a request through a
raised zero therefore has no analogue at this root.

One possible next step is to let a represented subtree accept
requests at lower top labels while its outer simulation handles
the higher ones. The proof obligation is to preserve those
requests when a parent makes parallel copies. The present
representation works because *no* internal request from the active
part can enter a represented subtree. This distinction is also why
the [fourth seed](THREE-ROWS.md) remains open.

For the broader approach see the
[open forest proof](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/FORESTS.md).
Here all the label arithmetic stays in the natural numbers. The
countable trees only enter the accessibility argument.

## Rechecking

Run from the repository root. The Base group reuses checked
imports when replaying local declarations.

```sh
cabal build -j1 --ghc-options=-rtsopts spec
spec=$(cabal list-bin spec)
"$spec" --num-threads=1 -p '/Triple\/binary.px/||/Grafts\/second.px/||/three-row subtree proofs replay/||/graft induction replays/||/Agda profile cuts match PX/' +RTS -M3000m -A12m -F1.4 -RTS
"$spec" --num-threads=1 -p '/BusyBeaver\/secondmatrix.px/||/second diagonal comparisons replay/' +RTS -M6300m -A16m -F1.25 -RTS
cd agda
agda --safe Everything.agda +RTS -M3400m -RTS
```

The agreement test runs the PX program and compares the
corresponding Agda equalities to the checked-in file. Agda
checks each by computation. A separate one-off comparison with
the Haskell extraction of `matrixStep` matched 2,792 calls.
It used counts 0 through 3 on all matrices of one to three
columns and zero to three rows with entries 0 or 1, plus the
second diagonal, three examples with skipped or repeated labels,
and nine longer chains. The eight committed examples include
all transitions down to a blank column and from there to the
empty matrix.
