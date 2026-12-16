# A binary machine with matrix feedback

[Source](../machine/Matrix.hs) · [Tests](../test/MatrixSpec.hs) ·
[PX recurrence](MATRIX-PROGRESSION.md#what-survives-compression)

The machine has **111 working states**, two symbols and one halt arm.
The [external argument](#from-a-single-pass-to-the-blank-machine)
gives a running time above $F_{\Lambda+1}(F_\Lambda(12))$, with
$\Lambda=\lim(\mathrm{BMS})$ in the short BM4 convention.

It starts on blank tape. One pass expands a matrix until nothing is
left. Its output determines the height of the next matrix. Once, the
machine also copies that same output into a repetition counter.

This retains the two uses of the first answer in the PX program
[`matrixcore.px`](../theories/Shared/BusyBeaver/matrixcore.px). The
matrix work within a pass uses fixed-index descent. It replaces the
inner stack of repeated races. The machine neither runs a proof checker
nor computes exactly the PX function.

## Reproduction

```sh
cabal run -v0 px-machine -- --matrix
cabal run -v0 px-machine -- --matrix --table
cabal test spec --test-option=--num-threads=1 --test-option=-p --test-option='/matrix feedback/'
```

Each row has a transition for 0 followed by one for 1. Each transition
is `[write, move, target]` with rightward move +1. The initial state is
0 and the first transition writes 1, moves right and enters 1. State
83 on 0 halts via target −1. The drawings below run in the opposite
direction to the physical tape.

The address table in `groups` is a certificate. On an overlapping read,
the logical phases must agree on the bit, direction and **physical**
target. Thus even callers with different logical continuations can
share an instruction if those continuations can themselves share.
The assembler checks coverage and compatibility. A missing logical
arm still requires a tape invariant.

**111 is optimal for merging these 169 phases.** On a common read,
a different write, a different move or a halt versus a continuation
makes a pair incompatible. So does a pair of incompatible destinations.
[The test](../test/MatrixSpec.hs) follows these implications, closing
cycles without counting them as contradictions. It checks all 6,105
pairs of the first phases in the 111 groups. Thus one representative
per group already needs 111 distinct states. This argument applies to
a fixed address per logical phase preserving every specified arm.
A different tape encoding, splitting phases by their context or using
several instructions for a transition could break this bound.

[The search tool](../machine-app/Pack.hs) reconstructs the incompatibility
graph from the logical rows. Run it without an argument for a maximum
clique, or give it a state budget to search with Z3. This reads no
saved grouping. The solution need not give the same state numbers
as the published table here.

```sh
cabal run -v0 px-pack
cabal run -v0 px-pack -- 111
```

The search uses Boolean variables for equality of phase
addresses. Transitivity and the common-read conditions constrain
them. For each read bit separately, count phases with a defined arm
that have no earlier equivalent phase with that bit defined.
Constrain both counts to at most 111. Classes with disjoint reads
can then be paired arbitrarily. Z3 found a solution. The checked
certificate needs no solver at build or test time. A budget of 99
fails before the solver starts. Reaching it requires eliminating at
least twelve of the current pairwise conflicts or changing how the
logical phases are represented on tape.

The replay test runs every transition on a bounded tape with checked
array accesses. Positions use the physical direction and count the
starting cell as zero.

| Steps from blank | Head | Contents |
| ---: | ---: | --- |
| 174 | 16 | Two registers of eight ones |
| 2,674 | 64 | Height 2, two fields, gap 29, fuel 8 |
| 8,080 | 68 | New width 64, fuel 4 |
| 4,922,060 | 2,300 | Height 30, thirty fields, gap 253 |
| 1,171,235,980 | 83,584 | After fourteen positive cuts, 874 fields, gap 125 |

At the last checkpoint the test compares **every bit** with the list
calculation and verifies the parent edges needed for the input-12
comparison. The run has used all 221 nonhalting transitions. Other
tests exercise refill and halt on constructed tapes, compare
individual cuts including the untouched counter and check the
projected prefix against the actual PX `matrixCut`. These finite
checks do not prove halting.

## From two runs of ones to a matrix

At `Init` the head sees the first of $W$ ones. The tape here and
below is written in the logical direction, with empty space on both
sides. $W$ is a multiple of four, at least eight.

```text
Init         1^W 0 1^P
NextField    1^v 0 1^u 0 ... 0 1^z 0^g 1^W 0 1^P
```

At `NextField` the newest matrix slot comes first. Single zeros
separate fields. The gap $g$ always has at least nine zeros. The
height is $H=W/2-2$ and the number of slots per column is $K=2H=W-4$.
The matrix seed $B_H$ has a zero column followed by a column of ones.
Only the latter is printed, as $H$ fields each of width $K+5=W+1$.

### Two jobs for one copier

One job needs an entire field. The other needs the height of the
matrix at each positive cut. Both shuttle between the same register
and the free end of the board. The register itself records which
job is in progress. Number its bits from zero.

| Job | First hole | Next hole | Bits added |
| --- | --- | --- | ---: |
| `PTake` | 1 and 2 | move one cell | $W-2$ |
| `HTake` | 2 | move two cells | $W/2-1$ |

Each hole causes one trip left via `HW` and `HGap`. `HWest` skips
single separators and `HPut` extends the first field by one. `HGo`
and `HRight` return across the gap. `HRestore` fills the first zero
in the register. `HSkip` reads whether the following bit is a second
zero, restores it to one either way, and branches. On seeing the
register's end, `PTake` continues to the fuel and `HTake` returns to
the board. The last one-cell hole is at $W-2$, so the separator
cannot be mistaken for its second cell. In both cases $W$ is restored.

Startup uses the two-cell copier on **seven** ones with three bits
already printed, a gap of two, and no fuel. The result is
$3+(7-2)=8$ ones. `MoreFuel` fills the gap bit next to the old
register, yielding two runs of eight. Normal entry prints two bits
instead of three. If $P=0$, this gives a new register of exactly
$W$ ones. The old register becomes fuel $W+1$. Restart with those
values. This single instruction path handles both startup and refill.

With fuel present, make four copies into the same field. After each
of the first three, erase its last bit. `PIf`, `P3` and `P4` detect
gaps of two, three and four. On reaching gap five the field has length

$$
  2+4(W-2)-3 = 4W-9 = 8H+7.
$$

`Twos` through `R1` consume eight bits at a time from its right end.
After each complete group, `HeadLeft` and `HeadCheck` insert three
ones and a separator on the left. The copier extends the three to
$3+(W-2)=W+1$. On the final group of seven, `R1` reads the separator,
so there is no further copy. Including that separator, the empty
space now has length $g_0=5+(8H+7)+1=4W-3$. This proves the seed
layout and explains why `XLast` is only entered on a one.

## The descent and its cost

A null slot has width three. A positive slot has width $d+5$ for a
positive multiple $d$ of $K$. There are always three leading ones
for `NextField` to skip. `Tip` distinguishes the two cases.

### A null slot

If there is a following field, move each subsequent separator four
cells to the left. Before processing a separator, its four preceding
bits are ones, because the previous separator has been filled and
each field has at least three ones. `Four` through `One` install the
new zero. `NextOrEnd` determines whether to fill the old separator
and continue. At the gap, `Drain` erases the final three surplus
ones. The remaining fields have their old widths and $g$ grows by
four. If the initial three ones were alone, `Tail` takes the return
path below instead.

### A positive slot

`Tip` replaces the fourth one by zero and `HRet` with `HMore` extends
the first three bits to five. This yields runs of lengths $5,d+1$.
`F1` and `F2` seek a double zero. At the board's end the following
bit is zero, so `SourceOrBoot` starts the one-cell copier. On return
`LocateActive` searches left and `HomeMode` sees a third zero on the
blank side. `HS` and `HDivider` split off one bit from the span.
The head enters `C6` at the start of $1^d$ in

$$
  1^{T+1}\,00\,1^d\,0\,1^{v_0}\,0\,1^{v_1}\cdots,
  \qquad T+1=5+(W/2-1)=H+6.
$$

Inside the positive cut both reused selectors see **one** after
their respective double zeros. `SourceOrBoot` is then looking at a
marked source with at least two ones remaining. `HomeMode` is next
to the nonempty output. Thus the startup exits do not interfere
with the cut.

Apply the [field-loop argument](https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb64-65/README.md#3-the-field-loop)
to the named [bb68 transitions](https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb68/kernel.txt) with this entry tape.
The argument uses even $d$, odd $T$, odd widths at least three, and
space for padding. Two fixed-length scans use the
[64/65-state construction's sharing tricks](https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb64-65/README.md#4-sharing-binary-states).
At the double zero found by `D5`, the next two bits are zero and
one, so `Dx` skips the second zero and `D6` only sees one. At
`TakeAmount` leave a temporary one. Both paths from `AmountRem`
return immediately to it. At exhaustion `SeedA` keeps the one.
Otherwise `GapRun` writes the intended zero, `Gap2` crosses the
single separator and `NextT` enters the nonempty register. This
preserves the number of moves and all output widths.

The workspace changes as follows.

1. `MakeSeam` marks $v_0$ for the end test. `D2` through `D8` count
   $d$ fields to $v_d$, materializing missing ones as width three.
   The restored workspace has runs $1,B,d+2$ in logical order with
   $B=T+1$.
2. Process $v_{d-1}$ down to $v_1$. Erase a source and restore it
   unit by unit while extending the output. Each unit moves the
   boundary of $B$ once until its remaining length is one. The
   transition from two to one triggers exactly one nested transfer
   of $d$ extra units. Later attempts are undone. The span transfer
   keeps a one at its edge, so `EndKind` can distinguish it from an
   ordinary source.
3. `FuseA` and the parity loop move the output into place, with
   the even span register on the first transfer and the odd
   shortened register on later transfers. `TerminalT` resets the
   workspace with $B$ increased by one. At the stop marker, the
   remaining lengths $1,d+T,d+2$ have parities odd, odd, even, so
   `WipeEven` and `WipeOdd` clear exactly the workspace.

Thus after padding the tail to at least $d+1$ fields the result is

$$
 (b_1,\ldots,b_{d-1},v_0,v_1,\ldots),\qquad
 b_i = v_i+d\,\mathbf 1_{v_i\ge H+5+d-1-i}.
$$

Only padding touches the gap, consuming four cells per new null
slot. All loops in a cut have finite source, span or transfer counts.

### Why the projection is a descent

Number the slots from the oldest, so slot $Kj+r$ belongs to column
$j$, row $r$. Only rows $0\le r<H$ can have parents. Store the
distance $K(j-p)$ to a parent in column $p$ as the span. Following
that row's parent chain recovers the numerical entry. Unused rows
and the omitted part of the root are zero.

For a cut at $Kj+r$ with parent $Kp+r$, consider source
$KJ+s=Kj+r-1-i$ with parent $Kp_s+s$. Substituting its width into
the copier test gives

$$
  Kp_s+s\le Kp+r-H \quad\Longleftrightarrow\quad p_s<p.
$$

Indeed the right side of the inequality is below $Kp$ and above
every usable slot of the preceding column, since $K=2H$. A parent
across the cut stays in place, so the copied span increases by $d$.
Otherwise the parent moves with the copy. A width-three field is
always copied unchanged.

The same coordinates bound the total padding $U$ in a pass. If all
root slots were present, the retained prefix would already have
$Kj+r\ge d$ slots. At most $K$ root slots and one older dummy are
ever required. These oldest slots cannot be deleted and needed
again, because by the time they become active no positive field
remains. Hence $U\le K+1=W-3$ and
$g\ge 4W-3-4(W-3)=9$. The finite gap suffices even for the first
cut, before any deletion has earned space.

Use the [short BM4 projection](https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb68/README.md#why-it-halts).
The copied slots run from $Kp+r$ through $Kj+r-2$, translated
by $d$. Together with the retained low rows they give all of the
ordinary $M[1]$, possibly followed by the bottom $r-1$ rows of
the next seam of $M[2]$. At $r=0$ only an unused separator slot is
missing. At $r=1$ there is no extra seam.

This is a strict descendant. Expand at 2 and truncate excess
columns using cuts at 0. To erase excess high rows in the final
column, cut at 1 and truncate back to that width. The highest
remaining parent is replaced by its own parent or disappears,
leaving the lower rows fixed. Finitely many repetitions suffice.
Null-slot deletions can leave the projection unchanged for finitely
many steps, then delete an empty column or exhaust the tape.
[Hunter's well-ordering theorem](https://arxiv.org/pdf/2307.04606#page=8)
therefore implies termination of each pass.

This also gives a time comparison. Each extra seam is eventually
removed. The endpoint retreats by at most one slot in a step, and
all slots before that endpoint are preserved. Consequently the run
visits the ordinary $M[1]$ prefix before going below it. Apply this
successively along the fixed-index descent. If $s_M(1)$ counts its
zero-column deletions and $L$ counts null fields deleted by the
machine, including the final field, then $L\ge s_M(1)-1$. The
subtraction allows for an unprinted root. The same inequality holds
for a matrix reached partway through the pass, counting only its
remaining deletions.

## What the returns buy

On the last field the gap is $g=4W-3+4(L-1-U)$. `JoinGap` joins
the last three ones to the width register. `Budget` fills the fuel
separator. The next three fuel bits are retained and the fourth
becomes the new separator. Thus for $P\ge4$,

$$
 W'=W+g+3+4=5W+4(L-U),\qquad P'=P-4.
$$

When $P=1$, `Fuel2` instead halts after the pass. These are all
the reachable cases. Initially $P=8$. Two passes give $P=0$, at
which point the copier sets $P=W+1$ once. Since every new $W$ remains a
multiple of four and $W'\ge W+12$ by the padding bound, the last sequence of counters has residue one
and ends at one. In particular each pass is finite and the number
of passes is finite. This gives a paper halting argument for the
blank machine.

### A uniform estimate for a single pass

Use the [same hierarchy](MATRIX-PROGRESSION.md#an-extra-fast-growing-step-at-the-limit)
as for the reduced PX program. Put
$\Lambda=\lim(\mathrm{BMS})$ and $D(x)=F_{B_{x+1}}(x)=F_\Lambda(x)$.
For every pass beginning with $W\ge64$, set $x=W/4-4$. Then
$H=2x+6$. We claim that **the pass alone takes more than $D(x)$
steps**, and if it returns, $x'=W'/4-4>D(x)$.

Here is the external input to the estimate. In the
[fixed-index comparison, equations (3), (5), (7)](https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb68/lemmas/fixed-index.md),
let $Z$ be a zero column, $\mathcal W$ prepend $Z$ and add one to
the old bottom row, and $\Sigma$ prepend $Z$ and insert a chain
under the old rows. With $e_0=1$ and $e_{i+1}=2^{e_i}$ the estimate is

$$
 s_{\Sigma(\mathcal W(B_{x+1})Z^x)}(1)\ \ge\ e_{D(x)}.
$$

A cover takes the last source column to the last target column
and every parent edge to a strict same-row ancestor path under an
increasing column map. The comparison transfers the inequality to
a terminating target that covers this source.

Here the map is just the identity. The source has $x+4$ columns.
Every required parent is the immediately preceding column. The
numbers of rows requiring that edge, in column order, are

$$
  0,\ 1,\ 2,\ x+2,\ \underbrace{1,\ldots,1}_{x}.
$$

Indeed $\mathcal W$ adds the new bottom edge of the first seed
column and keeps the second column's $x+1$ edges. The inserted
chain adds one edge in each noninitial column.

Starting at $B_H$, after $t$ consecutive positive cuts the newest
column $t+1$ has $H-2t$ consecutive parents to the preceding
column. For $0\le t<x+2$, its top parent has span $K$. The
cut retains the lower $H-2t-1$ parents in that column. The next
seam copies the lower $H-2t-2$ of them, with the parent translated
one column forward. All earlier columns are unchanged. At $t=x+2$
the last column still has two parents. Column 3 retains $H-5$
parents, enough for $x+2$, and the other requirements hold as well.
At $x=12$ this is precisely the replayed checkpoint.

Thus $L\ge e_{D(x)}-1>D(x)$. Each deletion takes at least one step.
For a returning pass, $U\le W-3$ gives

$$
 x'=5W/4+L-U-4\ \ge\ x+3+L>D(x).
$$

### From a single pass to the blank machine

The first pass at width 8 has eleven null deletions and five
padding fields. It returns width 64 and fuel 4. The second pass
therefore starts at $x=12$. Write $y$ for its output parameter.
We have $y>D(12)$ and fuel zero. Refill sets the fuel to
$4(y+4)+1$. This entails $y+5$ more passes including the final one.

Since $D$ is strictly increasing, the time of the final pass exceeds
$D^{y+5}(y)$. In particular the complete running time satisfies

$$
 \mathrm{time} > D^{D(12)+1}(D(12))=F_{\Lambda+1}(D(12)).
$$

The [published adaptive 141-state comparison](https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/adaptive-one-y-141-milestones/PROOF.md)
uses $(\Lambda+\omega)[1]=\Lambda+2$ and $D(1)=7$, giving
$F_{\Lambda+\omega}(1)=F_{\Lambda+1}(D(7))$. The 111-state
machine clears that reported threshold with a larger argument.
This compares lower bounds. It leaves the actual runtimes unordered.

The conclusion depends on the field-loop, covering, counting and
well-foundedness results cited here. It is an external argument.
The PX proofs about the strength of the certificate theories and
the strict benefit of admitting a checked guest concern the full
[reflective program](MATRIX-PROGRESSION.md). Neither result has been
transferred to this binary table.

## Can the lower bound be written as one fast-growing call?

Write $D=F_\Lambda$, $G=F_{\Lambda+1}$ and $N=G(D(12))$.
For a table of **lower bounds**, the simplest entry is

$$
 BB(111)>F_{\Lambda+2}(1)=F_{\Lambda+\omega}(1).
$$

The exact expression gives more. With the [short BM4 convention](MATRIX-PROGRESSION.md#an-extra-fast-growing-step-at-the-limit)
and the [adaptive construction's sequence](https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/adaptive-one-y-141-milestones/PROOF.md)
$(\Lambda+\omega)[1]=\Lambda+2$, we have

$$
 G(10^{256}-1)<F_{\Lambda+2}(1)=G(D(7))
              <N<F_{\Lambda+2}(2).
$$

Here $F_0(x)=x+1$, $F_{a+1}(x)=F_a^{x+1}(x)$ and a limit selects
$a[x]$ at the same input. Superscripts on functions count iterations.
In particular $F_1(x)=2x+1$ and $F_2(x)=(x+1)2^{x+1}-1$.

* At input 1 the two-row seed reduces to the one-row seed and then
  two zero columns. Thus $D(1)=F_2(1)=7$, $G(1)=D(7)$ and
  $F_{\Lambda+2}(1)=G^2(1)=G(D(7))$.
* For $x\ge1$ each taller seed at $x$ expands to an extension of
  the preceding seed. By prefix comparison $D(x)\ge F_{B_1}(x)=F_{x+1}(x)$.
  Hence $D(7)\ge F_8(7)\ge F_3(7)>F_2(2047)>10^{256}$, using
  $F_2(7)=2047$. Strict increase of $D$ and $G$ gives the lower inequalities.
* $D(2)\ge F_3(2)>F_2(2)=23$, so $G(2)=D^3(2)>D(12)$.
  Hence $N<G^2(2)<G^3(2)=F_{\Lambda+2}(2)$.

This last inequality bounds the **expression**. The running time
could exceed both ends of the interval.

### An obstruction to exact equality

Consider any well-founded extension built **over** $D$. The base
instruction calls $D$. A successor at $x$ runs its predecessor $x+1$
times, starting at $x$. A limit selects another instruction in this
system, keeping $x$ unchanged. This covers $\Lambda+k$ and
$\Lambda+\omega$ with the sequences above, and allows arbitrary
further limits whose branches stay in the extension.

**No single instruction in this system returns $N$ on any
$n<D(12)$.** In particular it cannot do so below $10^{256}$.

1. Every completed call is a finite tree with $D$ at each leaf.
   The leaves run in order, each on the preceding output. If there
   are $l$ leaves the answer is $D^l(n)$. Our target is
   $D^{D(12)+2}(12)$. Strict increase allows cancellation of the
   last common calls. Fewer leaves would require $n\ge D(12)$.
   More leaves would put 12 in the range of $D$, impossible since
   $D(1)=7<12<D(2)$. Hence $n=12$ and $l=D(12)+2$.
2. Count leaves by starting with one and adding the arity minus one
   at each internal node. A limit adds zero. A successor reached at
   input $x$ adds $x$. Before the first leaf, every successor adds 12.
   If a successor occurs after the first leaf, it adds at least
   $D(12)$. In that case there was already a branching node before
   the first leaf, so $l\ge1+12+D(12)$, too many.
3. This leaves $l=1+12k$ for some $k$. But $D(12)+1=13\cdot 2^j$
   for some $j$. Indeed every nonempty seed-closure matrix acts by
   some positive number of $F_1$ calls at this input. A single zero
   column gives $F_1$, a successor with nonempty predecessor composes
   such runs, and a limit retains a nonempty prefix. Now apply
   $F_1(x)+1=2(x+1)$ at each step starting at 12.
   Thus $D(12)+1$ is not divisible by three, whereas $l-1=12k$ is.

This is a statement about the allowed operations. It makes no claim
about a specially chosen matrix below $\Lambda$ or a limit sequence
that jumps out of the extension.

### Exact notation with a small input

A Hardy-style notation for a **list** of instructions gives

$$
 N=\mathcal H_{\omega^{\Lambda+1}+\omega^\Lambda}(12).
$$

Read a formal sum of powers from the right. Delete a last exponent
zero and increment the input. Replace a last exponent $a+1$ by
$x+1$ copies of $a$ at current input $x$. Replace a limit exponent
$a$ by $a[x]$. The empty list returns the input. These rules give
$\mathcal H_{\omega^a}(x)=F_a(x)$ by induction, with the untouched
prefix waiting to run on the result. This is just the two instructions
$D$ then $G$ under matching conventions. It requires no identification
of the matrix labels with a different system of ordinal notations.

## Sources

* The positive cut adapts the **numerical transition data** of
  [hzyhhzy's bb68 field kernel](https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb68/kernel.txt). The startup paths are
  absent and the output goes back to a new controller. The
  [description of the slot argument](https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb68/README.md) and
  [fixed-index comparison](https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb68/lemmas/fixed-index.md) supply the mathematical
  ingredients for using a fixed copy count.
* [Maxilism's adaptive construction](https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/adaptive-one-y-141-milestones/PROOF.md)
  (© 2026 maxilism, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/))
  supplies the idea of accumulating deletions in a blank gap and
  using a result for further passes. The width copier, seed generation,
  gap accounting, return protocol and packing here are different.
* Well-foundedness is external, by [Rachel Hunter, Theorem 2.7](https://arxiv.org/pdf/2307.04606#page=8).
