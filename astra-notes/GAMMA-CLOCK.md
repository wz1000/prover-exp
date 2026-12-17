# Turning Veblen induction into a clock

[Rank towers](RANK-TOWERS.md) ·
[Recursive blocks](../theories/Shared/BusyBeaver/rankrecursion.px) ·
[The clock](../theories/Shared/BusyBeaver/gammaclock.px)

Give the program a decidable order on trees with only `Nil` leaves.
It uses each smaller element to build another block of jumps, then
sums those blocks. Induction along the order proves that the
recursive calls supply valid blocks. This connects
the [earlier Veblen induction results](METATHEORY.md#the-jump-that-spends-a-level)
directly to programs.

Write $\gamma_0=\varepsilon_0$ and $\gamma_{h+1}=\varphi_{\gamma_h}(0)$.
Here is what we get over the order of height $h$ produced by
`phiTowerOf [isOrdinal, precedes] h`.

| Height | External order type and length of block | External index of benchmark | Highest PX level used for validity |
| --- | --- | --- | --- |
| 0 | $\gamma_0$ | $\gamma_1$ | 1 |
| 1 | $\gamma_1$ | $\gamma_2$ | 2 |
| 2 | $\gamma_2$ | $\gamma_3$ | 3 |
| Each fixed $h$ | $\gamma_h$ | $\gamma_{h+1}$ | $h+1$ by a proof schema |

The first three are checked PX instances. Already the second has a
larger index than the [previous benchmark](RANK-TOWERS.md#where-this-sits-in-the-bashicu-matrix-system),
whose index lies strictly between $\gamma_1$ and $\gamma_2$.
The earlier construction gave a uniform theorem about its numerical
diagonal. The new one reaches higher indices at fixed heights.
There is now also a [single PX proof](../theories/Shared/BusyBeaver/gammauniform.px)
for all heights at once, assuming relative comprehension. The table
is used only in the proof. The three programs are unchanged.

## How to turn an order into a block

Take programs $m$ and $l$ for membership and strict comparison.
For each row $i$, let $a_i$ be the binary tree returned by
`rankCandidate i`. Start at a virtual root $\top$ above every
member. For a member $b$ or the root use the recursion

$$
 R_b=\texttt{sumRanks}\left(i\mapsto
 \begin{cases}
 R_{a_i} & m(a_i)\text{ and }a_i<b,\\
 \texttt{oneJump} & \text{otherwise}.
 \end{cases}\right)
$$

At the root we only check membership. In the PX code $R_b$ is
`blockBelow(m,l,b)` and $R_\top$ is `blockOf(m,l)`.
`rankOfOrder [m,l]` produces $R_\top$. The recursive reference
sits under a closure. Constructing the block is finite even for a
bad order. The interesting claim is that the resulting instructions
work when a caller starts asking for rows.

In PX, [`induction_yields_a_rank_extension`](../theories/Shared/BusyBeaver/rankrecursion.px)
proves

```text
anOrder(m,l) → inductionAlongHigh(m,l) →
  returns1(rankOfOrder,[m,l],blockOf(m,l)) ∧ rankExtension(blockOf(m,l)).
```

Suppose every smaller block is a valid extension. Each row supplies
either one of those extensions or the ordinary jump, so the
[series theorem](RANK-SERIES.md) gives validity here. The obstacle
is the restriction on induction. It accepts represented families of
level-one propositions. A formula such as `rankExtension` alone
cannot be passed as an argument.

The [rank predicate](../theories/Shared/BusyBeaver/rankpredicate.px)
already supplies a program $p$ representing that exact predicate
on all trees. Precompose it with $b\mapsto R_b$. This works even
on garbage inputs because building the closure always terminates.
PX proves both directions of the representation and applies the
order induction theorem to this one family. A final sum at the
root finishes the proof.

## Why this visits the whole order

The transfer above works even for orders with other atoms. It
would still prove validity if every row were rejected. To calculate
the length we need coverage too.

[`rankCandidate`](../theories/Shared/BusyBeaver/rankshapes.px) decodes
the row number into a depth budget and a shape code using the
existing diagonal enumeration of pairs. A zero budget or code gives
`Nil`. A positive code encodes a pair of child codes, interpreted
one level shallower. PX proves that every binary tree with only
`Nil` leaves has a stable code at all sufficiently large budgets.
The budget is bounded by the row number. Consequently each such
tree occurs after *every* row number.

[The coverage proof](../theories/Shared/BusyBeaver/gammashapes.px)
first checks this alphabet for the $\varepsilon_0$ notations.
For Veblen terms the argument alternates between a principal term
and a descending list of principal terms. One structural induction
proves both alphabet properties together. Induction on height now
works uniformly. Given any member $a$ at any height and any bound
$k$, PX supplies one $i>k$ at which **both** the root and every
$b>a$ return precisely $R_a$. No transfinite induction is needed
for this theorem.

## Calculating lengths externally

Assume a well-order with that coverage. A member with predecessors
of order type $\alpha$, or the root for an order of type $\alpha$,
has a block of length

$$
 d(\alpha)=\omega^{1+\alpha}.
$$

Use [ordered addition of block lengths](RANK-SERIES.md#why-the-lengths-add-in-order).

* At zero every row gives one jump, hence the sum is $\omega$.
* At $\beta+1$ the greatest predecessor occurs infinitely often.
  Every summand is at most $d(\beta)$, so the sum is
  $d(\beta)\cdot\omega=\omega^{1+(\beta+1)}$.
* At a nonzero limit the predecessor lengths are cofinal in
  $\omega^{1+\alpha}$. Every finite prefix sum stays below that
  additively indecomposable ordinal. The two bounds agree.

Agda [identifies the orders](../agda/Shared/Denotation/DenoteTowers.agda)
and [proves cofinality of the sequence](../agda/Shared/Ordinals/GammaZero.agda).
The calculation of the new block lengths and clock indices here is
a mathematical argument outside the formalizations.

Each $\gamma_h$ is an epsilon number, so $d(\gamma_h)=\gamma_h$.
Starting at builder rank 1 gives $1+\gamma_h=\gamma_h$. Its step
on $\omega$ gives a particular notation $b_h$ of value
$\varphi_{\gamma_h}(0)=\gamma_{h+1}$. The
[benchmark convention](VEBLEN-CLOCK.md#calculating-the-benchmark)
retains the actual sequences of children, including rejected rows.

## Why the fixed-height proof needs a new level

[`towerInduction(h)`](../theories/Shared/Ordinals/towerinduction.px)
expresses level-one induction along the order at height $h$.
The [successor theorem](../theories/Shared/Ordinals/towerstep.px)
is uniform in the tree $n$,

```text
towerInduction@2(n) → towerInduction(S :: n).
```

It spends one universe level. For a fixed height $h$, start with
the empty tower theorem at level $h+1$ and apply this step at
levels $h+1,h,\dots,2$. The [block theorem](../theories/Shared/BusyBeaver/gammaranks.px)
then supplies `gammaBlock(h)`, meaning that `gammaRanks h`
returns a valid extension. The levels on imports are static.
Induction on a variable $h$ cannot instantiate this proof schema
by putting $h+1$ on an import.

The [clock file](../theories/Shared/BusyBeaver/gammaclock.px)
gives three uses of the result.

1. `runGamma h` uses the block at that height. For each proved
   height PX proves termination, strict comparison and agreement
   of the compiled and exhaustive searches **for all inputs** and
   all starting triples satisfying the existing number relation.
2. `gammaBound`, `gammaClock` and `gammaSearch` take $h=n$.
   For each fixed numeral $n$, `the_diagonal_at_a_single_height`
   needs just `gammaBlock(n)` and the numeral check to prove
   $\texttt{gammaBound}(n)<\texttt{gammaClock}(n)=\texttt{gammaSearch}(n)$
   with all three results numerals. The benchmark computes
   $F_b(n)=F_{b_n}(n)$ for $b=\mathrm L(h\mapsto b_h)$, of value
   $\Gamma_0$. For the single universally quantified theorem the
   checked premise is `everyGammaBlock()`, namely
   $\forall h.\ \texttt{tick}(h)\to\texttt{gammaBlock}(h)$.
   The uniform induction theorem below supplies that premise.
3. `afterGamma` first takes `sumRanks gammaRanks` and then adds
   $\ell$ jumps. The same universal premise suffices. Externally,
   the sum has length $\sum_{h<\omega}\gamma_h=\Gamma_0$, giving
   index $\varphi_{\Gamma_0+\ell}(0)$. At $\ell=0$ the index is
   again $\Gamma_0$. Its first row uses the empty prefix, whereas
   the numerical diagonal starts with the entire height-zero block.

## One proof at all heights

The obstacle in the fixed-height proof is that the induction
hypothesis itself has to become a proposition at the next level.
Instead take a table in which the accessible part of **any** coded
order has a name. Write $A_L$ for the accessible part of the order
$L$. Being accessible means that every predecessor has already
been admitted by the least class closed under this rule. PX gives
[induction there](../theories/Shared/Comprehension/wellfounded.px)
for each named predicate, including predicates using $A_L$.

Here is the key [Veblen step](../theories/Shared/Comprehension/phi.px).
Let $V$ be the Veblen terms with indices in $L$. For an index $a$
prove that whenever $x$ is accessible in $V$, so is the singleton
term $[\varphi_a(x)]$, provided it is in normal form. **This whole
assertion about $a$ has a name in the same table.** Induct on $a$
and then on accessible $x$. To admit a smaller principal term
$\varphi_b(y)$ there are three cases.

* If $b<a$, the argument $y$ is below the target. Descend through
  its syntax to establish accessibility and use the index hypothesis.
* If $b=a$, use the argument hypothesis at $y<x$.
* If $a<b$, the smaller principal is itself below $x$. Accessibility
  passes to predecessors.

The structural descent in the first case is what prevents a circle.
The [principal-term lemma](../theories/Shared/Comprehension/principal.px)
uses induction on a candidate smaller list. A separate
[prefix lemma](../theories/Shared/Comprehension/prefix.px) admits a
valid sum from an accessible leading singleton and accessible tail.
Induction on the height now takes us from the known $\varepsilon_0$
base through every finite tower, using just one table.

There are two different applications.

* With the original [comprehension](COMPREHENSION.md) premise,
  [uniform recursion](../theories/Shared/Comprehension/towers.px)
  applies to the named class of inputs on which a program halts.
* For the clock we need induction for a level-one predicate about
  rank extensions. [Relative comprehension](../theories/Shared/Comprehension/lower.px)
  gives a name in a level-two table to every level-one family.
  Pulling induction back along these names gives
  `forall n. towerInduction(n)`. The [clock proof](../theories/Shared/BusyBeaver/gammauniform.px)
  derives every block, the simultaneous comparison at every numeral,
  and compilation after their sum. Its total wrapper returns zero on
  nonnumerals.

The [Agda model](../agda/Shared/Comprehension/Relative.agda) validates
the exact extra premise given excluded middle. The PX result is an
implication. Deriving the uniform comparison in ordinary PX without
the table remains open. The interpretation of the benchmark index
as $\Gamma_0$ is still external.

## Checks and limits

The [tests](../test/TheorySpec.hs) check the PX files, sample the
actual row choices, and run both searches. The first five rows test
the shapes `Nil` four times and then `[Nil]`. With the diagnostic
counter selecting a prefix of five and then prefixes of one, the
nested limit counts are 128 at height zero and 126 at heights one
and two. The latter orders reject `[Nil]`. At numerical input zero
all three compiled clocks and searches give 14.

This illustrates why the index alone settles no contest at a
particular finite input. Repeated small candidates delay the first
large choices. The calculation supplies neither a finite-input
comparison to a champion nor a binary machine size.

```sh
cabal build -j1 --ghc-options=-rtsopts spec
"$(cabal list-bin spec)" --num-threads=1 \
  -p '/gamma/||/rankshapes.px/||/rankrecursion.px/||/towerinduction.px/||/towerstep.px/||/Veblen builders/' \
  +RTS -M3600m -A12m -F1.4 -RTS
```
