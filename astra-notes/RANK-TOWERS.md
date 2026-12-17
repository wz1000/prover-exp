# Promoting operations on Veblen ranks at arbitrary order

[Rank sums](RANK-SERIES.md) ·
[The PX proof](../theories/Shared/BusyBeaver/ranktower.px) ·
[The clock](../theories/Shared/BusyBeaver/ranktowerclock.px) ·
[Clocks from Veblen induction](GAMMA-CLOCK.md)

One jump advances a builder by one Veblen rank. The operation
`sumRanks` takes a program producing a sequence of jumps or larger
blocks and makes a single new block. We can now give the old tower
iterator this operation as its diagonal. Its arguments at successive
orders are blocks, functions on blocks, functions on those functions,
and so on. The order can depend on the input.

PX proves the following for **every pair of numerals** $m,k$.

$$
 \exists v.\quad
 \texttt{towerRanks}(m\mathbin{::}k)\Downarrow v
 \ \land\ \texttt{rankExtension}(v).
$$

Here $m$ counts replacements of the entire family of promotions by
a limit of towers. The final tower has height $k$. Each replacement
builds a new family indexed by *all* finite orders.

The [clock theorem](../theories/Shared/BusyBeaver/ranktowerclock.px)
sets both numbers to $n$. For every numeral $n$ all three programs
terminate with numeral results satisfying

$$
 \texttt{rankTowerBound}(n)
 < \texttt{rankTowerClock}(n)
 = \texttt{rankTowerSearch}(n).
$$

The middle program uses the compiled fork. The last one performs
the corresponding exhaustive search. Under the external notation
calculation below, the first computes $F_b(n)$ for a specific
notation $b$ of value $\varphi_{\varepsilon_\omega}(0)$.

## Reifying the actual predicate

The [first two promotions](../theories/Shared/BusyBeaver/rankorbit.px)
used a separate formula and a separate induction at each order.
An induction *on* order needs something it can vary. A formula
abbreviation such as `rankMap` is fixed at elaboration time.
A program returning types can itself be an argument to a PX program.

The [definition of an extension](../theories/Shared/BusyBeaver/familyextension.px)
quantifies over arbitrary generators of level-zero relations.
It uses tests for equality of types and members at level zero.
We interpret all these judgments in universe one. The quantifiers
still range over ordinary trees.

The [disquote tactic](../src/Tactic/Disquote.hs) closes this
[goal](../theories/Shared/BusyBeaver/rankpredicate.px).

```text
exists p. shaped(p) /\ (forall x.
  (trueHigh([x], Nil, p) -> rankExtension(x)) /\
  (rankExtension(x) -> trueHigh([x], Nil, p)))
```

The witness is the [encoding](../src/Encode.hs) of the elaborated
formula with its argument at de Bruijn index zero. `shaped` alone
says very little about its terms. The proof also shows how each
term evaluates under the current binder stack. Descending through
a quantifier pushes a fresh variable. Implication uses the reverse
translation on its premise. The [atomic lemmas](../theories/Shared/Truth/disquote.px)
apply to arbitrary trees. For member equality the proof recovers
formation of the type by inverting the equation at level zero.

The Haskell tactic builds a separate derivation for each supplied
predicate using the existing [Tarski clauses](../theories/Shared/Truth/tarskihigh.px).
It uses implication introduction and elimination to reuse each
subderivation. The kernel checks the whole instance, including the
other direction and the witness. The tactic handles closed unary
predicates built from equality, evaluation, level-zero judgments
and the logical connectives. It refuses level-one judgments.

PX then proves that `underHigh(Nil, Nil, p)` maps every tree $x$
to a level-one proposition with `Refl` as a member exactly when
`rankExtension(x)`. Call this family $R_0$. Computing the type
does not decide whether it has a member. The executable clock
never has to build the formula code or evaluate this family.

## One operation on predicates

For any level-one proposition family $P$, the [self-map construction](../theories/Shared/Types/highmaps.px)
uses these types, with a constant codomain in the arrow.

$$
 \begin{aligned}
 D(P)&=\{x:\mathrm{Tree}\mid\mathrm{guarded}(P(x))\},\\
 M(P)(f)&=\mathrm{Id}_{D(P)\to D(P)}(f,f).
 \end{aligned}
$$

* The subset inherits literal tree equality. Even a higher-order
  program inspecting the source of an argument can qualify. We
  never ask it to respect extensional equality of functions.
* The [guard](../theories/Shared/Reflection/lifted.px) pairs a
  witness with a fixed truth mentioning $U_0$. It leaves
  inhabitation unchanged. If $D(P)$ formed at level zero, its
  family at `Nil` would form there, contradicting the guard.
  This rules out the lower-level case when inverting membership
  of the function type. A function checked only on lower-level
  arguments would give too weak a conclusion.

Write $P[x]$ for `holdsAtHigh(P,x)`. PX proves that $M(P)$ is
again a proposition family, and proves both directions of

$$
 M(P)[f]\quad\Longleftrightarrow\quad
 \forall x.\ P[x]\to\exists y.\ f(x)\Downarrow y\land P[y].
$$

Formation of the identity type uses syntactic reflexivity of its
ends. That works even for a tree $f$ that fails the test. Membership
supplies the actual function judgment. The first two applications
of $M$ to $R_0$ agree exactly with `rankMap` and `rankOperator`.
Both equivalences are PX theorems.

## One induction at every order

A [space](../theories/Shared/BusyBeaver/highspace.px) consists of
$P$ and a program $d$ that takes every sequence in $P$ to an
element of $P$. No equations for $d$ are required. PX proves that

$$
 \begin{aligned}
 d'(s)(x)&=d(i\mapsto s(i)(x)),\\
 P_d(f)(x)&=d(i\mapsto f^i(x))
 \end{aligned}
$$

give a diagonal for $M(P)$ and an element of $M(M(P))$
respectively. The first proof feeds a fixed argument to every
row. The second uses a single induction on the iteration count.

Take $R_{j+1}=M(R_j)$ and $d_{j+1}=d_j'$ with
$d_0=\texttt{sumRanks}$. A family $A$ supplies $A_j$ in
$R_{j+2}$ for every $j$. The [stack proof](../theories/Shared/BusyBeaver/hightower.px)
follows the actual `climbAt` recursion.

$$
 C(A,0,j)=\mathrm{id},\qquad
 C(A,k+1,j)=C(A,k,j+1)(A_j).
$$

The induction hypothesis at $j+1$ gives an element of $R_{j+3}$.
It acts on $R_{j+2}$, precisely the type of $A_j$. Thus the
stack stays in $R_{j+2}$ at every height. Applying $d_{j+2}$ to
all these heights produces a new family $\mathcal T(A)$. PX
iterates $\mathcal T$ starting from $A_j=P_{d_j}$.

The program uses the original `towerKit`, `buildStages`, `climbAt`
and `orbitMap`. The earlier three-program relation still proves
the numerical comparison and equality of searches. The new unary
proof handles the operations that construct rank extensions.

## Calculating the benchmark externally

Work in the free construction of blocks from one jump and ordered
countable sums. Keep the whole tree of sums. A limit in the
iteration constructs a block, and a later use of that block
selects a prefix of its children. The distinction affects finite
runs.

Use the [unnormalised arithmetic and iteration](PROMOTION-TOWERS.md#why-one-stack-frame-means-exponentiation)
with these diagonals. Write $I_a(f,x)$ for iteration and
$\Pi_j(a)(f)(x)=I_a(f,x)$ at order $j$. The same stack identity
holds for this interpretation,

$$
 \Pi_{j+1}(b)(\Pi_j(a))=\Pi_j(a^b).
$$

Indeed $I_b(f,I_a(f,x))=I_{a+b}(f,x)$ by induction on $b$.
Iterating the block $I_a(f,-)$ for $b$ steps therefore gives
$I_{a\cdot b}(f,x)$. In the power identity the successor case
repeats a block of length $a^b$ a total of $a$ times. At a limit,
$d_{j+1}$ passes the remaining argument through to every child
of $d_j$. These equalities concern the generated operations on
the free construction. They require no distributive law for
arbitrary code-inspecting PX programs.

Set

$$
 E(a,0)=1,\quad E(a,k+1)=a^{E(a,k)},\qquad
 a_0=\omega,\quad a_{m+1}=\mathrm L(k\mapsto E(a_m,k)).
$$

Here $\mathrm L$ retains the sequence as a limit node and
$\omega=\mathrm L(i\mapsto i)$ starts at zero.
The stack identity gives $\Pi_0(E(a_m,k))$ as the bottom
operation after $m$ replacements and a stack of height $k$.

One further exponentiation comes from the **choice of seed**.
The initial map $f=P_{d_0}(\mathrm{id})$ repeats its argument
in a constant sum. By [ordered addition of lengths](RANK-SERIES.md#why-the-lengths-add-in-order)
it sends length $\delta$ to $\delta\cdot\omega$.
Consequently $I_b(f,\texttt{oneJump})$ has length $\omega^{|b|}$.
At zero its length is one. A successor multiplies by $\omega$
on the right. At a limit the children have strictly increasing
cofinal exponents, so

$$
 \sum_{i<\omega}\omega^{|b_i|}
   =\sup_i\omega^{|b_i|}
   =\omega^{\sup_i|b_i|}.
$$

The generated limits have that property by the right-recursive
arithmetic with positive multipliers and bases at least $\omega$,
and by strict increase of each tower up to its first fixed point.
Hence

$$
 \boxed{\delta(m,k)=\omega^{|E(a_m,k)|}.}
$$

| Stage $m$ | Height $k$ | Length of the block |
| --- | --- | --- |
| Any | 0 | $\omega$ |
| 0 | 1 | $\omega^\omega$ |
| 0 | 2 | $\omega^{\omega^\omega}$ |
| 0 | 3 | $\omega^{\omega^{\omega^\omega}}$ |
| 1 | 1 | $\varepsilon_0$ |
| 2 | 1 | $\varepsilon_1$ |

The [tower limit calculation](PROMOTION-TOWERS.md#what-iterating-the-family-buys)
gives $|a_{m+1}|=\varepsilon_m$. For $n>0$,
$\varepsilon_{n-1}\le\delta(n,n)<\varepsilon_n$. Thus the
diagonal lengths are cofinal in $\varepsilon_\omega$. Starting
at rank 1 gives $1+\delta(n,n)=\delta(n,n)$.

Let $b_n$ be the exact notation obtained by applying the step of
that row's builder to $\omega$, and $b=\mathrm L(n\mapsto b_n)$.
The [common fixed point argument](RANK-SERIES.md#why-the-lengths-add-in-order)
gives $|b_n|=\varphi_{\delta(n,n)}(0)$ and
$|b|=\varphi_{\varepsilon_\omega}(0)$. By the choice of rows,
`rankTowerBound` computes $F_b(n)=F_{b_n}(n)$ with the
[benchmark convention](VEBLEN-CLOCK.md#calculating-the-benchmark).
The other use of these blocks,
`sumRanks towerSeries`, has length $\sum_n\delta(n,n)=\varepsilon_\omega$.
With $\ell$ further ordinary jumps the benchmark for `afterRankTowers`
has index $\varphi_{\varepsilon_\omega+\ell}(0)$. Its first row
uses the empty prefix. The numerical diagonal uses the whole
block of length $\omega$ there.

## Where this sits in the Bashicu Matrix System

The benchmark index lies between the first two nontrivial terms of
the [earlier induction sequence](METATHEORY.md). With
$\gamma_0=\varepsilon_0$ and $\gamma_{j+1}=\varphi_{\gamma_j}(0)$,

$$
 \gamma_1 < \varphi_{\varepsilon_\omega}(0)
 < \gamma_2 < \Gamma_0.
$$

Indeed $\varepsilon_0 < \varepsilon_\omega < \gamma_1$ since
$\gamma_1$ is a fixed point of $\xi\mapsto\varepsilon_\xi$ above
$\omega$. Apply the strictly increasing map $\xi\mapsto\varphi_\xi(0)$.
The [closure property of $\Gamma_0$](https://plato.stanford.edu/entries/proof-theory/)
keeps all finite iterations below it. The earlier results concern
transfinite induction. Here the index describes a numerical program.

There is a useful offset of one row. Write $B_h=(0^h)(1^h)$ for a
two-column seed of height $h$ and $\beta_h$ for the order type of
the generated matrices with at most $h$ rows. The seed $B_{h+1}$
has rank $\beta_h$. The [finite-height Lean result](https://github.com/hzyhhzy/proof-theoretic-ordinal-results)
identifies $\beta_{n+1}$ with the well-ordering ordinal of
$\Pi^1_n\text{-}\mathrm{CA}_0$, using $\mathrm{ACA}_0$ at $n=0$.
The [full Lean result](https://github.com/apgoucher/z2_eq_bm4)
identifies the supremum with the well-ordering ordinal of full
second-order arithmetic $Z_2$. In particular,

$$
 \underbrace{\varepsilon_0}_{\beta_1}
 < \varphi_{\varepsilon_\omega}(0)
 < \Gamma_0
 < \underbrace{|\Pi^1_1\text{-}\mathrm{CA}_0|_{\rm WO}}_{\beta_2}
 < \underbrace{|\Pi^1_6\text{-}\mathrm{CA}_0|_{\rm WO}}_{\beta_7}
 < \lim(\mathrm{BMS}).
$$

The [65-state construction](https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb64-65/README.md)
uses $F_{\lim(\mathrm{BMS})}(7)=F_{B_8}(7)$, hence a starting
index of rank $\beta_7$. Comparing indices alone leaves the
fixed-input running times open. The clock theorem supplies a lower
bound and different choices of fundamental sequences affect finite runs.

The same theory at $\beta_2$ occurs in our [paper interpretation of
PX arithmetic](SIGNED-MEMBERSHIP.md). If that interpretation holds,
every unconditional PX proof of totality for a particular program
on numerals yields such a proof in $\Pi^1_1\text{-}\mathrm{CA}_0$.
An ordinal comparison alone cannot establish unprovability of a
particular arithmetic totality statement. Our [matrix program](MATRIX-PROGRESSION.md)
separately uses the full BMS limit with a soundness premise in PX.
The [class comprehension experiment](COMPREHENSION.md#arithmetic-strength)
examines an extension in which one name can collect all finite stages
of a recursion on inductive definitions.

## Seeing the difference in a short run

Use the [counting diagonal](RANK-SERIES.md#a-small-experiment-that-detects-the-order-of-iteration).
It consumes a path of row numbers, choosing row one once the path
runs out. The [tests](../test/TheorySpec.hs) check the following
numbers of choices, among others.

| $(m,k)$ | Default | $[2]$ | $[2,2]$ | $[2,2,2]$ |
| --- | --- | --- | --- | --- |
| $(0,0)$ | 6 | 12 | 17 | 19 |
| $(0,1)$ | 6 | 13 | 25 | 36 |
| $(0,2)$ | 7 | 15 | 30 | 58 |
| $(0,3)$ | 7 | 16 | 32 | 63 |
| $(0,4)$ | 8 | 18 | 37 | 73 |
| $(1,1)$ | 7 | 15 | 30 | 58 |
| $(2,3)$ | 9 | 22 | 46 | 93 |

Why do $(0,2)$ and $(1,1)$ agree here? Write $B_b$ for
$I_b(f,\texttt{oneJump})$. The two outer sequences begin with

$$
 \begin{aligned}
 B_{\omega^\omega}&=\mathrm{sum}(B_1,B_\omega,B_{\omega^2},\ldots),\\
 B_{a_1}&=\mathrm{sum}(B_1,B_\omega,B_{\omega^\omega},\ldots).
 \end{aligned}
$$

Row two takes only the first two blocks. Row **three** includes
the first difference. For the remaining default choices, an
ordinary jump takes a count $c$ to $1+2c$. Each of $B_1,B_\omega$
and $B_{\omega^2}$ takes it to $2+2c$, since its first block is
an ordinary jump. The first block of $B_{\omega^\omega}$ is $B_1$,
so it gives $3+2c$. Starting from 2, the common prefix takes us
to 6 and then 14. The third block gives 30 or 31. Including the
outer choice gives **31 or 32**. The tests check these predictions
independently in components zero through three.

## Scope and reproduction

The new theorems are Shared PX proofs with no Markov premise.
The tests replay the representation proof in the Haskell kernel.
The rank calculation is external. It gives a lower benchmark for
these programs, leaving the proof-theoretic ordinal of PX and the
binary machine size open. The construction adds no kernel rules
and needs no change to the Agda model.

```sh
cabal run -j1 -v0 prover-exp -- theories/Shared/BusyBeaver/ranktowerclock.px
cabal build -j1 spec
"$(cabal list-bin spec)" --num-threads=1 \
  -p '/BusyBeaver\/ranktower/||/rankpredicate/||/highspace/||/hightower/||/disquote/||/highmaps/||/Veblen builders/||/rank tower/'
```
