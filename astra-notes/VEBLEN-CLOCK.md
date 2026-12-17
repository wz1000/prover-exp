# The Veblen clock

[PX entry points](../theories/Shared/BusyBeaver/veblenclock.px) ·
[Previous construction](PROMOTION-TOWERS.md) ·
[Independent Veblen notations](../theories/Shared/Ordinals/phi.px)

A family of iterators can supply the **iteration count** for a
transformation of the family below it. For example, suppose we can
go from an ordinal to the next epsilon number. Iterating this step
$\omega$ times from $\omega$ takes us to $\varepsilon_\omega$.
But if we can supply the current ordinal $\alpha$ as an iterator,
we can go from $\alpha$ to $\varepsilon_\alpha$. Repeating that
operation approaches a fixed point of the epsilon enumeration itself.

PX now does this uniformly at every finite rank. Its rank argument
is a numeral, independent of the numerical argument of the clock.

| Rank $k$ | Ordinal value of the benchmark index |
| --- | --- |
| 0 | $\varphi_1(0)=\varepsilon_0$ |
| 1 | $\varphi_2(0)=\zeta_0$, the first $\alpha=\varepsilon_\alpha$ |
| 2 | $\varphi_3(0)$, the first fixed point of the zeta enumeration |
| Any finite $k$ | $\varphi_{k+1}(0)$ |
| Diagonal $k=n$ | $\varphi_\omega(0)$ |

With the sequences [specified below](#calculating-the-benchmark),
the diagonal result is

$$
 F_{\varphi_\omega(0)}(n)
 = \texttt{veblenBound}(n)
 < \texttt{veblenClock}(n)
 = \texttt{veblenSearch}(n).
$$

**PX proves** termination, the strict inequality between program
outputs and exact agreement with exhaustive search. **The ordinal
calculation** identifying the first program is external. The rank
argument makes actual operations on programs. The computation never
traverses a Veblen notation or consults an ordinal comparison
procedure.

## What changed in the proof

### An old predicate becomes a type

The old `promotionFamily(out, ops)` says that for every $j$, the
program `ops` returns a valid operation of order $j+2$ at $j$.
The old `transformsFamilies(out, h)` says that $h$ takes any such
family to another one. They were predicates in the logic. The crucial
step was making their conditions available to a program that builds
the next predicate.

The [indexed product](../theories/Shared/BusyBeaver/indexedrelations.px)
takes a program $j\mapsto R_j$ producing relations on triples of
trees. It builds one relation on triples of families,

$$
 (f,g,h)\in\prod_j R_j
 \quad\Longleftrightarrow\quad
 \forall j\in\mathbb N.\ (f(j),g(j),h(j))\in R_j.
$$

The right side includes termination of the three calls. The
level-zero type uses an intersection over trees, with a trivial test
on nonnumerals. At a numeral it asks for a successful bounded
evaluation of the three calls with a related result. The bound is
existential and can differ for each input.

The [equivalence proof](../theories/Shared/BusyBeaver/familyrelation.px)
specialises the product to the earlier hierarchy. Write $U$ for the
resulting relation. The old family predicate is exactly $(p,p,p)\in U$.
For the old transformation predicate the correct arrow is

$$
 \operatorname{same}(U)\Rightarrow U,\qquad
 \operatorname{same}(U)=\{(p,p,p)\mid(p,p,p)\in U\}.
$$

That restriction matters. The original predicate only promises that
a transformation works on **one family at a time**. An unrestricted
arrow would additionally require it to preserve relationships between
three different families. PX proves both directions of the restricted
equivalence. The new constructors below satisfy the stronger
unrestricted condition.

### The two closure rules

A [diagonal space](../theories/Shared/BusyBeaver/diagonalspace.px)
consists of a represented relation $R$ and a program $d$ selecting a
diagonal. If three row generators give related results at each numeral,
applying $d$ to those generators gives three related objects.
The bottom diagonal on number functions is $d(r)(x)=r(x)(x)$.

We can form two new spaces.

* **Endomorphisms.** The relation is $R\Rightarrow R$.
  Its diagonal acts by $d^\uparrow(r)(x)=d(i\mapsto r(i)(x))$.
* **Indexed families.** The relation is $\prod_j R_j$.
  Its diagonal acts by $d^\Pi(r)(j)=d_j(i\mapsto r(i)(j))$.

The second rule distinguishes the component $j$ requested by the
caller from the row $i$ selected by the diagonal. This is how a
variable number of layers can pass the decision down to the final
numeral.

The [generalised tower proof](../theories/Shared/BusyBeaver/towerbuilder.px)
now starts from **any** diagonal space $X$. Write $X_0=X$ and
$X_{j+1}=X_j\Rightarrow X_j$ with the first rule's diagonal. The
first family construction is

$$
 B_0(X)=\prod_{j\ge 0} X_{j+2}.
$$

It packages the [earlier arbitrary-order promotion](PROMOTION-TOWERS.md#delaying-one-choice)
at every $j$. A useful instance is $X=B_0(Y)$. Objects of order
zero are then whole families over $Y$.

## A construction that returns another construction

Each builder $B$ works over an arbitrary space $X$. Besides the new
space $B(X)$ it supplies three programs.

| Program | Type | Purpose |
| --- | --- | --- |
| Seed $p$ | $B(X)$ | Represent $\omega$ |
| Step $h$ | $B(X)\to B(X)$ | Move to the next fixed point |
| Projection $\pi$ | $B(X)\to((X\to X)\to(X\to X))$ | Use the represented ordinal to iterate an operation on $X$ |

At rank zero these are the family of ordinary promotions, the tower
diagonal and projection at order zero. PX proves their action on
related inputs. The third column describes the coherent ordinal
representatives constructed by the clock. Arbitrary related objects
need not denote ordinals.

### Crossing one link

To get a new builder from $B$, form the [chain](../theories/Shared/BusyBeaver/familychain.px)

$$
 Y_0=X,\qquad Y_{i+1}=B(Y_i).
$$

Write $p_i,h_i,\pi_i$ for the programs provided at link $i$.
The new space is $\prod_i Y_{i+1}$. Its seed has components $p_i$,
and its projection sends $a$ to $\pi_0(a_0)$. For a family $a$ in
this product there are two operations,

$$
 \begin{aligned}
 U(a)_i &= h_i(a_i),\\
 V(a)_i &= \pi_{i+1}(a_{i+1})(h_i)(p_i).
 \end{aligned}
$$

The second line is the main idea. $a_{i+1}$ belongs to $Y_{i+2}$,
so its projection iterates endomorphisms of $Y_{i+1}$. This is
exactly where $h_i$ operates. Using $a_i$ as the count would miss
by one type.

The [next step](../theories/Shared/BusyBeaver/familyjump.px) is

$$
  h'(a)=d^\Pi\big(k\mapsto V^k(U(a))\big).
$$

The initial $U$ moves strictly above the starting point even if
that point is already fixed by $V$. The new step again preserves
the whole product. Hence the new construction has the same interface
as $B$. PX proves this once for a variable builder, and ordinary
induction on the numeral $k$ supplies the builder at rank $k$.

The runtime pair returned by `veblenBuilder k` contains the program
producing the diagonal, seed and step, and the projection. Its
relation generator exists in the proof. The runtime pair omits it.

## Calculating the benchmark

Use well-founded trees of zero, successor and countable limit
$\mathrm L(i\mapsto a_i)$. The ordinal value of a limit is the
supremum of its children's values. Retain the chosen children as
part of the notation. At input $n$, a numerical limit uses child
$n$. The [right-recursive arithmetic](PROMOTION-TOWERS.md#calculating-the-ordinals)
specifies the children of sums, products and powers.

For each space $X$ with diagonal $d$ and each notation $a$, let
$I^X_a(t,x)$ iterate $t$ on $x$. At zero it returns $x$. A successor
applies $t$ once more. A limit uses the diagonal,

$$
 I^X_{\mathrm L(a_i)}(t,x)=d(i\mapsto I^X_{a_i}(t,x)).
$$

In particular, on unary number functions with $s(n)=n+1$ and
$A(p)(n)=p^{n+1}(n)$, write $F_a=I_a(A,s)$.

### Coherent representatives

A representative of $a$ in $B_0(X)$ has at component $j$ the
operator $(t,x)\mapsto I^{X_j}_a(t,x)$. At the next builder, a
representative has at component $i$ a representative of the **same
notation** $a$ in $B(Y_i)$. We only need these representatives on
the total, extensional arguments used by the benchmark.

There are two useful facts, by induction on the builder rank.

1. Projecting a representative of $a$ gives $I^X_a$. At rank zero
   this reads component zero. Each further rank reads component
   zero and then projects at the preceding rank.
2. The diagonal of representatives of $a_i$ represents
   $\mathrm L(a_i)$. At rank zero the diagonal passes through the two
   arguments $t,x$ by the endomorphism rule. At the next rank use
   the product rule at each component and the induction hypothesis.

Thus iterating a step representing a notation operation $J$ through
a notation $b$ represents iteration of $J$ through $b$. The proof
is induction on $b$, with the second fact handling its limit case.
Neither fact requires replacing two different notations by one on
the basis of ordinal value alone.

### The exact sequences

Let $E(a,0)=1$ and $E(a,k+1)=a^{E(a,k)}$. Write $J_r$ for the
operation on notations performed by the step at rank $r$. The
[tower calculation](PROMOTION-TOWERS.md#why-one-stack-frame-means-exponentiation)
applies to every base diagonal because it uses only its pointwise
extension to functions. It gives the initial equation below. The
other equations are the two operations on the chain and the final
diagonal,

$$
 \begin{aligned}
 J_0(a)&=\mathrm L(k\mapsto E(a,k)),\\
 K_r(0)&=\omega,\\
 K_r(b+1)&=J_r(K_r(b)),\\
 K_r(\mathrm L(b_i))&=\mathrm L(i\mapsto K_r(b_i)),\\
 J_{r+1}(a)&=\mathrm L(k\mapsto K_r^k(J_r(a))).
 \end{aligned}
$$

Indeed $U$ applies $J_r$ componentwise. In $V$, projection of the
component above supplies iteration through $b$, with initial seed
$\omega$ and step $J_r$. This is precisely $K_r(b)$. The superscript
$k$ on $K_r$ counts ordinary function applications. Coherence and the
two facts above justify the equations at every finite rank.

### Ordinal values

Use $\varphi_0(\alpha)=\omega^\alpha$. The next function
$\varphi_{r+1}$ enumerates the fixed points of $\varphi_r$ from
index zero. The limit function $\varphi_\omega$ enumerates the
common fixed points of the finite ranks.

For $|a|=\alpha\ge\omega$ we claim $|J_r(a)|$ is the least fixed
point of $\varphi_r$ strictly greater than $\alpha$.

* **Rank zero.** The tower limit is the first fixed point of
  $\xi\mapsto\alpha^\xi$ above $\alpha$. Such a fixed point is
  an epsilon number since $\alpha^\xi\ge\omega^\xi\ge\xi$.
  Conversely if $\beta>\alpha$ is an epsilon number, then
  $\alpha\cdot\beta=\beta$ and
  $\omega^\beta\le\alpha^\beta\le(\omega^\alpha)^\beta=\beta$.
  Here $\alpha\cdot\beta=\beta$ follows by bounding it above by
  $\omega^\alpha\cdot\omega^\beta=\omega^{\alpha+\beta}=\beta$.
* **Enumeration.** Starting at $\omega$, the first step gives
  $\varphi_{r+1}(0)$. After $m+1$ steps we have
  $\varphi_{r+1}(m)$ for finite $m$. Continuity removes this
  offset at the first limit. For every infinite $|b|$ we therefore
  have $|K_r(b)|=\varphi_{r+1}(|b|)$, by induction with the
  successor and supremum rules.
* **Next rank.** Start at $|J_r(a)|>\alpha$. Repeatedly apply
  the normal function $\varphi_{r+1}$ and take the supremum.
  This is a fixed point by continuity. Every fixed point of
  $\varphi_{r+1}$ above $\alpha$ is also fixed by $\varphi_r$,
  hence bounds the starting point and every iterate. This proves
  minimality.

The extracted iterator at rank $r$ uses $J_r(\omega)$, of value
$\varphi_{r+1}(0)$. The program `veblenBound` computes $F_b$ for

$$
 b=\mathrm L(r\mapsto J_r(\omega)).
$$

The index $b$ has value $\varphi_\omega(0)$. For each finite rank, all
sufficiently late rows are fixed by that rank, so their supremum is
a common fixed point by continuity. Every common fixed point bounds
each row.

This index also appears in the [earlier induction results](METATHEORY.md).
Here the proof of termination uses ordinary induction on programs
that construct spaces. We have no internal equality with the
[independently implemented ordinal descent](../theories/Shared/Ordinals/phihardy.px)
and no claim that their fundamental sequences agree.

## How to test a fast-growing iterator

The [tests](../test/TheorySpec.hs) run both the compiled and
exhaustive evaluator at zero through rank three. They give 14.
The benchmark at one gives 3. Those answers alone would miss a
builder that always returned rank zero.

For a diagnostic with more information, supply a different bottom
diagonal,

$$
 d_{\rm count}(r)(x)=1+r(1)(x).
$$

Use identity for both the constructor and its seed, then run at zero.
An ordinary successor does nothing. A limit adds one and selects row
one. The answer counts limit choices made along that path.

At rank zero the path goes through the outer tower limit and then
$\omega$, for a count of two. At rank $r+1$, row one of the outer
limit selects $K_r(J_r(\omega))$. Following row one through the
iteration count $J_r(\omega)$ consumes $c_r$ choices and leaves
one step to perform. That step produces $J_r(\omega)$ again, for
another $c_r$ choices. Thus

$$
  c_0=2,\qquad c_{r+1}=1+2c_r.
$$

The same executable `veblenBuilder` gives 2, 5, 11 and 23 at the
first four ranks. This checks the interaction between adjacent
layers and the supplied diagonal, independently of the clock's
rapid numerical growth.

## Proof boundaries

* [Shared PX](../theories/Shared/BusyBeaver/veblenclock.px) proves
  totality, comparison and exact search compilation for every
  finite rank and input, allowing arbitrary related seeds. The
  proof uses the existing level-zero propositions without Markov.
* [Base PX](../theories/Base/BusyBeaver/certifiedveblen.px) starts
  the exhaustive search with a checked successor guest. Under a
  well-formed true hypothesis and a level-zero license, the proof
  checks can be eliminated throughout the construction. The test
  uses a real successor proof at rank two and input zero. The
  answer changes from 14 to 8 when that proof is replaced by `Nil`.
* The calculation of the ordinal index is external. The programs
  have no binary state count yet. In particular the
  [99-state table](DEPTH-TAPE.md) still runs the earlier depth clock.

```sh
cabal run -v0 prover-exp -- theories/Shared/BusyBeaver/familyrelation.px
cabal run -v0 prover-exp -- theories/Shared/BusyBeaver/veblenclock.px
cabal run -v0 prover-exp -- theories/Base/BusyBeaver/certifiedveblen.px
```

## The next boundary

The last diagonal computes a number. It has no projection supplying
an iterator for the limit rank. To continue past $\omega$ as a
**builder rank** we would want a builder at the limit with the same
interface as the finite ones.

A candidate space is $\prod_i B_i(X)$. At component $i$ we can
take the step at rank $i+n$ and project down $n$ times by reading
component zero. A diagonal over $n$ would then approach a common
fixed point. The unresolved issue is coherence. The sequence of
approximants would depend on $i$, so the components might represent
different notations of the same ordinal value. The calculation
above deliberately uses the same notation in every component. A
limit construction must either synchronise the rows or explain why
this weaker form of agreement suffices.

For synchronised rows, use step $n$ everywhere in row $n$.
When $i\le n$, apply the step to component $n$ and read component
zero $n-i$ times. When $i>n$, lift step $n$ pointwise through the
extra products. This last operation already appears as $U$ in the
successor construction. The question is whether we can implement both
directions uniformly while preserving the relations on all inputs.
