# Reflecting the operation that builds a progression

[PX proof](../theories/Shared/BusyBeaver/reflection.px) ·
[First-order interpreter](../examples/Shared/BusyBeaver/reflectionclock.px) ·
[99-state machine](../machine/DepthClock.hs) ·
[Binary simulation](DEPTH-TAPE.md) ·
[Previous clock](BRANCH-CLOCK.md)

[Promotion towers](PROMOTION-TOWERS.md) extend the PX construction to
variable function orders. The three new diagonals have benchmarks at
$\varepsilon_0$, $\varepsilon_\omega$ and $\varepsilon_{\omega^\omega}$
with specified fundamental sequences.
The tape bounds below refer to the two-pass depth clock.

The [branching clock](BRANCH-CLOCK.md) searches a language of loops,
uses the answer as the next primitive and repeats. Its growth is
between adjacent values of $F_{\omega^2}$. We can make the **operation
that constructs those primitives** an input to the very same iteration.

This gives a two-pass, 99-state blank-tape machine. With
$G(n)=F_{\omega^\omega}(n)$ its running time satisfies

$$
  G(G(6)) < T < G(G(G(6))).
$$

PX proves termination and numerical lower bounds for both source
computations. The comparison of running times and the simulation on
tape are paper proofs. [The table and checks](DEPTH-TAPE.md) make
the construction reproducible. These results concern our own
machines and do not establish a Busy Beaver record.

## One constructor, used at two types

Fix a total, nondecreasing unary program $p$ with $p(x)>x$. The
running example is $p(x)=x+2$, the [record of successor](LOOP-REFLECTION.md#bringing-in-a-px-certificate).

* A **stage** is a program $p$ taking a numeral to a numeral.
* An **operation** $A$ takes a program $p$ to a new program $A(p)$.
  For a progression, the new program must satisfy the same conditions
  and give at least the old answers.

Write $A^i(p)$ for constructing $i$ new programs in succession. The
lift $L$ takes an operation to an operation,

$$
 L(A)(p)(x) = 1 + (A^{x+1}(p))(x).
$$

The stage count depends on the argument of the generated program.
For instance, $L(A)(p)(2)$ builds $A(A(A(p)))$ and calls it at 2.
Every subsequent invocation makes its own choice of stage count.

The initial operation pairs a seed with itself,

$$
 A_0(p)(x) = 1+p^r(r),\qquad r=p(x).
$$

Here the exponent counts ordinary calls of $p$. Set
$A_{k+1}=L(A_k)$. Now $A_k^i$ iterates a **program constructor**.
The same PX function `buildStages` implements $A_k^i(p)$ with
arguments $A_k,p,i$, and $A_k$ itself with arguments $L,A_0,k$.
There is no bound on $k$ in the program or the proof.

| Expression | Computation |
| --- | --- |
| $A_0^h(p)$ | Complete loop of height $h$ |
| $A_1(p)(x)$ | One plus the maximum over all loop trees through height $x+1$, run at $x$ |
| $A_1^d(p)$ | Largest compiled counter for a common guest at competition depth $d$ |
| $A_2(p)(n)$ | One plus the previous branching diagonal at $n$ |
| $A_3(p)(n)$ | Build $n+1$ consecutive progressions of the preceding kind, then call the result at $n$ and add one |

The last two rows use the appropriate seed, $p(x)=x+2$ for the
comparison with the original binary program. At zero these layers
give $7,8,9,10,\ldots$ starting with $A_0(p)(0)$. At positive inputs
one must preserve the difference between calling a program and
building a new one.

### What the internal proof needs

[PX proves](../theories/Shared/BusyBeaver/reflection.px) that $L$
preserves progressions. In this theorem the input operation need only
be inflationary on each admissible seed. We never need it to preserve
an order between *different* seeds.

To compare $L(A)(p)(n)$ and $L(A)(p)(m)$ for $n\le m$, first compare
the stages with indices $n+1$ and $m+1$ on the **same** input.
This uses the order along the progression. The later stage itself is
nondecreasing, so the argument can then move from $n$ to $m$. The
outer successor turns the bound against every earlier stage into a
strict one.

For $D_p(n)=A_{n+2}(p)(n)$ the uniform escape theorem is

$$
  k,i\le n+1 \quad\Longrightarrow\quad
  (A_k^i(p))(n)<D_p(n).
$$

Indeed $A_{k+1}(p)$ beats those $i$ stages and increasing the depth
can only help. In particular no fixed pair of depth and stage can
eventually compute the diagonal. The quantifiers include all finite
pairs inside one PX theorem.

[The search proof](../theories/Shared/BusyBeaver/reflectionsearch.px)
also runs the other evaluator. It starts with `shortPrograms` and
`trials`, which actually enumerate trees through height $x+1$ and
execute them at $x$. The complete tree attains the maximum. Iterating
the fork constructor implements that tree. The proof then relates two
program constructors whenever applied to seeds that agree on
numerals. Both iterating and lifting preserve this relation. Thus
`exhaustiveReflection` and `reflectionDiagonal` compute the same
answer, even when their initial leaves use different implementations.

This is reflection over a family of total program constructors.
Nothing in the argument lets PX infer the soundness of its own
unrestricted proof checker.

## Measuring the gain

[The PX comparison](../theories/Shared/BusyBeaver/reflectionbound.px)
defines a second family independently of the fork. Let $s(x)=x+1$ and

$$
 B_0(p)(x)=p^{x+1}(x),\qquad
 B_{k+1}(p)(x)=(B_k^x(p))(x).
$$

For $F_0=s$ use $F_{\alpha+1}(x)=F_\alpha^{x+1}(x)$ and

$$
 F_{\alpha+\omega^{k+1}}(x)=F_{\alpha+\omega^k x}(x),\qquad
 F_{\omega^\omega}(x)=F_{\omega^x}(x).
$$

In the first limit equation the prefix $\alpha$ has no terms below
$\omega^{k+1}$. These are the [two-rank conventions](LOOP-REFLECTION.md#fast-growing-lower-bound)
extended to powers. Induction on $k$ gives
$B_k(F_\alpha)=F_{\alpha+\omega^k}$ for prefixes ending at or above
that power, including zero. At a successor depth the $x$ applications
append exactly $x$ copies of the next smaller power. Thus the PX
program `omegaPower k n` computes $B_k(s)(n)=F_{\omega^k}(n)$.

The proof compares answers at all ordered inputs $n\le m$. The first
fork at $m$ produces $r>m$ and then makes $r$ calls starting at $r$.
This covers the $n+1$ calls starting at $n$ in $B_0$. At a limit, the
standard index $n$ fits the new budget $m+1$, and the added successor
gives a strict gain. PX obtains

$$
 F_{\omega^\omega}(n)<D_p(n),\qquad
 F_{\omega^{n+1}}(n)<D_p(n)
$$

for the recorded successor seed. [The stronger fixed-depth result](../theories/Shared/BusyBeaver/reflectionfeedback.px)
gives $F_{\omega^k}(n)<A_k(p)(n)$ for **every positive $k$**, even
when $k$ is far larger than $n$.

## Feeding the answer back

The [blank-input entry](../examples/Shared/BusyBeaver/reflectionclock.px)
takes two passes. Write

$$
 Y=D_p(6)=A_8(p)(6),\qquad Z=A_{2Y}(p)(6).
$$

The second pass uses the first answer as a **depth**, while its
numerical argument is again 6. On the tape $Y$ already occupies
$2Y+1$ ones. That same block represents depth $2Y$ without a copy.

PX proves `depthEntry Nil` returns $Z$ and establishes

$$
 Y>F_{\omega^\omega}(6),\qquad Z>F_{\omega^{2Y}}(6).
$$

The proof supplies the terminating computations and their order
without materializing the numerals. At input zero the analogous
two passes return 9 and 25. The second depth is 18.

[The compilation proof](../theories/Shared/BusyBeaver/reflectionclock.px)
connects arbitrary generated operations to a single first-order stack
machine. Each stack represents a seed. The induction hypothesis at
level $k$ works above *any* such stack. It can therefore be applied
$x+1$ times, with the partial result becoming the next seed. This
uniform hypothesis is what allows a level to be selected by a
previous answer. Induction over the syntax of a fixed stack alone
would miss newly generated words.

### Starting from a checked PX proof

The [Base theorem](../theories/Base/BusyBeaver/certifiedreflection.px)
connects the *two-pass* program to an evaluator that checks a
successor ticket whenever it calls the guest. Assume a well-formed,
true hypothesis $H$ and a level-zero Base license for successor
under $H$. The checked evaluator runs the first exhaustive diagonal
with this wrapped guest. Its answer chooses the second depth, where
it again runs the exhaustive construction with the wrapped guest.

PX proves that the checked result equals `depthFeedback` on **every**
numeral. The critical equality is the first answer. An upper bound
there would select a different program on the second pass. The
proof transports the license across the recorded leaf, proves exact
agreement of the first searches and finally applies the compiler
theorem at the resulting positive depth.

The [regression test](../test/TheorySpec.hs) supplies the encoded
proof of `successor_under_the_empty_plan`. At zero the checked and
compiled programs both return 25. Replacing the ticket's proof by
`Nil` makes the checked version return 13. This tests the effect
of a real check. The binary machine specializes the licensed case
and contains no proof checker.

The other new proofs are in Shared PX. They require no new kernel
rules or Agda postulates. The Base argument uses the existing
soundness proof for the selected fragment.

```sh
cabal run -v0 prover-exp -- theories/Shared/BusyBeaver/reflectionfeedback.px
cabal run -v0 prover-exp -- theories/Base/BusyBeaver/certifiedreflection.px
```

## Bounding the whole binary run

This section gives the external growth argument for the [tape
simulation](DEPTH-TAPE.md). All comparisons here are at inputs
$t\ge2$. Set $H_j(t)=F_{\omega^j}(t)$ so that $G(t)=H_t(t)$.

### Comparisons used at limits

For a prefix $\alpha$ ending at or above $\omega^j$, the function
$F_{\alpha+\omega^j c}(t)$ strictly increases with $t$ and with
the natural coefficient $c$. All these functions exceed their input.
One way to prove the facts together is to start with any strictly
increasing $F_\alpha$ above the identity. At $j=0$, a successor
iterates that function $t+1$ times. At $j+1$, each increment of
the coefficient computes the preceding function extended by $t$
copies of the smaller power. Apply the induction hypothesis on $j$
with that preceding function as seed. This proves the coefficient
claim by induction on $c$ and allows both the input and the number
of copies to grow.

In particular, appending a whole power at least covers one ordinary
successor by following the first copy down to level zero. This is
the only ordinal comparison needed. In general larger ordinal indices
alone do not guarantee larger values at small arguments.

Consequently $H_{j+1}(t)\ge F_{\omega^j+1}(t)\ge H_j^2(t)$.
For $j=0$ use $F_t(t)\ge F_2(t)$. Hence $H_j(6)>j$.
Since $2Y\ge Y+1$, the internal bound on $Z$ gives

$$
 Z>H_{2Y}(6)\ge H_Y(H_Y(6))>H_Y(Y)=G(Y)>G(G(6)).
$$

### How high can a lift go?

Suppose $q(t)\le F_{\alpha+1}(t)$ for all $t\ge2$, with $\alpha$
a multiple of $\omega^j$. The following bound is uniform in $q$,

$$
 A_j(q)(t)<F_{\alpha+\omega^j\cdot 2+1}(t).
$$

For $j=0$ put $a=F_{\alpha+1}$, $r=q(t)$ and
$v=F_{\alpha+2}(t)=a^{t+1}(t)$. We have $v>r$. The fork gives
at most $1+a^r(r)<a^{v+1}(v)$, which takes just two calls of
$F_{\alpha+2}$ at $t$. This is bounded by $F_{\alpha+3}(t)$.

At $j+1$ iterate the induction hypothesis $t+1$ times. Each step
appends two copies of $\omega^j$ to the prefix. Put
$\beta=\alpha+\omega^{j+1}$ and $u=F_\beta(t)$. We have
$u\ge F_2(t)>2(t+1)+1$. Thus

$$
\begin{aligned}
 A_{j+1}(q)(t)
 &\le 1+F_{\alpha+\omega^j\cdot 2(t+1)+1}(t)\\
 &<F_{\alpha+\omega^j u}(u)=F_\beta(u)
 \le F_{\beta+1}(t).
\end{aligned}
$$

For the strict step there is room for an additional copy of the
smaller power, covering the final successor, and the argument grows
by more than one. Appending another $\omega^{j+1}$ covers the last
successor too, giving the stated inductive bound. Keep the sharper
$F_{\beta+1}$ estimate at the outermost positive layer.

### Counting transitions

For the recorded successor $p(t)=t+2\le F_1(t)$. In particular

$$
 Y<F_{\omega^8+1}(6),\qquad Z<F_{\omega^{2Y}+1}(6).
$$

The [scan count](DEPTH-TAPE.md#termination-and-running-time) gives
$Z<T<2^Z$. For $j\ge1$, $H_{j+1}(6)$ covers two iterations
of $F_{\omega^j+1}$ at 6. Indeed six copies of $\omega^j$
cover the prefix $\omega^j$ followed by two ordinary successors.
For $t\ge2$, $F_{\omega^j+1}(t)\ge F_2(t)>2^t$. Applying the
two-iteration estimate at $j=8$ and $j=2Y$ respectively yields

$$
 2Y+1<H_9(6)<G(9),\qquad
 T<2^Z<H_{2Y+1}(6)<G(2Y+1).
$$

Since $G(6)>9$, we get

$$
 \boxed{G^2(6)<T<G^2(9)<G^3(6).}
$$

The exponents on $G$ count function applications. Even the first
pass clears the [68-state branching machine's upper bound](BRANCH-CLOCK.md#upper-bound-for-both-new-runs)
of $F_{\omega^2}(9)$. For example $H_3(6)\ge H_2(H_2(6))>H_2(9)$
and $Y>H_8(6)$. The new result measures the gain within this family.
It assigns no proof-theoretic ordinal to PX.

## Using the diagonal as the next operation

There is a stronger [internal PX result](../theories/Shared/BusyBeaver/reflectionlimit.px)
beyond the two-pass table. The previous construction gives an
operation on seeds,

$$
 A_\omega(p)(x)=D_p(x)=A_{x+2}(p)(x).
$$

To use this as an input to $L$, PX has to prove its progression
property for **every** admissible $p$. For $n\le m$, compare the
operations at depths $n+2$ and $m+2$ on the same seed and then
increase the argument. Each row also dominates $p$, so the diagonal
has both required properties. The catalogue implementation agrees
on all numerals for any two equivalent initial seeds.

The standard comparator now begins at
$B_\omega(p)(x)=B_x(p)(x)$. It too accepts an arbitrary seed.
If the small seed is bounded on ordered inputs by the large seed,
$B_\omega$ applied to the small one is bounded by $A_\omega$
applied to the large one. The proof uses the finite comparison at
depth $n$ and the extra room up to depth $m+2$.

This uniformity lets us iterate both operations above the limit.
Write $A_{\omega+j}=L^j(A_\omega)$ and lift the standard comparator
using $x$ iterations as before. The ordinal convention at the new
limits is

$$
 (\alpha+\omega^\omega)[n]=\alpha+\omega^n,\qquad
 (\omega^{\omega\cdot2})[n]=\omega^{\omega+n},
$$

with the first prefix divisible by $\omega^\omega$. The same prefix
calculation as before identifies the standard operation at lift $j$
with appending $\omega^{\omega+j}$ to a suitable prefix.

PX proves that for every $j>0$ and $n$ the compiled answer
$A_{\omega+j}(p)(n)$ strictly exceeds $F_{\omega^{\omega+j}}(n)$
for the recorded successor seed. Taking $j=n$ and handling zero
by the first diagonal gives

$$
 \boxed{
  \texttt{secondSearch}(p,n)=\texttt{secondDiagonal}(p,n)
  >F_{\omega^{\omega\cdot2}}(n).
 }
$$

At input 6 even one lift above the limit clears the two-pass
binary upper bound. Indeed $F_{\omega^{\omega+1}}(6)$ starts
at index $\omega^\omega\cdot6$, covering the ordinary successor
of $\omega^\omega$ and hence at least seven iterations of $G$.
That comparison uses the external index argument.

The implementation question is concrete. In the two-pass table,
the first answer becomes a single new rank at the bottom marker.
The new program needs to install a fresh finite-depth computation
**above a suspended seed**, potentially many times at different
inputs. In a stack interpreter one could add a limit letter whose
action on input $x$ is to replace itself by the finite letter
$x+2$ and then evaluate the resulting stack. Returning must also
restore the limit letter. The current difference encoding uses a
fixed finite endpoint per pass. A binary encoding for these nested
returns remains open.

```sh
cabal run -v0 prover-exp -- theories/Shared/BusyBeaver/reflectionlimit.px
```
