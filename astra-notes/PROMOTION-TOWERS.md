# Programs that promote operations at any order

[PX programs and numerical theorem](../theories/Shared/BusyBeaver/reflectionepsilon.px) ·
[Logical relations](../theories/Shared/Types/relations.px) ·
[Promotion](../theories/Shared/BusyBeaver/reflectionorder.px) ·
[Towers](../theories/Shared/BusyBeaver/reflectiontower.px) ·
[Transformations of families](../theories/Shared/BusyBeaver/reflectionfamily.px) ·
[Previous clock](DEPTH-CLOCK.md)

The previous [limit construction](DEPTH-CLOCK.md#using-the-diagonal-as-the-next-operation)
built an operation on programs and then lifted that particular operation
again. Here the **order of the operation** is itself an argument.
The same PX program can promote a function on programs, a function on
those functions, and so on. A second program takes a whole family of
promotions and builds its replacement.

For every triple of naturals $m,k,n$, PX proves that all three runs halt
with natural answers and

$$
  \texttt{towerBound}(m,k,n)
  < \texttt{towerClock}(m,k,n)
  = \texttt{towerSearch}(m,k,n).
$$

The first program uses ordinary fast-growing successors. The last
searches loop trees. The middle one removes the search, even beneath
newly generated functions. All three use the same promotions.

Taking two diagonals of that theorem and then promoting the
family transformation itself gives three clocks.

| PX entry at $n$ | What the input selects | Strict lower bound with the sequences below |
| --- | --- | --- |
| `epsilonClock` | Height $k=n$ with $m=0$ | $F_{\varepsilon_0}(n)$ |
| `nestedClock` | Family index $m=n$ and height $k=n$ | $F_{\varepsilon_\omega}(n)$ |
| `familyClock` | Depth $d=n$ of promotion of the family transformation | $F_{\varepsilon_{\omega^\omega}}(n)$ |

The inequalities between **program outputs** are internal theorems.
The ordinal interpretation is a mathematical calculation outside PX.
The choice of notation matters especially for the last two lines.
All three entries are PX source programs. The [99-state table](DEPTH-TAPE.md)
still implements the earlier two-pass clock.

## What the program does

An object of order zero is a unary program on naturals. An object of
order $j+1$ takes an object of order $j$ and returns another one.
In particular, the following are different operations.

* A seed $p$ takes a number, for example $p(x)=x+1$.
* A constructor $A$ takes a seed. The standard constructor is
  $A(p)(x)=p^{x+1}(x)$.
* A promotion $P_0$ takes a constructor. It gives
  $P_0(A)(p)(x)=A^x(p)(x)$.
* The next promotion $P_1$ can take $P_0$ itself.
  $P_1(P_0)(A)(p)(x)=P_0^x(A)(p)(x)$.

An exponent here counts applications, with the result of one becoming
the argument of the next. In the last example at $x=2$ we get
$P_0(P_0(A))(p)(2)$. A fresh invocation of a constructed seed uses its
**own** numerical argument. Caching 2 as the budget for every inner
invocation would compute a different function.

### Delaying one choice

For a sequence $r$ of objects of order $j$, define its diagonal by

$$
 \begin{aligned}
 D_0(r)(x)&=r(x)(x),\\
 D_{j+1}(r)(a)&=D_j(i\mapsto r(i)(a)).
 \end{aligned}
$$

The argument $a$ is a function of some order. We can supply it to a
row without knowing which row will win. `diagonalCall` saves $a$ and
the old row generator in a closure. Only the last numerical argument
selects a row. This gives a uniform program

$$
 P_j(t)(a)=D_j(i\mapsto t^i(a)).
$$

Here $a$ has order $j$, $t$ has order $j+1$, and $P_j$ has order $j+2$.
In PX, `promoteAt j` constructs $P_j$. The iteration uses the original
`buildStages` at every order.

### Promoting a family

For any family $P$ with these orders, `climbAt P k j` is

$$
 \begin{aligned}
 C(P,0,j)&=\mathrm{id},\\
 C(P,k+1,j)&=C(P,k,j+1)(P_j).
 \end{aligned}
$$

This associates to the left. Height three at order zero gives
$(P_2(P_1))(P_0)$. The result always has order $j+2$, independent
of $k$. The empty tower is the identity on objects of order $j+1$.

The crucial parameter is $j$. If we only constructed a tower at zero,
we could use its answer as a constructor transformer. Having it at
**every** $j$ lets us replace the entire family,

$$
  \mathcal T(P)_j=D_{j+2}(k\mapsto C(P,k,j)).
$$

`towerLift` implements $\mathcal T$. Set $P^{(0)}=P$ and
$P^{(m+1)}=\mathcal T(P^{(m)})$. The common top of the three
evaluators is $C(P^{(m)},k,0)$. It takes a constructor, a seed and
finally a number. Even when $m$ is supplied at run time, each
application of $\mathcal T$ produces code for the next family.

## Why one PX theorem can cover every order

The proof needs to say what counts as a good argument at an order
chosen at run time. Expanding a larger formula for each fixed order
would leave an infinite list of separate proofs.

The [logical relation library](../theories/Shared/Types/relations.px)
represents a ternary relation by a PX program producing a proposition
at universe level zero. For two such relations $U,V$, the arrow
$U\Rightarrow V$ relates $(f,g,h)$ when, for every related $(a,b,c)$,
the three calls terminate and their results are related by $V$.

This is a type one can **build** even when some of the programs
diverge. The type asks for a depth at which `evalAt` succeeds on
the triple of calls and the result proposition holds. At a fixed
depth the evaluator itself always finishes. Pairing the calls allows
one common depth. The introduction and elimination theorems connect
this type to three genuine unbounded evaluations.

Write $N$ for three equal numerals. Given any output relation $V$,
`relationAt` builds

$$
 R_0=N\Rightarrow V,\qquad R_{j+1}=R_j\Rightarrow R_j.
$$

Induct on $j$. At zero, related arguments select the same row.
At the next order, apply each row to the given related arguments,
then use the previous diagonal theorem. This proves closure under
$D_j$ for all $j$. Induction on the iteration count gives closure
under $P_j$. Induction on height gives closure under $C$, uniformly
in the starting order. Diagonal closure now applies again to prove
the rule for $\mathcal T$.

The constructions only quantify over trees and use one fixed level
of type membership. Higher function orders here cost no additional
universes. This is a proof about the generated programs, with no
reflection rule for arbitrary PX proofs.

## Where the search enters

Use the output relation $x<y=z$ on numerals. The [comparison
proof](../theories/Shared/BusyBeaver/reflectioncomparison.px) starts
with successor on the benchmark side and its record $n+2$ on both
search sides.

A pointwise diagonal of nondecreasing rows can decrease. For example,
constant rows 10 and 2 give 10 at zero and 2 at one. The old search
theorem requires a rising seed. Requiring that property throughout
the higher orders would create a new ordering problem at every
diagonal.

Instead `numericFork` and `numericSearch` first take the
[record](../theories/Shared/BusyBeaver/loopseed.px) of their incoming
function, one plus the maximum of the preceding record and the new
value, starting with prior record zero. This seed is rising. Agreement
is preserved, and the record at $m$ covers even the benchmark at
every $n\le m$.

At a call of `numericSearch` on a seed and input $n$, the search
enumerates loop trees through height $n+1$ and adds one
to the best result. The [compiled first lift](../theories/Shared/BusyBeaver/reflectionsearch.px)
constructs the complete loop by iterating the fork on the recorded
seed. A single fork covers the benchmark's $n+1$ iterations, and
the lift strictly beats that fork. This proves the three constructors
related at order one. The theorem for arbitrary promotions then does
all the remaining work.

### Starting from a PX proof

The [Base theorem](../theories/Base/BusyBeaver/certifiedtower.px)
replaces the search seed by a program that checks a proof each time
it invokes successor. Given a well-formed, true hypothesis $H$ and
a level-zero Base license for successor under $H$, PX proves that
this evaluator agrees with the compiled clock for all $m,k,n$.
The license gives agreement of the seeds. The same logical relation
then transports that agreement through the entire tower.

At $m=k=1,n=0$ the encoded proof of
`successor_under_the_empty_plan` from the [previous
clock](../theories/Base/BusyBeaver/certifiedreflection.px) gives 14.
Substituting `Nil` for the proof gives 8. This test exercises a real
checker. The general theorem does not assume a license for the clock
itself.

## Calculating the ordinals

This is an external argument about the standard evaluator
`towerBound`. We keep the chosen limit sequences as part of an
ordinal notation. This avoids assuming that two expressions of equal
ordinal value have identical finite runs.

A notation is zero, a successor, or a limit $\mathrm{L}(a_i)$ with
its sequence. Interpret the limit by the supremum of the ordinal
values of its rows. Write $\omega=\mathrm{L}(0,1,2,\ldots)$.
The following operations recurse on the right operand.

| Operation | Zero | Successor of $b$ | $\mathrm{L}(b_i)$ |
| --- | --- | --- | --- |
| Add on the right of $a$ | $a$ | $(a+b)+1$ | $\mathrm{L}(a+b_i)$ |
| Multiply $a$ on the right | $0$ | $a\cdot b+a$ | $\mathrm{L}(a\cdot b_i)$ |
| Raise $a$ to a power | $1$ | $a^b\cdot a$ | $\mathrm{L}(a^{b_i})$ |

Here the exponentiation bases in the tower calculation are at least
$\omega$. Keep these expressions unnormalised. The underlying ordinal
operations are ordinary ordinal addition, multiplication and power.

For an endomorphism $t$ of order-$j$ objects, define iteration at that
order by the same recursion,

$$
 \begin{aligned}
 I_0(t,x)&=x,\\
 I_{b+1}(t,x)&=t(I_b(t,x)),\\
 I_{\mathrm{L}(b_i)}(t,x)&=D_j(i\mapsto I_{b_i}(t,x)).
 \end{aligned}
$$

Write $\Pi_j(a)(t)(x)=I_a(t,x)$. Thus $P_j=\Pi_j(\omega)$.
With the standard constructor $A$ and seed $s(n)=n+1$ we have
$F_a=I_a(A,s)$. In particular $F_{b+1}(n)=F_b^{n+1}(n)$ and
$F_{\mathrm{L}(b_i)}(n)=F_{b_n}(n)$.

### Why one stack frame means exponentiation

Two elementary identities, each by induction on $b$, are

$$
 I_b(t,I_a(t,x))=I_{a+b}(t,x),\qquad
 I_b(\Pi_j(a)(t),x)=I_{a\cdot b}(t,x).
$$

In the second successor case, apply the first identity to concatenate
one more block of length $a$. Both limit cases select the same row
on both sides. Now induct on $b$ once more to obtain

$$
 \boxed{\Pi_{j+1}(b)(\Pi_j(a))=\Pi_j(a^b).}
$$

At zero the two sides are the identity on constructors of the
appropriate order. At a successor we apply $\Pi_j(a)$ to the previous
result. This repeats blocks of length $a^b$ a total of $a$ times,
giving $a^b\cdot a$. At a limit we pass the remaining arguments
through the diagonal until it selects $i$ on both sides. This is
exactly the defining equation of $D_{j+1}$. The equalities here are
extensional on the total functions used in the benchmark.

### What iterating the family buys

Define $E(a,0)=1$ and $E(a,k+1)=a^{E(a,k)}$. If the promotion
at every order is $\Pi_j(a)$ then the stack identity gives

$$
 C(P,k,j)=\Pi_j(E(a,k)).
$$

Applying $\mathcal T$ therefore replaces $a$ at **all** orders
by the notation $\mathrm{L}(k\mapsto E(a,k))$. Starting with
$a_0=\omega$, set $a_{m+1}=\mathrm{L}(k\mapsto E(a_m,k))$. We get

$$
 \texttt{towerBound}(m,k,n)=F_{E(a_m,k)}(n).
$$

At $m=0$ the indices are $1,\omega,\omega^\omega,
\omega^{\omega^\omega},\ldots$. The sequence convention agrees here
with the usual Cantor descent. A successor exponent gives $n$ copies
of the preceding power, and a limit exponent takes its own row $n$.
Thus `epsilonBound` is $F_{\varepsilon_0}$ with
$\varepsilon_0[n]=E(\omega,n)$.

The ordinal value of $a_1$ is the first fixed point of
$\xi\mapsto\omega^\xi$. If $a$ is an epsilon number, the next
tower limit is the least fixed point of $\xi\mapsto a^\xi$ above $a$,
by continuity and iteration from 1. This is the **next epsilon
number**. Indeed $a^\xi\ge\omega^\xi\ge\xi$, so a fixed point must
itself be an epsilon number. Conversely for any epsilon number
$b>a$, $a\cdot b=\omega^{a+b}=b$, hence
$a^b=\omega^{a\cdot b}=b$.

Consequently $|a_{m+1}|=\varepsilon_m$. For $n>0$ the index
$E(a_n,n)$ lies between $\varepsilon_{n-1}$ inclusive and
$\varepsilon_n$ exclusive. The limit

$$
 B=\mathrm{L}(n\mapsto E(a_n,n))
$$

has value $\varepsilon_\omega$, and `nestedBound` computes
$F_B(n)$ at $n$. This specifies a particular sequence for the limit
and for the powers beneath it. For example the row at 2 is an
$\varepsilon_1$-based tower of height two. Replacing that row by
$\varepsilon_2$ would be a different benchmark.

## Promoting the rule that changes a family

Take $H_0=\mathcal T$. The [third construction](../theories/Shared/BusyBeaver/reflectionfamily.px)
accepts any transformation $H$ that takes a valid family to a valid
family. It produces another such transformation by

$$
  \Delta(H)(P)_j=D_{j+2}\big(i\mapsto (H^i(P))_j\big),
  \qquad H_{d+1}=\Delta(H_d).
$$

The subscript $j$ is the requested order. Selecting a family using
$j$ would be a mistake. Each row first receives $j$ and the eventual
numerical argument selects the row. PX proves the transformation law
for arbitrary $H$, then iterates `promoteFamily` on `towerLift`.
The last program takes order zero of $H_n(P)$ and applies it to
the same three constructors and seeds. This yields

$$
 \texttt{familyBound}(n)<\texttt{familyClock}(n)=\texttt{familySearch}(n).
$$

On notations define $h_0(a)=\mathrm{L}(k\mapsto E(a,k))$ and
$h_{d+1}(a)=\mathrm{L}(i\mapsto h_d^i(a))$. If the incoming
family represents $a$, the defining equation of $\Delta$ shows by
induction that $H_d$ produces a family representing $h_d(a)$.
For any of these notations of value $\varepsilon_\beta$,

$$
 |h_d(a)|=\varepsilon_{\beta+\omega^d}.
$$

The base case is the next-epsilon calculation above. Each iteration
at depth $d$ adds $\omega^d$ to the subscript. Taking the supremum
of all finite repetitions adds $\omega^{d+1}$. Starting instead at
$\omega$ gives $|h_0(\omega)|=\varepsilon_0$ and
$|h_d(\omega)|=\varepsilon_{\omega^d}$ for $d>0$. For the first
limit take the supremum of $\omega,\varepsilon_0,\varepsilon_1,\ldots$.
At each further limit the positive rows have subscripts
$\omega^d,\omega^d\cdot2,\ldots$.

Thus `familyBound` computes $F_{\mathrm{L}(d\mapsto h_d(\omega))}$
with notation value $\varepsilon_{\omega^\omega}$. In particular
the two notations of value $\varepsilon_\omega$ used here have
different rows. At 2, $h_1(\omega)$ selects $a_2$, whereas $B$
selects $E(a_2,2)$.

Ordinal values alone do not compare two finite runs. The strict
inequalities quoted at the start come from the PX relation on actual
calls. This calculation gives no upper bound on the proof-theoretic
strength of PX.

## A tractable way to run the construction

[The executable tests](../test/TheorySpec.hs) substitute
$A(p)(x)=1+p(x)$ and $p(x)=x$. This constructor never changes
the input to its argument. At fixed $n$ every diagonal now selects
the same $n$. To compute the number of calls of $A$, replace
$\omega$ in the calculation by the finite number $n$, and replace
each family limit by its $n$th row.

At input 2 the base family therefore counts $1,2,4,16$ applications
at heights zero through three. The next family uses base $2^2=4$.
At height two it counts $4^4=256$. The following family already
counts 256 at height one. The program returns 258 in both cases.
At input 3, base family and height two, it returns $3+3^3=30$.
The family transformation at depth one and input 2 applies the
tower lift twice. Its counting run also returns 258.

The tests also use the real successor constructor and the real
exhaustive search. In particular `towerBound 0 1 2` returns 23.
At zero the compiled and exhaustive answers for the base family
alternate between 14 and 2 starting at height zero. Selecting zero
iterations sometimes exposes the original seed. This is a useful
check against accidentally using the old $n+1$ lift at every order.

## What could fit on a tape

The type-building programs occur only in the proof. At run time
we need the seed, the constructor and rules for choosing and
repeating rows. The iteration identities give another route to a
first-order evaluator. Keep the unnormalised notation and a stack of
suspended arguments. A successor installs one constructor. A limit
rewrites its last factor or exponent at the current input. Each call
of a saved argument must start with the original notation, so a
destructive rewrite needs either a saved copy or an undo step.

### Eliminating records on generated seeds

In fact the compiled clock admits another simplification. The
[direct evaluator](../theories/Shared/BusyBeaver/reflectiondirect.px)
removes every prefix scan. PX proves the local rule for each
strictly increasing advancing seed. The proof that the rule applies
throughout these particular towers is external.

Let $X_0$ consist of strictly increasing natural functions with
$p(n)>n$. Order them by pointwise comparison at **positive** inputs
only. Let $X_{j+1}$ consist of total operations on $X_j$ satisfying
$t(a)\ge a$ for every $a$, ordered pointwise on $X_j$. We need no
assumption comparing $t(a)$ with $t(b)$ at different arguments.

For any increasing chain $r_i$ in $X_j$, its diagonal belongs to
$X_j$ and dominates both $r_0$ and $r_1$. At order zero,

$$
  r_n(n)<r_n(n+1)\le r_{n+1}(n+1).
$$

The second comparison is at a positive argument even when $n=0$.
At every positive $n$ both rows zero and one are available below
row $n$. At the next order, apply all rows to the same object $a$.
Their diagonal dominates $r_0(a)\ge a$ and $r_1(a)$ by induction.
This gives exactly the two required conclusions.

* $P_j$ belongs to $X_{j+2}$. The orbit $t^i(a)$ is increasing
  and the diagonal dominates its first iterate $t(a)$.
* For any such family, $C(P,k,j)$ belongs to $X_{j+2}$ and increases
  weakly with $k$. At height zero the identity is least. For the
  induction step compare the two shorter towers at $j+1$ on the same
  argument $P_j$.
* Therefore $\mathcal T(P)_j$ belongs to $X_{j+2}$ as well. This
  argument repeats for every family index $m$.

For $p\in X_0$ the record at zero is $1+p(0)$. At $n+1$ its previous
value $1+p(n)$ is at most $p(n+1)$, giving $1+p(n+1)$. The direct
constructor can therefore start with $q(x)=1+p(x)$. Each fork
$B(q)(x)=1+q^{q(x)}(q(x))$ is strictly increasing and dominates
$q$ everywhere. Increasing the argument increases the starting
value and can only add calls of an advancing function.
The full constructor $1+B^{x+1}(q)(x)$ is strictly increasing
by the same adjacent-input argument and dominates $p$.
Both constructors thus agree on $X_0$ and belong to $X_1$.

All the higher operations are extensional on these domains.
Consequently `directTower m k n` gives the same answer as
`towerClock m k n` and `directNested` agrees with `nestedClock`.
The weaker order at positive inputs is essential to this proof.
A diagonal can select row zero at zero, even when row one there is
much larger.

## Boundary and reproduction

The variable order theorem quantifies over $j$ in $R_j$. The final
construction also quantifies over transformations of families, but
always at one fixed function order over families. The [Veblen
clock](VEBLEN-CLOCK.md) represents the family condition itself as
a relation and runs arbitrary-order towers over whole families.
It reaches a benchmark of index $\varphi_\omega(0)$ by using an
iterator from the next layer to count steps of the current one.
A [reusable limit](VEBLEN-CLOCK.md#a-limit-we-can-use-again) keeps
the components synchronised and takes the next diagonal to
$\varphi_{\omega^2}(0)$.

The Shared files check the numerical results without an assumption
of Markov's principle. The separate Base file imports the soundness
proof for the selected fragment. Its ticket theorem covers
`towerClock`, hence `epsilonClock` and `nestedClock`. The later
`familyClock` has the Shared comparison and compilation theorem.
The direct clock has a local PX optimization theorem and an external
argument for its use throughout the towers.

```sh
cabal run -v0 prover-exp -- theories/Shared/BusyBeaver/reflectionfamily.px
cabal run -v0 prover-exp -- theories/Shared/BusyBeaver/reflectiondirect.px
cabal run -v0 prover-exp -- theories/Base/BusyBeaver/certifiedtower.px
```
