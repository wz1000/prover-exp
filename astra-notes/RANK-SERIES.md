# Summing operations on Veblen ranks

[The previous clock](VEBLEN-CLOCK.md) ·
[The series theorem](../theories/Shared/BusyBeaver/familylimit.px) ·
[The executable clock](../theories/Shared/BusyBeaver/powerclock.px)

Think of a jump as instructions for transforming a whole family of
iterators. Its **length** is the number of Veblen ranks it advances.
The original jump has length one. The new PX operation `sumRanks`
accepts a program that supplies a block of instructions at each
numeral. It returns another block.

For example, repeat the one-step block to get a block of length
$\omega$. Repeat that block to get $\omega^2$. Now give `sumRanks`
the program that produces successive blocks of lengths

$$
  1,\ \omega,\ \omega^2,\ \omega^3,\ldots
$$

The result has length $\omega^\omega$. It can be applied to a
builder, followed by another jump, or supplied as an element of
another series. The caller decides which.

There are two distinct results here.

* **In PX**, any program yielding a valid extension at every numeral
  gives another valid extension. The clock built from any such
  extension terminates, strictly beats the corresponding benchmark,
  and returns the same number as the exhaustive search. These
  statements also hold after any finite number of further jumps.
* **Externally**, we can assign lengths to the particular operations
  generated from the ordinary jump by well-founded sums. For the
  power clock below the benchmark index is
  $\varphi_{\Theta}(0)$ with $\Theta=\omega^{\omega^{\omega^\omega}}$.
  The equations below specify which sequences to use at limits.

## What an extension must supply

The previous construction used a [builder](VEBLEN-CLOCK.md#a-construction-that-returns-another-construction)
$B$. Given a space $X$ with a diagonal, it constructs $B(X)$ with
a seed, a step and a projection that turns an element of $B(X)$
into an iterator on $X$. A proof that a program sends builders to
builders suffices for ordinary finite iteration.

For a countable sum we also need to move between the spaces.
The [PX interface](../theories/Shared/BusyBeaver/familyextension.px)
packages three programs as `link :: push :: wide`.

| Field | Action |
| --- | --- |
| `link` | Transform the generator of the relation on the space. |
| `push` | Supply a builder with the new step. |
| `wide` | Supply a builder carrying the old step on the larger space. |

`rankExtension` requires both builder operations to use the **same**
`link`. The two steps can therefore be used on the same related
inputs. The `readsBottom` condition says that component zero of
three related objects in the new space yields three related objects
in the old space. The projection is thus fixed by the representation.
The evaluator carries the `link` closure in the triple. Only the
proof needs to run it to generate the relations.

This contract expresses closure and successful computation. It
allows operations with no ordinal meaning. The interpretation of
`wide` as preserving an exact notation is an additional invariant
of the constructors we use.

## How the sum runs

Given a sequence of extensions $e_0,e_1,\ldots$, set $B_0=B$ and
$B_{i+1}=e_i.\mathrm{push}(B_i)$. The new space is

$$
  \prod_{i\ge0} B_i(X).
$$

The seed and diagonal act componentwise. The projection reads the
first component and uses the original builder's projection. This
also gives the required `readsBottom` property for the sum.

Suppose we have asked for row two. We use the step after the
prefix $e_0,e_1$. The question is how that step can act on a
product containing all the other spaces as well.

| Output component | What happens in row two |
| --- | --- |
| 0 | Read component zero twice from the answer at 2. |
| 1 | Read component zero once from the answer at 2. |
| 2 | Apply the step of $B_2$ to the input at 2. |
| 3 | Apply the step of $e_2.\mathrm{wide}(B_2)$ to the input at 3. |
| 4 | Use $e_3.\mathrm{wide}$ on that builder, then act on the input at 4. |

The [program](../theories/Shared/BusyBeaver/synchronised.px) drops
one operation and one component together, recursively processes the
remaining row, then restores one component. At row zero it uses the
pointwise lifts down the entire remaining sequence. The proof is
ordinary induction on the row number. The index of the requested
component can vary independently.

The full sum takes the diagonal of these rows. Its own pointwise
lift uses only row zero. Both versions use the same product of
relations. This last fact is why the sum itself can be used in
another series.

## Why the lengths add in order

Use the [coherent representatives](VEBLEN-CLOCK.md#coherent-representatives)
of the previous clock. We say a builder is at rank $\tau$ if,
on these representatives, its step takes a notation of value
$\alpha\ge\omega$ to the least member of the range of
$\varphi_\tau$ strictly above $\alpha$. The initial rank is 1.
The [ordinary jump](VEBLEN-CLOCK.md#whole-blocks-of-jumps)
raises the rank by one. Its lift applies the previous step
componentwise, and its component zero represents the input notation.

Suppose the blocks have positive lengths $\delta_i$. The prefix
ranks are

$$
 \tau_0=\tau,\qquad \tau_{i+1}=\tau_i+\delta_i.
$$

Write $H_i$ for the exact notation operation of $B_i$.
The row calculation above shows that every component in row $i$
represents the same notation $H_i(a)$. Each restoration and each
pointwise lift preserves it. Consequently the sum has step

$$
 H(a)=\mathrm L(i\mapsto H_i(a)).
$$

Its own lift represents $H_0(a)$ everywhere. Only the step changes
when switching between the full operation and its lift. For the
ordinary jump the seed and diagonal are the same by construction.
For a sum they are assembled from the same prefix builders in
both cases. This proves the invariant required for subsequent sums,
including the choice of children at limit nodes.

Set $\lambda=\sup_i\tau_i$. For every $\gamma<\lambda$ a tail
of the sequence of answers is fixed by $\varphi_\gamma$, hence so is
its supremum. The first answer is already strictly above $|a|$.
Every common fixed point above $|a|$ bounds every answer by
minimality. The supremum is therefore the least member of the range
of $\varphi_\lambda$ above $|a|$. By continuity of ordinal addition
in its right argument,

$$
 \lambda=\tau+\sum_{i<\omega}\delta_i.
$$

The length of the sum is the ordered ordinal sum. In particular
repeating a block of length $\delta$ gives $\delta\cdot\omega$.

## Reusing the iterator twice

The [orbit program](../theories/Shared/BusyBeaver/diagonalspace.px)
already knows how to iterate a function and give the whole sequence
of answers to a diagonal $d$,

$$
 P_d(f)(x)=d(i\mapsto f^i(x)).
$$

Put $S=\texttt{sumRanks}$. The [new proof](../theories/Shared/BusyBeaver/rankorbit.px)
applies the same program at two types.

$$
 \begin{aligned}
 P(f)(x)&=S(i\mapsto f^i(x)),\\
 Q(g)(f)(x)&=S(i\mapsto (g^i(f))(x)).
 \end{aligned}
$$

Here $x$ is an extension, $f$ acts on extensions and $g$ acts
on such functions. $P$ is `omegaAt(sumRanks)`.
$Q$ is the same promotion with the diagonal passed under one
argument, `omegaAt(underDiag(sumRanks))`.

The difference is visible in the first few blocks. $P(f)$ supplies
$x,f(x),f(f(x)),\ldots$. In $Q(g)$ the argument $x$ stays fixed
while the functions applied to it are $f,g(f),g(g(f)),\ldots$.
PX proves the relevant closure condition for each use. A function
that preserves extensions gives a valid entire orbit. An operator
that preserves such functions gives a valid orbit when each
function is applied to the same extension.

The executable `powerRanks (j :: m :: k)` uses three finite loops.
In mathematical notation they are

$$
  g=Q^j(P),\qquad f=g^m(P(\mathrm{id})),\qquad
  v=f^k(\texttt{oneJump}).
$$

Here are some possible loop counts.

| $j$ | $m$ | $k$ | Length of $v$ |
| --- | --- | --- | --- |
| 0 | 0 | 0 | $1$ |
| 0 | 0 | $k$ | $\omega^k$ |
| 0 | 1 | 1 | $\omega^\omega$ |
| 0 | 2 | 1 | $\omega^{\omega^2}$ |
| 1 | 1 | 1 | $\omega^{\omega^\omega}$ |
| 2 | 1 | 1 | $\omega^{\omega^{\omega^2}}$ |

### Calculating all three loops

Write $M_\alpha$ for the length action
$\delta\mapsto\delta\cdot\omega^\alpha$ of a map of extensions.
These symbols describe ordinal values only. Different maps with
the same length action can have different finite behaviour.

First, $P(\mathrm{id})$ has action $M_1$ by constant repetition.
For $\alpha>0$, applying $P$ to a map with action $M_\alpha$
produces action $M_{\alpha\cdot\omega}$. The lengths being summed
are

$$
 \delta,\quad \delta\cdot\omega^\alpha,\quad
 \delta\cdot\omega^{\alpha\cdot 2},\quad\ldots
$$

Factor $\delta$ out on the left. The remaining powers have
strictly increasing exponents, so each new power absorbs the
preceding finite sum. Their supremum is
$\omega^{\alpha\cdot\omega}$.

Next let $N_\beta$ describe the operator action
$M_\alpha\mapsto M_{\alpha\cdot\omega^\beta}$ on positive
$\alpha$. The previous calculation gives $P$ action $N_1$.
If $g$ has action $N_\beta$ for $\beta>0$, the $i$th map in
$Q(g)(f)$ has action $M_{\alpha\cdot\omega^{\beta\cdot i}}$.
Again the exponents increase strictly. Summing their outputs gives
$Q(g)$ action $N_{\beta\cdot\omega}$.

It follows that $g$ has action $N_{\omega^j}$, $f$ has action
$M_{\omega^{\omega^j\cdot m}}$, and the length returned by the
three loops is

$$
 \boxed{\delta(j,m,k)=\omega^{\,\omega^{\,\omega^j\cdot m}\cdot k}.}
$$

The clock starts at rank 1, applies this block, then allows $l$
further ordinary jumps. Its benchmark index at the seed is
$\varphi_{1+\delta(j,m,k)+l}(0)$. At $k=0$ the length is one
and the initial 1 still matters.

## Two uses of the growing sequence

The [power clock](../theories/Shared/BusyBeaver/powerclock.px)
uses $j=n$, $m=k=1$, $l=0$. Let $v_j$ be this block at fixed $j$.
Its length is $\delta_j=\omega^{\omega^{\omega^j}}$.
If $a_j$ is the notation obtained by applying the step of
$v_j.\mathrm{push}(B)$ to $\omega$ for the initial builder $B$,
then $|a_j|=\varphi_{\delta_j}(0)$. The numerical diagonal uses

$$
 b=\mathrm L(j\mapsto a_j),\qquad
 |b|=\varphi_\Theta(0),\qquad
 \Theta=\sup_j\delta_j=\omega^{\omega^{\omega^\omega}}.
$$

This is the common fixed point argument again, now at $\Theta$.
With the [previous convention for $F$](VEBLEN-CLOCK.md#calculating-the-benchmark)
the result is

$$
 F_b(n)=\texttt{powerBound}(n)
 <\texttt{powerClock}(n)=\texttt{powerSearch}(n).
$$

PX proves termination and the last two comparisons. The first
identity uses the external notation calculation.

The [second use](../theories/Shared/BusyBeaver/powerlimit.px)
is `sumRanks powerSeries`, which takes the very same $v_j$ as
successive blocks and returns an extension of length
$\sum_j\delta_j=\Theta$. The program `afterPowers` applies it,
then executes $l$ further jumps. The resulting benchmark index is
$\varphi_{\Theta+l}(0)$. At $l=0$ the ordinal agrees with the
numerical diagonal. The two programs select their rows differently.

* `powerBound` uses a whole block $v_j$ in row $j$.
* The sum uses the prefix of length $j$, starting with the empty
  prefix in row zero.

Their first rows already differ, with indices
$\varphi_\omega(0)$ and $\varphi_1(0)$ respectively. No equality
of their numerical outputs follows just from equality of the limit
ordinals.

## A small experiment that detects the order of iteration

At input zero the compiled and exhaustive clocks both give 14
across many different ranks. Use the [path tests](../test/TheorySpec.hs)
to see the effect of changing the program. Give the builder a
diagonal that consumes a list of row numbers, defaulting to row one
when that list runs out. Each choice adds one to the output. Use
identity as both the constructor and the seed.

The initial step at $\omega$ counts two choices along the default
path. If the current step counts $c$, an ordinary jump changes the
count to $J(c)=1+2c$ by the [orbit calculation](VEBLEN-CLOCK.md#how-to-test-a-fast-growing-iterator).
Write $C_e(c)$ for the count after applying block $e$ to such a
step. For the generated blocks the default path always leaves one
successor. A sum starts with one choice and then follows its
selected prefix. With all later choices set to one,

$$
 \begin{aligned}
 \text{row one}&:\quad 1+C_{e_0}(c),\\
 \text{row two}&:\quad 1+C_{e_1}(C_{e_0}(c)).
 \end{aligned}
$$

For example, in a constant sum of ordinary jumps the second row
counts $1+J(J(2))=12$. In the growing sequence
$1,\omega,\omega^2,\ldots$ the second block contributes its own
extra choice, giving 13. Reading components zero through three
separately gives 13 each. This checks restoration below the selected
row and lifting above it.

| $j,m,k$ | Initial choices | Count |
| --- | --- | --- |
| $0,0,1$ | 2 | 12 |
| $0,1,1$ | 2 | 13 |
| $1,1,1$ | 2 | 15 |
| $2,1,1$ | 2 | 16 |
| $1,1,1$ | 2, 2 | 30 |
| $2,1,1$ | 2, 2 | 32 |
| $3,1,1$ | 2, 2 | 33 |

These are measurements of choices in the executable iterators.
They are independent of the ordinal interpretation.

For the sum of the whole growing sequence the default count is
seven. The next ordinary jump gives $1+2\cdot7=15$. Starting at
row two of the sum instead gives 16 in each of the first four
components.

## What is checked

The [Shared proof](../theories/Shared/BusyBeaver/powerclock.px)
works for every `rankExtension`, every finite number of extra jumps,
every numerical input and any related triple of seeds. The
[Base proof](../theories/Base/BusyBeaver/certifiedveblen.px)
eliminates a check of a successor proof under a true, well-formed
hypothesis and a valid level-zero license. The same argument
applies to each of the three clock families. The test supplies a
successor proof to the block of length $\omega^\omega$ followed
by one jump. At zero the result is 14 with the proof and 8 after
substituting `Nil` for it. These proofs use no Markov assumption or
new kernel rule.

The ordinal calculation above is external. It supplies neither a
proof-theoretic upper bound for PX nor a state count for a binary
Turing machine.

```sh
cabal run -v0 prover-exp -- theories/Shared/BusyBeaver/familylimit.px
cabal run -v0 prover-exp -- theories/Shared/BusyBeaver/rankorbit.px
cabal run -v0 prover-exp -- theories/Shared/BusyBeaver/powerlimit.px
cabal run -v0 prover-exp -- theories/Base/BusyBeaver/certifiedveblen.px
```

## What would make the next proof shorter

The code for $P$ and $Q$ already comes from one PX iterator.
Their closure proofs still repeat the induction on finite orbits
at each function type. The original promotion tower avoided this
duplication by [representing its relation as a type](VEBLEN-CLOCK.md#an-old-predicate-becomes-a-type).
Here `rankExtension` quantifies over arbitrary generators of
level-zero relations. An analogous representation would need to
handle that quantification.

A useful experiment would be to represent this one predicate at the
next universe level, prove its equivalence with the current formula,
and reuse the arbitrary-order promotion proof. A smaller alternative
would restrict the representation to operations generated by
`oneJump` and `sumRanks`. The question is whether that smaller class
has a uniform elimination rule strong enough for application to
arbitrary builders.
