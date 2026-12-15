# How fast can PX grow by reading its own proofs?

[Strict progression](../theories/Base/BusyBeaver/progression.px) ·
[Limit program](../theories/Base/BusyBeaver/limit.px) ·
[Growth proof](../theories/Shared/BusyBeaver/growth.px) ·
[Other bounds](BUSY-BEAVER.md)

**PX can generate an infinite sequence of strictly stronger proof
systems, one finite stage at a time, and prove their combined program
total.** The starting system is the evaluation fragment of PX. The
checker stays fixed. At each step a PX program writes one additional
hypothesis, and the ambient PX theory proves that hypothesis true.
A single internal proof works for every finite index.

The combined program has two jobs. On proof tickets it diagonalizes, so
no finite stage certifies its totality. On a numeral $n$ it generates
a tower of programs. The first budget it computes is at least $f_n(n)$.
Its final score is strictly greater than $f_{n+1}(n)$ even if the first
catalogue contains nothing useful. The more interesting bound is what
the *second* catalogue can contain.

These are proofs in PX, using base checking without Markov's principle.
The kernel is unchanged. The concrete size calculation below also uses
Haskell measurements. We have no sub-100-state binary implementation of
the proof search.

There are three indices worth keeping separate.

| Index | What changes | Status |
| --- | --- | --- |
| $k$ | Which predicate folds the checker permits | Totality reflection proved here at selector 0. The all-level version is conditional. |
| $i$ | How many true totality claims we have adjoined | One unconditional PX proof for every finite $i$, with the selector fixed at 0. |
| $j$ | How many times we generate a stronger family of trial programs | Unconditional for any starting family proved total, including the union over $i$. |

## A single step

The [base runner](../theories/Base/BusyBeaver/reflected.px) uses proof
packets. A packet $t=f::ps::d$ contains a PX closure, a table of proofs it can cite,
and a final proof. A packet qualifies at level $k$ when the real
[base checker](../self/check.px) accepts $[ps,d]$ from no assumptions
with precisely this conclusion

$$
 \forall x.\ \exists h\,y.\ \mathrm{Eval}\ h\ []\ (\mathrm{App}\ (\mathrm{Quote}\ f)\ (\mathrm{Quote}\ x))\ y
$$

and the [level selector](../self/firstorder.px) puts the whole bundle at
most at $k$. The order of the witnesses matters to the syntactic test.
The conclusion says the function returns on **all tree inputs**. Its
result can be any tree. A function specified only on numerals needs a
wrapper returning a default value outside that domain, with a proof for
the wrapper. Evaluation depth $h$ is existential and can depend on $x$.

At input $n$ and stock $u$ enumerate the atoms in $u$, then repeat $n$
times the operation which keeps every tree so far and adds every ordered
pair of them. Let $D_k(u,n)$ be one more than the largest of

* $n$ itself,
* the numerical results of calling each qualifying $f$ on $n$.

Malformed packets and rejected claims contribute zero. A non-numerical
result does not raise the maximum. There is no cutoff on the evaluation of
a qualified program. No semantic oracle appears in the executable code.

The driver executes code obtained as data. The
[small test](../examples/Shared/BusyBeaver/trial.px) proves the exact
claim for successor. [TheorySpec](../test/TheorySpec.hs) passes its encoded
proof bundle to the PX runner. At 3 the answer is 4. Reusing the same
certificate for a divergent closure gives zero. The race with both entries
and malformed data returns 5.

## What the proofs establish

Write $R(k)$ for **totality reflection**. Whenever a qualifying proof at
level $k$ asserts that $f$ is total, $f$ actually returns on every tree.
This asks only about the displayed sentence form. It does not postulate
a truth predicate for arbitrary formulas.

**A finite maximum.** For any returning trial program, PX proves the
maximum exists for every finite list, including a malformed list tail.
It proves strict dominance over its numerical input and every numerical
answer. This uses tree induction and determinism of evaluation. The
theorem applies even to closures and trees computed during the run.

**Eventual dominance at a fixed level.** Assume $R(k)$. Take a qualifying
packet over $u$ with $i$ forks. For every numeral $n\ge i$, PX proves
$D_k(u,n)$ returns and is greater than $f(n)$ whenever that is numerical.
The bound includes the proof and citations. The catalogue is indexed by
construction height. Fork count is a sufficient threshold for inclusion
and can be much larger than necessary. The catalogue is exhaustive and
allows duplicates. Its size makes literal evaluation impractical well
before the interesting inputs.

**A total function beyond the fragment.** Under the same $R(k)$, the
program `outgrow(k)` takes an arbitrary tree $x$, builds the catalogue
using the atoms of $x$ and its fork count, and runs the race on $x$.
Its output is always numerical. No packet at level $k$ certifies the
displayed totality claim for this program. If $ps,d$ did, take
$x=\text{outgrow}(k)::ps::d$. The catalogue contains $x$ by construction.
The race would produce a numeral strictly above the very same numeral.
This argument needs no fixed vocabulary and no assumption that a stream
can enumerate every atom in PX. It is an internal separation between the
fragment checked and the logic proving the fragment sound.

**The exact price of an unrestricted trial.** Drop the level cutoff.
The program `openTrial` checks a packet and, on success, evaluates its
closure. The following equivalence is proved internally.

$$
 \bigl(\forall t\,x.\ \exists y.\ \text{openTrial}(t::x)\downarrow y\bigr)
 \quad\Longleftrightarrow\quad
 \forall k.\ R(k).
$$

Forwards, run the trial on a licensed packet. Symbolic execution rules
out the fallback branch by determinism of the actual checker. Its return
therefore contains an evaluation of the certified closure. Backwards,
the checker always returns, and every accepted proof has some selected
level. Use that level's reflection exactly once. This equivalence concerns
**all individual trials**. Totality of a single chosen blank-tape seed
would be a weaker statement.

**Why the premise matters.** Under uniform reflection, `openDiagonal`
is a total numerical function on trees which has no accepted totality
proof at any level. It races just its input packet against itself.
The proof of this implication is internal. Discharging the premise
uniformly in the same sound system would give an accepted proof of the
claim it rules out, given the usual conversion of a proof into a closed
bundle of the displayed formula. Nothing here establishes full
self-soundness. Consistency alone does not justify calling a function
whose totality a theory asserts.

## How the program writes its next hypothesis

[The level-zero proof](../theories/Base/BusyBeaver/selected.px)
specializes
the [selector soundness theorem](../theories/Base/Reflection/selectorzero.px).
The selector examines the rules of the proof and its citations. At zero it
allows tree logic with induction and evaluation, including the evaluation
fold. The ambient theory can use types to interpret the formulas of this
fragment. In particular, PX proves **both directions** of

$$
 \mathrm{True}(\mathrm{Tot}(f)) \iff \forall x.\ f(x)\downarrow .
$$

$\mathrm{Tot}(f)$ is the exact formula above. The forward direction lets
the evaluator run a certified function. The reverse direction justifies
**adding the next hypothesis**. In the proof, the three bound variables are
looked up in the order $[y,h,x]$. This identifies the atom in the
interpreted formula with the actual evaluation of the quoted closure.

For a hypothesis $H$, let $T(H)$ accept a ticket $(f,ps,d)$ when the
level-zero checker certifies $H\Rightarrow\mathrm{Tot}(f)$ from no
assumptions. Let $G_H(t,x)$ run the program in an accepted ticket $t$
on $x$ and return zero on rejection. Start with $H_0=(\mathrm{Nil}=
\mathrm{Nil})$. There is an explicit proof transformation taking every
original level-zero certificate to one under $H_0$.

Define $s(x)=x$ for numerals and $s(x)=0$ otherwise. The
[progression](../theories/Base/BusyBeaver/progression.px) computes

$$
 B_H(x)=1+\max(s(x),s(G_H(x,x))), \qquad
 H_{i+1}=H_i\land\mathrm{Tot}(B_{H_i}).
$$

1. If $H$ is true and shaped correctly, every ticket selected under $H$
   runs. The driver terminates on every input, including bad tickets.
   Thus $B_H$ is total and the new conjunct is true.
2. If $T(H)$ certified $B_H$, take that very ticket as $x$. Its numerical
   answer would have to exceed itself. This rules out **every** such
   certificate, regardless of the proof table or the atoms it uses.
3. The next stage accepts $B_H$ by assuming the conjunction, projecting
   its right side and discharging the assumption. The PX program
   `newPacket` builds this very proof. Its three proof rules still carry
   a large formula.
4. The old proofs survive. The code constructs a proof of
   $(H\Rightarrow P)\Rightarrow((H\land Q)\Rightarrow P)$ and applies
   it to the old proof. This keeps the original proof under its original
   context, reuses its citation table and preserves the selected level.
   PX checks the transformation against `checkBase` and `selectLevel`.

`every_finite_stage_strictly_extends_the_last` proves strict inclusion of
the sets of certified **program totality claims**. This is a syntactic
result about specific programs. It does not show that each new program
computes a numerical function unavailable by any other algorithm.
In fact, on numeral inputs $B_H$ is just successor. Such inputs cannot
be tickets for callable closures. Its difficult behavior is on trees
that contain proofs.

The [execution tests](../test/TheorySpec.hs) feed the same generated
ticket to $T(H_0)$ and $T(H_1)$. On input 3 the former returns its
fallback 0 and the latter returns 4. The latter runs the new program.

## Crossing the first limit

A ticket for `omegaTrial` is `Nil :: i :: f :: ps :: d`. The program
computes $H_i$ from $i$ and calls $G_{H_i}$ on the rest. Any tree can
be supplied for $i$. The recursion follows the initial successor chain,
defaulting to stage zero at its end. PX proves totality of this single
driver and exact agreement with every licensed program. No call to
a truth predicate is needed at runtime.

Write $G_0$ for this union driver. The [limit program](../theories/Base/BusyBeaver/limit.px)
`omegaBeaver u` does the following.

* On a nonnumeral $x$, run the one-ticket diagonal
  $1+\max(s(x),s(G_0(x,x)))$.
* On a numeral $n$, run the generated family $G_{n+1}(u,n)$ described below.

The leading `Nil` ensures that each union ticket takes the first branch.
A certificate at **any** finite stage gives a ticket $x$ with which the
first branch contradicts itself. This proves that no finite stage can
certify the whole program. Termination of both branches is proved in
the ambient logic. The noncertification theorem needs no alphabet
assumption. By itself it says nothing about the numerical growth rate,
or about certificates for a version restricted to numerical inputs.

## Generating a faster family from a slower one

Let $L(u,x)$ be the catalogue at depth $x$ over the atoms of $u$.
For any total family $G$ of programs indexed by trees put

$$
 C_G(u,x)=1+\max\bigl(\{x\}\cup
    \{s(G(t,x)): t\in L(u,x)\}\bigr).
$$

The [promotion operation](../theories/Shared/BusyBeaver/generation.px)
produces a PX closure $G'$ with the same calling convention. At a
numerical argument $x$, first compute $r=C_G(u,x)$. Then compute
$G'(u,x)=C_G(u,-)^r(r)$. Each iteration sets the next search depth
**and** the argument supplied to every program. The closure defaults to
zero at a nonnumerical argument. The [race proof](../theories/Shared/BusyBeaver/race.px)
justifies all these calls from totality of $G$.

`generate j g` constructs $G_j$ from $G_0=g$ by $j$ promotions. The code
builds actual closures, each capturing the preceding family. Once $u$
itself fits at depth $n$, a promotion can call its predecessor with
the same stock. The proof uses this fact to transmit strict inequalities
back down the whole chain. For each fixed generation $i$ and row $t$ over
the stock, $G_{n+1}(u,n)$ eventually exceeds $G_i(t,n)$ whenever the latter
is numerical. A sufficient threshold is the maximum of $i$ and the two
fork counts of $u,t$.

Applying this to the union driver gives a numerical comparison. `omegaBeaver u` eventually beats the numerical
answers of **every program licensed at any finite stage with a ticket
over the stock**. In this comparison both programs receive the same $n$.
The threshold depends on the ticket. The proof never assumes that the
competitor is monotone.

## What a small seed actually reaches

The [growth proof](../theories/Shared/BusyBeaver/growth.px) uses the
project's convention $f_0(x)=x+1$ and $f_{j+1}(x)=f_j^x(x)$.
`a_small_seed_reaches_a_fast_growing_proof_budget` proves, for any total
starting family and every stock, with $r=C_{G_n}(u,n)$ and
$z=G_{n+1}(u,n)$,

$$
 r\ge f_n(n),\qquad z>f_{n+1}(n).
$$

If $u$ fits at depth $r$, then for every $t\in L(u,r)$ with a numerical
answer, $z>G_0(t,r)$. Here the comparison uses **$r$**, which may be much
larger than $n$. This is why a seed smaller than a single certificate
can still reach a very substantial proof search. Specialize the generic
theorem with `the_union_of_the_finite_stages_is_total` to get the bound for
the numerical branch of `omegaBeaver`.

Two details of the proof matter. Every stock offers at least one row,
even before it offers itself. If every challenge reaches $f_j$, the
first call starts the remaining $r$ iterations strictly ahead of $n$,
with at least $n$ iterations to spend. Strict increase of $f_j$ keeps
the lead. Thus promotion beats $f_{j+1}$, and a challenge over the new
family reaches at least that level. Separately, the second challenge
with the enlarged budget still beats the original rows by following the
stock through the intermediate generations. These are different inductions.

### Counting actual stages at input 4

This calculation uses the syntax of the executable and measured tree
heights. It is **external**. The theorems about totality, promotion and
the renewed budget above are internal. Here is a concrete closed PX
entry using the definitions in `limit.px`.

```text
def proofSeed = fun blank ->
  let stock = Nil :: 1 :: newPacket (axiomAt 0) in
  omegaBeaver stock 4
```

Let $P_i$ be the union ticket for the new claim at stage $i\ge1$,
namely `Nil :: i :: newPacket (axiomAt (i-1))` in mathematical shorthand.
The stock above is $P_1$. Its atoms are the alphabet of the search. Every $P_i$ uses only its atoms. The templates
are fixed, $H_0$ occurs in $P_1$, and the numeral 1 already contains both
numeral tags.

The [Haskell tests](../test/TheorySpec.hs) apply each template to a marker
leaf and measure both the overall height and the greatest depth of that
leaf. A leaf has height zero. The code wraps its argument without
inspecting it. Substitution of a tree of height $h$ therefore gives exact
heights.

| Expression | Height |
| --- | ---: |
| `extend H` | $\max(736,30+h)$ |
| `newPacket H` | $\max(745,39+h)$ |
| $H_i$ for $i\ge1$ | $736+30(i-1)$ |
| $P_i$ for $i\ge1$ | $747+30(i-1)$ |

$P_1$ has **20,277,344 forks and 86 distinct atoms**. The height is 747.
Nesting the new claim copies the old hypothesis both as a conjunct and
inside a closure. This roughly doubles the unshared tree size per stage.
The height grows linearly.

[The height proof](../theories/Shared/BusyBeaver/heights.px)
shows in PX that the catalogue contains every tree over the stock that
passes the recursive height test. The proof moves one round of pairing
from the beginning to the end of the iteration, so both subtrees can
use the full preceding round. `every_score_at_the_renewed_height_counts`
combines this result with the fast-growing bound. The fork-count bound
alone would give a much weaker estimate.

At $n=4$, $r\ge f_4(4)>747$. Thus the renewed budget covers every $P_i$
through

$$
 1+\left\lfloor\frac{r-747}{30}\right\rfloor .
$$

In particular the second challenge reaches a certified representative
of each of that many strict extensions. It also covers *every other*
ticket over this alphabet within the same height. The score exceeds
$f_5(4)$, and exceeds each numerical answer on $r$ from these tickets.
That last statement is valuable when we have an independently large
lower bound for a particular guest. Counting stages alone cannot give
such a bound. The diagonal witnesses themselves are easy on numerals.

For a second application, if $z$ is the first score then the next
renewed depth is at least $f_z(z)$. Such examples are specifications
backed by totality and lower bounds. The tests never try to materialize
one of these catalogues. Even without duplicates the number of trees
has recurrence $N_0=86,\ N_{j+1}=86+N_j^2$ for this stock.

## A different climb through all selector levels

The [program `climb u n`](../theories/Base/BusyBeaver/climb.px) uses
$C_u(n)=D_n(u,n)$. It computes $r=C_u(n)$,
then computes $C_u^r(r)$. Each call uses the **current** argument to
determine the proof fragment, the finite search and the argument passed
to every competitor. The first result also chooses the remaining number
of calls. The fixed finite iteration count is what makes the outer loop
well founded, although the calls themselves get harder.

PX proves that for every accepted packet over $u$, there is a threshold
beyond which both its construction and its selected level fit. This
threshold theorem is unconditional. Under $\forall k.\ R(k)$ the program
returns and eventually exceeds the output of every such certified numerical
function. The proof requires no monotonicity of the guest. The **first**
call beats $f(n)$ and all later calls exceed their own inputs.

`proofBeaver` in [unbounded](../theories/Base/BusyBeaver/unbounded.px)
uses the same feedback rule with no level filter. Its dominance theorem
has an explicit fork-count threshold. Both variants are executable even
when the proof of their totality has an undischarged premise.

## Can we erase the checker?

[Generator coverage](../theories/Base/BusyBeaver/generator.px) gives an
internal equivalence. For a fixed selector ceiling $k$ the following
statements imply one another.

* Totality reflection $R(k)$ holds.
* Some total PX family $G$ has a row computing each certified function,
  with exactly the same evaluations on all tree inputs.

The forward witness uses the actual proof checker. Conversely run the
representing row and transfer its result back to the certified function.
The equivalence imposes no size bound on the row or the generator. For
compression, the useful extra theorem is that a short row can replace
the entire ticket in the numerical bound. The challenge is to find a
small generator and exhibit the translation for a useful class of
certificates. Exact coverage of the entire fragment is stronger than the
one-sided numerical comparison needed for a single large finite score.

There is a hard constraint. The diagonal of a total generator is outside
its own rows. If it covers a fragment, that fragment cannot also certify
the diagonal's totality. This is precisely the gap exploited by the chain
above.

The [98-state regrowth machine](RANK-DESCENT.md#binary-representation)
generates a second Cantor program from a counter. Its high-level algorithm
has a closed PX termination proof and its table has differential tests.
Its ordinals stay below $\varepsilon_0$. It implements none of these
proof races.

A more compact tape program could build a *description* of $H_i$ as an
index and represent the three-rule certificate by projection from the
index. Shared subtrees can prevent repeated copies of $H_{i-1}$. To
preserve the theorem about actual proof search, one must still justify
the handling of arbitrary other proof steps, measure the decoding cost
and show which descriptions fit at the computed budget. A compiler
that retained only the projections would keep the easiest numerical
competitors in this progression.

## Making the new claims do more numerical work

The following variant is a proposal. The proofs above use the small
diagonal $B_H$. A stronger experiment would replace it with

$$
 B^+_{H,u}(x)=
 \begin{cases}
   C_{G_H}(u,x) & x\text{ is a numeral},\\
   B_H(x) & \text{otherwise}.
 \end{cases}
$$

Here $u$ is fixed when constructing the new hypothesis. A purported
certificate for this program is a nonnumeral, since its first field is
a closure. Feeding it back uses the same contradiction. The numerical
branch now eventually beats every $T(H)$-certified program with a ticket
over $u$, *before* we reach the limit. The race proof already gives the
numerical comparison. The remaining work is to rebuild the extension
proof with this closure and account for its extra syntax.

There is a useful way to test proposed compression schemes against this
variant. Supply the earlier diagonal by a fixed short instruction, and
prove it behaves as if the earlier ticket had been generated and checked.
Then count which **other** proof-derived competitors still have short
descriptions. A driver that only iterates its earlier diagonal may have a
small description, but would lose the comparison with arbitrary
certified programs. The comparison theorem is the reason to carry the
metatheory into the machine.

## Reproducing the checks

The files below check individual PX theorems. Loading the truth proof
is the expensive part. The test group shares imported proofs and can
run sequentially. The stage and limit tests use a local evaluation step
limit of 300 million because tree equality visits each node. This is a
test allowance. No kernel rule or evaluation semantics changed.

```sh
cabal run prover-exp -- theories/Shared/BusyBeaver/heights.px
cabal run prover-exp -- theories/Base/BusyBeaver/limit.px
cabal run prover-exp -- theories/Base/BusyBeaver/climb.px
cabal test spec --test-option=--num-threads=1 --test-option=-p \
  --test-option='/reflected beavers/||/generated certificate crosses/||/the limit runs/||/height cost/||(/BusyBeaver/&&(/selected.px/||/progression.px/||/limit.px/||/race.px/||/generation.px/||/BusyBeaver\/growth.px/||/heights.px/))'
```

The selector-zero proof suffices for the whole finite progression.
An attempted specialization of the initial reflection step at selector
four exceeded an 8.5 GiB heap allowance while loading dependencies.
There is no result here from that attempt.
