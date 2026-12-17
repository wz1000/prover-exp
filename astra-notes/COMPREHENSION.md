# A name for an entire sequence of inductive definitions

[The original arithmetic bound](SIGNED-MEMBERSHIP.md) · [The Gamma clock](GAMMA-CLOCK.md) · [The PX premise](../theories/Shared/Comprehension/classes.px) · [The Agda model](../agda/Shared/Comprehension/Model.agda)

Suppose we know how to prove that a program terminates by following
the edges of a graph down to a leaf. Now let the **existence of an
edge in the next graph** depend on whether a particular node of the
first graph was accessible. Either answer may enable the edge. Repeat
this at every finite stage. Can a single PX proof handle them all?

There is an experiment with one extra premise, `comprehension()`.
The [graph theorem](../theories/Shared/Comprehension/queries.px)
gives one program which builds one finite name $H$ for this whole
sequence. Membership of $(i,x)$ in $H$ says that $x$ is in the
accessible part at stage $i$. PX proves the defining equation and
induction at **every** numerical stage. The name can itself be a
parameter in a subsequent definition.

All prerequisites stay explicit. The kernel, evaluator, built-in
predicates and default theory are unchanged. A program builds syntax.
A proof can reason about its meaning. Even recognizing the positive
answers to arbitrary self-membership questions by halting is impossible.

## What is checked

| Result | Status |
| --- | --- |
| One projection gives least fixed points with induction over the named classes. Two nested projections give a single class collecting an $\omega$-sequence of them. | Internal PX implications. Neither proof uses classical logic or Markov. |
| Either answer to a previous accessibility question can select an arbitrary partial edge program. | Internal PX from `comprehension()`, which includes excluded middle for entries. No hypotheses on those programs. |
| The exact premise has a model. Accepted totality proofs with the premise give ordinary base-checker certificates at each input. | Safe Agda, with an explicit excluded-middle parameter. Covers both base and Markov bundles. |
| No monotone signed definition preserving separation can cover all the table's self-queries. | Internal PX. Applying this to the particular raw PX membership operator is a paper argument below. |
| Induction for named classes through every finite Veblen tower, including the class of terminating inputs. | [Internal PX](../theories/Shared/Comprehension/towers.px) under the original premise. |
| The uniform Gamma clock comparison. | [Internal PX](../theories/Shared/BusyBeaver/gammauniform.px) under a different, stratified premise, validated in [safe Agda](../agda/Shared/Comprehension/Relative.agda) with excluded middle. |
| Accessibility for the actual matrix program through the two-row seed. | [Internal PX](../theories/Shared/Comprehension/matrices.px) from the table equations and the [ordinary descent proof](../theories/Shared/Ordinals/twoseed.px). |
| Recursion through the three-row seed and totality at all nodes reached from it. | [Labelled forest induction](LABELLED-FORESTS.md) in PX under the original classical premise. |
| Encoding iterated hyperjumps, interpreting second-order arithmetic and separating arithmetic strength from ordinary PX. | Paper arguments. We have no checked translation of the second-order calculus or of the full matrix system. |

## One extra kind of quantification

Write $E(a,x)$ for `(a :: x) in t at 0`. The witness $t$ is a
type. Each tree $a$ names a class of objects. Different names can
have the same members. To denote the class defined by a formula
$p$ with class parameters $s$, use the finite tree

```text
classSection(d,p,s) = Class :: d :: p :: s
reads(t,d,p,x,s) = E(classSection(d,p,s), x).
```

The index $d$ selects a collection of equations. These indices are
ordinary trees, independent of the universe levels of PX. For an
arithmetic row, `arithmeticClasses(t,d)` specifies the following tests.

| Code | Meaning at object $x$ and stack $s$ |
| --- | --- |
| `Empty` | False |
| `Head` | Test $x$ in the first class on the stack |
| `Skip p` | Drop one class and test $p$ |
| `Pull f p` | Some run of the PX program $f$ on $x$ returns a $y$ satisfying $p$ |
| `If p q` | The truth of $p$ implies the truth of $q$ |
| `Objects p` | For every tree $y$, test $p$ at $y::x$ |

One more equation, `projectsClasses(t,d,e)`, says

$$
 R_d(\mathrm{Classes}\ p,x,s)
 \quad\longleftrightarrow\quad
 \forall a.\ R_e(p,x,a::s).
$$

Here $R$ abbreviates `reads`. A chain $d\to e\to r$ permits two
nested class quantifiers. The actual closed premise uses one arithmetic
row with $0\to0$. This admits **arbitrarily many** nestings. The
semantic definition descends to a smaller formula at every binder.
The table below summarizes sufficient hypotheses. Each row uses
the same table $E$ at every index, and the arithmetic tests are
available at the indices where they are used.

| Projection equations available | What can be formed |
| --- | --- |
| None | Preimages under partial programs, complements, object quantifiers |
| $d\to e$ | Least fixed point of one represented monotone operator |
| $d\to e\to r$ | One class of all finite stages of iterated inductive definitions |
| $0\to0$ | Arbitrary finite nesting of set quantifiers |

The additional clause `classicalTable` says that $t$ forms a type
and every $E(a,x)$ satisfies excluded middle. Already `Pull` applied
to the always-true test gives a class for the domain of any partial
program, so that clause implies excluded middle for halting in PX.

The key restriction is the separation of the two environments.
`Pull` receives the object. `Classes` puts the name on the *class*
stack, where `Head` can ask about membership. No instruction copies
a bound class name into an object slot. A caller may still pass any
particular finite tree to a program.

Why is this restriction essential? From any name $a$ PX builds a
name $b$ for its complement. If $E(a,x)$ meant $E(x,x)$ for every
$x$, substitution of $b$ would give $E(b,b)\leftrightarrow\neg E(b,b)$.
Even a program halting exactly on that diagonal would give such an
$a$ via `Pull`. Both contradictions are [checked](../theories/Shared/Comprehension/classes.px)
using the arithmetic clauses alone.

## From one fixed point to an infinite history

For a formula $p$ let $F(A)$ have name `classSection(e,p,A :: s)`.
The [first construction](../theories/Shared/Comprehension/least.px)
is the same intersection that occurs in the
[arithmetic upper bound](SIGNED-MEMBERSHIP.md#available-machinery),

$$
 L(x) \iff \forall A.\ (F(A)\subseteq A)\to A(x).
$$

If $F$ is monotone on named classes, $F(L)$ is contained in every
closed $A$. Thus $F(L)\subseteq L$, making $F(L)$ itself closed,
so $L\subseteq F(L)$. The class quantifier ranges over every
name, including the result $L$ and its image. Induction holds for
every **named** closed class. The [graph proof](../theories/Shared/Comprehension/graphs.px)
uses the domain of a partial program as that class. If termination
on all children of $x$ implies termination at $x$, the function
terminates on the accessible part.

For the next step, allow a test $P(A,i,x)$ to depend on a history
$A$. Require that agreement on rows below $i$ implies agreement of
the test at $i$. The dependence on those earlier answers can be
negative. [The history formula](../theories/Shared/Comprehension/history.px)
is short,

$$
 \begin{aligned}
 \mathrm{Good}(A,i)&\iff
    \forall j<i.\ \forall y.\ A(j,y)\leftrightarrow P(A,j,y),\\
 H(i,x)&\iff \forall A.\ \mathrm{Good}(A,i)\to P(A,i,x).
 \end{aligned}
$$

There is a possible trap. If no candidate is good, this declares
the whole row true. The proof avoids assuming the existence of
an infinite sequence.

1. Two candidates good up to $i$ agree below $i$. At each earlier
   row their agreement so far gives equal tests, and their equations
   give equal answers.
2. Assume $H$ itself is good up to $i$. Instantiating its defining
   universal with $H$ gives $H(i,x)\to P(H,i,x)$. Conversely,
   every good candidate agrees with $H$ below $i$ by step 1, so
   $P(H,i,x)$ implies $H(i,x)$.
3. Thus $H$ is good up to the next cut. The empty cut is automatic.
   Ordinary induction on numerical trees finishes the proof.

Now put a least fixed point inside $P$. For a rule $F_{i,A}(Y)$
assume monotonicity in the current approximation $Y$. Assume also
that histories agreeing below $i$ give the same **closed classes**
at $i$. This follows, for example, when the rule uses only earlier
rows of $A$. [The series theorem](../theories/Shared/Comprehension/series.px)
gives a single name satisfying

$$
 \boxed{H_i=\mu Y.\ F_{i,H}(Y)\qquad(i\in\mathbb N).}
$$

The inner projection forms the intersection of closed classes.
The outer one quantifies over proposed histories. The program
`buildStages` constructs that formula in a fixed number of groupings,
independent of the stage number. No countable choice or simultaneous
monotonicity in the whole history is required. A program producing a
different name for each input $i$ would leave open how to refer to all
the answers together.

### An edge that asks one question

[Graph series](../theories/Shared/Comprehension/graphseries.px)
takes $F_{i,H}(Y)(x)$ to mean that every child of $x$ in graph $i$
belongs to $Y$. [Queries](../theories/Shared/Comprehension/queries.px)
specializes this to two ordinary programs $u,v$. On a proposed edge
from $x$ to $y$, define $Q$ as follows.

* If $i=j+1$ and $y=z::w$, ask $H(j,z)$.
* Otherwise $Q$ is false, including the entire first stage.

The edge exists exactly when the selected program halts on $y::i::x$,
using $u$ for yes and $v$ for no. The proof checks this definition for
arbitrary trees. There is no callback from the evaluator into $H$.
In particular, the state of the next graph can depend on the
**inaccessibility** of an earlier node.

For a small example take $u$ to stop everywhere and $v$ to stop
nowhere. At zero there are no edges. All nodes are accessible.
At one every parent has every pair as a child, so the empty class is
closed and no node is accessible. At two all nodes are accessible
again. The alternation follows by induction from the checked rules.

## Which model validates the premise?

The answer matters because PX already has a [least model](SEMANTICS.md).
Agda checks a **different** interpretation of the same kernel rules.
Take the [self-returning intersection](../agda/Shared/Accessibility/Countermodels.agda)
$A$ over `Tree`. Its family always returns $A$. The membership equation
at $A$ reduces to the same relation again, so any partial equivalence
relation can be used as a seed there. In the least model $A$ is
unformed.

[Names](../agda/Shared/Comprehension/Names.agda) interprets a semantic
class as a Boolean predicate on trees. `Holds` recurses structurally
on the formula. Its class quantifier ranges over all such predicates.
The challenge is that the PX equation only quantifies over **finite
tree names**. The following argument is enough.

* `Class :: d :: p :: s` denotes the class of $x$ satisfying $p$
  under the interpretations of the names in $s$.
* `Counter :: p :: x :: s` denotes one counterexample to the
  universal claim at $p,x,s$ if there is one, and the empty class
  otherwise. The Agda parameter `(P : Set) → Dec P` supplies the
  witness in the positive case of the counterexample existence test.

If the formula holds at every name, it holds at this particular
name and therefore at every semantic class. Conversely, any universal
claim about all semantic classes holds at all names. The definitions
recurse on the smaller stack of names. This gives enough names for
these formulas without enumerating the powerset of the trees.
It also explains why there is no general algorithm for interpreting
a name.

[The model](../agda/Shared/Comprehension/Model.agda) assigns to $A$
the relation of equality restricted to pairs $a::x$ for which $x$
belongs to the denotation of $a$. Taking $t=A$ validates the exact
[exported premise](../agda/Shared/Agreement/Comprehension.agda).
[The tests](../test/TheorySpec.hs) compare its syntax to the premise
of both the halting theorem and the final graph theorem and replay
the PX proofs. The export tests agreement on this formula. The
Agda checker and the Haskell checker are still distinct implementations.

[Base](../agda/Base/Comprehension/Soundness.agda) and
[Markov](../agda/Markov/Comprehension/Soundness.agda) prove that a
closed checked bundle ending in `comprehension() → P` gives $P$ in
the seeded interpretation. In particular there is no such bundle for
falsehood, assuming the Agda parameter. For $P=\forall x.\ \exists v.\ f(x)\Downarrow v$,
[pointwise certification](../agda/Shared/Evaluation/Totality.agda)
recovers for each $x$ a proof of termination at $x$ accepted by the
ordinary **base** checker. This is an existence theorem with the same
classical parameter. It does not remove the premise from a uniform
proof of totality.

### Why ordinary PX cannot already supply this table

Here is a separate paper argument, independent of the comparison to
second-order arithmetic. It needs just **one** projection and classical
entries. Suppose such a $t$ existed in the original least model.

1. At level zero, the [raw signed step](../agda/Shared/Semantics/Signed/Raw.agda)
   is arithmetic in one predicate variable $Y$. Pack the sign, type,
   and two values into one object. Give malformed queries neither
   sign. Swap the two signs by a partial program $f$ on valid queries.
   There are no lower universe tables to supply.
2. Express this step as a formula of the arithmetic row. Tree equality,
   shape checks and numeral recognition are computable. An application
   with specified output is tested by a program that runs it and
   succeeds only on that output. Use `Pull` into the true test for
   these domains and `Pull` into `Head` for recursive queries. Object
   binders supply arbitrary trees. Classical implication and falsehood
   encode the remaining connectives. This is a finite translation of
   the step clauses. It does not need a program enumerating atoms.
3. Let $L$ be the intersection computed for this formula. It is closed,
   so the external least raw relation lies inside it, even if $L$ is
   least only among **named** classes. To exclude clashes say $B$
   and $C$ are separated if no $q\in B$ has $f(q)\in C$. The dual
   clauses preserve separation by the [signed argument](SIGNED-MEMBERSHIP.md#first-definition-raw-membership-with-signs).
   Taking $B$ to be the complement of the inverse image of $L$
   under $f$ now shows $B$ is closed and $L\subseteq B$.
4. On a formed $t$, [agreement](../agda/Shared/Semantics/Signed/Agreement.agda)
   gives a raw positive answer when $E(x,x)$ holds and a negative
   answer when it fails. Both kinds are included in $L$. Hence
   the preimage of $L$ under the program packing
   $(+,t,x::x,x::x)$ names the diagonal. Contradiction.

[Signed PX](../theories/Shared/Comprehension/signed.px) checks the
generic separation and contradiction from the operator hypotheses.
The specific compilation in step 2 and the connection of that
compilation to Agda's raw clauses remain on paper. This argument
excludes **every** possible witness in the original model, beyond the
observation that the chosen seed fails to form there. Together with
the seeded model it gives a relative independence argument for the
premise, for base PX and PX with Markov.

## Arithmetic strength

There are two ways to see why this goes beyond doing more work at
a fixed finite level. Both comparisons in this section are on paper.

### The graph operation implements iterated hyperjumps

Use the well-founded-tree version of the hyperjump $J(X)$. Its bits
say which primitive recursive trees relative to $X$ have no infinite
path. Taking the complement gives the equally common analytic
convention. See [Suzuki and Yokoyama, §2.3](https://arxiv.org/pdf/2402.07136#page=8)
for the connection with $\Pi^1_1$ comprehension and $\beta$-models.

Here is how two fixed programs in the graph theorem can encode the
whole operation.

1. Reserve a node $R(e)$ for the root of tree number $e$. A state
   holds $e$, a candidate finite path and a configuration of the
   primitive recursive oracle test for that path. Failures have no
   children. After success, branch over the next natural number and
   check the longer path. Include a test of the empty path.
2. Both programs accept ordinary transitions in exactly the same
   way. At a query for bit $k$, require the child to be
   $R(k)::w$, with $w$ the next configuration including the proposed
   reply. Only the program for the matching reply accepts that edge.
   Reject malformed transitions by getting stuck. The first row then
   uses the empty oracle. Every later row uses the previous root bits.
3. For fixed oracle answers each finite test terminates. An infinite
   run therefore passes through unboundedly many successful prefix
   tests, giving a path, and a path supplies a run. On these
   number-coded graphs accessibility agrees with absence of a path.
   The complement of a path's range is a closed class excluding its
   start. Conversely, from an inaccessible node choose the least
   numbered inaccessible child at each step. The equation gives such
   a child and arithmetic comprehension describes the finite prefixes
   of this deterministic choice.

Thus the root columns give $J(\varnothing),J^2(\varnothing),\ldots$
as sections of one class. In an arbitrary Henkin interpretation,
paths and jumps here are **relative to the sets of that interpretation**.
In the Agda construction the class-quantifier formula for the least
fixed point ranges semantically over all predicates. A formal reduction
still requires a PX presentation of the universal oracle tree test
and proofs of its transition and path properties.

### A direct interpretation of second-order arithmetic

There is also a route that does not need a universal graph. Interpret
two-sorted classical arithmetic in PX under the premise.

* Number variables range over unary numerals in the object environment.
  Guard number quantifiers by a numeral test. Equality, addition,
  multiplication and extraction of any fixed projection are ordinary
  programs, total on their intended inputs by tree induction.
  Test a computable predicate by pulling back the always-true
  class along a program that succeeds just on true instances.
* Set variables range over names. Interpret $n\in X_j$ by pulling
  back `Skip` repeated $j$ times followed by `Head` along the program
  computing $n$. Set equality, if used, is agreement on all numerals.
  Tree equality of the two names plays no role.
* Translate falsehood, implication, universal number and universal set
  quantification by the four corresponding tests. Numerical arguments
  travel on the object stack and set parameters on the class stack.
  Induction on each source formula gives its defining equivalence.
  To form $\{n\mid P(n,\vec m,\vec X)\}$, precompose its test with
  $n\mapsto n::\vec m$ and take the resulting `classSection` with stack
  $\vec X$. This gives an explicit comprehension witness.
* For classical proofs one can use the negative translation with
  $\bot,\to,\forall$ and double-negated atoms. Each translated
  formula is stable under double negation. If $E(a,n)\leftrightarrow P$
  for a translated $P$, then $\neg\neg E(a,n)\leftrightarrow P$ too.
  Thus even the excluded-middle clause can be omitted for this
  **negative** interpretation. It was used above to read the edges
  as ordinary classical alternatives. A negative translation does
  not in general give a PX witness for a positive existential.
* PX tree induction proves induction on numerals for the translated
  formulas, including formulas with the table parameter. A chain of
  $k$ projection edges suffices for comprehension with $k$ nested
  set binders. Finite blocks of same-kind set quantifiers can be
  combined by coding tagged columns, since arithmetic sections can
  both pack and project any finite tuple of sets.

The self-edge $0\to0$ thus covers every fixed comprehension instance
of full second-order arithmetic $Z_2$. Each instance uses finite
syntax. This is a proof-by-proof lower bound. It leaves open how much
more the single uniform table can express.

### A separating sentence

Write $T=\Pi^1_1\text{-}\mathrm{CA}_0$. A useful arithmetic target
is $\mathrm{Con}(T)$, the assertion that no natural number codes a
$T$-proof of contradiction. Even a chain permitting two nested
set binders suffices for the following argument. This uses arithmetic
rows at all three indices and the unrestricted PX induction schema.

Work first in classical second-order arithmetic. The relation
$Y=J(X)$ is expressible by requiring every bit to agree with the
universal well-foundedness test. Its two implications can be written
as a conjunction of a universal and an existential set condition,
with numerical quantifiers. For each $n$, induction gives a unique
finite sequence from $\varnothing$ through jump $n$. The predicate
that a bit occurs in row $n$ of some correct finite sequence is
$\Sigma^1_2$. To see the quantifier count, collect the existential
path witnesses for all negative bits into a single set. For each
ill-founded tree choose the leftmost path using its set of extendible
nodes, available uniformly by $\Pi^1_1$ comprehension. This avoids
any appeal to countable choice. The positive bits require one
universal set test. Comprehension now collects all the finite iterates.

Take the sets Turing reducible to some row. They admit a countable
code by enumerating row and program pairs, replacing nontotal or
non-Boolean programs by the empty set. This family is closed under
finite joins and relative computability. An oracle computable in
one row has its hyperjump computable in the next, by the usual
relativized tree reduction. Whenever an oracle tree has a path,
the next jump computes a path by the same least-child construction.
This is the standard [minimum $\beta$-model argument, Simpson I.5.4
and VII.1](https://sgslogic.net/t20/sosoa/chapter1.pdf#page=27).
The coded model gets analytic tests right relative to the ambient
universe, satisfies the comprehension axioms of $T$, and has the
ambient numbers. Satisfaction for this countable coded structure
is obtained by recursion on formula depth. The $\omega$-th Turing
jump relative to the model code suffices and is available by
$\Pi^1_1$ comprehension. Induction on proof
codes gives $\mathrm{Con}(T)$.

The negative translation preserves this universal assertion about
a primitive recursive proof test. If $T$ is consistent, Gödel's
second incompleteness theorem rules out a proof in $T$. Subject to
the [original arithmetic interpretation](SIGNED-MEMBERSHIP.md), it
also rules out a proof in ordinary PX, including its Markov version.
This is a strict arithmetic separation **on paper**. The PX files
do not contain a proof of $\mathrm{Con}(T)$. Nothing here establishes
a matching upper bound or the minimal number of projections.

## Consequences for the clocks

The [Gamma construction](GAMMA-CLOCK.md#one-proof-at-all-heights)
gives a way to see exactly which predicates we need. For the ordinary
table, PX can build a name for the accessible part of any order.
Its closure under Veblen terms is a theorem in the same table. The
class of inputs on which a program returns has a name too. This
suffices to justify recursion on each tower, uniformly in the height.

The clock's induction predicate says something stronger. The result
of a recursive call must preserve an entire family of relations on
programs. Its PX proof uses level-one type membership. To run the
same induction with this predicate we use
[`relativeComprehension()`](../theories/Shared/Comprehension/lower.px).
It asks for a type $t$ at level two satisfying the same arithmetic
and projection equations there, and for every program $f$ a name
$a$ such that

$$
 E_2(a,x)\quad\longleftrightarrow\quad
 \exists u.\ f(x)\Downarrow u\ \land\ \mathrm{Refl}\in_1 u.
$$

This covers partial programs and malformed results. The formula
does not require a decision procedure for the right side, excluded
middle for table entries, or any hypothesis about ordinals. It is
a different premise from the level-zero table. We have no derivation
of this naming principle from that table.

In the [relative model](../agda/Shared/Comprehension/Relative.agda)
the self-returning intersection first acquires its assigned PER at
level two. Below it, membership is definitionally identical to
ordinary membership. Agda checks this by reflexivity. So we can
interpret a name `Lower :: f` by the right side above **before**
we construct the new table. The [cumulativity proof](../agda/Shared/Semantics/Types.agda)
uses the fact that once active the assigned PER persists unchanged.
Allowing names for predicates on the table's own level would instead
admit the diagonal self-query described above.

The [export](../agda/Shared/Agreement/Relative.agda) is the antecedent
of the actual uniform clock theorem. The test also checks that the
all-tree wrapper proves exactly the corresponding totality implication.
Both soundness modules instantiate their bundle and pointwise theorems
as `Higher`. This verifies the model and a general certificate theorem
in Agda, with the same classical parameter. The concrete derivations
are checked and replayed by the Haskell PX kernel.

The [Lean comparison with BM4](https://github.com/apgoucher/z2_eq_bm4)
identifies the supremum of the recursive well-order types certified
by $Z_2$ with $\lim(\mathrm{BMS})$. Through the paper translation,
the extension can express the corresponding minimum principles on
**named** subsets of the numbers. This suggests a supply of proofs
cofinal at that scale. There is a difference between those
presentations and the particular descent program in
[the matrix experiment](MATRIX-PROGRESSION.md). Even an equality
of order types supplies no executable simulation on a specific input.

The [matrix class](../theories/Shared/Comprehension/matrices.px)
uses vertices $(i,z)$, with $z$ the raw matrix. A child $(n,w)$
records the numerical choice $n$ that produced $w$. The incoming
label $i$ has no effect on the next step. This makes edge recognition
one evaluation of `matrixStep`, with no search over copy counts.
Taking the universal quantifier over arrival labels and pulling back
along `forestMatrix` gives a named class on the forest order.
[Exact descent](MATRIX-PROGRESSION.md#reading-a-forest-as-one-row)
then puts every represented matrix in the accessible part.

The full limit belongs to this class exactly if every seed does.
The [labelled forest argument](LABELLED-FORESTS.md) uses the graph
history construction to handle the third seed. It obtains induction
over raw one- and two-row printouts of labelled forests, including
all positive staircases. At label $b$ the stage for the children
can refer to classes through $b$. Inserting a previously justified
copy is therefore a single permitted move for those children.
The [new sufficient premise](../theories/Shared/Comprehension/Grafts/thirdseed.px)
for the full limit is uniform accessibility at heights $n+4$ for
every numeral $n$. The table has not changed.

## Rechecking

```sh
cabal build -j1 --ghc-options=-rtsopts spec
"$(cabal list-bin spec)" --num-threads=1 -p '/class comprehension/' +RTS -M2000m -RTS
cd agda
agda --safe Everything.agda +RTS -M3400m -RTS
```
