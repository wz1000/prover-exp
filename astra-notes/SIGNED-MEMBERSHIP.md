# Interpreting PX with two positive inductive definitions per level

[Type semantics](SEMANTICS.md) · [Kernel equations](../src/Kernel/Definition.hs) · [Agda equations](../agda/Shared/Kernel/Definition.agda) · [Agda model](../agda/Shared/Semantics/Types.agda)

**Claim on paper.** Every arithmetic theorem of the mathematical PX rules, with or without Markov, translates to a theorem of $\Pi^1_1\text{-CA}_0$ under the ordinary coding of finite trees. This subsystem of second-order arithmetic permits the sets of natural numbers defined by universal set quantification over an arithmetic formula. The following gives a proof-by-proof interpretation. It supplies neither a uniform reflection theorem inside PX nor a verified translation of the Haskell implementation.

The idea is to compute partial answers to member questions before asking which type codes are valid. A negative fact is explicit evidence in a second relation. Absence of a positive fact is insufficient. Only after formation do we know every membership question at that type has exactly one answer in the classical model.

## Checked part of the argument

Agda checks the construction on trees and its agreement with the existing model. The second-order arithmetic coding and the strength comparison below are paper arguments.

| Step | Checked result | Assumption |
| --- | --- | --- |
| [Raw](../agda/Shared/Semantics/Signed/Raw.agda) | `Step` takes a signed table as a parameter. `least` places `Raw` inside every closed table. `clash` rules out opposing answers even on malformed inputs. | None |
| [Formation](../agda/Shared/Semantics/Signed/Formation.agda) | `Rule` consults the fixed raw table. `least-form` proves leastness. `Lower` builds the tower solely from the earlier signed levels. | None |
| [Agreement](../agda/Shared/Semantics/Signed/Agreement.agda) | Given agreement below, `decode` and `refute` turn answers at a formed code into evidence for and against membership in the original model. | None beyond the stated hypotheses |
| [Agreement](../agda/Shared/Semantics/Signed/Agreement.agda) | `encode`, `exclude`, `exhaustive` and `Towers.AtLevel` give the reverse implications, both directions of formation and agreement at every finite level. | Excluded middle for Agda's `Set` |
| [Formula semantics](../agda/Shared/Semantics/Signed/Model.agda), [base checker](../agda/Base/Consistency/Signed.agda), [Markov checker](../agda/Markov/Kernel/Signed.agda) | `agree` compares every formula under every valuation. Each `checked` theorem validates accepted sequents in the signed interpretation. | The same explicit parameter |

There are two separate uses of induction here. The definitions build the signed tables without a recursive appeal to the original model. The *comparison proof* inducts over the original model's formation evidence and transports its established equations. This explains why checking the comparison in Agda still leaves work to formalize the arithmetic interpretation.

The classical step is visible in a failed function test. From the failure of a universal condition we extract a particular related pair on which the condition fails. Conversely, to build a positive answer at each input pair we split on whether the domain relates it. A PX procedure that decides those questions would be a much stronger demand.

The [recursive intersection experiment](ACCESSIBILITY.md#what-the-signs-detect) gives a concrete case where raw answers are incomplete. For that class of types the characterizations of both signs are constructive.

## Available machinery

Number trees, finite sequences, environments, names and finite derivations. Use ordinary equality and the existence of a finite evaluation derivation for `Eval`. This is arithmetic. Last-rule inversion and joining finite derivations prove its equations. Induction on a run, comparing the corresponding premises of another, proves determinism across depth bounds. Use the same approach for evaluation in the [evaluation-only fragment](../self/firstorder.px).

For a monotone operator $F$ on sets of numbers given by an arithmetic formula with previously constructed sets as parameters, form

$$
L(z)\quad\Longleftrightarrow\quad
\forall X\,\big(F(X)\subseteq X\ \to\ z\in X\big).
$$

This is a [standard use of $\Pi^1_1$ comprehension](https://www.andrew.cmu.edu/user/avigad/Students/towsner.pdf#page=33). By monotonicity, $F(L)$ lies in every pre-fixed point, so $F(L)\subseteq L$. Then $F(L)$ itself is pre-fixed, giving the other inclusion. Induction on $L$ means proving closure of the subset of $L$ satisfying the desired property. All properties used below are arithmetical with set parameters. No sequence of iterates indexed by an external system of ordinal notations is needed.

## First definition, raw membership with signs

Fix a level. The lower universe interpretations are already available. Omit the `lower` disjuncts for now. Code queries by triples $(A,u,v)$ and a sign. The new set $P$ is the least fixed point of a positive operator $F$.

* At `Tree`, `Nat` and available `U i` put the intended relation in the positive part and its complement in the negative part. These are literal equality, equality of numeral codes, and the previously computed type equality $T_i$. The numeral relation satisfies the two natural-number clauses by immediate inversion.
* For a binder or identity, take the corresponding member formula with its outer `SameType A A` guard removed. Fix $A$ by its outer constructor. For the positive answer put this formula in negation normal form. For the negative answer do the same to its classical negation. In each, replace positive recursive membership literals by positive queries and negative ones by negative queries. A failed shape test on the values, as in `Sigma` or `Id`, therefore supports a negative answer.
* Give neither sign to an unrecognized outer type shape or an unavailable universe. Apply the shape test **outside** the dualization. This matters when a new universe becomes available later.

For example the positive function test at $A=\mathrm{Pi}(D,f)$ is

$$
\forall x,y.\ P^-(D,x,y)\ \lor\
\exists C,r,s.\ f(x)\Downarrow C\land u(x)\Downarrow r\land v(y)\Downarrow s\land P^+(C,r,s).
$$

The negative test has an existential pair with $P^+(D,x,y)$ and requires, for all $C,r,s$, that one of the three applications fails to have that stated value or $P^-(C,r,s)$ holds. The application statements are ordinary arithmetic, including when negated. Both tests are monotone in the set of signed answers.

**No clash.** Define $N$ to contain a query just when its opposite is absent from $P$. A formula on $N$ and its dual on $P$ cannot both hold. Induct on the formula. For a recursive literal this is the definition of $N$. For a conjunction against a disjunction use the selected disjunct, and for an existential against a universal use the given witness. It follows that $F(N)$ cannot contain a query opposite to one in $F(P)=P$. Hence $F(N)\subseteq N$. Leastness gives $P\subseteq N$, precisely disjointness of the signs.

Nothing here says the relation is decidable by a program. It may even lack both answers on an unformed code.

## Second definition, type equality

Freeze $P$. Define $T$ as the least fixed point of the type clauses, replacing each member test by $P^+$. Membership may occur in an antecedent, but it is now a fixed parameter. The recursive occurrences of $T$ are positive. The family clause has exactly the form

$$
\forall x,y.\ P^+(D,x,y)\ \to\
\exists C,C'.\ f(x)\Downarrow C\land g(y)\Downarrow C'\land T(C,C').
$$

Write $R_A(u,v)$ for $P^+(A,u,v)$. By induction on $T(A,B)$ prove together

1. $T(B,A)$.
2. At each of $A,B$ every value pair has a sign.
3. $R_A=R_B$ and this relation is symmetric and transitive, a partial equivalence relation (PER).

Ground types and previous universes have the properties by construction. For identity types, endpoint changes lie in the base PER union literal equality. That union is an equivalence relation and changing either endpoint along it preserves whether the endpoints are related. Only the pair of reflexivity witnesses can pass the member test.

Here are the details for binders. The domains already carry the same PER $R$ with exhaustive signs. At $x\,R\,y$, both $x\,R\,x$ and $y\,R\,y$ hold. Apply the family premise at all three pairs. Evaluation is deterministic. The induction hypotheses therefore identify the member PERs of the fibres at $f(x),g(x),f(y),g(y)$, with exhaustive signs. Swapping the arguments and using symmetry gives the reverse family test.

For sign exhaustiveness one must check which recursive queries actually matter. If the input pair is unrelated, the domain sign settles the guard. If related, all usable family results have the just-described exhaustive signs. In the negative universal test, any other candidate result fails an application equality by determinism. In particular a diverging candidate function at a required input makes the negative clause true, without a decision algorithm for divergence. Thus the two tests reduce classically to a proposition and its negation on these formed inputs.

* For `Pi` the two functions are compared at all related arguments in the common fibre PER. Symmetry swaps arguments. For transitivity compose the comparisons at $(x,y)$ and $(y,y)$ using determinism of the middle call.
* For `Isect` the same two values are tested in every required fibre. Intersections of PERs are PERs.
* For `Sigma` compose the first components in the base and the second components in the common fibre.
* For `Set` retain the base relation just on classes whose fibre has a self-related witness. Inhabitation is unchanged along a related pair.

All four descriptions are invariant under replacing a type by the compared type. This proves the simultaneous claims.

Now prove transitivity of $T$ by a second induction on $T(A,B)$ with an arbitrary third code $C$ and $T(B,C)$. The outer constructors match by inversion. In the binder case compose the domain comparisons. For $x\,R\,y$, compose $f(x)\sim g(x)$ from the first premise at $(x,x)$ with $g(x)\sim h(y)$ from the second at $(x,y)$. Use the induction hypothesis for the first comparison and determinism for $g(x)$. Identity endpoints compose in the base relation union equality. Together with symmetry this gives $T(A,A)$ and $T(B,B)$ for every related pair.

## Restoring the kernel clauses

Interpret actual member equality by

$$
M(A,u,v)\quad\Longleftrightarrow\quad T(A,A)\land R_A(u,v).
$$

In the type equations each use of raw membership has a base or domain type comparison in the same clause. Such a code is formed. In the member equations the outer type guard restores formation. A domain query is on a formed domain. A fibre query needs a related input, so the family condition provides a formed result and determinism identifies it. Exhaustiveness now converts a negative sign to ordinary negation in both directions. In particular replacing the positive raw relation by $M$ in a negative position loses nothing. These observations recover both fold and unfold, including the clauses with witnesses for `Set` and `Sigma`.

The signed operators increase with the level. Every older universe keeps its exact relation, and an unavailable one formerly supplied neither sign. Therefore both signs persist by leastness. On old formed codes they were exhaustive and disjoint, so no answer changes. Induct on old type equality to lift it to the next level. In the binder case the old domain has exactly the same members, so no new family premise is needed. This proves cumulativity of $T$ and agreement of $M$ on old formed types. The omitted `lower` disjuncts now add nothing. Levels with no predecessors can all use the base construction.

## Scope of the comparison

A finite proof mentions finitely many levels. Construct both sets at each required level up through the maximum. Type and member atoms translate to lookups in those sets. Arithmetic induction on codes with these sets as parameters validates the unrestricted tree induction rule. Ill-arity predicates without clauses can be empty. Successful primitive evaluator steps have finite derivations. The propositional and quantifier rules are valid classically, as is the additional premise `markovNil()` for the extension. This gives a translation of each fixed proof of an arithmetic conclusion.

It would be a separate result to construct a single tower of models for all levels *within* this weak upper theory, or to prove a matching lower bound. In particular this argument supplies no exact proof-theoretic ordinal. It also does not establish that adding Markov preserves all arithmetic theorems of full PX.

[Class comprehension](COMPREHENSION.md) tests an extra premise that
allows the fixed point construction itself to be iterated inside PX.
The [diagonal argument](COMPREHENSION.md#why-ordinary-px-cannot-already-supply-this-table)
explains why the original model cannot validate this premise.
