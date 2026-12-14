# A two-node countermodel for Markov's principle in PX

This is a mathematical argument in a classical metatheory, not a machine-checked result. Its target is the base (`withoutMP`) intuitionistic [rule relation](../agda/Shared/Kernel/Rules.agda) with the current [predicate equations](../agda/Shared/Kernel/Definition.agda), at all finite levels. The nontrivial step is extending a countermodel for arithmetic to the equations for type and member equality. In particular a naive restriction of the type relations of a nonstandard model to the standard trees need not work.

Write `W(c,v)` for `∃n. n ∈ Nat at 0 ∧ Eval n Nil c v` and `MP` for `∀c v. ¬¬W(c,v) → W(c,v)`. The construction below shows that there is even a **fixed pair of finite trees** for which the implication fails at the root. It does not compute which pair. The ordinary classical finite-tree model validates MP. Thus the claim is independence for the stated first-order rules.

## Choose a terminal world

Take a recursively enumerable classical first-order theory L in the PX signature. Include the following sentences, all true in the intended classical model.

* Include pair injectivity, disjointness of distinct atom constants and exclusion of a pair equal to any named atom. Include every first-order instance of structural induction with parameters, all the predicate equations at their specified arities and successful closed evaluator runs. Interpret other arities as empty.
* Include the full ground diagram for `Eval` and equality on finite trees, both positive and negative answers. This is effective because the depth is supplied. Include the analogous diagram for `Nat` membership.
* At each level include the partial equivalence relation laws for type equality and for the member relation of each type, formation from membership, invariance of the member relation under type equality, and agreement of membership at adjacent levels on types formed at the lower level. Include determinism of application across depths. These are uniform first-order sentences, one finite list per level. Their validity follows from the ordinary [type model](../agda/Shared/Semantics/Types.agda), [transport across levels](../agda/Shared/Semantics/Boundaries.lagda.md) and [evaluation](../agda/Shared/Evaluation/Evaluation.agda).
* Include the equations with the redundant lower disjunct removed as well. The standard model validates these by direct inversion of the [formation and membership witnesses](../agda/Shared/Semantics/Typing.agda). This ensures that a binder formed in N satisfies the family test **at its current level**, even if a particular proof of formation came from below. Similarly a member of a function type in N passes the pointwise test at that level.

The effective presentation is essential. The complete first-order theory of the standard model would decide all the sentences `W(c,v)`.

The set of finite pairs with a successful run is recursively enumerable and its complement is not. For the reduction from the [halting problem](https://plato.stanford.edu/entries/computability/), represent a machine configuration by a state and two finite lists of tape symbols with implicit blanks. A finite case tree implements its transition function. A recursive PX loop returns `Nil` at a final state and otherwise calls itself on the next configuration. Each step terminates, each recursive invocation consumes application depth and a finite halting run has a finite depth. Compiling a machine and its input this way is effective. Only the result `v = Nil` is needed.

If L proved every true standard failure `¬W(c,Nil)` for these machines, enumerating its proofs would enumerate nonhalting. Soundness in the standard model excludes false failures. So for some standard nonhalting program `c`, L does not prove `¬W(c,Nil)`. By [classical first-order completeness](https://plato.stanford.edu/entries/modeltheory-fo/) take a model N of L with `W(c,Nil)`. Its successful depth cannot be a standard numeral.

Finite trees embed in N by interpretation of their closed terms. We identify them with their images. This inclusion deliberately fails to be elementary.

## Put a standard root below N

Use [intuitionistic Kripke semantics](https://plato.stanford.edu/entries/logic-intuitionistic/) with two nodes. At the root R the domain consists of exactly the ordinary finite trees. At the leaf use N. An existential at R needs a witness in R. A universal or an implication at R must also pass the test at N. In particular an assertion `∀x y. D(x,y) → C(x,y)` must hold for current inputs satisfying D here and all inputs satisfying D at the leaf.

Use literal equality and actual bounded evaluation at R. Equality is decidable and persistent. The evaluation equations hold because their successful witnesses lie in finite trees, with inequalities and the non-pair condition absolute on those trees. For example the formula saying a named atom is not a pair remains true even when its quantifiers see the larger domain. The ordinary structural induction argument works for the property “R forces the motive at this finite tree”. The future part of induction follows in N from its induction instances, even with parameters. No induction on the external structure of a nonstandard tree is being assumed.

It remains to define persistent root interpretations of `SameType` and `SameMember` that satisfy **both** directions of every equation.

## Build the type relations at R

Work upwards in the levels. For a given level let `T` be a partial equivalence relation on the root codes and let `E_A` be a partial equivalence relation on root values for each formed code `A`. Formed means `T(A,A)`. Related codes must have identical member relations. Require all type and member facts to persist to N. A table extends another if it preserves all old type pairs and leaves the member relation of every already formed code **exactly unchanged**.

Start at the empty table. Take unions of chains at limits. The following successor operation uses the old table for dependencies. For the moment omit the redundant `lower` disjunct.

* Enter `Nat` and `Tree` with their usual relations. Enter each available `U i` with the already completed root type equality at level `i`.
* Compare identity codes using old type equality on their bases and the old member relation or literal equality on corresponding endpoints. Their only possible member pair is `(Refl,Refl)`, admitted when the old base relation relates the endpoints.
* Compare two binders of the same kind with domains `D,D′` and families `F,G`. Require old `T(D,D′)`. For every old `E_D(x,y)`, require actual terminating root applications `F(x),G(y)` with old-related results. **Also require the complete family condition in N** at that level. This second test includes the nonstandard inputs.
* For a newly formed binder compute its member relation by the corresponding clause using old domain and fibre relations and actual root applications. For `Pi` and `Isect` also require the pointwise condition in N. This is exactly the future part of the universal implication. For `Sigma`, `Set` and `Id` the local witnesses already persist. Equivalently one may intersect every member relation with the corresponding leaf relation restricted to standard inputs, since the extra condition is automatic for the positive clauses.

In particular we do not declare a member at one stage and retract it when a domain grows. We wait for the **whole domain relation** before forming the binder. A family can compute a type larger than its own code, so structural recursion on that code would be inadequate.

### Verification of the construction

1. **Persistence.** Every entered type pair satisfies the leaf formation clause. For families the future test is explicit. For identities and ground types it follows from persistence of the old data. The same argument works for membership. Old lower-level type facts persist by induction on the levels.
2. **Type equivalence.** The identity endpoint comparison is the union of a partial equivalence relation with the diagonal, hence an equivalence relation. For binders symmetry exchanges the arguments. To compose `F ~ G` and `G ~ H` at `x ~ y` use `F(x) ~ G(x)` from `x ~ x` and `G(x) ~ H(y)`. Determinism identifies the middle value. The leaf test composes by the leaf laws. This also proves that each related code is related to itself.
3. **Member equivalence and transport.** For a formed binder, at every related pair the needed fibres are already formed and carry the same old relation. Thus swapping the two arguments, or using a third related argument, does not change the relation used for the output. For `Pi` compose the calls at `x,y` and `y,y`, identifying the common output by determinism. For `Isect` use pointwise intersection. For `Sigma` compose the first components and transport the second components within the common fibre. For `Set` existence of a witness in the fibre is invariant under changing to a related base element. For `Id` changing an endpoint by literal equality or by the base relation preserves whether the endpoints are related. These arguments give partial equivalence and equality of the member relations for related type codes. Intersecting with the leaf test preserves these laws by the extra sentences of L.
4. **Extension.** On coherent tables ordered as above the successor operation is monotone. If a smaller table already supports a binder comparison, the larger one has exactly the same members of its domain. Each test of a fibre uses a persistent type pair. Its member relation is also unchanged. All local and future conditions for a previously formed binder therefore give the same relation, in both directions. The other constructors follow directly. Starting from the empty table gives a chain. There are set-many ground pairs, so iteration reaches a fixed point. In the countable root each strict addition introduces a previously absent pair and the member relations are fixed when their code enters.
5. **Levels.** Compare the iteration for level `i` with the completed table for `i+1` by induction on the lower iteration. Each old universe has the same relation, and the domain and all needed fibres transfer by the induction hypothesis. For the future tests use cumulativity and agreement on old formed types in N. In particular, a leaf binder formed below has exactly the same leaf members above. This proves inclusion of old type pairs and equality of old member relations. Restoring the `lower` disjunct therefore changes neither fixed point. The levels with no predecessors can all use the base construction.

At the fixed point the local and future tests are exactly those of the unfolded formulas. For an existential followed by a universal the root first chooses its witnesses. A leaf disjunct by itself cannot supply a missing local existential. This is why the construction checks the actual clause shapes instead of merely importing the leaf predicates. The two-node structure validates the first-order reasoning rules, induction, primitive computation, folding and unfolding.

## Read the failed instance

At R, `W(c,Nil)` has no witness. At N it holds. Neither world forces its negation, so R forces `¬¬W(c,Nil)`. R therefore fails to force MP. The same argument works for an arbitrary tree depth, since every actual finite evaluation fits inside a numeral bound.

The two-node construction also works if additional effectively enumerable axioms are imposed **at the leaf** and they hold in the standard model. It is not a general theorem that arbitrary extra axioms hold at the root. New rules that refer directly to global semantic truth or impose a stronger induction principle would need a fresh check.

## What this distinguishes

* A fixed implication can fail in this model even though it is true of actual programs. The leaf's fictitious terminating depth cannot be used to run PX on a machine.
* There is no counterexample here to the **rule on closed proofs**. If PX proves `¬¬W(c,v)` for closed code and result, [the constructive Agda theorem](../agda/Markov/Kernel/Results.agda) gives a real successful run. A finite run yields a PX proof by the evaluation clauses. The argument uses a derivation with no open hypotheses. A proof of the implication must work under arbitrary hypotheses.
* Failure of MP does not imply failure of positive continuity. The diagonal proof establishes a sufficient condition. A different argument may need less.

There is also a useful strengthening. Add **any effectively enumerable collection** of true sentences of the form `∀x. P(x) → ∃y. Q(x,y)`, where P and Q use only equality, evaluation, natural membership, conjunction, disjunction, falsity and existence. Include them in L when choosing N. At the root each true positive premise is an actual finite fact, and the standard truth of the sentence gives finite witnesses to its conclusion. At N the sentence holds by construction. Hence the new axioms hold throughout, while MP still fails at R. This shows why collecting more and more true theorems of that shape cannot yield the uniform implication. It does not translate proofs that use MP back to proofs without it.
