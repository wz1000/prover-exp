# Markov's principle in PX

Suppose a computation cannot fail to return a specified value. Can we exhibit the depth at which it returns? There are three different questions about that inference.

| Question | Result | Evidence |
| --- | --- | --- |
| Can the base rules prove the implication uniformly? | The two-world argument gives independence, even with all the current type equations. A rule acting on closed proofs behaves differently. | [Countermodel](MARKOV-MODEL.md), on paper in classical mathematics |
| Can we justify consistency of the extension constructively? | Yes, for the full Agda transcription at every level. We also recover ordinary witnesses for a specified class of conclusions, including calls of proved total sequences. | [Safe Agda](../agda/Markov/Kernel/Results.agda) |
| Does the extension increase proof-theoretic strength? | The fresh-predicate induction test still gives ε₀. Closed positive theorems are preserved. There is a proof transformation for the evaluation fragment. General syntactic Π₂ conservation with type folds remains open here. | [Agda ordinal argument](../agda/Markov/Ordinals/MarkovBounds.agda) and [separate conservation arguments](MARKOV-CONSERVATION.md) |

The [kernel extension](MARKOV-KERNEL.md) supplies the fixed-result axiom by default. Base PX (`--no-markov`) can still study the extension by taking that formula as a hypothesis. The [discharge theorem](../agda/Markov/Kernel/Discharge.agda) translates a closed extended derivation of A to a base derivation of `markovNil() → A`. The Agda proofs apply to the transcribed rules and checker. The Haskell kernel checks the PX scripts independently.

## How much search is covered?

Let `B = Nat → Nat` at level 0, and write `W(c,v)` for `∃n ∈ Nat. Eval n Nil c v`. The following four principles imply one another by the [fifteen checked PX theorems](../examples/Conditional/Continuity/markov.px).

| Name | Instance to which double-negation elimination applies |
| --- | --- |
| `markovForEvaluation()` | `W(c,v)` for any code and specified value |
| `markovAtAnyDepth()` | `∃k. Eval k Nil c v`, with k any tree |
| `markovForHalting()` | `∃k v. Eval k Nil c v` |
| `markovForSequences()` | `∃n ∈ Nat. f(n) = 0` for any `f ∈ B` |

The [explicit diagonal example](DIAGONAL.md) checks a further simplification. It is enough to allow just the success value `Nil`, giving an axiom with one program argument.

Every tree depth can be raised to a numeral depth. To forget the value, run the computation in a `Let` and return `Nil`. To demand a specified value, compare the result with it and execute Ω on a mismatch. The wrapper halts precisely on a match.

For the sequence reduction, take the total program

```text
test(n) = if evalAt n [] c == Some v then 0 else 1.
```

A zero gives a successful run by correctness of the [bounded self-interpreter](../theories/Shared/Evaluation/deciding.px). For the reverse reduction, enumerate trees made from `S` and `Z`. Interpret the length of the right spine of each candidate as a natural. Every trial terminates, and each numeral occurs as a candidate encoding itself. If some zero exists, the [search theorem](../theories/Shared/Search/search.px) supplies a successful candidate. The code `verifiedSearch(f)` tests that candidate again. Consequently even the reverse implication, from an evaluation of the search to a genuine zero, needs no assumption that the enumerator is infallible.

This is Markov's principle for **program-represented tests**. It applies to any decidable predicate for which we supply a total PX characteristic program and prove the specification. The stronger Agda parameter `Continuity.Markov` ranges over arbitrary decidable predicates on Agda naturals. There is no identification of the two domains here.

For the constant-one function, the search never succeeds and we can refute its success. For a general sequence we need evidence that assuming there is no zero leads to absurdity. The principle supplies neither that evidence nor a decision of halting.

## Why a rule on proofs can work when the implication fails

At a standard root world, some particular finite code c has no successful run. A larger world agrees on every **fixed finite depth**, yet contains a nonstandard witness to `W(c,Nil)`. At the root nobody can establish `¬W`, even in the future, so `¬¬W` holds there. There is still no finite witness at the root. The [construction of the two worlds](MARKOV-MODEL.md) includes the details for induction, evaluation, dependent families, identity, subsets, intersections and universes.

Now give Agda an actual closed derivation of `¬¬W`. The function `markov-rule` produces a witness in the ordinary model, without a Markov assumption. For closed c and v the finite run can in turn be reified by PX evaluation clauses. The distinction is between taking **a derivation with no open assumptions** as input and accepting **an arbitrary hypothetical proof** of `¬¬W` in PX. The latter must work at the root of the countermodel too.

## Constructive consistency and witness extraction

The ordinary Agda interpretation turns `∃n` into an actual witness. Its direct [soundness theorem for the extension](../agda/Conditional/Continuity/Continuity.agda) takes an external Markov parameter. To avoid that parameter, interpret a derivation once for **every possible final answer type R**. A proof can use intermediate results in a calculation that produces R. It need not be able to extract all its intermediate choices in advance.

### A small operation on evidence

[Cover.agda](../agda/Markov/Interpretation/Cover.agda) defines a plan and a type of paths through it. A path lists the replies to the requests made on that branch. A plan can finish immediately, return a final answer, ask for a successful evaluation, or compose two plans with the second depending on the first reply. An evaluation request must provide a function

```text
(Hit(c,v) → R) → R
Hit(c,v) = Σ n : ℕ. Evalᵣ (numeral n) Nil c v.
```

In words, the request already knows how to deliver R if told what to do with a successful run. No unrestricted oracle can be queried. There is one path through an immediate finish, no path after a final answer, and a path through a request is a genuine run.

Write `J_R A` for a plan together with a function taking any path through it to an A. Plan induction gives the following operations.

```text
pure    : A → J_R A
bind    : J_R A → (A → J_R B) → J_R B
run     : J_R A → (A → R) → R
abort   : R → J_R ⊥
```

With `R = ⊥` every plan has a path under double negation. In particular `J_⊥ ⊥ → ⊥`. With `R = A` the identity continuation extracts an A from `J_A A`. The choice of R is the reason the model proves more than consistency.

Why use plans when `(A → R) → R` already has the desired execution rule? The recursive evidence for type equality has to occur **strictly positively** in its definition. An arbitrary continuation uses A inside the domain of a function in another domain. The plan representation keeps A only in the codomain of `Path plan → A`. Plans mention actual evaluation derivations and R independently of the recursive type relations. Only the direction `J_R A → ((A → R) → R)` is needed in general.

### Interpreting the rules

The [formula semantics](../agda/Markov/Interpretation/Semantics.agda) keeps equality, actual evaluation, falsity, conjunction, disjunction and existential witnesses direct. For implication and universal quantification it uses

```text
⟪P → Q⟫ = ⟪P⟫ → J_R ⟪Q⟫
⟪∀x. P⟫ = (x : Tree) → J_R ⟪P⟫.
```

[Soundness](../agda/Markov/Interpretation/Soundness.agda) turns direct evidence for the hypotheses into `J_R` of the conclusion. Each elimination sequences the necessary plans. The induction rule recurses on the actual input tree. The [evaluation clauses](../agda/Markov/Interpretation/Evaluates.agda) check actual tree shapes and equality. If a negative premise conflicts with that check, it supplies `J_R ⊥`, which can be used in the computation.

For a successful evaluation proposition W, a translated double negation is a function `h : (W → J_R ⊥) → J_R ⊥`. To request a run with continuation `k : Hit → R`, pass h the function that converts a W to a hit, calls k and uses `abort` on the resulting answer. Run the resulting `J_R ⊥` by empty elimination. This supplies precisely the justification required by `ask`. [`recover` and `valid`](../agda/Markov/Interpretation/Consistency.agda) implement the argument for both depth conventions.

### The difficult part is type equality

Suppose `D` is a domain and `F` a family. At related inputs x and y, family equality used to give two actual calls and a proof that their outputs are equal types. Now it gives a **plan** for that evidence. Uniformly choosing a result from every plan would assume the very operation we are trying to account for.

Instead [`Fibre`](../agda/Markov/Interpretation/Types.agda) defines membership at a family result by asking for each possible path i through the family plan r for

```text
J_R (El (type evidence returned by r on i) u v).
```

For transport between plans, fix a path on the destination side and request a source path inside `J_R`. Determinism of application identifies the common fibre code. Transport in the smaller type now suffices. This is how `atˡ` and `atʳ` work. Symmetry and lifting preserve the plan and map its output, so the same path can be reused. The resulting partial equivalence relations and preservation across levels are proved in Agda.

The [typing equations](../agda/Markov/Interpretation/Typing.agda) also need the reverse direction. For example, a dependent pair contains evidence about its second component in a fibre. Unfolding needs an actual code for that fibre. `at-fibre` requests a path, obtains the code and the family application and turns the component evidence into ordinary membership **inside the plan**. Treating every unfold as a direct projection would lose this step.

### What comes back out

[Results.agda](../agda/Markov/Kernel/Results.agda) gives the precise boundary of the current transfer.

* `consistent` and `never-false` exclude a derivation and an accepted proof respectively of falsity from any of the three extra hypotheses. `kernel-consistent` handles proofs using the leaf directly. There is no excluded-middle, Markov or bounded-persistence parameter.
* `Positive` includes tree equality, evaluation, natural member equality at any level, falsity, conjunction, disjunction and existence. For such a goal choose its ordinary interpretation as R. The continuation reads the witnesses, yielding ordinary Agda evidence.
* `Goal` also permits leading universal quantifiers and implications from positive hypotheses. Specialize at an input or supply a premise **before** choosing the answer. A theorem `∀x. ∃y. P(x,y)` in this class therefore yields a function returning the witness and its evidence for each input.
* `Goal` separately permits equality in `Nat → Nat` both as a premise and as a conclusion. An ordinary sequence gives a plan that immediately performs its required calls. Conversely, for each related pair of numeral inputs choose the answer to be the two calls with numerically equal outputs. `total` specializes this to a proof of `f ∈ Nat → Nat` and returns a numeral and evaluation evidence on every numeral.
* `positive-sound` takes a derivation with the Markov hypothesis, `conditional` takes a proof of the corresponding implication, and `positive-checked` starts with the transcribed checker. `markov-rule` takes an assumption-free derivation of the double negation of a positive formula.

These results live in safe Agda. They do not imply that PX itself proves its consistency. Nor do they identify the strength of the weakest metatheory in which a consistency reduction can be carried out.

## What changes in proof-theoretic strength?

The implication itself adds a theorem according to the countermodel. It gives new ways to use hypotheses, for example the [positive continuity proof](CONTINUITY.md). It is a separate question whether it adds any new unconditional induction proofs or positive arithmetic theorems.

### The fresh-predicate test

[MarkovBounds.agda](../agda/Markov/Ordinals/MarkovBounds.agda) works with the same transfinite induction statement as [ExactEvaluation](../agda/Base/Ordinals/ExactEvaluation.agda). The predicate being inducted on is a free unary atom that the type and evaluation equations cannot define. The order is the program order on Cantor notations.

The upper-bound proof already embeds derivations in an infinitary **classical** calculus. In that calculus the three versions of the principle have derivations of height 10 and formula rank at most 7, independently of the interpretation of the atoms. Take an embedding of height h and cut rank r with the Markov hypothesis. Cut once against the small derivation and eliminate cuts. The explicit new height bound is

```text
tower (max 8 r) ((10 ⊕ h) ⊕ 1).
```

Here ⊕ is natural sum and `tower` iterates ordinal exponentiation as in [CutElimination](../agda/Shared/ProofTheory/CutElimination.agda). This stays below ε₀. The existing boundedness argument can now exclude a climb through the entire ε₀ order.

* `kernel-limit-evaluation` and `Full.kernel-limit` cover proofs with a direct `MarkovNil` leaf. The embedding inserts the height-10 derivation at every occurrence.
* `limit-evaluation` works constructively for the fragment with only evaluation folds. `consistent-evaluation` is also a check independent of the model with plans. The raw formula avoids any use of type predicates.
* `Full.limit` uses the earlier [excluded-middle parameter for the full embedding](../agda/Base/Levels/LevelDecided.agda). This parameter is used for the **ordinal** result. The full consistency and extraction theorems above have no such parameter.
* The lower witnesses for every fixed finite ω-tower already [check without MP](../agda/Base/Ordinals/ExactEvaluation.agda). The supremum on this test therefore stays ε₀.

The cut discharges the assumption **after embedding**. Its output is a cut-free infinitary proof. This explains why it does not yield a PX derivation of the principle, or a finitary translation for arbitrary conclusions. It gives no upper bound for [induction over represented type families](METATHEORY.md), where the existing lower results already extend much further.

### Conservation

For closed positive statements, a finite witness can be reified by PX introduction and evaluation clauses. For the evaluation fragment one can also translate whole proofs of universally quantified positive statements using an answer formula. The [details and limitations](MARKOV-CONSERVATION.md) are arguments on paper. In full PX the Agda theorem establishes ordinary semantic truth for the stated goals. The further claim that every such uniform theorem has an ordinary PX proof is open here.

## What this changes for continuity

The positive coordinate theorem quantifies over `F ∈ B → B` and asks for one bound n **before** quantifying over every competing `g ∈ B`. The current extraction theorem cannot be applied to this formula. There are two distinct obstacles.

1. To import an arbitrary ordinary F one would have to show it acts correctly on **all** sequences in the model for a fixed R. A sequence there may request answers on individual calls. The conversion to an ordinary total sequence uses interpretations for **every** R.
2. For the proposed bound n, the statement that n works for all g is a universal inside the witness. Extracting a bound separately after being handed each g would allow n to depend on g. That would be a different theorem.

The [worked example](DIAGONAL.md) names the particular search program and fixed point in the [diagonal construction](../examples/Conditional/Continuity/continuitycore.px) by explicit tree terms. In the original theorem the diagonal d is existentially hidden together with its specification. Merely projecting a depth for **some** d from one interpretation gives no guarantee it is the d whose specification was obtained in another.

With d fixed by code, [the new PX proof](../examples/Conditional/Continuity/diagonal.px) splits the argument into two statements.

1. From the membership proof for F, a sequence f and a coordinate j, prove under MP that the actual answer a and a successful depth n for this specific diagonal exist. After inlining the code, the witness part uses evaluation, natural membership and existence. This fits `Goal` with a sequence premise. Determinism identifies a across interpretations.
2. Without MP prove that **any** such run on that d gives a modulus. Use ordinary soundness on this implication. Apply it to the extracted run.

The Haskell kernel checks both PX statements and a specialization of the first to the identity functional. For the constructive external result for provably typed F, the remaining step is to reconstruct or import the derivations into Agda and apply the two interpretations to the common code. Neither nonderivability of MP nor the new consistency theorem settles whether the unrestricted positive continuity statement follows in base PX.

## Rechecking

```sh
cabal run -v0 prover-exp -- --statements examples/Conditional/Continuity/markov.px
cabal run -v0 prover-exp -- examples/Conditional/Continuity/diagonal.px
cd agda
agda --library-file=../vendor/libraries Everything.agda
```
