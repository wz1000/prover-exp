# What can PX prove about PX?

[Language guide](../README.md) · [Results by file](RESULTS.md) · [Evaluation and PERs](SEMANTICS.md)

Three claims sound as though they might conflict. PX proves its own checker sound on increasingly large fragments. It constructs sentences that a fragment cannot settle. Its ordinal induction theorems also reach far beyond an ε₀ upper bound proved in Agda. The way to reconcile them is to track **which proofs**, **whose notion of truth**, and **which predicates** each theorem quantifies over.

The original proofs described here use `checkBase`. The [Markov extension](MARKOV-KERNEL.md) has a separate checker `checkMarkov`. It starts with one certified formula. [Truth of that formula](../theories/Conditional/Reflection/markovtruth.px) requires Markov in the reflecting theory, and lets the [same level argument](../examples/WithMarkov/Reflection/markovreflection.px) apply to the new checker.

## Soundness from one level up

Call the logic of trees with evaluation `E`. Write `Tₙ` for the fragment also allowing type and membership folds through `n`. A fold introduces a judgment from the disjunction of its defining clauses. Fragment tests inspect those introduction steps, including in the proofs supplied for citation. They need not prohibit every mention of a higher predicate. Such an atom can be interpreted as false when the fragment cannot introduce it. Unfolding from a false premise is then vacuously sound.

A proof checker answers a syntactic question about one input. A soundness theorem quantifies over all inputs. In schematic notation, with `b` a bundle consisting of a citation table and proof, the results are

| Assumption on `b` | If `check(b)` returns `Proved [] p` | Internal source |
| --- | --- | --- |
| `b` uses only `E` | `p` holds under every assignment in truth 0 | [firstorder](../theories/Base/Reflection/firstorder.px) |
| `b` uses at most `T₀` | `p` holds under every assignment in truth 1 | [firstorderhigh](../theories/Base/Reflection/firstorderhigh.px) |
| `b` uses at most `T₁` | `p` holds under every assignment in truth 2 | [firstordertwo](../theories/Base/Reflection/firstordertwo.px) |

For a nonempty hypothesis list, the underlying validity argument assumes its members are true under the assignment. It must also preserve validity of earlier table entries since a new proof can cite them. Taking `p = Bot` and no hypotheses yields the corresponding consistency theorems.

The mechanism is easier to see with modus ponens. Induction on an accepted `ImpE` node supplies truth of `P → Q` and of `P`. The [truth law for implication](../theories/Shared/Truth/tarski.px) allows us to apply the former to the latter and obtain truth of `Q`. For a universal introduction the assignment varies, so the argument must also prove that the hypotheses stay true when the fresh variable is changed. For `Fold` the crucial theorem says that the **formula actually produced by the clause generator** is true exactly when the corresponding semantic judgment holds. This last obligation changes with the level.

The truth program returns a **type**. Our logic then asks whether `Refl` is a member. This lets the program return a meaning for a quantified statement without deciding it. [The worked encoding](SEMANTICS.md#crossing-a-level) explains why a higher type can express even a failing lower membership judgment.

### What about a proof of the soundness theorem itself?

That proof is another tree. Its own type folds can put it outside the fragment it just justified. The same checker program can process both trees. What changes is the bound required to justify the result.

[`selectLevel`](../self/firstorder.px) scans the proof and table. It assigns zero to the evaluation fragment, requires `j+1` for a type or member fold at `j`, and combines requirements by maxima. An unused table entry with a level can increase the bound. Consider a bundle for which the selected value is 3. The [selection theorem](../theories/Base/Reflection/levels.px) still applies, but the [truth-2 theorem](../theories/Base/Reflection/selectortwo.px) has a premise that the bound is at most 2.

This leaves three very different potential achievements.

1. Generate and check a separate proof for each fixed level.
2. Produce proofs of a family of instances by a program and prove the program correct.
3. Prove one sentence asserting that no possible input to the unrestricted checker yields a contradiction.

A level selector produces a numeral. A proof selector would have to produce derivations. Static level indices also mean that rechecking one script at several numerals gives several proofs. See [the limits of iterating reflection](BOOTSTRAP.md#where-a-chain-has-to-stop).

Agda can look at the whole transcribed checker from outside. [`Consistency.checked`](../agda/Base/Consistency/Consistency.agda) proves validity at every level in its model, and `never-false` excludes an accepted empty-hypothesis proof of falsity. The semantic proof is constructive. It relies on Agda's ability to build the type model and on the definitions being faithful to the intended implementation. The [comparison with Haskell](RESULTS.md#how-closely-the-copies-track-one-another) identifies the remaining gap.

## The program that searches for its own refutation

A useful starting point is positive completeness. For the evaluation fragment and a given code tree `c`, [PX proves](../theories/Base/Incompleteness/reflecting.px)

```text
halts(c) ↔ there exists an E-proof of the sentence “c halts”.
```

A successful computation has a finite witness. The interpreter will find it given enough count. An `EvalRun` step and existential introductions give the proof. Conversely the soundness theorem tells us the proof's assertion is true. A proof of non-halting also entails actual non-halting. It is the existence of negative proofs for all negative cases that fails.

Here is the Gödel program, in words.

> Search for a proof that this very computation has no result. Halt upon finding one.

There is no circular data structure. A closure `r` receives a tree `x` and builds the syntax `App (Quote x) (Quote x)`. Apply `r` to itself. At that call the syntax just built is the syntax of the entire running computation. See [`refuter` and `goedel`](../theories/Base/Incompleteness/unprovable.px).

Fix a tree `w` and let `g = goedel(w)`. The search enumerates proof bundles over the atoms of `u = w :: g`.

* If `g` halts, it found an accepted proof of its own non-halting. Soundness gives non-halting, a contradiction. Hence `g` has no result.
* If a bundle over those atoms proves that `g` has no result, completeness of the search makes `g` halt. This contradicts the first conclusion.
* Any proof of halting in `E`, over any atoms, would imply that `g` halts. That too is impossible.

[`sentence.px`](../theories/Base/Incompleteness/sentence.px) packages all three conclusions, including the truth of the negative sentence. [A separate theorem](../theories/Base/Incompleteness/settling.px) rules out a single PX program finding proofs that settle every halting question, without requiring its output to use a specified stock. [The extended checker](../examples/WithMarkov/Incompleteness/markovincomplete.px) has both results under the Markov hypothesis. Its program searches a different proof relation, since candidates can cite the Markov axiom.

Why specify a stock? The evaluator can copy an atom it encountered but cannot turn a numeral into an arbitrary new text atom. [`Support.preserves`](../agda/Shared/Semantics/Boundaries.lagda.md) proves this invariant including the special closure tag. The program can change when the stock changes.

We can still exhibit **one fixed sentence** that no bundle in the fragment proves or refutes, even with arbitrary new names. Take `∀w. ¬halts(goedel(w))`. If a bundle proved this, instantiate it at a stock containing that bundle and the tags `AllE` and `Const`. The resulting proof of the instance uses only names in that stock. This contradicts the result for that stock. Truth and soundness exclude a refutation. See the [base theorem](../theories/Base/Incompleteness/unrestricted.px) and [Markov theorem](../examples/WithMarkov/Incompleteness/unrestricted.px).

[Proof search up to renaming](RENAMING.md#one-program-in-the-empty-environment) gives the stronger computational form. One can fix a single closed program `g` for both fragments by searching the larger one. [Base proofs still check with Markov](../theories/Markov/Checking/markovextension.px), even in the presence of repeated citation keys. The joint result uses Markov in the reflecting logic. Base PX can handle its own evaluation fragment separately. Any proof of `itLoops(g)` supplies the very names needed to encode a successful candidate, so `g` would halt. Soundness refutes the alleged proof. No stock restriction or freshness premise occurs in this direction.

To show that `g` actually has no result, we must reverse the argument. A successful search supplies numbers for the names. Turning those numbers back into a proof requires enough distinct atoms. [PX proves the converse](../theories/Shared/Search/packetcorrect.px) assuming every tree omits some atom. Then `g` cannot halt and soundness excludes every proof of halting too. [Safe Agda](../agda/Shared/Agreement/SpareAgreement.agda) verifies that precise premise for strings. The earlier universal sentence requires no such premise in PX.

## Turning a consistency proof into a forbidden proof

Let `bᵤ` search for a stock-`u` proof of `Bot` in `E`. The sentence `Con(u)` says that `bᵤ` has no result. Its truth is [already established](../theories/Base/Incompleteness/inconsistency.px). The issue is whether the searched fragment can itself establish this sentence.

Use the same `g` and a stock satisfying the conditions in [`secondincompleteness.px`](../theories/Base/Incompleteness/secondincompleteness.px). The crucial implication is

```text
halts(g) → halts(bᵤ)
```

If `g` halts, it has found a proof of its non-halting. Its successful run also gives a proof of its halting. The latter can be made using the permitted atoms and can be checked under the former's citation table. Join the proofs by implication elimination. The result proves `Bot`, so the contradiction search finds it.

Now suppose the required stock proof of the implication is available. A purported stock proof of `Con(u)` could be combined with it to derive `¬halts(g)` in the fragment, exactly the result the first argument excludes.

**What remains open is one change of representation.** The [step theorem](../theories/Base/Incompleteness/steps.px) has a checked PX derivation. The [candidate witness](../theories/Base/Incompleteness/stockedproof.px) quotes that derivation and its statement. To use this candidate in the [conditional theorem](../theories/Base/Incompleteness/accepted.px), PX still needs evidence of the closed claim `proves(Nil, theProof(), theStep())`. That means passing the fragment test and successfully replaying the quoted derivation. The source estimates about twelve million rules. Merely knowing that the checker is sound gives an implication from acceptance, with no way to infer acceptance from truth.

For the [Markov version](MARKOV-KERNEL.md#what-the-new-checker-cannot-prove), both searches use `checkMarkov`. Base PX proves the corresponding implication from the diagonal run to the contradiction search. The proof tree hypothesis uses `checkBase` with an empty citation list, so the implication can be used under any table built by the extended checker.

## Why two ordinal calculations coexist

For an order `<`, a property `P` is progressive if, at every `x`, knowing `P` at all predecessors suffices to establish `P(x)`. Transfinite induction is the implication

```text
(∀ x. (∀ y. y < x → P(y)) → P(x)) → ∀ x. P(x)
```

Restrict the quantifiers to the order's domain where appropriate. The key question is what we can use for `P`.

### Test one — a fresh predicate

The [Agda test](../agda/Base/Ordinals/UpperBound.agda) uses a unary atom. The syntax admits it but no primitive predicate has arity one. No correct fold or unfold defines it. The argument can vary its reading independently of the kernel's type and evaluation clauses.

Consider the sequence `1, ω, ω^ω, ω^(ω^ω), …`. Its supremum is `ε₀`. For the evaluation fragment, [`ExactEvaluation`](../agda/Base/Ordinals/ExactEvaluation.agda) constructs checked proofs for every fixed finite tower bound and rules out the corresponding induction along the full program order of type ε₀. The [pure first-order result](../agda/Base/Ordinals/Exact.agda) assumes the defining equations of the order. For evaluation those equations are themselves [proved within the fragment](../agda/Base/Programs/ProgramEquations.agda).

The upper bound translates finite proofs to infinitary ones below ω² with a finite bound on cut rank. Cuts are uses of intermediate formulas. Eliminating them increases the bound by iterated exponentiation, which remains below ε₀ for any finite rank. A further boundedness argument uses the freedom to vary the unary atom to exclude a proof reaching the entire order. A bound on proof height by itself would not imply that last step. [The same test with Markov's principle](MARKOV.md#the-fresh-predicate-test) still has supremum ε₀.

[`LevelExact`](../agda/Base/Levels/LevelExact.agda) obtains the same exact result for this test over the whole transcribed kernel **with excluded middle in the external argument**. The order formulas in the general bound use atoms of their proper arities. The type clauses can be interpreted in the model while the fresh atom remains independent.

### Test two — a represented family

PX asks for induction for each program `f` that returns a proposition code at every tree. The assertion at `x` is that the returned type has `Refl` as a member. The proof may transform the representation of `f` and pass the transformed program to an induction hypothesis.

Write `Below(P,b)` for “`P` holds at each notation below `b`”. The [first jump](../theories/Shared/Ordinals/induction.px) roughly asks whether one can extend `Below(P,b)` to `Below(P,b + ω^a)` for each admissible `b`. In the program, adjoining an exponent must leave the notation in normal form. The jump itself is another family. A progressive family gives a progressive jump.

The pivotal move in the height induction is applying the induction hypothesis for **all families** at the preceding height to **the jump of the current family**. This lets PX climb the entire sequence of finite ω-towers in one theorem. Every notation lies below some tower. PX then gets induction along all the ε₀ notations for these families. It even has a [uniform specialization to the truth of a shaped formula](../theories/Shared/Ordinals/wellordering.px).

Why can't we substitute the fresh unary predicate into this theorem? We would need a program returning proposition codes and a proof that their meanings coincide with the freely interpreted atom. The kernel supplies no such representation. Passing its syntax to the existing truth interpreter gives the interpreter's fixed reading of unsupported atoms. It cannot track an independently varied predicate.

### The jump that spends a level

The Veblen operation `φ(α,0)` names a common fixed point of earlier functions. The base is `φ(0,x) = ω^x` and `φ(1,0) = ε₀`. The notation program builds Veblen terms from an order of indices. [Agda identifies the transcribed construction](../agda/Shared/Denotation/DenoteVeblen.agda) with the order below `φ(α,0)` when the indices represent the order below `α`.

The internal argument has to show that at each index the corresponding jump works for **every** lower family. For natural indices tree induction suffices. For a general index order, the next level can represent that whole statement as a proposition. With the order and linearity hypotheses, [the descent theorem](../theories/Shared/Ordinals/phihigher.px) has the shape

```text
TIₙ₊₁(indices) → TIₙ(Veblen terms over those indices)
```

Define `γ₀ = ε₀` and `δ₀ = ω`. For both sequences the next term is `φ(previous,0)`.

| Levels used in the displayed derivations | Selected instances for level-0 families |
| --- | --- |
| 0 | [`ε₀`](../theories/Shared/Ordinals/induction.px), [`ε_ω`](../theories/Shared/Ordinals/sums.px), [`δ₁ = φ(ω,0)`](../theories/Shared/Ordinals/phiinduction.px) |
| Through 1 | [`γ₁`](../theories/Shared/Ordinals/phihigh.px), [`φ(ε₀·2,0)`](../theories/Shared/Ordinals/phibeyond.px), [`δ₂`](../theories/Shared/Ordinals/towers.px) |
| Through 2 | [`γ₂` and `δ₃`](../theories/Shared/Ordinals/phitwo.px) |
| Through 3 | [`γ₃` and `δ₄`](../theories/Shared/Ordinals/phithree.px) |

These are examples of what has been reached. They do not establish which levels are necessary. Agda [identifies the towers](../agda/Shared/Denotation/DenoteTowers.agda) and [proves cofinality of the γ sequence in Γ₀](../agda/Shared/Ordinals/GammaZero.agda). Each internal descent currently uses a fixed number of levels. There is no single all-heights induction proof here, no induction theorem along Γ₀ itself and no matching upper bound for this family measure.

The separate [staged calculation](../agda/Base/Levels/LevelConsistent.agda) needs a bounded proof of persistence for the negative occurrences of domain membership. [LevelRaising](../agda/Base/Levels/LevelRaising.agda) derives it except for families over domains other than Nat and Tree. For some of those it is false in the model of the stages, so the calculation holds, with no hypothesis, for the proofs of level 0 that take apart no such family. Its obstruction at `φ(ε₀,0)` concerns the stated level-free orders and its particular induction test. It does not settle the strength of the family theorem above. The [research directions](DIRECTIONS.md) separate these open problems.
