# What can be removed from a proof using Markov?

The [Agda result](../agda/Markov/Kernel/Results.agda) turns derivations into semantic evidence. This note asks for a **PX derivation** as output. The distinction is most visible for proofs about all inputs.

## Closed positive consequences of full PX

Suppose that PX with the evaluation form of Markov's principle proves a closed formula P built from the following ingredients.

* Tree equality, `Eval` with its four arguments, falsity and member equality at `Nat` at any fixed level.
* Conjunction, disjunction and existential quantification.

Then ordinary PX proves P. In particular, if ordinary PX proves `¬¬P`, then it proves P.

Here is the metatheoretic proof. [`positive-sound` and `markov-rule`](../agda/Markov/Kernel/Results.agda) respectively give ordinary evidence of P in the two cases. The following reification step is a paper argument for the rules, outside the Agda formalization.

1. Follow the chosen branches and witnesses. Every semantic tree has a closed term, obtained with `embed`. At a binder substitute that closed tree. No free variable needs to stand for an unknown value.
2. True ground equalities have identical normal trees. Use reflexivity. Ground unequal trees admit a finite refutation of equality. Repeated pair injectivity reaches a clash of two distinct atoms or of a pair and an atom.
3. A natural membership fact gives identical numerals by [canonicity](../agda/Conditional/Continuity/Continuity.agda). Apply the zero clause and finitely many successor clauses at the requested level.
4. For an evaluation, traverse the finite `Evalᵣ` derivation. Each constructor specifies an evaluation disjunct, the values of its existential variables and the smaller derivations needed. Use the refutation of a ground equality in the different branch of `Eq`. For a split on an atom, that atom clashes with an arbitrary pair. Generalize the two fresh components. Build the disjunct and fold. This proof needs only the predicate rules and avoids any completeness assumption about the budgeted Haskell evaluator.
5. Reassemble the positive formula with the introduction rules. A falsity case has no evidence.

So the addition changes no theorem in this closed positive class, despite changing what can be proved **under a double-negation hypothesis**. The model of [the failed implication](MARKOV-MODEL.md) explains how both facts can hold.

The method also gives a uniform **external** procedure for each concrete instance of a universally quantified positive result. It can choose different witnesses on different inputs. It does not construct one PX proof with a free input. Generalization of a proof about a particular numeral would be invalid.

## A syntactic result for the evaluation fragment

The following proof on paper gives more for the fragment in [WithEvaluation](../agda/Shared/Reflection/WithEvaluation.agda). The relevant restriction is on **folds**. Only `Evaluates` can be folded. Type atoms can still occur and can be unfolded.

Let an evaluation-positive formula use equality, `Eval`, falsity, conjunction, disjunction and existence. If the fragment plus `raw-markov` proves

```text
∀x.  P(x) → Q(x)
```

with P and Q evaluation-positive, the fragment alone proves it. Tuples and the case without a premise are included. This covers `∀x. ∃y. Eval ...`. The proof also handles the numeric version as a premise, but in this fragment there is no introduction rule for natural membership. Use the raw version to obtain the meaningful principle. There is **no** restriction of the full-system internal equivalence proof to this fragment in this claim.

### First erase the unused predicates

Replace type and member atoms everywhere in the proof by falsity. The final formula in the displayed class is unchanged. A type unfold now has falsity as premise, so derive its translated conclusion by explosion. There are no type folds to check. Erasure commutes with substitution in formulas and preserves all other rules. Discharged assumptions can be treated as an ordinary natural deduction context, allowing repetitions. If necessary add a redundant assumption using conjunction introduction followed by projection.

### Translate with a fixed answer

Fix a formula A. Write `D B = (B → A) → A`. Rename all bound and eigenvariables away from A, taking particular care with induction and name abstraction. The proof transformation uses the familiar idea of interpreting absurdity by the desired conclusion. For the background on the Friedman–Dragalin method and Markov's rule see [Moschovakis, *Markov's principle, Markov's rule and the notion of constructive proof*](https://www.math.ucla.edu/~joan/kreiselmarkovrevised2023v2.pdf). Here one also has to check the PX predicate equations.

Translate equality and evaluation atoms B to `D B` and falsity to A. Translate conjunction, implication and universal quantification componentwise. Translate disjunction and existence to `D` of the disjunction or existential of the translations. Write `B*` for the result.

* Every translation follows from A and is stable under D. For implications use stability of the codomain. For a universal specialize the continuation to the argument currently being proved. For the wrapped cases use `D (D B) → D B`.
* The introduction and elimination rules follow by induction on the derivation. To eliminate a wrapped disjunction or existential into a translated goal G, first aim at `D G`, use the appropriate branches with the continuation `G → A`, then use stability. The implication and universal rules are direct. The translation of any double-negation elimination instance follows by stability, in particular the Markov hypothesis.
* To transport along `D (s = t)`, target the stable translated conclusion, open the equality under its continuation and use ordinary substitution. Pair injectivity and clashes work the same way. For equality decision, split on the original equality decision. The positive case injects directly. In the negative case a wrapped equality yields A.
* For tree induction use the translated motive. From an actual `notPair t` we can derive its translation, since each wrapped equality with a pair can be sent to A. The pair step translates directly. Renaming keeps A independent of the variables abstracted in both premises.
* A primitive successful evaluator run proves the original atom, hence its translation.

### Why folding evaluation works

For every evaluation-positive B there are proofs of `B* ↔ D B`. In the conjunction case open the two continuations in sequence, and in the existential case pass the chosen value through the continuation. No choice principle or uniform decision procedure for B is involved.

The unfolded evaluation formula has two further kinds of subformula. They satisfy the same equivalence.

* `s ≠ t` translates to `D(s = t) → A`. Decide equality. If equal, the translated negation gives A. If different, use that inequality directly. Conversely a wrapped inequality and a wrapped equality give A.
* `notPair t` translates to `∀x y. D(t = x ∙ y) → A`. Tree induction gives `notPair t ∨ ∃x y. t = x ∙ y`. In the first case inject the non-pair proof. In the second case the translated non-pair condition gives A. The converse again opens the two continuations.

All the remaining combinations in the eleven clauses are positive. Hence `(unfold Eval)* ↔ D(unfold Eval)`, and ordinary fold and unfold under D give exactly the translated rules. This is the PX-specific step.

### Recover the desired theorem

For a fresh arbitrary tuple z take `A = Q(z)`. First fix this answer and translate the proof of the **whole universal sentence**. Then specialize the translated universal to z. This order avoids substituting into the answer formula. From P(z) derive its translation, obtain `Q(z)*`, convert it to `D Q(z)` and apply the identity continuation. Discharge P(z) and generalize z. This yields a single intuitionistic derivation. The same argument works with no premise.

## Where the proof stops

The type equations contain conditions such as `∀x y. M(D,x,y) → ∃c c′. ...`. A separate continuation for each pair of arguments need not give a continuation for the entire family. Also, member equality occurs to the left of an implication. Replacing type atoms by falsity would invalidate the type folds. The positive-clause proof above therefore does not establish syntactic Π₂ conservation for unrestricted PX.

The [Agda model with an answer parameter](MARKOV.md) deals with this difficulty by constructing **new** type relations. To turn that proof into a PX proof transformation one would need to represent those relations, the plans and their interpretation within the target proof system, with a bound on the additional levels used. A translation that costs a new universe would give a different result from level-preserving conservation.
