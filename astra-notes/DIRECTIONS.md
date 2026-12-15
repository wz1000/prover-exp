# Research directions

[Language guide](../README.md) · [Catalogue](RESULTS.md) · [Bootstrap construction](BOOTSTRAP.md) · [Smaller semantics](REFLECTION.md) · [Busy Beaver experiments](BUSY-BEAVER.md)

The most informative next experiment is to use **the same operation for forming an upper proposition about a lower judgment** in two places, the proof of soundness and the proof that jumps preserve progressiveness. Keep the present type system as a reference implementation. The result will tell us which laws those two clients actually consume before we choose new axioms.

The items below are proposals. Each points to the existing evidence and a result that would count as progress.

## 1. Separate the operations the proofs need

**Starting point.** [`holdingLow`](../self/meaning.px) packs a lower assertion into a higher type. [`holdsLow`](../theories/Shared/Reflection/lifted.px) also handles the result of a possibly partial application. [`phihigh`](../theories/Shared/Ordinals/phihigh.px) uses assertions of this kind to speak about every family at once.

**First change.** Give the operations names with public formation, introduction and elimination lemmas. Keep the present encodings as their definitions. Try to prove the interpretation of a lower `SameMember` atom and one direction of the jump preservation assertion using only those lemmas. Include an invalid input tree and a program with no result among the examples.

**What to learn.** A need to inspect the construction may reveal a requirement for literal tree equality, substitution, canonicity, or transport across levels. Record which one. If clients depend only on the semantic laws, the implementation can vary behind those laws. A claim that old proof data or computations are unchanged requires a separate translation argument.

## 2. Make the next level inherit the previous table

**Starting point.** [`Successor`](../agda/Shared/Semantics/Successor.lagda.md) proves that at a successor, the newest universe and the preceding `lower` case suffice beside the common clauses. The equivalence needs only the preceding folding implication at the same arguments and valuation. [`Boundaries`](../agda/Shared/Semantics/Boundaries.lagda.md) proves how any older universe introduction is obtained.

**Experiment.**

1. Derive short introduction and inversion lemmas over the current kernel. In the old-universe branches of the inversion proof, use the preceding fold to construct the `lower` branch.
2. Factor the common binder and ground cases from [`typingone`](../theories/Shared/Reflection/typingone.px) and the table of level 1. Package the previous unfolding theorem and the adjacent truth agreement lemma.
3. Prove that older well-formed unfoldings stay in the vocabulary on which adjacent truth agrees. A bound on folds used in a proof does not give this syntactic fact.
4. Produce the next table theorem and a truth-3 selector corollary. Try raising the same derivation one more time to expose assumptions specific to level 2.

**Success criterion.** No hand-written branch per older universe in the successor proof. Each instance still has to check against the actual PX generator and existing proof encoding. A proof generator producing a derivation for each numeral and a single internal quantification over all levels are separate milestones.

**Status.** [`typingsuccessor`](../theories/Shared/Reflection/typingsuccessor.px) meets the criterion for the tables. The same two steps close the older universes and `lower` at every level, and the table of level n+1 is read from what the same text proves one level down. Its instances for the tables of levels 1 and 2 are checked. The level-3 instance and the truth-3 selector did not fit in a 32 GB address space.

## 3. Compare three implications under the same obligations

[`lifted.px`](../theories/Shared/Reflection/lifted.px) guards the premise with a pair carrying a high truth. [`stability.px`](../examples/Shared/Types/stability.px) checks two alternatives at the first successor.

| Candidate | Benefit | Obligation to test |
| --- | --- | --- |
| Existing `Sigma highTrue (const P)` | Works for arbitrary high premises | Baseline for all cases, including formation recovered by inversion |
| `Isect (U n) (const P)` as the premise | Preserves the original related pairs | Generalize the proof that the box cannot be formed lower and recover formation of `P` |
| Bare `Isect P (const Q)` | Simplest truth code | Prove stability of every output of the modified translator, including computed fibres and malformed inputs |

Port the higher implication truth law and a client that uses substitution. Compare generated proof nodes and evaluated tree sizes as well as source lines. If stability is enough for formulas but arbitrary ordinal families lack it, use the two interfaces in different places. Adding general downward membership as a primitive rule would require a new logical justification. Its [validity in the model](../agda/Shared/Semantics/Boundaries.lagda.md) is a starting point.

## 4. Test the smaller language on a task that could fail

Start with [structural satisfaction](REFLECTION.md#satisfaction-without-a-general-type-universe). Supply scope, assignments, simultaneous substitution and their laws. Permit induction for formulas using the new satisfaction predicate. Prove the first soundness theorem, then a second one that interprets the first satisfaction predicate on arbitrary computed inputs. Measure how much proof the second stage actually reuses.

Next port [induction below the ω-towers](../theories/Shared/Ordinals/induction.px). First use one open formula as the predicate. Then allow an arbitrary program producing proposition codes. Require the jump to preserve the level of its output. Repeat the test with [`jumpsAlong`](../theories/Shared/Ordinals/phijumps.px), which accepts a sequence of indices whose length is determined at runtime.

| Observation | Consequence for the design |
| --- | --- |
| Both versions close at the original level | Try to port the general [Veblen descent](../theories/Shared/Ordinals/phihigher.px) without PERs. |
| Only the open-formula version closes | Investigate substitution versus dynamic generation. Report the narrower predicate class explicitly. |
| A level is consumed at every jump | Trace which application forces the new truth predicate. Test a formation witness or a restricted language of generators. |
| A proposed rule admits the [diagonal negation program](REFLECTION.md#why-arbitrary-same-level-code-generation-is-dangerous) | Reject the rule. Establish a well-founded domain before proceeding. |

A useful independent question is how far extensional mathematics can be rebuilt as a library of relation codes. Start with naturals and fixed function spaces. Reproduce the [distinct but extensionally equal closures](../theories/Shared/Types/types.px) and the [polymorphic identity theorem](../theories/Shared/Types/parametricity.px). Attempt dependent families and a universe only once the necessary transport laws are explicit. [Continuity on computable Baire space](CONTINUITY.md) gives a further test that uses only ground types and arrows. Check whether one can prove a positive bound without the Markov premise. The [explicit diagonal](DIAGONAL.md) separates finding a successful run from proving it is a modulus. The next step for the [extraction argument](MARKOV.md#what-this-changes-for-continuity) is a checked transfer to Agda. For continuity of operations on computable reals, first specify the representation of reals, the equality relation, the class of operations and the form of continuity sought. The current free theorem does not supply those results.

## 5. Reduce reflection costs without strengthening the logic

The [field induction example](../examples/Shared/Reflection/fields.px) shows that one hypothesis for an arbitrary field index can replace repeated positional invariants. The [local counts](BOOTSTRAP.md#3-induct-on-what-the-checker-actually-sees) also show why shorter scripts need a second measure. The new pair of validator proofs, including their common lemma, has slightly more local rule nodes.

Three experiments target different costs.

* **Traversal.** Generate the field-induction proof for arbitrary motives. For calls below immediate fields, derive induction on all proper subtrees. Keep an explicit refusal case for malformed inputs.
* **Symbolic execution.** Prove an application-level equation for a named helper once, then apply it repeatedly without reopening closure environments. Model this on the very weak assumptions of [`runWith` soundness](../theories/Shared/Evaluation/soundness.px). Start with a rule that repeatedly instantiates a formula or updates a hypothesis list.
* **Rule descriptions.** Express tags, premise positions, binder positions and side conditions once. Generate checker cases and application equations. Check the generated proofs against the old kernel and compare the results against an independently stated sequent relation.

Record source size, local rule count, shared bundle size, counts of distinct dependencies, checker steps, elapsed time and peak memory where available. Compare the same theorem and fragment, and record every extra assumption. A convenient interface and a cheaper verification are separate wins.

## 6. Give extensions an explicit proof protocol

The [working chain](../examples/Shared/Reflection/bootstrap.px) proves preservation of acceptance consequences over arbitrary finite lists of certified extensions. [The truth corollary](../examples/Shared/Reflection/bootstraptruth.px) follows once from the seed. Neither theorem checks incoming certificates at runtime. The example also allows a checker that simply refuses every input.

A next version could check a list of local steps, each pointing to previously checked sequents. Prove an invariant for the whole prefix, including undischarged hypotheses. Verify that a registration certificate names the exact previous checker, rule implementation and sequent operation. Check registration using the earlier rules. Where a universal certificate is too expensive, allow a per-use proof expansion.

Require a translation of old derivations to the extended format and a separate termination proof if the goal is a usable replacement checker. Test nested new rules, a repeated premise, an open sequent, a missing citation and a forward reference. The important theorem is that an arbitrary mixture of old and new nodes preserves the prefix invariant.

## 7. Finish the concrete incompleteness argument

[`stockedproof.px`](../theories/Base/Incompleteness/stockedproof.px) identifies the closed target `proves(Nil, theProof(), theStep())`. Its [role in the argument](METATHEORY.md#turning-a-consistency-proof-into-a-forbidden-proof) makes the constraints on a faster replay precise.

* Measure how much of a representative smaller proof is spent checking repeated formula shapes, comparing closed trees and reconstructing environments. Preserve the distinct accounting of evaluator steps and logical depth.
* Investigate an evaluator with bounded retained state or checked traces assembled from subcomputations. A successful native benchmark is useful evidence about cost. The mathematical deliverable is still a PX derivation of the required successful computation.
* Preserve sharing by proving an assembly theorem. The current witness cites nothing. Either prove that conversion back to standalone form preserves the statement, support and acceptance, or generalize the incompleteness argument to compatible tables. In the latter case prove that weakening and combining tables cannot change what a name denotes.

[Proof search up to renaming](RENAMING.md#one-program-in-the-empty-environment) now handles all names for a fixed program. The remaining question is whether PX can prove its actual nonhalting without a premise about unused atoms. Try interpreting the evaluation fragment over a larger atom domain, using tagged numerals as extra atoms. Prove soundness there and transfer a run on the original fixed code into that model. A hypothetical hit would then be realizable there and would refute the transferred run. The interpretation must preserve the atom branch of `Split`, variable lookup and the semantics of each proof rule. The earlier [universal sentence](RENAMING.md#one-undecided-sentence-without-any-bound-on-names) avoids this issue by letting the proof choose its stock.

## 8. Close the external gaps

**Implementation agreement.** Specify a relation between Haskell sequents, serialized PX verdicts and Agda sequents. Include hypothesis reordering and duplicate removal, canonical constants, binder scope and the distinction between citation lookup and a nested proof. Prove preservation of one step, then induction over citation tables. Separately relate the evaluator and definitions. The [current tests](RESULTS.md#how-closely-the-copies-track-one-another) are useful regression cases for each proposed relation.

**Ordinal identification.** [The earlier ε-function grammar](../agda/Shared/Denotation/DenoteEpsilonFunction.agda) admits multiple notations for one ordinal. Either restrict to canonical forms and prove normalization, order preservation and coverage, or use the later Veblen grammar as the reference. Identify the program order independently of proving induction on it.

**Staged analysis.** The positive cases of [`Raising`](../agda/Base/Levels/LevelKernel.agda) and the families over Nat and Tree are [derived](../agda/Base/Levels/LevelRaising.agda). The [staged theorems](../agda/Base/Levels/LevelConsistent.agda) hold with no hypothesis for proofs that take apart no other family. For families over other domains the hypothesis is false in the model of the stages, and symmetry of type equality fails at a single stage, so a bounded proof of persistence, transport, symmetry and transitivity at each stage cannot exist. Change the stages so that a domain found a type has all its members by the next stage. One candidate folds a family over `d` only once `T(d, d)` is found. It would need persistence from a type found equal to itself, and a translation that derives `T(d, d)` from the proof's `T(d, d′)` at a bounded rise in stage. The stage gap, derivation height and cut rank stay part of each statement. Whether the members of Pi and Isect over other domains satisfy the hypothesis is open.

**Strength of represented induction.** Formulate an upper-bound test in which the varying predicate is a represented family. Check whether the boundedness argument can vary its interpretation consistently with all folding clauses. It was free to vary the unary atom in [the existing calculation](../agda/Base/Levels/LevelDecided.agda). A candidate upper bound must accommodate the [explicit tower proofs](../theories/Shared/Ordinals/phithree.px). Neither that sequence of lower examples nor its external supremum settles the exact ordinal.

## Suggested order

Start with the derived lower assertion and shorter successor inversion. Both can be tried against the present checker. Use the resulting laws to specify the smaller satisfaction experiment and its Veblen test. Pursue proof sharing separately, since the large replay remains useful whichever semantic design wins. The point at which the weaker interface fails to express a needed premise is as informative as a successful port.
