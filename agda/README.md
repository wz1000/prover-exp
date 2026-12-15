# The kernel's logic is sound, proved in Agda

`Base/Consistency/Consistency.agda` proves the following properties of the Agda
transcription of `src/Kernel/Thm.hs`.

```agda
checked     : check π ≡ just (g ⊦ p) → Valid g p    -- what an accepted proof proves holds wherever its hypotheses do
never-false : check π ≡ just ([] ⊦ Bot) → ⊥         -- no proof of what is false is accepted

sound       : g ⊢ p → Valid g p                     -- the same, of the rules as a relation
consistent  : [] ⊢ Bot → ⊥
distinct    : [] ⊢ EqType l TNat TTree → ⊥
```

Nothing is postulated, and every module is checked with `--safe`.

Proofs are grouped by their relation to Markov and then by topic.
`Shared` contains the common kernel, mathematics and results usable with or without Markov.
`Base` studies the original rules. `Conditional` includes results taking
Markov as a hypothesis. `Markov` studies the extended checker and its
interpretations. Theorems there can still be constructive. Check the type
for the assumptions of a particular theorem. The tables below use short
module names. [Everything](Everything.agda) imports the development.

The Haskell kernel corresponds to `Step.check` on `ProofFor withoutMP`.
[Markov](../astra-notes/MARKOV-KERNEL.md) is an ordinary premise. The experimental
entry point `Step.checkMarkov` takes `ProofFor withMP`. The latter
allows the fixed leaf. [Markov.Kernel.Discharge](Markov/Kernel/Discharge.agda) translates
a closed accepted theorem A to a base derivation of `Imp markovNil A`.
[Markov.Kernel.Certificates](Markov/Kernel/Certificates.agda) translates accepted
proofs in both directions and checks that the new certificates replay.
[Table discharge](Shared/Kernel/Discharge.agda) leaves a bundle shared. It
converts a granted citation to an assumption and an implication. The
conversion preserves all verdicts under discharge exactly when the
premise has no free variables.
[Markov.Kernel.Results](Markov/Kernel/Results.agda) proves consistency and extraction
for `Goal` constructively. Its `kernel-sound` theorem for arbitrary
sequents takes external Markov as a parameter. The ordinal bounds for
both systems are in [MarkovBounds](Markov/Ordinals/MarkovBounds.agda).

[`Bundle.exact`](Shared/Kernel/Bundle.agda) proves that checking a table
of numbered proofs and its root gives exactly the outcome of expanding
citations and using `Step.replay`. Each entry sees only its predecessors.
`Bundle.derives` gives derivability of the accepted sequent.
Both consistency modules above prove `bundle-consistent` without axioms.

[`ReplayNames.Replay.replay-names`](Shared/Kernel/ReplayNames.agda) proves exact
replay under injective renaming of free variables, including rejection.
[Identifiers](Shared/Search/Identifiers.agda) specializes the theorem to
numbering by first occurrence. [Witnesses](Shared/Search/Witnesses.agda)
shows why numbering still leaves a restriction on proof search. For
each PX generator there is a provable existential for which it cannot
output the literal witness of any direct proof. The [base](Base/Search/Witnesses.agda)
and [Markov](Markov/Search/Witnesses.agda) results use the respective
consistency theorems. See [the precise restriction](../astra-notes/ATOMS.md#when-even-one-direct-proof-needs-a-new-leaf).

[Difference tests](../astra-notes/DIFFERENCE.md) live in [Shared/Difference](Shared/Difference/).
[Translation](Shared/Difference/Translation.agda) proves correctness from fair index
traces, [Opens](Shared/Difference/Opens.agda) characterizes positive finite
observations and [Selection](Shared/Difference/Selection.agda) isolates the
extra principle needed to choose a least hit or report its absence.
[Classes](Shared/Difference/Omega/Classes.agda) proves both translations of [the question](../astra-notes/DIFFERENCE.md#the-question)
at [level ω](Shared/Difference/Omega/Levels.agda) for every numbering with the interface
[Numbering](Shared/Difference/Omega/Numbering.agda); the steps to the standard numbering are listed there.
[Uniform](Shared/Difference/Omega/Uniform.agda) gives the [numerical ω construction](../astra-notes/OMEGA.md)
for finite tree programs, which [Trees](Shared/Difference/Omega/Trees.agda) shows satisfy the interface.
[PX/Numbering](Shared/Difference/Omega/PX/Numbering.agda) shows that PX programs under the evaluation
relation satisfy it too, through a PX self-interpreter proved to agree with a depth-bounded
evaluator; [PX/Backward](Shared/Difference/Omega/PX/Backward.agda) gives the reverse translation as
a PX program and [PX/Forward](Shared/Difference/Omega/PX/Forward.agda) the forward one, built from
[PX/Cells](Shared/Difference/Omega/PX/Cells.agda), [PX/Grid](Shared/Difference/Omega/PX/Grid.agda),
[PX/Score](Shared/Difference/Omega/PX/Score.agda) and [PX/Search](Shared/Difference/Omega/PX/Search.agda);
[PX/Coverage](Shared/Difference/Omega/PX/Coverage.agda) proves that its family covers what the Agda
translation emits, and [PX/Classes](Shared/Difference/Omega/PX/Classes.agda) gives the classes they yield
([Effective](Shared/Difference/Omega/Effective.agda)): on a space whose finite intersections a PX program
computes, the Markov classes are the K classes whose family is a PX program.
[PX/Complexity](Shared/Difference/Omega/PX/Complexity.agda)
bounds Kolmogorov complexity with PX as the machine and the length of names by each other, and
[PX/Names](Shared/Difference/Omega/PX/Names.agda) carries Markov tests between the two kinds of names.
[PX/Transfer](Shared/Difference/Omega/PX/Transfer.agda) proves that the classes pass to any machine
with computable translations to and from PX that preserve runs and have size bounds PX can apply.
[PX/AlphabetCost](Shared/Difference/Omega/PX/AlphabetCost.agda) rules out constant additive
overhead from PX pairs to binary bits. [PX/BitLength](Shared/Difference/Omega/PX/BitLength.agda)
instantiates the general theorem for PX measured by a binary serialization.
[Histories](Shared/Difference/Histories.agda), [Budget](Shared/Difference/Budget.agda) and
[Requirement](Shared/Difference/Requirement.agda) check parts of the [presentation arguments](../astra-notes/PRESENTATIONS.md);
Requirement checks one requirement of the separation against the reports of one bounded test.
[Levels/Presentation](Shared/Difference/Levels/Presentation.agda) defines level α of the hierarchy for an
ordinal given by a presentation, and [Levels/Classes](Shared/Difference/Levels/Classes.agda) the two classes
there; at the natural presentation of ω both are those above.
[Levels/Forward](Shared/Difference/Levels/Forward.agda) proves the translation from index tests to families
of opens for every presentation with a normal form ([Levels/Form](Shared/Difference/Levels/Form.agda),
[Levels/Search](Shared/Difference/Levels/Search.agda)) and every numbering with the fixed point of
[Levels/Tracking](Shared/Difference/Levels/Tracking.agda); [Levels/OmegaTwo](Shared/Difference/Levels/OmegaTwo.agda)
gives the natural presentation of ω·2 and its normal form, [Levels/TwoTests](Shared/Difference/Levels/TwoTests.agda)
the tracking of tests given block by block, and [Levels/Trees](Shared/Difference/Levels/Trees.agda) and
[Levels/PX](Shared/Difference/Levels/PX.agda) its fixed point for tree programs and for PX programs.
[Levels/Reverse](Shared/Difference/Levels/Reverse.agda) is the reverse translation at any presentation and
[Levels/Theorem](Shared/Difference/Levels/Theorem.agda) the two classes on any effective space;
[Levels/Examples](Shared/Difference/Levels/Examples.agda) computes the family at ω·2 for tree programs.
[Levels/Decoded](Shared/Difference/Levels/Decoded.agda) tracks the index tests of Levels/Classes at any
presentation, so that the class theorem holds there for every numbering with the fixed point it names,
and [Levels/Interleaved](Shared/Difference/Levels/Interleaved.agda) builds that fixed point at ω·2 for tree
programs by splitting a test into its two blocks;
[Levels/OmegaSquared](Shared/Difference/Levels/OmegaSquared.agda) gives ω² and its normal form, one power
block with a single exponent. [Levels/Separation](Shared/Difference/Levels/Separation.agda) states the
separation claimed for one presentation of ω, which [Separation/Theorem](Shared/Difference/Separation/Theorem.agda)
proves under two hypotheses, and shows that a presentation with a normal form cannot witness it. [Separation/Order](Shared/Difference/Separation/Order.agda) builds an order
from blocks of pairs appended on top and one block inserted below each block, a presentation of type ω
for every stream of such requests; [Separation/Construction](Shared/Difference/Separation/Construction.agda)
runs the priority construction of the separation on it, so that its order is a presentation of type ω, and
by [Separation/Injury](Shared/Difference/Separation/Injury.agda) every requirement has a last attempt;
[Separation/Reports](Shared/Difference/Separation/Reports.agda) shows that the least ranks a requirement reads
are hits and stay or fall from stage to stage; [Separation/Locality](Shared/Difference/Separation/Locality.agda)
shows that after the snapshot of an attempt its requirement keeps, every code allocated later lies above
the J codes allocated before it unless it is one of the 2N inserted below the attempt's own marker;
with the count of [Separation/Count](Shared/Difference/Separation/Count.agda) in place of positions,
[Separation/KHalf](Shared/Difference/Separation/KHalf.agda) proves the K half with excluded middle: given
for every point a name within its attempt's bound, a requirement's last attempt defeats its family;
[Separation/Markers](Shared/Difference/Separation/Markers.agda) shows how every attempt moves, that its
round stays below its snapshot's number of rounds, that markers increase and are marked only by their own
snapshot, so that the codes of the index test's lists have the keys it assumes, and that every attempt is
launched; [Separation/Objects](Shared/Difference/Separation/Objects.agda) gives its space, property and
index test and states the two halves of the separation; with the changes an index can still make in a
round, [Separation/Allowance](Shared/Difference/Separation/Allowance.agda),
[Separation/MarkovHalf](Shared/Difference/Separation/MarkovHalf.agda) proves the Markov half with excluded
middle: the index test is correct on every name of every point; and
[Separation/Theorem](Shared/Difference/Separation/Theorem.agda) assembles the separation for families read
on rank codes, under excluded middle, a name of each point within its attempt's bound and a code for the
index test. [Levels/TreeSwitching](Shared/Difference/Levels/TreeSwitching.agda) and
[Levels/PXSwitching](Shared/Difference/Levels/PXSwitching.agda) give that fixed point as one tree program and
one PX program for every presentation whose order and slots programs compute on codes;
[Levels/TreeOrders](Shared/Difference/Levels/TreeOrders.agda) and [Levels/PXOrders](Shared/Difference/Levels/PXOrders.agda)
give those programs at ω·2 and ω². [Levels/Powers](Shared/Difference/Levels/Powers.agda) states what a power
block needs, a well-order with successor, tag and a strictly increasing natural sum, and builds its block
code; [Levels/Stacks](Shared/Difference/Levels/Stacks.agda) presents every stack of singletons and power
blocks with no singleton below a power, with its normal form.
[Levels/VectorBlock](Shared/Difference/Levels/VectorBlock.agda) gives the power block of coefficient vectors
compared lexicographically, and [Levels/Cantor](Shared/Difference/Levels/Cantor.agda) so presents every
ordinal below ω^ω in Cantor normal form, with its normal form; [Levels/CantorTrees](Shared/Difference/Levels/CantorTrees.agda) and
[Levels/CantorPX](Shared/Difference/Levels/CantorPX.agda) compute its order and slots by tree and PX programs,
so that at every such level, ω·k and ω^k among them, the classes are related as at ω with no hypothesis.
[Levels/CnfBlock](Shared/Difference/Levels/CnfBlock.agda) gives the power block of ω^a for a Cantor normal form
a, with the natural sum by insertion of exponents, and [Levels/Epsilon](Shared/Difference/Levels/Epsilon.agda)
presents every ordinal below ε₀ in Cantor normal form, with its normal form.
[Levels/EpsilonTerms](Shared/Difference/Levels/EpsilonTerms.agda) writes its decisions as Boolean functions
the way programs compute them, and [Levels/EpsilonPX](Shared/Difference/Levels/EpsilonPX.agda) computes its
order and slots by PX programs that apply themselves, decoding codes to terms, checking them and comparing
them, and [Levels/EpsilonTrees](Shared/Difference/Levels/EpsilonTrees.agda) by tree programs that run machines
on work lists of codes in a loop whose fuel the codes bound, so that at every level below ε₀ the classes are
related as at ω for PX programs and for tree programs with no hypothesis.
[Levels/EpsilonExponents](Shared/Difference/Levels/EpsilonExponents.agda) builds the power block of ω^a over any
decidable well-founded strict total order of exponents with a least element and codes, and
[Levels/EpsilonVeblen](Shared/Difference/Levels/EpsilonVeblen.agda) instantiates it with the Veblen normal forms
and presents every ordinal below Γ₀ by the Cantor exponents of its Veblen normal form, with its normal form.
[Levels/EpsilonExponentsPX](Shared/Difference/Levels/EpsilonExponentsPX.agda) gives the PX programs of its power
blocks over any order of exponents with PX programs for the exponents, and
[Levels/EpsilonVeblenPX](Shared/Difference/Levels/EpsilonVeblenPX.agda) those for the Veblen normal forms, a
program applying itself that decides their order by recursion on the sum of the sizes of the two terms, so that
at every level below Γ₀ the classes are related as at ω for PX programs with no hypothesis; for tree programs
they are related given programs comparing its codes, which are not written.

## Checking it

With Agda 2.8.0 and its standard library 2.4:

```
cd agda && agda Everything.agda
```

From nothing this takes about five minutes; with `+RTS -M22g -RTS` the
process peaks at 11 GB resident. Most of both go to `Unfolded`, `Applied`
and the chain up to `Shared/Difference/Omega/Forward`. Under an address-space limit of 16 GB, GHC's runtime
needs to be told how much heap it may use, for instance `+RTS -M11g -RTS`.

## How it goes

| Module | What is in it |
| --- | --- |
| `Names`, `Syntax`, `Equality` | Trees, terms, formulas and substitution: `Kernel.Tree`, `Kernel.Code`, `Kernel.Formula`. |
| `Definition` | The clauses of the three predicates and `unfold`: `Kernel.Definition`. |
| `Evaluator` | `eval`: `Kernel.Eval`. |
| `Step` | `step` and `check`, as the functions they are: `Kernel.Thm`. What they accept is derivable. |
| `Rules` | `g ⊢ p`: derivable, with one way of deriving for each case in which `step` gives a sequent. |
| `Semantics` | What a formula means, given a relation for each predicate; what substitution means. |
| `Soundness` | One lemma for each rule: it takes sequents that hold to one that holds. Those of a predicate and of running a program ask that each predicate be a fixed point of its clauses and that the evaluator return evaluations; the others ask nothing of the predicates. |
| `Evaluation`, `Evaluates` | Evaluation as the least relation closed under its clauses; it is deterministic, the evaluator is sound for it, and it is a fixed point. |
| [Completeness](Shared/Evaluation/Completeness.agda), [Certificate](Shared/Evaluation/Certificate.agda) | An inductive evaluation supplies a budget for the evaluator and a proof of the halting claim accepted by the base checker. |
| [Alphabet](Shared/Search/Alphabet.agda) | Preserving even two-step `Clash` refutations under raw pairing and unrestricted assignments forces distinct source atoms to denote distinct leaves. Natural numbers suffice for those refutations. |
| [AtomRenaming](Shared/Search/AtomRenaming.agda) | An injective renaming fixing instruction tags preserves runs. Fixing the checker and verdict lets a proof bundle be renamed without changing the verdict. |
| [AtomSearch](Shared/Search/AtomSearch.agda) | Canonical representatives under renaming and a decidable finite search round. A fixed checker has a successful input exactly when some round succeeds. [Comparison with PX](../astra-notes/RENAMING.md) |
| [SpareAtoms](Shared/Search/SpareAtoms.agda), [SpareAgreement](Shared/Agreement/SpareAgreement.agda) | Every tree omits an atom. The model validates the premise extracted from [packet realization](../theories/Shared/Search/realize.px), including the compiled `occurs` closure. |
| `Types` | The model of the type predicates, and that it is made of partial equivalence relations. |
| `Model`, `Typing` | The two type predicates are fixed points of their clauses in the model. |
| [Signed membership](../astra-notes/SIGNED-MEMBERSHIP.md#checked-part-of-the-argument) | Two positive definitions per level. Their agreement with the ordinary interpretation and the two checker theorems take excluded middle explicitly. |
| [Accessibility](Shared/Accessibility/Encoding.agda), [converse](Shared/Accessibility/Converse.agda) | A computed intersection presents inductive accessibility in the standard model. The [formula exported from PX](Shared/Agreement/Accessibility.agda) holds there. |
| [Countermodels](Shared/Accessibility/Countermodels.agda), [independence](Markov/Accessibility/Converse.agda) | A self-returning intersection may instead be assigned any partial equivalence relation. Neither checker proves or refutes the converse. [Proof guide](../astra-notes/ACCESSIBILITY.md) |
| [Base graph induction](Base/Accessibility/Induction.agda), [Markov graph induction](Markov/Accessibility/Induction.agda) | Discharge an explicit graph induction premise in both interpretations. Even [termination on linear graphs](Markov/Accessibility/Termination.agda) is independent. |
| [Conservation](Markov/Accessibility/Conservation.agda) | Extract base certificates from closed formation proofs and from closed halting proofs using both Markov and graph induction. [Scope and examples](../astra-notes/GRAPH-INDUCTION.md) |
| `Consistency` | The theorems. |
| `Agreement` | The definitions held to the kernel's, by computing. |
| `Examples` | A few of the kernel's own test derivations, made with these rules. |
| `Passed`, `Plain` | The rules of the connectives and of equality prove nothing false, with no model: by a truth that is a program. |
| `FirstOrder` | The rules of the connectives, the quantifiers, equality and induction prove only what is true, with no model of the predicates: by truth as a recursion on the formula. |
| `Cantor` | The ordinals below ε₀ in Cantor normal form: an order that can be decided and is well-founded, addition, and powers of ω. |
| `Tait` | Infinitary derivations of closed formulas, with the ω-rule, a bound on the height and one on the rank of the cuts, in a theory that decides some atoms; weakening and inversion. |
| `Closing` | A formula with a tree put for each name, as a closed formula of the calculus; this commutes with substitution. |
| `Embedding` | Every proof of that fragment is an infinitary derivation, below ω². |
| `CutElimination` | The cuts of an infinitary derivation can be eliminated, below ε₀. |
| `UpperBound` | Hence that fragment is consistent with no model, and proves transfinite induction, from hypotheses that hold in a reading of the other atoms, along no order as long as ε₀. |
| `Truth` | What holds in the reading a model gives is true in it; what is true holds in it, when no implication assumes a quantified formula. |
| `Substitution`, `Derivations` | Substitutions compose; proofs made with chosen rules, among them the logical ones, built rule by rule, with what `check` makes of them. |
| `Notations` | The notations below ε₀ as atoms of that fragment, with the equations that define them as the hypothesis. |
| `Gentzen` | From them, that fragment proves transfinite induction along the notations below each ω_k. |
| `Exact` | So the ordinal of that fragment is ε₀. |
| `Decision` | Whether code evaluates to a value at a depth can be decided. |
| `WithEvaluation` | The fragment with evaluation as well is consistent by cut elimination alone, and proves transfinite induction along no order as long as ε₀. |
| `Programs`, `Transport` | The order on notations as a program of the kernel; formulas put for the atoms of the order in a first-order proof. |
| `ProgramOrder`, `ProgramTrue`, `ExactEvaluation` | With the program's order: induction below each ω_k from the equations, the ordinals laid along it, and all of it together. |
| `Unfolded`, `Applied`, `Folded` | What the evaluation of each form of code comes to, proved in the fragment with evaluation. |
| `Evaluating`, `ProgramSteps` | The same as rules at any terms; with them, each check of the program unfolded down to the calls it makes, and folded up from them. |
| `ProgramEquations` | The equations of the order, proved of the program in the fragment with evaluation; so induction below each ω_k with no hypothesis. |
| `Uniqueness` | Every model of the equations of the order reads it as `Exact` does. |
| `Veblen`, `VeblenArithmetic` | The ordinals below Γ₀ in Veblen normal form: an order that can be decided, linear and well-founded; sums, ω^ and the binary Veblen function, with their laws. |
| `VeblenCantor`, `GammaZero`, `VeblenExamples` | The ordinals below ε₀ among them; the ladder γ_n up to Γ₀; comparisons decided by computation. |
| `VeblenElimination`, `VeblenPredicative` | Predicative cut elimination for any infinitary calculus whose cuts can be reduced, and the arithmetic of the notations it calls. |
| `LevelDecided`, `LevelExact` | With excluded middle as a parameter and the model: every proof of the whole logic is a derivation in the calculus that decides every atom by the model, so it proves induction for an atom of one argument along no order as long as ε₀, exactly. |
| `LevelFormulas`, `LevelStages`, `LevelBounded`, `LevelLemmas` | The type predicates of level 0 read at stages below Γ₀, in a calculus given abstractly: its cuts eliminated predicatively, it is consistent and bounded by φ(ε₀, 0); a formula beside its negation, and stages moved. |
| `LevelEmbedding` | The proofs of level 0 as derivations of `Tait` beside four closure axioms of the type predicates of level 0, which are left open. |
| `LevelKernel`, `LevelNumerals` | The calculus with stages for the kernel: members of Nat decided, the other atoms of level 0 complex with the kernel's clauses; the raising hypothesis; the clauses of members of Nat true or false. |
| `LevelInstances`, `LevelRaising`, `LevelFamilies`, `LevelUsing` | Derivations of that calculus built along a formula at trees; the raising lemma derived wherever the type is no family over a domain other than Nat and Tree (false in the model of the stages for some families that are); the test of the fragment on the sequents rules are applied to. |
| `LevelTranslation`, `LevelConsistent` | Those derivations read at stages; so, with no hypothesis, the proofs of level 0 that take apart no family over another domain are consistent, prove induction along no order as long as φ(ε₀, 0), and find types only below the stage ε₀. |
| `DenoteLists`, `DenoteCantor`, `DenoteVeblen`, `DenotePowers`, `DenoteTowers`, `DenoteEpsilon`, `DenoteSums`, `DenoteEpsilonFunction`, `DenoteAgreement` | The notation programs of the language's ordinal theorems as functions on trees, and the ordinals their orders are laid along. |

The clauses of the type predicates are not an inductive definition:
a family of types is asked for at the members of its domain, so
membership occurs to the left of an implication. The model is built
level by level instead, and at each level the ways for two trees to be
the same type are defined together with the relation each gives its
members, by induction-recursion. The clauses then hold only because
those relations are symmetric and transitive, and membership depends
only on the type; proving that is most of `Types`.

`Plain` is apart from this. For proofs that use only the rules of the
connectives and of equality, whether a formula holds can be computed,
and consistency is by induction on the proof with nothing stronger than
that. It is the argument the language makes about its own checker in
`theories/Base/Reflection/consistency.px`, here made about this one, and it is the
first step of proving consistency fragment by fragment, each with a
definition of truth for its formulas (S. Artemov, "Provability of
Consistency", arXiv:2611.31591). `Step.Using` is the induction it goes
by: over the proofs the checker accepts that are made with some of the
rules only.

`FirstOrder` is the next step, and the counterpart of
`theories/Base/Reflection/firstorder.px`: all the rules but those of a predicate and of
running a program. With quantifiers truth is no longer a program, but
it is still a recursion on the formula, with every predicate read as
holding of nothing; so this fragment too is sound without the model of
the types, which is the only part of the development that needs
induction-recursion.

```agda
first-order-true       : first-order π ≡ true → check π ≡ just ([] ⊦ p) → ∀ η → ⟦ p ⟧ η
first-order-consistent : first-order π ≡ true → check π ≡ just ([] ⊦ Bot) → ⊥
```

`FirstOrder.WithMarkov` also allows the Markov leaf. Since this model
interprets every evaluation atom as false, a witness of a run gives a
contradiction. A double negation of the existence of a run therefore
also gives a contradiction. This proves the leaf valid here without
external Markov. The fragment excludes `EvalRun`, `Fold` and `Unfold`.

## The ordinal of the fragment: ε₀

A model shows that the fragment is sound, but not how strong it is. The
modules from `Cantor` on measure it as arithmetic is measured, by the
orders along which it proves transfinite induction, and find ε₀ exactly:
it proves induction along the notations below each ω_k (ω_0 = 0,
ω_{k+1} = ω^{ω_k}), and along no order as long as ε₀. The upper bound is
the ordinal analysis of arithmetic with the ω-rule, done for trees
(`Cantor` to `UpperBound`); the lower bound is Gentzen's proof, made in
the fragment (`Notations`, `Gentzen`); `Truth` reads the orders as true,
and `Exact` puts the two together.

### The upper bound

The ordinals are the terms ω^ a + b in Cantor normal form (`Cantor`),
compared by exponent first; the order can be decided, and it is
well-founded on the terms in normal form. Ordinary addition `_⊕_` is
enough: it is strictly increasing on the right, and a sum of two
ordinals below a power of ω stays below it.

The calculus (`Tait`) is classical and one-sided: a sequent is a list of
closed formulas in negation normal form, read as their disjunction. An
equation between closed trees is an axiom when it is true. A theory of
atoms `T` says which closed predicate atoms are facts and which are
fictions, never both; a fact is an axiom, and so is the negation of a
fiction; any other atom is an axiom only together with its negation. A
universal formula is proved by proving each of its instances, one for
every tree. A derivation `T ⊢[ α ∣ ρ ] Γ` has height below α and every
cut formula of rank below ρ. A classical bound is a bound for the
intuitionistic fragment too. For this fragment the theory can be any,
and the results are stated with `none`, which decides nothing.

A proof of the fragment proves a sequent of the logic; with a tree put
for each name (`Closing`), the formula it proves and the negations of
its hypotheses are a closed sequent, and that has a derivation
(`Embedding`). Generalising, eliminating an existential and induction
become the ω-rule: the instance of induction at a tree is proved by
cuts at a height that grows with the depth of the tree, so the height
stays below ω². The height and the rank of the cuts depend on the
proof, not on the trees.

Cut elimination (`CutElimination`) is the usual one: a cut on a
formula of the greatest rank is replaced by cuts on its parts, by
inverting the side where it is a conjunction or a universal and following
the other side up to where its dual was introduced; every such cut goes
at once, raising the height from α to ω^α. From rank ρ the height is a
tower of ρ ω's on the first height.

```agda
embedding          : first-order π ≡ true → check π ≡ just (g ⊦ p)
                   → Σ[ h ∈ O ] h < ω² × Σ[ ρ ∈ ℕ ] (∀ η → T ⊢[ h ∣ ρ ] close η p ∷ negs η g)
cut-free           : T ⊢[ α ∣ ρ ] Γ → T ⊢[ tower ρ α ∣ 0 ] Γ
cut-free-embedding : first-order π ≡ true → check π ≡ just (g ⊦ p)
                   → Σ[ h ∈ O ] h < ω² × Σ[ ρ ∈ ℕ ] (∀ η → T ⊢[ tower ρ h ∣ 0 ] close η p ∷ negs η g)
```

Two things follow (`UpperBound`). No rule applies to a false equation
alone, so with no cut falsity has no derivation, and the fragment is
consistent: this uses no model, only that the cuts go.

```agda
consistent : first-order π ≡ true → check π ≡ just ([] ⊦ Bot) → ⊥
```

The second is the boundedness theorem. Let `Prec` be a formula of two
bound variables and `p₀` a predicate; `TI Prec p₀` says that if `p₀`
holds of a tree whenever it holds of every tree below it, the nearer
bound variable of `Prec` being below the other, then it holds of every
tree; its atoms of `p₀` have one argument. A reading says when an atom
counts as false and when its negation does; a `Base p₀` is one that
never counts an atom both ways and says nothing of `p₀` of one tree. A closed formula `Holds-in` a reading when its negation
can be refuted in it: equations as they are, atoms as the reading has
them, the connectives and quantifiers as Tarski said, and an implication
when what it assumes is refuted or what it concludes holds. The order is
`u ≺ t` when `Prec ⟨ u , t ⟩` holds in the base (`order-reads`).
`Out nobody β s` says that from `s` there are steps down in this order
to every rank below β: that the rank of `s` is at least β.

```agda
ti-bounded-under   : first-order π ≡ true → check π ≡ just ([] ⊦ Imp Hyp (TI Prec p₀))
                   → Σ[ α ∈ O ] ∀ η → Holds-in (base ι₀) (close η Hyp)
                     → ∀ s → ¬ Bounded.Out p₀ ι₀ (form (↑ (↑ ⟪ η ⟫)) Prec) nobody (ω^⟨ α ⟩) s
not-along-ε₀-under : first-order π ≡ true → check π ≡ just ([] ⊦ Imp Hyp (TI Prec p₀))
                   → ∀ η → Holds-in (base ι₀) (close η Hyp)
                   → (f : O → Tree) → ¬ (∀ {β γ} → β < γ → Holds-in (base ι₀) (close η (Prec ⟨ f β , f γ ⟩)))
```

So if the fragment proves transfinite induction along an order, from a
hypothesis that holds in the base, every tree has rank below ω^α in it,
for the α below ε₀ that cut elimination gives the proof; and no order
into which the ordinals below ε₀ can be laid in order has it proved.
(`ti-bounded-from` and `not-along-ε₀-from` take the hypotheses of the
sequent instead; with none, and with no atom false, they are
`ti-bounded` and `not-along-ε₀`.) The proof reads `p₀`, in a derivation
of height α, as false of the trees out of reach in ω^α steps down from
those the derivation has so far assumed, and the other atoms as the base
has them, and shows by induction on the cut-free derivation that the
formulas of the sequent other than the negated progressiveness cannot
all be refuted. Where progressiveness is used on a tree, at a premise of
height β, the tree is within reach in ω^β ⊕ 𝟙, and assuming it costs ω^β
more; that stays below ω^α.

### Holding and truth

A model of the predicates, as `Semantics` takes one, with some atoms
decided, by their predicate and number of arguments, gives a reading
(`Truth.Model`): an atom decided is false when it does not hold, its
negation when it does, and the other atoms are not read. Then what holds
is true, and what is true holds when it is `ruled`: its atoms are all
decided, and what each implication assumes has no quantifier, so that
whether it is true can be told. A false disjunction of existentials of
what can be told is refuted (`sought-refuted`).

```agda
holds-is-true : ∀ η p → Holds-in model (close η p) → ⟦ p ⟧ (env η)
true-is-held  : ∀ η p → ruled decided p ≡ true → ⟦ p ⟧ (env η) → Holds-in model (close η p)
```

So the boundedness theorem is about truth, for ruled orders and
hypotheses: `not-along-ε₀-true` in a model with `p₀` of one argument
not decided, and, with no hypothesis, `not-along-ε₀-true-bare` in the
truth of `FirstOrder`, where no predicate holds, every predicate but
`p₀` being decided.

### The lower bound

The fragment has no recursion on trees but induction, and no function
symbols, so it cannot define the order on notations; the order comes in
as predicate atoms, with the equations that define it as a hypothesis
(`Notations`). The notations are those of `theories/Shared/Ordinals/ordinals.px`: the
list of the exponents of a Cantor normal form, from the greatest down,
each again a notation; of two, the lesser has the lesser exponent where
they first differ, or is continued by the other. One thing differs: the
list is built from its end, `b ∙ a` being `b` with `a` put after it, so
that `b ∙ a` is b + ω^a and Gentzen's jump b ↦ b + ω^a is pairing. With
the list built from the front, as the kernel's programs build it, the
jump would need an atom for appending and lemmas about it. There are
three atoms, all binary so that `Semantics` can read them: `N x` (x is a
notation), `L x y` (x is below y), and `E p x` (x is p with exponents
put after it). `Hyp` is the conjunction of their equations, each split
into implications whose premises have no quantifier: what a notation
is, `N (b ∙ a)` when b and a are and a is no greater than the last
exponent of b; nothing below an atom, and below `b ∙ a` what is below b,
b, and what continues b with an exponent below a; what continues p is
p and what continues it with one more exponent. They fix the three
relations on all trees, by recursion on the last argument. `Below k` is
the order of the notations below ω_k: `N x ∧ N y ∧ L x y ∧ L y ω_k`.

Gentzen's proof (`Gentzen`) is that of `theories/Shared/Ordinals/induction.px`, made of
formulas instead of types. From the equations, by induction on trees,
the order is transitive. The jump of a formula X of one variable says
of a: for every b, if X holds below b, it holds below b ∙ a. If X is
progressive, so is its jump, by an induction along what continues b ∙ c
for c below a. If every progressive formula holds below ω_k, then the
jump of X holds below ω_k and so at ω_k, and X holds below ω_{k+1}. The
formulas grow with k: the proof for k is made by recursion on k, with
the jump of X for X. The proofs are built rule by rule
(`Derivations`), each rule with what `check` makes of it, so they are
accepted by the checker as it is. The proof uses thirteen of the
sixteen equations (`Used`: not that a notation is Nil or a pair, nor
that b ∙ a is one when its parts are and a is no greater than the last
exponent of b, nor that p continues p), and is made from those; from
all of them it follows.

```agda
lower-bound : ∀ k p₀ → Σ[ π ∈ Proof ] first-order π ≡ true × check π ≡ just ([] ⊦ Imp Hyp (TI (Below k) p₀))
```

### Exact

In the notations themselves (`Exact`), the three atoms are read by
programs on trees, which decide them; the equations are true there
(`hyp-true`), and the notation of an ordinal below ε₀ (`ν`, from its
Cantor normal form) is a notation, in order. So the ordinals below ω_k
are laid in order along `Below k`, those below ε₀ along the whole order
`Notation-order`, and:

```agda
exact :
  (∀ k p₀ → Σ[ π ∈ Proof ] first-order π ≡ true × check π ≡ just ([] ⊦ Imp Hyp (TI (Below k) p₀)))
  × (∀ k η {β γ} → β < γ → γ < ω-tower k → ⟦ Below k ⟨ ν β , ν γ ⟩ ⟧ η)
  × (∀ Prec p₀ → ruled order-atom Prec ≡ true
     → ∀ π → first-order π ≡ true → check π ≡ just ([] ⊦ Imp Hyp (TI Prec p₀))
     → ∀ η (f : O → Tree) → ¬ (∀ {β γ} → β < γ → ⟦ Prec ⟨ f β , f γ ⟩ ⟧ (Std.env η)))
not-the-whole :
  ∀ p₀ π → first-order π ≡ true → ¬ (check π ≡ just ([] ⊦ Imp Hyp (TI Notation-order p₀)))
```

The atoms of the order are those of the three predicates with two
arguments, and `p₀`'s have one, so `p₀` may be any predicate.

The fragment proves, from the equations, induction along orders as long
as each ω_k, and along none as long as ε₀.

What this does not say:

- It is about the fragment only. Its formulas speak of trees through
  equations and pairing; the predicates are atoms with no meaning but
  what a hypothesis says of them. The orders the kernel's own notations
  use are defined by programs and types, through rules outside the
  fragment; the fragment with evaluation, below, has programs, and
  nothing here is about types or about the whole logic.
- The orders are those of the formulation: formulas over the three
  atoms, with the equations as the hypothesis of the implication proved.
  The upper bound with truth is for ruled formulas only, read in the
  model `Exact` gives, or in any model `Truth.Model` is given where the
  hypothesis is true. Every model of the equations reads the three
  atoms as `Exact` does, by recursion on the last argument, a notation
  being said of one tree (`Uniqueness`); so the bound holds read in
  every model of the equations, for formulas over the atoms of the
  order (`unprovable-in-every-model`). For other formulas it is stated
  with `Holds-in`, which for an implication asks for more than truth.
- There is a proof for each k, not one proof for all k.
- That nothing longer than ω_k can be laid along `Below k` is not
  proved; it is not needed for the bound to be exact.
- The bound on the rank is `¬ Out`, a negation: that no tree has a
  descent as long as ω^α. It is not a function from the trees to the
  ordinals.

### With evaluation

The fragment of `theories/Base/Reflection/firstorder.px` with evaluation has every rule,
a predicate folded only when it is evaluation (`with-evaluation`, as
`withEvaluation` in `self/firstorder.px`). Its theory of atoms
(`WithEvaluation`) decides an atom when it has as many arguments as its
predicate: one of evaluation by evaluating (`Decision` decides it), one
of the type predicates as false, these being never true; atoms of other
numbers of arguments, among them those of `p₀`, are left open, and the
checker never folds or unfolds such an atom. Each proof is then a
derivation below ω² in the calculus with that theory: evaluation folded
or unfolded at closed arguments is either true, and has a derivation of
the height of its rank, or false, and is left out, or cut against its
negation, which is true; an atom of a type predicate unfolded is false
and is left out; running a program gives a fact. Cut elimination and
the boundedness theorem are those of the fragment, the base being the
model in which evaluation is the relation it is and nothing else holds.

```agda
consistent-with-evaluation        : ∀ π → with-evaluation π ≡ true → check π ≡ just ([] ⊦ Bot) → ⊥
not-along-ε₀-true-with-evaluation :
  ∀ Prec p₀ → ruled proper Prec ≡ true → ∀ π → with-evaluation π ≡ true → check π ≡ just ([] ⊦ TI Prec p₀)
  → ∀ η (f : O → Tree) → ¬ (∀ {β γ} → β < γ → ⟦ Prec ⟨ f β , f γ ⟩ ⟧ (env η))
```

Here the order on notations can be a program (`Programs`): one closure
checks that a tree is a notation, that one is below another, and that
one continues another, passed itself with what to check; it returns Nil
when the check succeeds and is stuck when it fails. Where a relation
holds in more than one way a hint says which, so that each check makes
at most one call of unbounded depth. The relations are the formulas
that, at some depth and with some hint, the program so asked returns
Nil. Put for the three atoms, they leave Gentzen's proof a first-order
proof (`Transport`), and so one of the fragment with evaluation from
`Equations`, the thirteen equations Gentzen's proof uses with the
program's relations in them (`ProgramOrder`).

The fragment proves those equations of the program
(`ProgramEquations`). `Unfolded`, `Applied` and `Folded` prove in it,
for every depth, environment, code and value, how each form of code
evaluates: by unfolding, a split, a comparison, an application, a pair,
a quotation or a variable evaluates only in its own ways, and code of
no form not at all; by folding, it evaluates in each of them. Put in
for all their variables at once, these are rules at any terms
(`Evaluating`), by which each check of the program is followed down to
the calls it makes, and up from them (`ProgramSteps`). An equation is
then a few such steps. Two need an induction: that what is below
b ∙ a, and is neither below b nor b, continues b with an exponent below
a, by induction on the count of steps the hint gives the walk from b;
that what continues b ∙ d, for d below a, is below b ∙ a, by induction
on what continues b ∙ d. So the lower bound has no hypothesis:

```agda
lower-bound-with-evaluation :
  ∀ k p₀ → Σ[ π ∈ Proof ] with-evaluation π ≡ true × check π ≡ just ([] ⊦ TI (Program-below k) p₀)
equations-true : ∀ η → Kernel.⟦ Equations ⟧ η
```

The second is by `Consistency`: what the logic proves is true in the
model of the kernel.

The program checks what `Exact` reads the atoms as, so the ordinals
below ω_k are laid in order along its order below ω_k, and all below ε₀
along the whole of it (`ProgramTrue`). Together (`ExactEvaluation`),
`Program-order` being `Notation-order` with the program's relations,
and `Program-below k` its part below ω_k:

```agda
exact-with-evaluation :
  (∀ k p₀ → Σ[ π ∈ Proof ] with-evaluation π ≡ true × check π ≡ just ([] ⊦ TI (Program-below k) p₀))
  × (∀ k η {β γ} → β < γ → γ < ω-tower k → ⟦ Program-below k ⟨ ν β , ν γ ⟩ ⟧ η)
  × (∀ η {β γ} → β < γ → ⟦ Program-order ⟨ ν β , ν γ ⟩ ⟧ η)
  × (∀ p₀ π → with-evaluation π ≡ true → ¬ (check π ≡ just ([] ⊦ TI Program-order p₀)))
```

The fragment with evaluation proves, from nothing, transfinite
induction along the program's order below each ω_k, and not along the
whole of it, along which the ordinals below ε₀ are laid; nor along any
ruled order along which they are (`not-along-ε₀-true-with-evaluation`).
Its ordinal is ε₀.

What this does not say:

- The order is checked with a hint, not decided: the relations are
  that some hint is accepted. Of the three equations Gentzen's proof
  does not use, two are proved of the program as well (a notation is
  Nil or a pair; p continues p). The third, that b ∙ a is a notation
  when its parts are and a is no greater than the last exponent of b,
  is not: it asks for two calls of unbounded depth at once, each proved
  at a depth of its own, and the fragment is not shown to prove that
  what evaluates at a depth evaluates at a greater one.
- That the program's relations hold only where those of `Exact` do is
  not proved; the bound does not need it.
- There is a proof for each k, not one for all k.

## Beyond ε₀: the notations below Γ₀

A logic with levels of types is measured by longer orders than ε₀; the
modules from `Veblen` on make the notations and the cut elimination
that measure them, so far apart from the kernel.

A term φ⟨ a , b ⟩+ c is read as φ(a, b) + c, φ being the binary Veblen
function: φ(0, b) = ω^b, and φ(a, ·) for a > 0 enumerates the common
fixed points of the φ(a′, ·) with a′ < a (`Veblen`). Below Γ₀, the
least α with φ(α, 0) = α, no other function is needed. The order is
defined on every term, and is there a strict order that can be
decided; on the terms in normal form (terms added not increasing, and
no b a fixed point of φ(a, ·)) it is linear and well-founded, and
being in normal form can be decided. `VeblenArithmetic` has the sums,
ω^ and φ on the ordinals, with the laws cut elimination asks of them:
φ is strictly monotone in its second argument and monotone in its
first, φ(α, φ(β, γ)) = φ(β, γ) when α < β, each φ(α, β) is above α and
at least β and closed under sums, and is an ε-number when α > 0.

`VeblenCantor` embeds the Cantor normal forms of `Cantor`, ω^ a + b
being φ(0, a) + b: the embedding keeps and reflects the order, sums and
ω^, and its image is exactly the ordinals below ε₀ = φ(1, 0).
`GammaZero` climbs to Γ₀ by the ladder γ_0 = ε₀, γ_{n+1} = φ(γ_n, 0):
it increases, and every notation is below some γ_n.

`VeblenPredicative` is the second stage of cut elimination, for an
abstract calculus: derivations of a height and a bound on the rank of
their cuts, made of rules with any set of premises (ω-rules among
them) and of cuts. Given that a cut of rank σ on derivations with cuts
below σ is replaced by one whose height is the sum of theirs, the cuts
of ranks from β up to β + ω^ρ are eliminated, the height α becoming
φ(ρ, α):

```agda
elim : ∀ ρ → ⊢[ α , β ⊕ ω^⟨ ρ ⟩ ] s → ⊢[ φ ρ α , β ] s
```

by induction on ρ and, inside it, on the derivation; `VeblenElimination`
has the facts about the notations this calls. It is applied below to a
calculus with the type predicates read at stages.

## The type predicates

### Read classically: ε₀ again

`LevelDecided` and `LevelExact` take excluded middle as a module
parameter, and use the model of `Model`. With it, every atom with as
many arguments as its predicate is decided by the model, the type
predicates of every level as well as evaluation: those that hold are
facts, the others fictions. Every proof the checker accepts, with every
rule and at every level, is then a derivation below ω² in the calculus
of `Tait` with that theory of atoms, as `WithEvaluation` embeds those
with evaluation: an atom folded or unfolded is either true, and what it
unfolds to has a derivation of the height of its rank, or false, and is
left out, or cut against the negation of what it unfolds to, which is
true. The cuts go below ε₀, and the boundedness theorem applies as it
is, the base being the model:

```agda
embedding-classical   : check π ≡ just (g ⊦ p)
                      → Σ[ h ∈ O ] h < ω² × Σ[ ρ ∈ ℕ ] (∀ η → by-model ⊢[ h ∣ ρ ] close η p ∷ negs η g)
consistent-classical  : check π ≡ just ([] ⊦ Bot) → ⊥
not-along-ε₀-classical :
  ∀ Prec p₀ → whole Prec ≡ true → ∀ π → check π ≡ just (g ⊦ TI Prec p₀)
  → ∀ η → (∀ {h} → h ∈ g → whole h ≡ true × ⟦ h ⟧ (env η))
  → (f : O → Tree) → ¬ (∀ {β γ} → β < γ → ⟦ Prec ⟨ f β , f γ ⟩ ⟧ (env η))
exact-classical :
  (∀ k p₀ → Σ[ π ∈ Proof ] check π ≡ just ([] ⊦ TI (Program-below k) p₀))
  × (∀ η {β γ} → β < γ → ⟦ Program-order ⟨ ν β , ν γ ⟩ ⟧ η)
  × (∀ p₀ π → ¬ (check π ≡ just ([] ⊦ TI Program-order p₀)))
```

So, with excluded middle, the whole logic proves transfinite induction
for an atom of one argument along no order as long as ε₀ that is true
in the model, and with Gentzen's proof made with the program's order
this is exact. The reason is that the clauses of the predicates never
mention an atom of one argument: the type predicates cannot be made to
speak of `p₀`, so they add nothing to what can be said of it. Measured
by induction for an uninterpreted atom, the whole logic is where the
logic with evaluation was. What the levels add in the language itself,
induction for families of types along longer orders
(`theories/Shared/Ordinals/phiinduction.px`, `theories/Shared/Ordinals/phihigh.px`) and the consistency
of the level below, this measure does not see.

Excluded middle is needed for this: whether a tree is a type cannot be
decided, and refuting a clause that is false asks for a member of a
domain at which a family fails.

### With stages, for an abstract instance

`LevelFormulas`, `LevelStages` and `LevelBounded` are the start of the
constructive analysis. An atom of a type predicate of level 0, with as
many arguments as its predicate, is read at a stage, an ordinal below
Γ₀, of rank ω^stage; a formula of `Tait` is read with its positive atoms
at one stage and its negative ones at another (`staged`). In the
calculus of `LevelStages` an atom that is not decided (a complex one)
has no axiom: at the stage γ it is folded from what its clause says
read twice below γ, once with what is assumed at no stage and what is
concluded at δ₁, and once with what is assumed at δ₁ + g and what is
concluded at δ₂, for some δ₁ + g ≤ δ₂ < γ; its negation is unfolded
from the negation of that, for every such pair. The gap g is 1 for an
atom of `SameType` and 0 for one of `SameMember`: the members of a
domain found to be a type at δ₁ are asked for at δ₁ + 1, and a member
is asked to be of a type found at a stage below its own. A cut on a complex atom is
replaced by one on what it unfolds to, which is of lower rank, so
`VeblenPredicative` eliminates the cuts; with none, falsity has no
derivation, and the boundedness theorem holds with φ for ω^:

```agda
consistent      : ∀ ρ → ¬ (⊢[ α , ω^⟨ ρ ⟩ ] ne (T.atom "Nil") (T.atom "Nil") ∷ [])
not-along-φ-ε₀  : ρ < ε₀ → α < φ ε₀ 𝟘 → ⊢[ α , ω^⟨ ρ ⟩ ] TI ∷ Λ → Refuted (known ι₀) Λ
                → (f : O → Tree) → ¬ (∀ {β γ} → β < γ → γ < φ ε₀ 𝟘 → f β ≺ f γ)
```

These are about an abstract instance: the modules take as parameters
which atoms are facts and fictions, which are complex, and the clauses.
`LevelLemmas` adds what every instance has whose atoms that are not
complex are facts or fictions at every stage: a formula beside its
negation with no cut, at the height ω to its rank, and the stages of a
derivation moved, positive ones up and negative ones down, at the same
height (`identity`, `restage`).

### The proofs of level 0, at stages

`LevelEmbedding`, `LevelKernel`, `LevelTranslation`, `LevelNumerals`,
`LevelFamilies`, `LevelUsing`, `LevelInstances`, `LevelRaising` and
`LevelConsistent` apply the calculus with stages to the kernel. The
fragment (`level-zero`) has every rule, a predicate folded only when it
is evaluation or a type predicate of level 0, and a type predicate of
level 0 unfolded only when the type, its first argument, is rigid: a
term every instance of which is no Pi, Isect, Sigma or Set over a domain
other than Nat and Tree, as its shape shows (`LevelFamilies.rigid`: an
atom, a pair not headed by one of those four names, or one of them with
the domain written `Nat` or `Tree`). In ordinary terms its proofs may
take apart numbers, trees, identities, and the functions, pairs, subsets
and intersections over numbers and trees, at any family; they may build
families over other domains, for instance functions on functions, but
not take one apart (apply such a function, take such a pair apart), nor
a type given only by a variable. The test is on the sequents a rule
is applied to (`LevelUsing`, `Step.Using` with that). Excluded middle
and the model of the types are not used, and nothing is assumed.

First the proofs become derivations of `Tait` (`LevelEmbedding`). An
atom of evaluation is decided by evaluating, one of a type predicate of
another level is false, and the atoms of `SameType 0` and `SameMember 0`
are left open. A proof is then a derivation of what it proves beside the
negations of its hypotheses and of four closure axioms, that each type
predicate of level 0 holds where its clauses do, and its clauses where
it holds and its first argument is soft (no family over another domain:
a premise of equations only). Folding or unfolding an atom is an
instance of one of them, the premise of an unfolding derived from its
truth at the rigid term; the other rules are those of `Embedding` with
the four among the hypotheses (they name no name), and evaluation is as
in `WithEvaluation`. Cut elimination keeps the four in the sequent, and
may instantiate them at any trees.

The calculus with stages for the kernel (`LevelKernel`), a tree put for
each name, decides the atoms `LevelEmbedding` decides, and the atoms of
members of Nat by whether the two are the same numeral, at every stage:
a numeral is a member of Nat whatever the stage at which Nat is found a
type. Every other atom of level 0 is complex, its clause the kernel's at
the trees of its arguments.

A derivation with no cut, of height α, is read at the stages β and
β + ω^α, for every β (`LevelTranslation`): negative atoms of level 0 at
β, positive ones at β + ω^α, the closure axioms left out. An instance
that folds an atom becomes a fold, its premise read twice, at β and at
δ₁ + g for δ₁ = β + ω^α₀, followed by a cut against the other premise.
An instance that unfolds an atom at a first argument that is not soft
is cut against the refutation of its premise, which has no atom of level
0. One at a soft first argument becomes a cut against its negation
unfolded at γ₁ = β + ω^α₀: for every pair below γ₁ the other premise,
read at γ₁, assumes the clause with what it assumes at a stage above the
pair's, and that is what the raising lemma gives:

```agda
Raising : Set
Raising = ∀ k ts → Complex k ts → ∀ δ₁ δ₂ γ θ → δ₁ ⊕ gap k ≤ δ₂ → δ₂ ≤ γ → δ₂ < θ
  → ⊢[ ω^⟨ ω^⟨ θ ⟩ ⟩ , ω^⟨ θ ⟩ ]
      ~ staged 𝟘 δ₁ (clause k ts) ∷ ~ staged (δ₁ ⊕ gap k) δ₂ (clause k ts) ∷ staged γ δ₂ (clause k ts) ∷ []
```

What an atom unfolds to at a pair of stages gives its clause with what
the clause assumes read at any stage above. The only things a clause of
level 0 assumes are members of the domain of a family, in the clauses of
the four types that bind and in those of members of Pi and Isect. The
clauses of members of Nat are true or false outright (`LevelNumerals`).

`LevelRaising` writes the two clauses out (they are the kernel's by
`refl`) and derives the hypothesis for every other clause: there each
disjunct reads the same at the two stages, having no negative atom of
level 0, or is false by an equation, the arguments not matching its
pattern. `LevelInstances` builds such derivations along a formula whose
variables are given trees, at heights that do not depend on the stages.
For a family, the hypothesis says that a member of a domain found a
type at δ₁, at whatever stage it was found a member, is one at δ₁ + 1
(at δ₁ for members of Pi and Isect, whose type is found at δ₁). For Nat
and Tree that is derived too: a numeral is a member of Nat at every
stage, a tree one of Tree at every stage from 1, and nothing else is.
So the lemma holds, with no hypothesis, at every first argument that is
soft, and the translation needs it nowhere else:

```agda
raising-soft : ∀ k x u → Soft x → RaisingAt k (lift x ∷ u)
raising : RaisingHard → Raising
```

where `Soft x` says that x is no Pi, Isect, Sigma or Set over a domain
other than Nat and Tree, `RaisingAt k ts` is the body of `Raising` at
`k` and `ts`, and `RaisingHard` asks for it at the families over other
domains, of types and of members of Pi and Isect.

For the families of types that hypothesis is false in the model of the
stages, in which an atom holds at a stage when what it unfolds to holds
at some pair below and every derivation's sequent holds; so it has no
derivation. The argument is on paper, not in Agda. An identity type
reads the members of its first type, and a member is found only at a
stage above that at which its type is found equal to itself. Let B be
Pi Nat (λ_. Tree), found a type at 4 with its members at 5, f and g two
programs giving the same trees at the numerals, and h a program giving
at each x a program that gives what f gives and is different for each x.
Then t = Pi B (λ_. Id B f f) is found equal to itself at 7, while
t′ = Pi B (λx. Id B (h x) (h x)) is found equal to itself, to t and t
to it only at 8, as `Id B (h x) (h x)` is found equal to
`Id B (h y) (h y)` only once `h x` and `h y` are found one member of B;
the members of t come at 8 and those of t′ at 9. For c and u two programs giving Refl,
`Id t c c` is found equal to `Id t′ u u` at 10 but `Id t′ u u` to
`Id t c c` only at 11: symmetry fails at a stage. With G giving
`Id t′ u u` at f and `Id t c c` elsewhere, d = Pi B G is found equal to
d′ = Pi B (λ_. Id t′ u u) at 11 but to itself only at 12, so d has no
member at 12 and has members at 13. The clause of
T(Pi d (λ_. Nat), Pi d′ (λ_. Tree)) read at (0, 11) and at (12, 12)
holds, as d has no member there, and read at (13, 12) does not: the
hypothesis for δ₁ = 11, δ₂ = 12 and γ = θ = 13 is false. Whether it holds
for the members of Pi and Isect over other domains is not settled.

All the stages are β + x with x below ω^α; from 0 they stay below ε₀,
the heights below ω^ω^τ and the cuts below ω^τ, for τ = ω^α. With
`LevelBounded` (`LevelConsistent`):

```agda
consistent-level-zero : ∀ π → level-zero π ≡ true → check π ≡ just ([] ⊦ Bot) → ⊥
not-along-φ-ε₀-level-zero :
  ∀ Prec p₀ → level-free Prec ≡ true → ∀ π → level-zero π ≡ true → check π ≡ just ([] ⊦ TI Prec p₀)
  → ∀ η (f : O → Tree) → ¬ (∀ {β γ} → β < γ → γ < φ ε₀ 𝟘 → f β ≺ f γ)
types-below-ε₀ :
  ∀ π d d′ → level-zero π ≡ true → check π ≡ just ([] ⊦ EqType (+ 0) (embed d) (embed d′))
  → ∀ η → Σ[ γ ∈ O ] γ < ε₀ × Σ[ α ∈ O ] α < ε₀ × Σ[ ρ ∈ O ] ρ < ε₀
    × ⊢[ α , ω^⟨ ρ ⟩ ] pos (stage type γ) (lift d ∷ lift d′ ∷ []) ∷ []
```

There `u ≺ t` is the order, which has no atom of level 0, read with
evaluation decided and the type predicates of the other levels false
(`order`, `told`).

The last theorem is a measure the type predicates are seen by: a tree
the fragment proves to be a type is one at a stage below ε₀ of the
calculus with stages. So it is for the fixed points of an operator with
no induction over them, whose elements are proved at stages below ε₀
while the theory's ordinal is φ(ε₀, 0). The levels' own theorems are
not measured by either bound: induction for families of types along
φ(ω, 0) at level 0 (`theories/Shared/Ordinals/phiinduction.px`) has for its predicate a
complex atom, which the boundedness theorem does not read; a bound for
it would read such atoms as false of the trees out of reach, and then
folding them asks that what they unfold to not be derived, a reading of
the stages relative to the set out of reach.

What this does not say:

- The three theorems are for the fragment only: proofs that take apart
  a family over a domain other than Nat and Tree, or a type given by a
  variable, are outside it. For the whole of level 0 the calculus would
  have to change so that a domain found a type has all its members by
  the next stage: for instance fold a family over d only when T(d, d)
  has been found, show that a type found equal to itself has all its
  members at the next stage (not established), and have the translation
  derive T(d, d) from the T(d, d′) a proof gives at some higher stage,
  which needs the symmetry and transitivity of the stages up to a rise
  in stage, as derivations; not done.
- The bound on induction is for orders with no atom of level 0.
- The checker of the whole logic is not covered: only proofs that fold
  no type predicate of another level.

## What the language's ordinal theorems are about

The theories of `theories/` prove transfinite induction along orders
given by programs, and name in comments the ordinals they are meant to
reach. The modules `Denote*` say that they do. Each program of the
notations is transcribed case for case as a function on trees
(`DenoteLists`, then each module for its own theory), and an order
given by programs (m, l) is laid along the ordinals below β when the
trees m accepts are read one to one onto them, l being the order of
what they are read as (`DenoteTowers`); it is then a well-order of
order type β.

- `DenoteCantor`: the notations of `ordinals.px`, `isOrdinal` and
  `precedes`, are isomorphic to `Cantor.O`, the ordinals below ε₀.
- `DenoteVeblen`, `DenotePowers`: the terms of `phi.px` over an order of
  indices read as exactly the ordinals below c are read as exactly those
  below φ(c, 0); the lists of `exponentiation.px` over it, as exactly
  those below ω^c.
- `DenoteTowers`: the towers of `towers.px` of every height n are laid
  along γ_n over the notations below ε₀, and along δ_n over the numbers
  (δ_0 = ω, each next one φ of the one before and 0).
- `DenoteEpsilon`, `DenoteSums`: the notations of `epsilon.px` over an
  order read as exactly the ordinals below c are read as exactly those
  below the next ε-number, so the rungs of `ladder.px` are laid along
  ε_n; the sum of `sums.px` along the ladder is laid along ε_ω.
- `DenoteEpsilonFunction`: the order of the ε-function notations of
  `veblen.px` is well-founded on all the notations it accepts, and they
  stand for ordinals below ε_c; but it is not linear on them
  (`not-linear`: ε₀ is written both as [Eps 0] and as [[Eps 0]], and
  neither is below the other). That they are read onto the ordinals
  below ε_c is not proved.
- `DenoteAgreement` holds the transcriptions to the kernel's own values
  of the programs on some trees, by computing; it is written by hand
  from what the kernel prints, not by the tests, so it is kept in step
  with the theories by hand.

## What it rests on

**Agda.** The proof is in Agda's type theory with induction-recursion,
which is far stronger than the logic it is about.

**The Agda being the kernel.** `Step`, `Definition`, `Evaluator` and
`Syntax` are the Haskell written again by hand, to be read side by side
with it. They differ where it does not matter to what is accepted:

- Hypotheses are a list here and a set there.
- Binders carry no hints.
- A clause's placeholders are names of their own kind here; there they
  are the names `$0`, `$1`, ...
- The evaluator is bounded in how deep it nests as well as in its
  steps, by the same number, which is what lets Agda accept it. A step
  is spent on the way into each nesting, so the bound is never met
  first.
- A level is any integer here and an `Int` there, and the two part at
  the least `Int`. A level under the lowest has no universes below it;
  but at the least `Int` the kernel's `n - 1` wraps around, and it has
  a clause for each of some 2⁶³ universes. That level is not covered.

`Shared/Agreement/Agreement.agda` closes part of this gap by computing. It is written by
the kernel's tests (`test/AgdaSpec.hs`) from what the kernel returns,
and Agda checks that its own definitions return the same:

- each predicate unfolded, at a level with the clauses for universes
  and for the level below and at one without;
- the evaluator on some programs, with just enough steps and with one
  too few;
- the checker on some proofs: ones it accepts, with every rule among
  them, and ones it refuses, for every way it has of refusing.

The tests fail if the file is not what they would write;
`ACCEPT=1 cabal test` writes it again. Beyond these instances the copy
is compared by reading.

**The Haskell doing what it says.** Nothing here is about the code
that runs: that sets of formulas, equality of trees held whole, and
the rest of the kernel compute what their definitions say is assumed.
What is outside the kernel needs no trust, since a theorem is only
made by `step`.
