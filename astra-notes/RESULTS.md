# What has been proved

[Language and implementation](../README.md) · [How the results fit together](METATHEORY.md) · [Design experiments and proposals](BOOTSTRAP.md) · [External proof details](../agda/README.md)

The `theories/` library spans 145 files, 1,901 theorem declarations and about 56,000 lines. This is a map by mathematical dependency. Counts are source declarations, including helper lemmas, before instantiating any file at another level. Use `cabal run -v0 prover-exp -- --statements theories/FILE.px` for the exact statements in a group.

The [two kernel modes](MARKOV-KERNEL.md) share the ordinary rules. The original results below are about base PX and the raw checker `checkBase`. New proofs for `checkMarkov` cover [termination and selection](../theories/markovtermination.px), [evaluation soundness](../theories/markovchecker.px), [the higher levels](../theories/markovhigh.px) and [their selector bounds](../theories/markovselection.px). [Reflection](../examples/markovreflection.px) supplies the Markov premise and the predicate equations through level two. [Incompleteness](../examples/markovincomplete.px) uses the extended checker for both searches.

**Internal** means a theorem constructed in the logic by a PX script, checked with the Haskell kernel. Many of its variables range over arbitrary trees describing programs or proofs. **External** below means an Agda theorem about Agda definitions. An equality test on particular encodings is a third kind of evidence. A theorem in one column does not fill a missing theorem in another.

## Scope at a glance

| Question | PX | Agda |
| --- | --- | --- |
| What happens when we run a program? | Determinism, depth decision, total bounded self-interpreter, soundness and completeness up to existence of a budget | Inductive evaluation, determinism, depth decision, soundness of the transcribed budgeted evaluator |
| Can proof search ignore the spelling of auxiliary atoms? | [A fixed program per fragment](RENAMING.md#one-program-in-the-empty-environment) escapes every proof of nonhalting. Actual nonhalting and absence of a halting proof follow given an unused atom for each tree. | [Canonical search](../agda/Shared/Search/AtomSearch.agda) is complete. [The exact unused atom premise](../agda/Shared/Agreement/SpareAgreement.agda) holds in the string model. |
| Does checking always finish? | Yes for the raw tree checker, including malformed input. Its verdict has a specified shape. | The checker is a total function on an inductive proof syntax. This excludes many malformed trees by construction. |
| Are accepted sequents valid? | Plain consistency, full first-order and evaluation soundness, then type folds through levels 0 and 1 at the next respective levels | Base PX at all levels constructively. For Markov, ordinary validity assumes external Markov. [Consistency and extraction for specified goals](../agda/Markov/Kernel/Results.agda) are constructive. |
| Does equality of types determine equality of their member relations? | Specific constructors and conditional closure lemmas. No analogous global theorem in the library. | Yes, including coherence between levels in the model. |
| Can the logic prove its own consistency? | Several lower-fragment results. A stock-relative second incompleteness argument still has a proof-checking hypothesis. | No accepted proof of falsity in the transcription. A separate staged analysis assumes `Raising`. |
| How far does induction reach? | Along concrete program orders for families of type codes, including finite Veblen towers | Exact ε₀ for a specified **fresh atom** test, separate external denotations for the PX orders. No exact ordinal here for the full family test. |

## Computing and doing mathematics internally

| Files | Result and scope |
| --- | --- |
| [programs](../theories/programs.px), [computability](../theories/computability.px) | Halting and application are existential evaluations. Self-application of the looping closure has no value at any depth. No program answers on all code and returns `True` exactly for the halting code. |
| [recursion](../theories/recursion.px), [cantor](../theories/cantor.px) | An operational fixed point for a program transformer, reasoning about successful applications in both directions even for partial computations. A Rice theorem for total extensional tests (if one input gets `True`, all do), and a diagonal obstruction to listing all total Boolean classifiers. |
| [arithmetic](../theories/arithmetic.px), [lists](../theories/lists.px), [pigeonhole](../theories/pigeonhole.px), [groups](../theories/groups.px) | Addition laws including commutativity and associativity, a list lookup lemma, pigeonhole via indices, and Cayley via faithful translations acting as permutations. |
| [types](../theories/types.px), [members](../theories/members.px) | Numerals, identity, inversion and extensionality rules. Two distinct trees compute equal functions on naturals. Every member has a program by taking itself. This witness need not respect extensional equality as a map into raw code. The example refutes the identity map as such a selector, leaving the general selection question separate. |
| [parametricity](../theories/parametricity.px) | A polymorphic endomap of the specified intersection type acts as the identity in its argument type. Instantiate it at a singleton subset at level 0 through `U 0` at level 1. The conclusion is `∃ u. applies(f,a,u) ∧ M₁(t,u,a)` for `T₀(t,t)` and `M₀(t,a,a)`. General relational parametricity and continuity of all operations on computable reals are outside these results. |
| [Continuity](CONTINUITY.md), [diagonal proof](../examples/continuitycore.px), [finite tables](../examples/continuity.px) | For level-0 endomaps of `Nat → Nat`, a coordinate modulus exists under double negation. Markov's principle for evaluation suffices for a positive modulus for any output prefix. [Agda](../agda/Conditional/Continuity/Continuity.agda) proves numeral canonicity and totality at every level. The continuity transfer takes a derivation and Markov's principle as parameters. |
| [Markov's principle](MARKOV.md), [kernel flag](MARKOV-KERNEL.md), [internal reductions](../examples/markov.px) | PX proves equivalence for numeral depth, tree depth, halting and zero search in total PX sequences. The [explicit diagonal](DIAGONAL.md) adds the fixed `Nil` result and checks the split continuity proof. [Safe Agda](../agda/Markov/Kernel/Results.agda) proves consistency of the extension and ordinary witness extraction for specified goals. [Independence](MARKOV-MODEL.md) and [syntactic conservation for restricted classes](MARKOV-CONSERVATION.md) are paper arguments. |

Read the hypotheses of [members](../theories/members.px) closely. `steady(D,F)` asks for transport of **members** across fibres. Knowing that those fibres are equal **types** does not by itself supply that rule in PX. Symmetry and transitivity for functions, sums and subsets are proved under the relevant component conditions, discharged for examples such as functions on naturals. The Agda model supplies general transport by a separate argument.

### Two evaluators inside PX

1. [depth](../theories/depth.px), [determinism](../theories/determinism.px), [evaluation](../theories/evaluation.px) give depth weakening, a common bound for different runs, uniqueness of the value across bounds, and convenient rules with depth existentially hidden. [bounded](../theories/bounded.px) gives a decision theorem at given depth. [deciding](../theories/deciding.px) relates the actual [`evalAt` program](../self/meaning.px) to that relation in both directions.
2. [running](../theories/running.px), [soundness](../theories/soundness.px), [completeness](../theories/completeness.px), [interpreter](../theories/interpreter.px), [counting](../theories/counting.px) treat the [step-counting interpreter](../self/eval.px). It always answers on its inputs. Successful answers report genuine evaluations. Every evaluation can be found with enough count. The final equivalence, suppressing application plumbing, is

   ```text
   (∃ k. Eval k r c v)  ↔  (∃ count d rest. run count r c returns Done v d rest)
   ```

   The proof tracks the count left over for subsequent subcomputations. The number of steps, the logical depth bound and the reported depth have different roles. In particular `Eval k` can hold at a non-minimal bound.

The hard termination case is `App`. Its next body comes from a closure, so code size can increase. Induct on depth first, then code for the cases that do not spend depth, and on the index for environment lookup. The successful-run proof abstracts over helpers, with a particularly weak interface for [fuel management](BOOTSTRAP.md#what-exactly-can-be-reused). For completeness of sequential execution, paying for each premise independently loses the budget needed by the next. The proof works backwards, letting an arbitrary suffix of work survive. This is a good pattern for the proposed proof checker as well.

## From a raw tree to a sound proof

### Totality and the first consistency result

| Files | Contribution |
| --- | --- |
| [termination](../theories/termination.px), [shapes](../theories/shapes.px), [substitution](../theories/substitution.px), [unfolding](../theories/unfolding.px), [checker](../theories/checker.px) | Validation of syntax, list operations, binding and substitution, generation of clauses, then `the_checker_always_returns`. It covers arbitrary input. A shaped successful verdict still needs a semantic proof. |
| [truth](../theories/truth.px), [held](../theories/held.px), [equations](../theories/equations.px), [replacing](../theories/replacing.px), [consistency](../theories/consistency.px) | A cheap [Boolean interpretation](../self/truth.px) suffices for the plain rules. Its treatment of quantifiers and predicates is deliberately degenerate. The plain proof cannot use their rules, induction, or `Cite`. It cannot derive `Bot` with empty hypotheses, whatever citation table was supplied. |

For a concrete source of proof size, a proof of disjunction elimination looks like `[OrE,d,a,b]`. Induction on a pair gives facts about `OrE` and `[d,a,b]`. It gives no fact directly about the third proof `b`. Hence invariants like `soundsWithin` carry the result at the root **and** at the first three entries of any tail. The same encoding tax recurs for formulas, scope, fragment tests and the level selector. [A checked alternative](../examples/fields.px) uses environment lookup to get all the fields in one hypothesis. Another cost comes from turning a low-level run of a helper body in a captured environment into the high-level application needed by a lemma, then using determinism to identify two independently obtained results.

### Truth by producing a type

[`meaning`](../self/meaning.px) computes a type code from an encoded formula, its bound values and an assignment list for free names. `trueIn(bs,fs,p)` says that some code so computed has `Refl` as a member at level 0. A proposition here is a type in which any related pair entails membership of `Refl`. No test of general quantified truth is required.

| Formula | Code, schematically | Why it works |
| --- | --- | --- |
| `s = t` | `Id Tree ⟦s⟧ ⟦t⟧` | Membership tests actual equality. |
| `Bot` | `Id Tree A B` | The distinct atoms clash. |
| `P → Q` | `Isect P (const Q)` | A common member of the fibres works whenever a related pair inhabits the domain. |
| `∀x. P x` | `Isect Tree P` | The domain has exactly diagonal equality on all trees. |
| `P ∧ Q`, `∃x. P x` | `occupied (Sigma P (const Q))`, `occupied (Sigma Tree P)` | `occupied C = Set trivial (const C)` turns existence of a witness into the canonical assertion. |
| `P ∨ Q` | Occupied sum indexed by a tree tag | The `A` branch picks the left, other tags the right. |
| `Eval k r c v` | `Id Tree (evalAt k r c) (Some v)` | Uses the decision theorem at this bound. |

In this table the parts on the right stand for their already translated meanings. At level 0 all other atomic predicates are interpreted as false. This explains a subtle asymmetry in the proof filters. A rule that **folds** a predicate must justify introducing it. An **unfold** from a predicate interpreted as false is vacuously sound. A proof can mention a higher predicate without using its strength.

| Files | Proof obligation |
| --- | --- |
| [propositions](../theories/propositions.px), [meaning](../theories/meaning.px), [tarski](../theories/tarski.px) | Implement the table, prove formation and the introduction and elimination directions of truth for the connectives and binders. |
| [among](../theories/among.px), [environments](../theories/environments.px), [scopes](../theories/scopes.px), [alike](../theories/alike.px), [filling](../theories/filling.px), [independence](../theories/independence.px) | Membership in hypothesis lists, lookup under binders, scope, semantic agreement, instantiation and abstraction, independence of unused free names. |
| [good](../theories/good.px), [sequents](../theories/sequents.px) | Validity of the logical, equality, freshness and tree induction rules under hypotheses. |
| [clauses](../theories/clauses.px), [folding](../theories/folding.px) | Relate generated syntax to the evaluation clauses in both directions, including the rule for successful execution. |
| [firstorder](../theories/firstorder.px) | Induct over the actual checker, propagate soundness through the citation table, specialize to empty hypotheses and refute `Bot`. |

The [filters](../self/firstorder.px) are tests on **proofs**. `firstOrder` allows logical rules, equality, induction and citations. `withEvaluation` also allows `EvalRun`, `Unfold` and `Fold Evaluates`. Both restrict the proofs in the accompanying table. The full validity statement is conditional on the hypotheses holding under the assignment. For no hypotheses the conclusion holds under every free assignment. The library proves this from above, using type judgments outside those fragments.


### Reflecting the type predicates themselves

At a successor level, [`meaningAt`](../self/meaning.px) must build a well-formed proposition even for `SameMember m t a b` when `t` is garbage. Writing `Id t a b` directly would lose formation. There are two independent devices here.

* **Expressing a lower judgment.** At level `m+1` encode `Tₘ(a,b)` by `Id (U m) a b`. For membership take `C = Id t a b`. Let `E` be the intersection over an empty domain, so every pair of trees is related. Let `D` be the subset of `E` requiring a witness in `C`. The code for “`C` holds below” is `Id (U m) (Id D A A) (Id D B A)`. The outer identity is a type regardless of its endpoints. For it to hold, the inner codes must be equal types below. Since `A` and `B` differ literally, their comparison must use membership in `D`. This forces the witness. Conversely a witness gives that comparison. For an older atom the interpreter recursively applies this construction to its lower meaning.
* **Using a high implication.** A high proof of membership in `Isect P (const Q)` can come from `lower`. In that branch modus ponens needs a *lower* member of `P`, while the hypothesis gives a high one. `premiseAt` wraps `P` in a dependent pair whose first component is a true identity over the newest universe. That domain cannot be formed lower. Inversion therefore gets an actual high intersection case. [Two checked alternatives](../examples/stability.px) use local stability or an intersection over `U 0` that preserves the original witnesses.

| Files | What the higher development reuses or proves again |
| --- | --- |
| [instances](../theories/instances.px), [coincidence](../theories/coincidence.px), [hypotheses](../theories/hypotheses.px), [wellformed](../theories/wellformed.px), [evaluating](../theories/evaluating.px), [unfoldedclauses](../theories/unfoldedclauses.px) | Scope, environments, assignments, hypothesis operations, term lists and clause syntax needed by the higher proofs. |
| [liftedzero](../theories/liftedzero.px), [lifted](../theories/lifted.px), [meaninghigh](../theories/meaninghigh.px), [tarskihigh](../theories/tarskihigh.px) | Lower assertions, the new guard, formation of meanings and compositional truth at a successor. |
| [alikehigh](../theories/alikehigh.px), [fillinghigh](../theories/fillinghigh.px), [independencehigh](../theories/independencehigh.px), [sequentshigh](../theories/sequentshigh.px) | Transport of truth through instantiation, fresh names and logical rules with the higher interpretation. |
| [clauseshigh](../theories/clauseshigh.px), [foldinghigh](../theories/foldinghigh.px), [premiseshigh](../theories/premiseshigh.px), [typinghigh](../theories/typinghigh.px) | Read the generated formula as its clauses. Handle evaluation and reconstruct the meaning of type and member premises, including binders with negative domain occurrences. |
| [truthzero](../theories/truthzero.px), [levelsbelow](../theories/levelsbelow.px), [lowering](../theories/lowering.px) | Adjacent truths agree on formulas whose **atoms** are in the older interpretation. This is stronger syntactic information than a bound on what a proof folds. |
| [soundhigh](../theories/soundhigh.px) | Generic implication from `unfoldsTrulyHigh()` to validity and consistency for the language below the selected level. |
| [typingone](../theories/typingone.px), [firstorderhigh](../theories/firstorderhigh.px) | Discharge that premise for the table at 0. Prove soundness and consistency for the `atLevelZero` proof filter using truth 1. |
| [typingtwo](../theories/typingtwo.px), [firstordertwo](../theories/firstordertwo.px) | Discharge it for the next table, including `U 0` and `lower`. Type and membership folds through 1 are sound at 2. |

The thousands of lines in this part buy two distinct things. One is a compositional truth definition in terms of the existing PER primitives. The other is a proof about the **specific executable clause generator**. The latter must recover bound-variable order, arities, fresh variables and the exact disjunction assembled for each level. For one part of it, [`Successor`](../agda/Shared/Semantics/Successor.lagda.md) proves that at any successor it suffices semantically to include just the newest universe and `lower` in addition to the common clauses. It uses the preceding fold, then specializes the result to the model. This simplification has yet to be used in PX's table proofs.

### How high does an individual proof need to go?

[levels](../theories/levels.px) proves that every accepted bundle gets a level from [`selectLevel`](../self/firstorder.px). Logical steps and evaluation need 0. A fold of type or membership at `j` needs `j+1`. Take maxima over subproofs and over entries of the supplied table that have a level. Entries with no level cannot be accepted and are skipped. An unused *levelled* entry can still raise the answer. This is a bound for the supplied representation.

[selectedbelow](../theories/selectedbelow.px), [selectorzero](../theories/selectorzero.px), [selector](../theories/selector.px), [selectortwo](../theories/selectortwo.px) connect that computation to validity. There is a uniform **selection** theorem and separate implications from the selected bound being at most 0, 1 or 2 to the corresponding truth result. A selected bound of 3 is not covered by those implications. The program returning a level and the loader rechecking a relative script do not give a single internally quantified reflection theorem. A further distinction from a selector that returns a **proof** is discussed in [the design notes](BOOTSTRAP.md#where-a-chain-has-to-stop).

## Incompleteness and the alphabet

Use `proves(table,d,p)` as defined in [proving](../theories/proving.px). It requires the evaluation fragment for the proof and table, and acceptance with no hypotheses. The following claims use that particular relation.

* [proving](../theories/proving.px), [reflecting](../theories/reflecting.px) prove **positive completeness** for existential evaluation and halting, and the converses by soundness. From `Eval k r c v` the constructed `EvalRun` may report another depth `d`. Existential introduction hides this difference. A proof of the negative halting formula also implies non-halting.
* [Search](../self/search.px) and [settlement](../self/settling.px) are programs. [search](../theories/search.px), [finding](../theories/finding.px), [atoms](../theories/atoms.px), [settling](../theories/settling.px) establish enumeration over a specified stock of atoms, control the support of witnesses and derive the impossibility of a program finding proofs settling halting for every input. A uniform finder would decide halting.
* [unprovable](../theories/unprovable.px), [sentence](../theories/sentence.px) go further. For **every** tree `w` they give a particular program `g = goedel(w)` that searches for a stock-supported refutation of its own halting. For every assignment, `itLoops(g)` is true, and `g` does not halt. No proof bundle `[table,d]` using only atoms of `w :: g` proves `itLoops(g)`. No bundle at all in this fragment proves `itHalts(g)`.
* [diagonalstock](../theories/diagonalstock.px) and [unrestricted](../theories/unrestricted.px) prove that the **one universal sentence** `∀w. ¬halts(goedel(w))` is true and neither provable nor refutable in this fragment over **any** names. Universal elimination at a stock containing the proof itself gives a forbidden stocked instance. [markovstock](../theories/markovstock.px) and [the Markov example](../examples/unrestricted.px) do the same for the extended fragment and its corresponding sentence.
* [orbits](../theories/orbits.px) and [orbitproof](../theories/orbitproof.px) prove that recoding names as slots preserves and reflects success for both proof tests. [orbitdiagonal](../theories/orbitdiagonal.px) verifies self-application for the witness-returning interface.
* [dovetail](../theories/dovetail.px), [packets](../theories/packets.px) and [packetsearch](../theories/packetsearch.px) verify a shared enumeration allowing gaps and repeated numberings. It reaches every successful proof. [packetdiagonal](../theories/packetdiagonal.px) uses this direction to exclude proofs of nonhalting for one fixed program per sound checker, with no stock bound.
* [realize](../theories/realize.px) assigns distinct names to slots given `spareAtoms()`. [packetcorrect](../theories/packetcorrect.px) proves that a hit then implies an actual proof. [packetresult](../theories/packetresult.px) and [the Markov instance](../examples/packetresult.px) give the full statement for the two evaluation fragments. [Agda](../agda/Shared/Search/SpareAtoms.agda) proves the premise for the compiled occurrence test. See [how the assumptions split](RENAMING.md#two-directions-with-different-assumptions).
* [tableextension](../theories/tableextension.px) and [markovextension](../theories/markovextension.px) show in base PX that every accepted evaluation proof still works in the extended checker. [One program for both fragments](../examples/packetresult.px) follows in PX with Markov. The same atom premise suffices to prove that the program has no result and both fragments lack proofs of its halting.

### What is still conditional

[The contradiction search](../self/contradicting.px), [contradicting](../theories/contradicting.px) and [inconsistency](../theories/inconsistency.px) give a consistency sentence `Con(u) = itLoops(contradictionSearch(u))`. The search does not halt and the fragment cannot prove that it halts. The hard direction asks whether the fragment can prove **non-halting** of this search.

1. [derivability](../theories/derivability.px), [citing](../theories/citing.px), [steps](../theories/steps.px) prove the needed program facts. If `g` halts, its search has found a stock proof of `itLoops(g)`. Its successful computation also supplies a stock proof of `itHalts(g)`. This second proof must keep working under the first proof's citation table. Combining by `ImpE` yields a stock proof of falsity. The contradiction search will find it.
2. [secondincompleteness](../theories/secondincompleteness.px), [unprovedconsistency](../theories/unprovedconsistency.px) reason about proofs **of** those implications. A stock proof of `halts(g) → halts(contradictionSearch(u))` together with a purported stock proof of `Con(u)` would give the forbidden stock proof of `itLoops(g)`.
3. [stepinside](../theories/stepinside.px), [stockedproof](../theories/stockedproof.px), [accepted](../theories/accepted.px) reduce the obligation to a concrete place. The step theorem has a PX derivation. Its statement and standalone proof are quoted as `theStep()` and `theProof()`. The explicit stock includes the proof and the needed tags. There is still a premise `proves(Nil, theProof(), theStep())` for that candidate, or an appropriate proof witness in the general result. This includes the fragment test and successful internal replay.

The source of [stockedproof](../theories/stockedproof.px) estimates about twelve million rules before paying for the checker interpreting each one. The closed replay has **not** been supplied there. The result is conditional and stock-relative. Loading the file, proving a general checker soundness implication, or replaying other proofs cannot discharge the premise. A useful next target is proof-producing replay in smaller shared pieces with a theorem for their assembly.

The [Markov version](../theories/markovincomplete.px) proves the stock-relative first result and excludes a uniform proof finder. Its [consistency search](../theories/markovsecond.px) reuses the [construction of a proof from a stocked run](../theories/stockedrun.px). Base PX proves the new step implication. Unprovability of the new consistency sentence still requires a suitably stocked, citation-free base proof tree for that implication. See [the precise assumptions](MARKOV-KERNEL.md#what-the-new-checker-cannot-prove).


## How far induction goes

There are three different claims one might make about an order. A program compares its notations. A theory proves induction for some class of predicates along the program's relation. A separate mathematical argument identifies its order type. The distinction is observable in this repository.

### The internal test

In [orders](../theories/orders.px), `m` recognizes elements and `l` compares them. `anOrder` requires answers and transitivity. Linearity on members is an extra condition. `inductionAlong(m,l)` quantifies over **programs** `f` returning a proposition at every tree. If for each member, holding at all lesser members implies holding there, the family holds at every member. Here holding means membership of `Refl`. The theorem does not quantify over all mathematical subsets.

| Construction | Internal results |
| --- | --- |
| [ordinals](../theories/ordinals.px), [induction](../theories/induction.px), [wellordering](../theories/wellordering.px) | Computations and order laws for Cantor notations. Build jumps of progressive predicates, prove induction below each finite tower of ω and obtain induction up to ε₀. Specialize uniformly to the truth of a shaped formula with an argument and assignment. |
| [exponentiation](../theories/exponentiation.px), [epsilon](../theories/epsilon.px), [ladder](../theories/ladder.px), [sums](../theories/sums.px), [sumsalong](../theories/sumsalong.px) | Descending lists, next ε-number, a uniform ladder of finite-index ε-numbers, sums including ε_ω and sums indexed by an order. |
| [veblen](../theories/veblen.px), [fixedpoints](../theories/fixedpoints.px), [iterated](../theories/iterated.px) | An earlier ε-function construction, induction over its terms, iteration and fixed points intended to reach φ(2,0) and φ(2,ε₀). The caveat about non-unique notations below applies here. |
| [phi](../theories/phi.px), [phijumps](../theories/phijumps.px), [phiinduction](../theories/phiinduction.px) | A different Veblen term grammar with linearity, jumps preserving progress and induction along the terms over natural numbers, φ(ω,0), already with level-0 families. |
| [typeshigh](../theories/typeshigh.px), [inductionhigh](../theories/inductionhigh.px), [jumpshigh](../theories/jumpshigh.px), [orderhigh](../theories/orderhigh.px), [phijumpshigh](../theories/phijumpshigh.px), [phihigh](../theories/phihigh.px), [phibeyond](../theories/phibeyond.px), [phihigher](../theories/phihigher.px) | Express preservation of progress for **all** lower families a level up. Induction on indices there yields induction on terms one level down, given order and linearity. Instances include φ(ε₀,0) and φ(ε₀·2,0). |
| [towers](../theories/towers.px), [phitwo](../theories/phitwo.px), [phithree](../theories/phithree.px) | Iterate that descent. With `γ₀ = ε₀`, `δ₀ = ω` and each successor `x ↦ φ(x,0)`, the explicit level-0 family instances reach `γ₃` and `δ₄` using levels through 3. |

Why spend a level? To iterate the jump at arbitrary indices the induction hypothesis needs to say that a jump works for **every input family**. A higher proposition can encode that assertion about the lower families. Mere induction for one fixed input fails to supply it when the recursive call changes the input. This is a working example of gaining expressive power one step at a time.

The tower builder and order results can be uniform in a tree encoding height. Each displayed induction proof, in contrast, uses a fixed number of levels. The finite pattern and an external identification of its supremum with Γ₀ do not prove the single internal statement for every height, induction along Γ₀, or an upper bound on PX.

### The external identifications

* [Cantor](../agda/Shared/Ordinals/Cantor.agda), [Veblen](../agda/Shared/Ordinals/Veblen.agda), [VeblenArithmetic](../agda/Shared/Ordinals/VeblenArithmetic.agda), [VeblenCantor](../agda/Shared/Ordinals/VeblenCantor.agda), [GammaZero](../agda/Shared/Ordinals/GammaZero.agda) develop well-orders, operations, the embedding of the ε₀ notations and the approach to Γ₀. [DenoteCantor](../agda/Shared/Denotation/DenoteCantor.agda), [DenotePowers](../agda/Shared/Denotation/DenotePowers.agda), [DenoteEpsilon](../agda/Shared/Denotation/DenoteEpsilon.agda), [DenoteSums](../agda/Shared/Denotation/DenoteSums.agda), [DenoteVeblen](../agda/Shared/Denotation/DenoteVeblen.agda) and [DenoteTowers](../agda/Shared/Denotation/DenoteTowers.agda) identify the corresponding **transcribed** orders, including the tower constructions for every finite height.
* [DenoteEpsilonFunction](../agda/Shared/Denotation/DenoteEpsilonFunction.agda) proves well-foundedness and a bound for the older ε-function notation. It also proves `not-linear`. `[Eps 0]` and `[[Eps 0]]` denote ε₀ and neither is less than the other. Surjectivity onto the claimed segment is not established. An induction proof can be perfectly good for the relation it mentions even when the informal ordinal name overstates the identification.
* [DenoteAgreement](../agda/Shared/Denotation/DenoteAgreement.agda) compares concrete computations by hand-maintained examples. The transcriptions still need a general connection to execution of the compiled PX programs.

## What Agda adds

The [module guide](../agda/README.md) gives the full roadmap and signatures. Here are the important dependencies and the places where the hypotheses change.

### Unconditional model soundness

`Step.check π ≡ just (Γ ⊦ P)` gives `Γ ⊢ P` by [Step](../agda/Shared/Kernel/Step.agda) and [Rules](../agda/Shared/Kernel/Rules.agda). [Soundness](../agda/Base/Consistency/Soundness.agda) obtains validity under every valuation from two obligations, agreement of the predicates with their unfoldings and soundness of successful evaluator runs. [Semantics](../agda/Shared/Semantics/Semantics.agda) and [Unfolding](../agda/Shared/Semantics/Unfolding.agda) handle binding and the meaning of the generated formulas. [Consistency](../agda/Base/Consistency/Consistency.agda) supplies the instances, yielding `sound`, `checked`, `consistent`, `never-false` and `distinct` (in particular no closed derivation equating `Nat` with `Tree` as types). No classical axiom or staged raising hypothesis is needed on this path.

* [Evaluation](../agda/Shared/Evaluation/Evaluation.agda), [Evaluates](../agda/Shared/Evaluation/Evaluates.agda), [Decision](../agda/Shared/Evaluation/Decision.agda) use an inductive evaluation relation. They establish determinism, weakening, the clauses in both directions, bounded decidability and the link from the transcribed evaluator. A bound on nesting in addition to spending fuel makes its termination visible to Agda.
* [Types](../agda/Shared/Semantics/Types.agda) defines evidence that two types agree together with the relation on members indexed by such evidence, using induction-recursion over a previously supplied lower interpretation. A family can use the already defined relation on its domain. This resolves the negative occurrence that blocks a naive inductive declaration.
* The member relation initially depends on **which evidence** introduced the type. One has to change evidence while keeping the relation, turn a comparison round, and compose comparisons that can use different intermediate arguments. Determinism identifies the computed fibres. Domain symmetry and transitivity supply diagonal comparisons like `x ~ x` from `x ~ y`. Coherence then transports the member evidence, including across a lift. [Model](../agda/Shared/Semantics/Model.agda) and [Typing](../agda/Shared/Semantics/Typing.agda) connect these relations back to the actual predicates and equations. [`stable`](../agda/Shared/Semantics/Boundaries.lagda.md) is a short example of the order in which the transports must be used.

This semantic strategy has a close relative in [Anand and Rahli's formalization of the Nuprl PER model](https://nuprl-web.cs.cornell.edu/documents/Anand/TowardsAFormallyVerifiedProofAssistant.pdf). The particular formation clauses and metatheory here are the ones in the Agda source.

### Cut elimination and the other induction test

[Plain](../agda/Shared/ProofTheory/Plain.agda) and [FirstOrder](../agda/Shared/Reflection/FirstOrder.agda) give simpler fragment proofs. Their syntax already includes checked subproofs for `Cited`. The ordinal analysis then asks about induction for a **fresh unary atom** `p₀`. The syntax admits atomic formulas of the wrong arity. No predicate has arity one, so a fold or unfold can never define that atom. The upper-bound argument can vary its reading independently. The class of varying predicates is quite different from a PX program returning types.

| Agda result | Exact scope |
| --- | --- |
| [Exact](../agda/Base/Ordinals/Exact.agda) | In the first-order fragment, with the order equations `Hyp` assumed, construct checked proofs of induction below each finite ω-tower. The boundedness theorem precludes the corresponding induction along an order containing the full ε₀ chain in the specified reading. |
| [WithEvaluation](../agda/Shared/Reflection/WithEvaluation.agda), [ExactEvaluation](../agda/Base/Ordinals/ExactEvaluation.agda) | Allow evaluation folds, arbitrary legal unfolds and running. [ProgramEquations](../agda/Base/Programs/ProgramEquations.agda) proves the equations for the actual transcribed order program in the fragment. The lower proofs have no remaining order hypothesis, and induction for the fresh atom along the whole program order is excluded. |
| [LevelExact](../agda/Base/Levels/LevelExact.agda) | With excluded middle, the full transcribed logic still has the ε₀ bound for this test on [order formulas whose atoms have the declared arities](../agda/Base/Levels/LevelDecided.agda), under the stated conditions on hypotheses and the embedding. The extra clauses cannot refer to the fresh unary atom. |
| [Markov.Discharge](../agda/Markov/Kernel/Discharge.agda) | A derivation of A with no hypotheses in the enabled logic is equivalent to a base derivation of `markovNil() → A`. |
| [MarkovBounds](../agda/Markov/Ordinals/MarkovBounds.agda) | The evaluation and full fresh-predicate bounds survive the three evaluation Markov formulas, including direct uses of `MarkovNil`. The full ordinal bound retains the excluded-middle parameter. |
| [LevelConsistent](../agda/Base/Levels/LevelConsistent.agda) | A separate constructive analysis of proofs folding at most level 0 **assumes** `Raises`. It gives consistency, an obstruction at φ(ε₀,0) for the specified level-free orders, and stages below ε₀ for provable closed type equalities. |

The first two arguments pass from finite proofs to infinitary derivations below ω² with finite cut rank, then eliminate cuts with iterated exponentiation below ε₀. The ω-rule handles the universal cases. Boundedness tracks which elements a cut-free proof can reach. See [Tait](../agda/Shared/ProofTheory/Tait.agda), [Closing](../agda/Shared/ProofTheory/Closing.agda), [Embedding](../agda/Shared/ProofTheory/Embedding.agda), [CutElimination](../agda/Shared/ProofTheory/CutElimination.agda), [UpperBound](../agda/Base/Ordinals/UpperBound.agda), [Gentzen](../agda/Shared/ProofTheory/Gentzen.agda). Proving the lower bound for programs also requires **internal proofs of the defining program equations**. Running a few comparisons externally would not give them.

The staged alternative assigns positive and negative occurrences different stages. In the hard unfold case a domain is found to be a type early, but its members can be supplied late. [LevelKernel](../agda/Base/Levels/LevelKernel.agda) asks for `Raising`, a derivation of the required persistence for the clauses **within height and cut-rank bounds**. [LevelTranslation](../agda/Base/Levels/LevelTranslation.agda) uses it. The semantic fact that a relation is independent of evidence gives no such bounded derivation. The conditional analysis and the unconditional consistency proof therefore coexist. Neither exact ε₀ result bounds the induction for program-generated propositions above.

## How closely the copies track one another

| Haskell | Raw PX | Agda | Remaining comparison |
| --- | --- | --- | --- |
| [Trees](../src/Kernel/Tree.hs), [formulas](../src/Kernel/Formula.hs) | [Encoded syntax](../self/formula.px) | [Syntax](../agda/Shared/Kernel/Syntax.agda), [Equality](../agda/Shared/Kernel/Equality.agda) | Closed subtrees may be stored whole in Haskell. PX recognizes canonical constants and open pairs. Agda omits binder hints and uses intrinsically scoped indices. |
| [Evaluator](../src/Kernel/Eval.hs) | [Counted interpreter](../self/eval.px) | [Evaluator](../agda/Shared/Evaluation/Evaluator.agda) | Machine budgets versus explicit count data. Agda forgets failure distinctions and also bounds nesting. For logical soundness only successes are used. |
| [Definitions](../src/Kernel/Definition.hs) | [Clause tables](../self/definitions.px) | [Definition](../agda/Shared/Kernel/Definition.agda) | Haskell uses reserved placeholder names, Agda distinct slots. Levels are machine `Int`, PX numerals, and Agda integers respectively. The Haskell `minBound - 1` wraparound is outside the correspondence. |
| [Rule step](../src/Kernel/Thm.hs) | [Checker](../self/check.px) | [Step](../agda/Shared/Kernel/Step.agda) | Sets versus lists of hypotheses, raw syntax validation, and citation tables versus recursive premises. Agreement must account for duplicate elimination, freshness, scope and the cache of known formulas. |

[AgdaSpec](../test/AgdaSpec.hs) checks generated text against [Agreement](../agda/Shared/Agreement/Agreement.agda). There are seven unfolding cases, 28 evaluator comparisons and 43 proof cases, including failures and three Markov-enabled examples. Agda checks the equalities by computation. [SelfSpec](../test/SelfSpec.hs) exercises successful and refused inputs and replays selected theories. [TheorySpec](../test/TheorySpec.hs) loads scripts, checks named results and some exact statements. Neither suite universally relates the implementations. A useful bridge theorem would start with **one-step preservation of encoded sequents**, then prove replay for topologically ordered citation bundles by induction. That would also identify the exact residual assumptions about evaluation and encodings.
