# Bootstrapping reflection one extension at a time

[Language](../README.md) · [Catalogue and proof obligations](RESULTS.md) · [Smaller semantics](REFLECTION.md) · [Research directions](DIRECTIONS.md)

**Yes, there is a useful chain.** Keep a small set of equations that explains how to check a proof, then pass a theorem about the checker to the next extension. Be precise about which theorem gets passed.

* If a new rule is a shortcut, pass **every accepted conclusion has an old proof**. The successor only has to show how to eliminate its own new step. We can iterate this construction inside PX over an arbitrary finite list. [The implementation](../examples/Shared/Reflection/bootstrap.px) and [the truth corollary](../examples/Shared/Reflection/bootstraptruth.px) do this now.
* If a new rule lets us state truth for the previous language, pass **every old step preserves an interpretation satisfying these laws**. Extend the interpretation, prove agreement where the vocabularies overlap, and justify the new cases. This may increase logical strength. PX already has two substantial instances with types and universes. A design for making the iteration cheaper follows below.

These solve different problems. A smaller proof checker can make using a large theory pleasant. It takes additional mathematical strength to justify a new reflection principle.

## A working chain in PX

[`bootstrap.px`](../examples/Shared/Reflection/bootstrap.px) uses the existing evaluation fragment as its reference checker. A witness for `P` is a proof tree that passes `withEvaluation` and for which `checkGiven [] []` returns `Proved [] P`. Take the following as abbreviations for statements about successful runs.

```text
Refines(c)   ≡ ∀ d P. c(d) ⇓ Proved [] P  →  ∃ a. Witness(a,P)
Extension(e) ≡ ∀ c c′. Refines(c) → e(c) ⇓ c′ → Refines(c′)
Certified(es) ≡ ∀ e occurring in es. Extension(e)
```

The seed performs exactly those two checks. Installation is a left fold. Given a certified list and a terminating installation, induction on the list propagates `Refines` for **any** starting checker satisfying it. The inductive hypothesis must quantify over the starting checker, because it changes after the first installation. No information about how many rules or which tags the previous checker uses is needed.

For the example, `P` is `A = A` and `Q` is `B = B`.

| Stage | Proof accepted | Conclusion | How to obtain a base witness |
| --- | --- | --- | --- |
| Seed | `d = AndI (Refl (Const A)) (Refl (Const B))` | `P ∧ Q` | Use `d`. |
| Add `exchange` | `Swap d` | `Q ∧ P` | For the supplied witness `a` use `AndI (AndE2 a) (AndE1 a)`. |
| Add `duplicate` | `Twice (Swap d)` | `(Q ∧ P) ∧ (Q ∧ P)` | Use `AndI b b` on the witness `b` for the previous row. |

Both extensions also have `Old sub` to delegate unchanged. The new checker inspects the previous **verdict**. The existence proof constructs a witness only in the reasoning about that run. The new checker never has to expand the whole old proof. In particular `duplicate` knows nothing about `Swap`.

The concrete product is a PX program that checks proofs in a growing language of rules. The general result is [`every_accepted_conclusion_has_a_base_proof`](../examples/Shared/Reflection/bootstrap.px). With [first-order soundness](../theories/Base/Reflection/firstorder.px) it gives two further kernel-checked theorems in [`bootstraptruth.px`](../examples/Shared/Reflection/bootstraptruth.px).

```text
Certified(es) ∧ install(es,seed) ⇓ c ∧ c(d) ⇓ Proved [] P
    → ∀ fs. trueIn([],fs,P)

Certified(es) ∧ install(es,seed) ⇓ c
    → ∀ d. ¬(c(d) ⇓ Proved [] Bot)
```

This is already a uniform theorem over unbounded finite chains. Its price is visible in `Extension`. Every successful new conclusion must have a witness in the fixed fragment. Accordingly the theorem cannot bootstrap a proof of a genuinely new axiom there.

**Scope.** The certificates are PX theorems. `install` itself performs no certificate check. A checker that always refuses satisfies the invariant, as does a diverging one. The result concerns empty hypothesis lists, permits free variables, and is conditional on successful installation and acceptance. There is no totality theorem, verified extractor or general preservation of old successful runs in this example. The two syntactic wrappers are layers. Arbitrary interleaving of old and new rules throughout a tree would require a generic recursive driver.

### A practical next version

1. Make proof nodes refer to already checked sequents by earlier indices. Have one driver validate references, apply a local rule and append its result. A table invariant says that each stored sequent has an old derivation with the stated hypotheses. This fits the existing citation mechanism. Reject missing, cyclic and forward references.
2. Register a derived rule with a proof of local preservation for **arbitrary** valid premise sequents. Include the exact rule program, base checker, encoding and conclusion in the statement that is checked. Run the certificate through the previously installed checker. A rule must have no opportunity to validate its own registration. A proof checked by a previous checker yields a theorem of the reference logic only if the particular certificate judgment is expressible and the refinement theorem covers it.
3. If the base cannot prove the rule's certificate, one safe alternative is to have the rule return a local proof expansion for each use. Let the old driver check the expansion against the premise slots and claimed result. This often costs less than proving a universal correctness theorem about the rule compiler. Keep the expansion as a shared graph.
4. For usability, separately require totality on well-formed inputs and a translation embedding old proofs. These are needed to show that each stage actually supports the previous workflow. The existing soundness invariant intentionally does not imply them.

A precedent for building stronger proof automation by verifying extensions is [Davis and Myreen's work on Milawa](https://www.cst.cam.ac.uk/~mom22/soundness.pdf). Their verification reaches much further down the implementation stack. Here the Haskell-to-PX correspondence remains a separate project.

## What to encode in the seed

There is a particularly economical reading of “put the rules in the axioms.” Make the **one-step checker equations** available as computation. Keep the **validity** of a step as a separate theorem. For example, a new core could expose these equations, where the premise sequents are already checked.

```text
step(AndI,  Γ ⊢ A, Δ ⊢ B)               = ok(Γ ∪ Δ ⊢ A ∧ B)
step(ImpE,  Γ ⊢ A → B, Δ ⊢ A)           = ok(Γ ∪ Δ ⊢ B)
step(AllI x, Γ ⊢ A)                      = ok(Γ ⊢ ∀.abstract(x,A))   if x fresh for Γ
step(Fold q ts, Γ ⊢ unfold(q,ts))        = ok(Γ ⊢ atom(q,ts))        if arity agrees
```

All unmatched cases refuse. Extend to a complete deterministic definition. Give `Check` a single recursion over a tree or a prefix of a table. Now `Check(quote d) = ok(quote P)` for a small derivation can follow by reduction, with a proof of the equations for an open node available by case analysis. The equations contain a program recognizing derivations. They never authorize the inference “`Check` has returned the code of `P`, therefore assert `P`.”

There are two implementation choices.

* **Keep the kernel.** Describe each node once as data giving the tag, binding positions, premise positions, shape tests and sequent operation. Generate the PX checker, Haskell cases and reusable equations from that description. Prove the PX equations by evaluation once per case and consume them as rewrite lemmas. Generating all three copies reduces drift. Equivalence to an independent specification still needs proof. An untrusted generator is enough if every change produces checkable derivations under today's kernel.
* **Change the seed.** Use trees over a small alphabet with structural recursion, equality, intuitionistic logic and tree induction. Supply structural functions for syntax, simultaneous substitution and a total local verifier. Their equations can be definitional if a termination discipline checks the descriptions. Keep arbitrary recursive user programs as code with a bounded run relation or explicit computation traces. This gives total internal normalization for checking syntax while preserving a partial object language. A general recursive evaluator used as unrestricted definitional equality would sacrifice that decision procedure.

A further reduction is possible for `EvalRun`. A computation certificate can carry the tree of premise runs for the eleven [evaluation clauses](../src/Kernel/Definition.hs). A small checker verifies one constructor at a time, and a fold of that trace constructs an ordinary `Eval` derivation. This trades kernel execution for certificate size. For large closed computations, retaining the fast evaluator with a proved simulation may be the better choice. In either design a proof-describing function can be ordinary executable code. It needs no special operation for semantic self-trust.


## A chain that actually gains strength

Here is a proposed second chain. It is a specification for a language experiment. Only the PX analogues identified below are implemented.

Let `L₀` be a first-order language of trees with the verifier equations, bounded evaluation and structural induction. Let `T₀` be its theory. Each verifier knows the code of its **rule set** as a finite description. A description can be data supplied to a generic step interpreter. Quoting that data again is harmless. All syntax has to be validated at the claimed stage.

| Stage | New vocabulary and axioms | What becomes provable if the obligations below are discharged |
| --- | --- | --- |
| `T₀` | Codes, substitution, evaluation, `Check(rules,d)` and their computational laws | Local equations, replay of concrete proofs, checker transformations, diagonal programs |
| `T₁` | `Sat₀(ρ,p)` for well-formed `L₀` formulas, compositional clauses, induction extended to formulas mentioning `Sat₀` | Soundness of `Check₀`, hence consistency of `T₀` |
| `T₂` | `Sat₁` for `L₁`, including an atomic clause for `Sat₀`, with the same induction policy | Soundness of `Check₁`, agreement on `L₀`, hence consistency of `T₁` |
| `Tₙ₊₁` | One new satisfaction predicate for `Lₙ` and the next instance of the rule package | Reflection for `Tₙ` under its own well-formedness and assignment conditions |

Write `ρ` for an environment supplying all free variables, together with an appropriate stack for bound ones. Either restrict the following equations to good inputs and prove their invariants, or give malformed inputs a specified false reading. Here is part of the proposed **finite compositional theory**, with quantifiers over arbitrary codes, not just a list of disquotations for particular closed sentences.

```text
Satₙ(ρ, Bot)           ↔ ⊥
Satₙ(ρ, Equal s t)     ↔ val(ρ,s) = val(ρ,t)
Satₙ(ρ, Imp p q)       ↔ (Satₙ(ρ,p) → Satₙ(ρ,q))
Satₙ(ρ, All p)         ↔ ∀ x. Satₙ(push(x,ρ),p)
Satₙ(ρ, Atom Satⱼ r t) ↔ Satⱼ(val(ρ,r),val(ρ,t))          j < n
```

In the last line the inner code and environment must pass the stage-`j` tests. The value of `t` need not be a syntactic subterm. The strict decrease in **stage** is what makes this safe. For connectives at one stage the formula decreases. The same design works with a finite table of predicates at each fixed stage, so a variable in the object theory need never be a predicate index. A separately justified model and syntax discipline are needed for such a change. Background on the role of induction and iterated truth is in the [Stanford Encyclopedia entry on axiomatic truth](https://plato.stanford.edu/entries/truth-axiomatic/).

### What exactly can be reused?

Let `Valid(S, Γ ⊢ p)` mean that every assignment satisfying all of `Γ` according to `S` satisfies `p`. Separate two lemmas.

```text
Local(S,R) ≡ every successful step of R on S-valid premises produces an S-valid sequent

Local(S,R) ∧ Check(R,d) = ok(s)  →  Valid(S,s)
```

The second lemma is induction on the verifier's traversal. It talks only about premise access and successful steps. For the first lemma split the proof by **laws of the interpretation**, with parameters for equality, compositionality, instantiation, freshness, the atom table and its equations. This is very close to the organization of [Agda soundness](../agda/Base/Consistency/Soundness.agda) and the hypothesis of [PX higher soundness](../theories/Base/Reflection/soundhigh.px).

PX already has a particularly good example of choosing the weakest useful interface. [`sound_whatever_it_is_handed`](../theories/Shared/Evaluation/soundness.px) reasons about [`runWith`](../self/eval.px) with a parameter for the function that spends fuel. It assumes **nothing** about that function. On a successful run it only needs upper bounds from `max`, correctness of successful lookups and correct comparison answers. Fuel discipline matters to termination and completeness. Soundness of returned values is independent of how the fuel was managed. [`interpreter.px`](../theories/Shared/Evaluation/interpreter.px) instantiates the three laws. The same factoring would let the proof traversal ignore how a predecessor obtained a valid premise sequent.

Take the move from `T₁` to `T₂` as a test.

1. Prove old-language agreement `Sat₁(ρ,p) ↔ Sat₀(ρ,p)` on well-formed `L₀` codes by formula induction. Reuse old **closed theorems** by inclusion. An old proof of soundness for `L₀` can be transported across this equivalence for sequents entirely in `L₀`.
2. A modus ponens node may now contain formulas mentioning `Sat₀`. It is outside that agreement lemma. Instantiate the old **proof of the rule** with `S = Sat₁`. It uses only the implication law, so it still works. Similarly, reuse the quantifier rule with instantiation and assignment independence proved for the extended syntax.
3. Justify the new old-language atom. Under `Sat₁` a statement about `Sat₀` reduces to actual `Sat₀` on the computed arguments. For example the `T₁` axiom expressing satisfaction of an implication reduces exactly to the `Sat₀` implication law already available. This is why one need not rederive the whole semantics of `L₀` from the bottom.
4. Check the induction rule for motives mentioning `Sat₀`. In the soundness argument the motive becomes `x ↦ Sat₁(push(x,ρ),p)`. Induction must be available for this new formula. If the seed had frozen induction to `L₀`, this step would fail even with all the right truth equations.
5. Assemble the local cases and apply the verifier induction. Recover `Con(T₁)` by specializing to the empty hypotheses and `Bot`. Recover each old-language reflection instance by disquoting its fixed conclusion.

The key design decision is to save the **parametric local proof**, not just its last theorem at one fixed interpretation. In a first-order kernel that parameter can be a tree program producing proposition codes, together with first-order statements of its laws. In a version with primitive satisfaction it can instead be a proof template elaborated separately at each successor. Counting those as one universally quantified object-language theorem would overstate the result.

### The closest route in this repository

PX already pays for a more general semantic vocabulary than a tower of `Sat` predicates. It has program-indexed types and a universe for the level below. Keep [`meaningAt`](../self/meaning.px) if the same project should also prove results about extensional computation and induction along program orders. A satisfaction-only core would be attractive for reflection alone. Recovering function spaces, dependent families, and the current ordinal arguments there would be a new mathematical project.

Use the bound computed by the [selector](../self/firstorder.px) from folds in a proof and its supplied table. The untyped evaluation fragment is the base. The next semantic increment interprets `SameType 0` and `SameMember 0`. The next adds the two level-1 predicates. Here is a plausible successor construction.

* Package [`unfoldsTrulyHigh`](../theories/Shared/Reflection/typinghigh.px) at the previous level and [agreement](../theories/Shared/Reflection/lowering.px) for formulas whose atoms all lie below the new threshold.
* For an older predicate with a fixed table, prove by syntax that its unfolding also uses only older atoms. Move its old equivalence across agreement in both directions. This requires the stronger **vocabulary** bound, not just a proof filter.
* For the newest pair, instantiate one proof for the common binder, identity and ground clauses, then handle the newest universe and `lower` as the two changing cases. Apply [`soundhigh`](../theories/Base/Reflection/soundhigh.px) unchanged.
* Emit an actual checked instance at the next numeral. A good acceptance test would be a `typingthree` and corresponding selector result generated without copying the level-2 table proof by hand. [`typingsuccessor`](../theories/Shared/Reflection/typingsuccessor.px) is that single text. Imported at its numeral, it closes the tables through truth 3. The truth-3 selector instance has not been checked yet.

Two complications deserve early tests. Raw table generation changes the disjunction with level. And agreement about lower atoms in a *formula* cannot be inferred merely from a bound on folds in a *proof*. Keeping these obligations explicit avoids a plausible but circular appeal to yesterday's soundness.


## Three ways to reduce the price of a successor

### 1. Make the universe table constant in size

At level `n+1` both type and member tables enumerate **every** universe `i ≤ n`, then include `lower` from `n`. Keep only the newest universe `n` and `lower`. At level 0 keep neither. The common clauses stay put.

For example `M₂(U 0,a,b)` now follows from `T₀(a,b)` by introducing `M₁(U 0,a,b)` and lifting it once. In general induct on the distance from `i+1` up to the target. Every old universe introduction is recovered. In the other direction, when unfolding an old judgment, a deleted disjunct for `i < n` gives the judgment at `n` by that same induction, hence supplies the shorter `lower` disjunct. This reasoning applies to type equality as well as membership. No lowering of arbitrary members is required.

**Checked here.** [`Universes.inherited`](../agda/Shared/Semantics/Boundaries.lagda.md) proves the arbitrary-distance introduction lemma parametrically in Agda. [Two PX derivations](../examples/Shared/Types/stability.px) use just those introductions for `U 0` at level 2.

[`Successor`](../agda/Shared/Semantics/Successor.lagda.md) proves a stronger result about the **actual generated formulas**. For either predicate, at any natural `n` and any assignment and arguments of the right arity, it proves

```text
(unfoldₙ(args) → Atomₙ(args)) →
   (unfoldₙ₊₁(args) ↔ shortTableₙ₊₁(args))
```

This works with arbitrary interpretations. Put the old universe disjunct into the previous table at the very same slot values, fold once, and use that as the witness for `lower`. In the reverse direction all shortened disjuncts are present in the full table. The module then instantiates this with [`Typing`](../agda/Shared/Semantics/Typing.agda) to prove both shorter fixed point equations in the existing model, unconditionally. This is a concrete example of an extension depending on **one direction of one previous law**.

The equivalence concerns meaning. Changing the literal output of `unfold` changes proof data, inversion case counts and the agreement fixtures. A safe first implementation is a derived, shorter case analysis with an expansion into today's proof format. A version change or translation would be needed before removing the longer format.

This is my first choice for simplifying the higher **tables**. It turns a growing list of essentially identical cases into one static successor template, at the cost of longer proofs when directly reaching a very old universe. The numeral size and the need to transport older meanings remain.

### 2. Remove the premise guard locally, or shrink it for arbitrary inputs

[`stability.px`](../examples/Shared/Types/stability.px) checks the following ideas in the existing logic. Write `G(P,Q) = Isect P (const Q)` and define

```text
Stable(P) ≡ T₀(P,P) → ∀ x y. M₁(P,x,y) → M₀(P,x,y)
```

The direction missing from cumulativity is needed only if `P` was already a low type. A high implication obtained directly from `Isect` applies immediately. If it came from `lower`, invert its **low formation** to get `T₀(P,P)`. Use `Stable(P)` on the supplied high premise. Apply the existing low elimination lemma and lift the result. This is `unguarded_elimination`.

There is a useful variance calculation here. To prove **stability of the implication itself** it suffices to know `Stable(Q)`. A low input can always go up. Apply the high implication to it and use low formation at that same input to get low typehood of the output. Now descend by stability of `Q`. No assumption on `P` is needed for this direction.

The file proves stability for `Tree`, the newest universe (vacuously), identities over stable types, occupied types, nondependent pairs, conjunction, disjunction, implication, and universal and existential codes under the stated conditions on their fibres. All atoms of the current level-1 truth translation have an outer identity over `Tree` or `U 0`. This suggests strengthening the recursive meaning theorem to return stability along with formation and canonicity, and using the plain implication in a new translator. **The end-to-end theorem for such a modified translator is still to be built.** An arbitrary family supplied to an ordinal proof need not come with this invariant.

For arbitrary well-formed high premises there is a second, independent solution. Use the newest universe as an inhabited indexing type.

```text
Box(P) = Isect (U 0) (const P)
P ⇒ Q  = Isect (Box(P)) (const Q)
```

`Box(P)` cannot be a type at 0, so its stability is immediate. Its high members are **exactly the original related pairs in `P`**. One direction returns the same pair at every index. For the other instantiate at `Tree in U 0`. The file proves formation, both transports, and the exact two-way law `boxed_implication` for arbitrary high types `P,Q` and arbitrary members `w,v`. The existing guard uses `Sigma highTrue (const P)` and changes the witnesses to `Refl :: x`. This alternative preserves them. It still uses a guard, and the proof here is for the 0-to-1 step. A higher-level implementation must prove the corresponding non-formation lemmas through repeated `lower` cases.

The [Agda lemma `stable`](../agda/Shared/Semantics/Boundaries.lagda.md) proves general stability in the model at every natural level. Adding that implication as a kernel rule would make elimination simpler for arbitrary PX codes. It is an **axiom extension** until internal derivability or conservativity is proved. Model soundness alone does not establish either, nor does it discharge the bounded `Raising` obligation in the staged analysis.

### 3. Induct on what the checker actually sees

[`fields.px`](../examples/Shared/Reflection/fields.px) gives a small, checked change of proof structure. A constructor is a list. PX already has a notion of list lookup in [`entry`](../theories/Shared/Mathematics/lists.px), so use it directly. For a program `f` of an extra argument `k` and a tree `t` write

```text
P(t)      = ∀ k. ∃ w. f(k,t) ⇓ w
Fields(s) = ∀ i x. Eval 0 s (Var i) x → P(x)
```

To establish `∀t. P(t)`, supply the atomic case and `Fields(ts) → P(tag :: ts)` for all `tag, ts`. Prove `P(t) ∧ Fields(t)` by ordinary binary induction. At a pair, the tail hypothesis proves the node case. Every lookup then returns either the head, covered by the head hypothesis, or a field of the tail. This works on malformed trees too. It has no dependence on the largest arity in the grammar.

The file applies this one lemma to the actual [term and formula validators](../self/formula.px). For a universal quantifier the *same* child hypothesis can be instantiated at `k` and `S :: k`. The examples reuse existing auxiliary termination theorems. The lemma as checked quantifies over totality goals of this shape. For general soundness motives one could generate the same proof with the motive substituted, or quantify over proposition-valued families in a stronger fragment.

**Does this actually save work?** Count the local inference nodes in the recorded Haskell proofs. Strip the outer naming rule, count each interior `Cited` as one node and do not traverse its referenced proof. The counts are reproducible with this fold over [`Kernel.Thm.Proof`](../src/Kernel/Thm.hs) after loading each file with [`Script.Load`](../src/Script/Load.hs).

```haskell
size :: Proof -> Int
size (Proof (Cited _ _)) = 1
size (Proof rule) = 1 + sum (fmap size rule)
```

| Local proof bodies | [Current validator proofs](../theories/Shared/Checking/termination.px) | [Using fields](../examples/Shared/Reflection/fields.px) |
| --- | ---: | ---: |
| Shared field induction lemma | — | 540 |
| Term validation | 71,193 + 6 | 71,154 |
| Formula validation | 68,482 + 6 | 68,448 |
| Total | 139,687 | 140,142 |

The sixes are the final specializations of the original stronger lemmas. The compared blocks including their definitions take 132 lines in the original and 98 lines in the example, excluding imports. The statement order of the final quantifiers differs. The formula example reuses the existing list-of-terms lemma, which itself cites the original term result. These local counts exclude the bodies of dependencies. The shorter scripts barely move the cost in rule nodes. Both still expose the same low-level runs. In the bootstrap example the corresponding counts are 8,878 for the general installation proof, 20,567 for `duplicate` and 30,861 for `exchange`. This suggests measuring the effect of helper equations on the local extension proofs next.

Further opportunities include the following.

| Recurring labor | Smallest change worth trying | What still needs a proof |
| --- | --- | --- |
| Calls on deeper subtrees than the immediate fields | Derive course-of-values tree induction once. Strengthen the motive at `t` to hold for every subtree of `t` including `t`. Generate a tactic giving hypotheses for each recursive position. | Decompose a proper subtree of a pair into a subtree of either half. For malformed data retain a refusal case. |
| Repeated `symex` with large fixed depths | Prove equations for named helpers at the level of `applies` and make the tactic compose them. Split checker traversal from a single local rule function. | Both directions for successful calls, and explicit totality if required. Keep the exact closure and environment in the proof of each equation. |
| Substitution, weakening and freshness repeated for each interpretation | Simultaneous substitutions and their composition laws, plus an environment agreement lemma parameterized by the atom interpretation. See the [Autosubst approach](https://www.ps.uni-saarland.de/Publications/documents/SchaeferEtAl_2015_Autosubst_-Reasoning.pdf). | PX canonicalizes closed pairs, and proofs can inspect raw terms. Prove re-canonicalization commutes with interpretation. |
| Huge quoted derivations | Preserve sharing with indexed sequents, cache local derivations, compose verified traces of checker execution. Start with the existing [standalone encoding](../src/Encode.hs) and check small instances both ways. | The incompleteness theorem currently needs a proof that cites nothing. Either translate sharing away with a proved bound on support, or prove the needed generalization to compatible tables. |
| Unbounded atom stocks | Encode names as bit lists over finitely many constructors. Give fresh-name generation a constructive bound. | A pair can be split by today's programs, an atom cannot. A faithful change requires a tagged representation and a simulation, or a deliberately different language. |

The table describes further proposals for shortening proofs. Neither a faster evaluator nor a smaller rule count is by itself evidence of simpler reflection. Measure the size of generated derivations, cost of replay, number of extra lemmas at the next level and the assumptions used. In particular the new example proves a useful interface, without a claim of improved runtime for the large existing scripts.


## Where a chain has to stop

There is no single threshold measured in primitive instructions. Consider five demands independently.

**1. Code can be very small.** A single leaf and binary pairing suffice to encode a finite signature by distinct tree shapes. One can compile branches on tags to destructors and tests. That says little about proof convenience. Replacing the `App` clause with a long recognition computation would move the same distinctions into every simulation proof. Conversely, adding primitive syntax eliminators with certified expansions can leave logical strength unchanged. The useful unit to minimize is a trusted **law** together with its adequacy argument.

**2. Quotation and evaluation can coexist.** The present partial language exhibits this. A *total* sublanguage with at least two distinct Boolean results cannot have a same-language total universal evaluator correct on all its own unary Boolean programs, including the diagonal one. If `U` were such an evaluator, `d(x) = flip(U(x,x))` at its own code would give a Boolean equal to its complement. This uses representable codes, closure under diagonal application and a fixed-point-free result operation. Bounded evaluators, partial evaluators, or evaluation of a smaller language escape the argument. The [PX halting proof](../theories/Shared/Computability/computability.px) makes the partial case concrete.

**3. Code equality and extensional equality serve different clients.** If two programs have different trees but are related as functions, the program testing equality with the first tree distinguishes them. It cannot respect that function PER as a map into Booleans with discrete equality. Keep the intensional representation available and prove extensionality where needed. Reduction under `Lam` or changing capture order can change an observable output. Indiscriminate normalization of quoted code would invalidate genuine PX statements.

**4. A truth predicate needs a boundary.** Suppose full diagonalization gives `L ↔ ¬Sat(⌜L⌝)` and disquotation applies to `L` itself. We get `L ↔ ¬L`. Assuming `L` gives a contradiction, hence `¬L`, and the reverse implication gives `L`. Intuitionistic reasoning already suffices. A hierarchy avoids the crucial instance. A partial truth theory could instead restrict disquotation to grounded formulas, at the cost of proving groundedness whenever using it. Merely making the evaluator partial does not restrict the logical truth axioms. See [Tarski's undefinability result](https://plato.stanford.edu/entries/goedel-incompleteness/) and [typed and untyped axiomatic truth theories](https://plato.stanford.edu/entries/truth-axiomatic/).

**5. Proof checking and self-reflection have different limits.** For a sufficiently expressive effective theory `T` with diagonalization and the usual provability conditions (provable theorems are provably provable, provability distributes over implication, and provability implies provable provability), Löb's theorem gives

```text
if T proves Prov_T(⌜P⌝) → P, then T proves P.
```

Taking `P = ⊥` rules out that self-consistency proof for consistent `T`. The exact predicate and conditions matter, as detailed in [Raatikainen on incompleteness](https://plato.stanford.edu/entries/goedel-incompleteness/). Applying this result to the concrete stock-restricted PX predicate would require establishing the relevant conditions. It does not close [the missing PX replay](RESULTS.md#what-is-still-conditional).

In particular distinguish the following.

* For every fixed numeral there is a separately checked proof at a higher level.
* A program gives a bound for each supplied proof, and the theory proves soundness for several bounded fragments. This is where [the selector](../theories/Base/Reflection/selectortwo.px) stands.
* A program produces a **proof** for every instance of a family, with one verification of that producer. Compare [Artemov, Definition 4.4](https://arxiv.org/html/2611.31591v2), where a primitive recursive selector for a family of derivations is paired with a proof verifying it.
* One theory proves the universal assertion that its own checker never accepts falsity.

These quantifiers cannot simply be exchanged. Taking the union of a nested sequence gives a home for all its finite proofs. Each proof uses finitely many stages, so if all stages are consistent and the rules are finitary, their union is externally consistent. A proof of that fact uses the uniform premise about the stages. The union does not acquire such a premise by containing each individual stage theorem. One can add a limit interpretation with its own justification and continue.

## Recommendation

Keep the raw tree machine and the distinction between a program and its PER. First derive subterm induction and local checker equations in the existing calculus. Then expose the shorter successor table as a derived view and try to close the next truth level using just the previous table theorem and the new cases. At the same time test the smaller implication encoding on a copy of the meaning theorem. Use the shared proof driver for the large closed replay if a verified conversion can preserve the required stock and citation conditions.

If the main goal becomes reflection with the least possible semantic machinery, prototype the `Satₙ` chain over the evaluation fragment separately. If the goal includes the current tower inductions, retain the PER hierarchy. The first comparison to make is how much new proof is needed to go from the first successor to the second, with the same quantified soundness statement and the same trust boundary. That measures exactly the reuse the bootstrap is meant to achieve.
