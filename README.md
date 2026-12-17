# A prover over trees

For the proposed foundations, start with [the smaller semantics](astra-notes/REFLECTION.md) and [the research plan](astra-notes/DIRECTIONS.md). For the current system, start with the language below and [the explanation of the three main results](astra-notes/METATHEORY.md).

PX has three uses for the same tree. It can be a value, the code that computes a value, or a description of a proof about that computation. A closure can take its own code apart. A proof can quantify over arbitrary closures, environments and putative proofs, including ill-formed ones. A checker written in PX can replay the proof.

Two results give a sense of the scope.

* [The halting theorem](theories/Shared/Computability/computability.px) constructs the code for self-application **inside the proof**. It refutes a decider for PX programs with no arithmetization of machines.
* [Soundness at level 2](theories/Base/Reflection/firstordertwo.px) quantifies over proof trees, their tables of cited proofs and assignments to free variables. It proves that if the PX checker accepts a conclusion from no hypotheses, with type and membership folds through level 1, the conclusion is true at level 2. The restriction applies to the cited proofs too. This is much stronger than replaying a collection of examples. Extending it to arbitrary levels is still work.

## Reading guide

| Question | Where to start |
| --- | --- |
| What is the language and what runs? | [Programs](#programs), [logic](#logic), [self-hosting](#what-self-hosts) below |
| What are `Eval`, PER equality and the lower-level assertion encoding? | [Evaluation, equality and truth](astra-notes/SEMANTICS.md) |
| How can PX prove consistency, incompleteness and induction beyond ε₀? | [What can PX prove about PX?](astra-notes/METATHEORY.md) |
| Can a program search for proofs using names it cannot generate? | [Proof search up to renaming and one program for both evaluation fragments](astra-notes/RENAMING.md#one-program-in-the-empty-environment) |
| What does proof sharing buy us? | [Numbered proofs, replay and memory measurements](astra-notes/SHARING.md), [fresh table keys](astra-notes/ATOMS.md#fresh-keys-in-the-present-logic) |
| Can a short-description bound replace an index for a difference test? | [General PX compiler](astra-notes/PX-GENERAL.md), [induction and consistency](astra-notes/RANK-REFLECTION.md), [numerical ω](astra-notes/PX-OMEGA.md), [ω·2](astra-notes/PX-BLOCKS.md), [tree programs in Agda](astra-notes/OMEGA.md), [finite colours and Cantor blocks](astra-notes/DIFFERENCE.md), [changing the rank presentation](astra-notes/PRESENTATIONS.md) |
| Which results hold, with which quantifiers? | [Catalogue of PX and Agda results](astra-notes/RESULTS.md) |
| Can one program iterate a Busy Beaver score it cannot compute directly? | [Higher Busy Beaver in PX](astra-notes/HIGHER-BUSY-BEAVER.md), [binary-machine experiments](astra-notes/BUSY-BEAVER.md) |
| Can transfinite induction produce a small running program? | [A 560-state candidate and a PX proof of its source program's growth](astra-notes/RANK-DESCENT.md) |
| Can a type that refers to itself justify induction? | [A recursive intersection and a sentence independent of both checkers](astra-notes/ACCESSIBILITY.md) |
| Can a formation proof be turned into a termination proof? | [Graph induction and base certificates for closed computations](astra-notes/GRAPH-INDUCTION.md) |
| What can we prove about higher-order programs? | [Continuity](astra-notes/CONTINUITY.md), [Markov’s principle](astra-notes/MARKOV.md), [Markov as a premise](astra-notes/MARKOV-KERNEL.md), [the explicit diagonal](astra-notes/DIAGONAL.md) |
| Why were the proofs hard? Can the next level inherit the last one? | [Bootstrapping and the limits of reflection](astra-notes/BOOTSTRAP.md) |
| Could a smaller truth language support both reflection and ordinal induction? | [The proposed operation and its limits](astra-notes/REFLECTION.md) |
| What should we try next, and how would we tell whether it worked? | [Research directions](astra-notes/DIRECTIONS.md) |
| How does the external proof work? | [Agda development and its hypotheses](agda/README.md), [simplifying the universe tables](agda/Shared/Semantics/Successor.lagda.md) |
| Can I try a small extension? | [Two new proof rules](examples/Shared/Reflection/bootstrap.px), [truth for any certified chain](examples/Shared/Reflection/bootstraptruth.px), [implication and stability](examples/Shared/Types/stability.px), [induction over fields](examples/Shared/Reflection/fields.px) |

[Consistency](agda/Base/Consistency/Consistency.agda) covers base PX. [Markov.Kernel.Results](agda/Markov/Kernel/Results.agda) studies an extension of the [Haskell checker](src/Kernel/Thm.hs) in Agda. Two further notes are executable Agda modules and live with that development.

* [Boundaries](agda/Shared/Semantics/Boundaries.lagda.md) proves preservation of atom support, downward membership for a lower type in the model, and inheritance of earlier universe introductions.
* [Successor](agda/Shared/Semantics/Successor.lagda.md) uses folding at the preceding level to show that each successor table needs only the newest universe clause alongside the common clauses and `lower`. The shorter equations hold in the model.

## Finding proofs

Under `theories/`, `examples/` and `agda/`, look first for the role of Markov's principle and then for the topic. The executable PX checker and search programs live in `self/`.

| Directory | What the proofs cover |
| --- | --- |
| `Shared` | Common machinery and mathematics independent of Markov |
| `Base` | Results about the original proof system |
| `Markov` | The extended checker and its interpretation, including constructive results about it |
| `Conditional` | Developments that take Markov as an explicit hypothesis where needed |
| `WithMarkov` | PX examples that explicitly assume `markovNil()` |

The directories group related results. For the exact dependencies of an individual theorem, read its statement with `--statements`. Assumptions appear as premises. The [catalogue](astra-notes/RESULTS.md) links the corresponding internal and external results.

## Running it

From the repository root, with GHC and Cabal, try these in order.

```sh
cabal run -v0 prover-exp -- examples/code.px
cabal run -v0 prover-exp -- examples/Conditional/Continuity/diagonal.px
cabal run -v0 prover-exp -- --recheck self/check.px examples/WithMarkov/Continuity/markovrule.px
cabal run -v0 prover-exp -- --statements examples/WithMarkov/Continuity/markovkernel.px
cabal run -v0 prover-exp -- --statements theories/Shared/Computability/computability.px
cabal run -v0 prover-exp -- examples/Shared/Reflection/fields.px
cabal run -v0 prover-exp -- --recheck self/check.px examples/Shared/Types/stability.px
cabal run -v0 prover-exp -- examples/Shared/Reflection/bootstrap.px
cabal run -v0 prover-exp -- examples/Shared/Reflection/bootstraptruth.px
cabal test
```

The kernel checks one logic. A result that uses [Markov’s principle](astra-notes/MARKOV-KERNEL.md) has the form `markovNil() -> A`. Scripts pass the hypothesis like any other argument. The [PX program](self/check.px) `checkMarkov` lets us study a checker that grants the principle.

The [driver](app/Main.hs) loads imports, checks declarations, displays the file's own theorem names and prints `main` if in scope. `--statements` expands the names into their statements, abbreviating large trees. `--recheck` also runs the specified PX checker on each of those theorems with its dependencies and compares the resulting sequents. The larger theories can take minutes even without replay.

For [a theory written relative to a level](theories/Shared/Ordinals/phihigher.px), try `cabal run -v0 prover-exp -- --at 3 theories/Shared/Ordinals/phihigher.px`. The [loader](src/Script/Load.hs) and [level translation](src/Surface/Level.hs) adjust judgments, explicit universe and predicate codes, patterns and tactics, then check the result again. This gives a family of separate derivations. A program can manipulate a numeral naming a level, but the kernel predicate in a particular formula has a static index.

Agda 2.8.0 with standard library 2.4 checks the external results separately.

```sh
cd agda
agda Everything.agda
```

If using a checkout-local library list, supply `--library-file=../vendor/libraries` from `agda/`. [Everything](agda/Everything.agda) imports the development in safe mode. The Haskell tests check the text of the agreement fixtures. Running Agda checks their equations.

## Programs

A closed [tree](src/Kernel/Tree.hs) is a named atom or a binary pair `x :: y`. Lists end in the atom `Nil`. The constructor notation `C x y` denotes `[C, x, y]`. A numeral has a special representation, `0 = Z` and `1 = S :: Z`. In particular `S :: n` and `[S, n]` are different. All of these are inspectable, including closures `Clo saved body`. There are no opaque function identities.

[Kernel.Atom](src/Kernel/Atom.hs) stores common tags compactly and provides a reversible numbering for all names. PX programs observe equality of atoms. See [which names PX needs](astra-notes/ATOMS.md) for the consequences for equality, enumeration and proof search.

The [compiler](src/Surface/Compile.hs) turns functions, recursive definitions, local bindings and pattern matches into [eight instructions](src/Kernel/Code.hs). It quotes global values, captures needed locals, implements recursion by self-application and compiles patterns to tests and bindings. Evaluation is eager.

| Code | Evaluation in environment `r` |
| --- | --- |
| `Var i` | Look up the zero-based index `i`. |
| `Quote v` | Return the tree `v` unchanged. |
| `Pair a b` | Evaluate both and pair their results. |
| `Lam e b` | Evaluate `e` to `s` and return `Clo s b`. Leave `b` as code. |
| `App f a` | Obtain `Clo s b` and `u`, then run `b` in `u :: s`. |
| `Let a b` | Evaluate `a` to `u` and run `b` in `u :: r`. |
| `Split s p a` | For a pair `x :: y` run `p` in `x :: y :: r`. For an atom run `a` in `r`. |
| `Eq a b t e` | Compare the two results as trees and run the selected branch. |

For example, this is a formula of the logic.

```text
Eval 1 Nil (App (Lam (Quote Nil) (Var 0)) (Quote A)) A
```

The function is `Clo Nil (Var 0)`. The body sees `[A]`. The [Haskell evaluator](src/Kernel/Eval.hs) spends five ticks on the application, lambda, saved environment, argument and variable. The **depth** is one. Only `App` adds one to the maximum depth of its three subruns. Its logical rule gives each subrun the same predecessor bound. Other rules preserve the bound. A derivation at depth 1 also works at depth 2. The logical bound is itself a tree, and the rules can inspect its leading `S` pairs without requiring a final `Z`.

There are three different kinds of question here.

* `Eval k r c v` asks for evaluation within an application depth. [`evalAt`](self/meaning.px) decides the bounded question.
* The evaluator uses an expendable **step budget**, charging instruction visits and recursive comparisons in `Eq`. It distinguishes a stuck computation from exhaustion. [The self-interpreter](self/eval.px) threads a binary count and reports the remaining count and depth on success.
* [`halts(c)`](theories/Shared/Evaluation/programs.px) means `∃ k v. Eval k Nil c v`. Both stuck code and an infinite loop can fail to halt in this sense. A budget failure alone proves neither. `applies(f,a,v)` runs `App (Quote f) (Quote a)` in the empty environment at some depth.

Use `def` for a computed value, `def rec` for a recursive program, `code(...)` to obtain compiled syntax and `code[x,h](...)` to spell out environment slots. `notation` abbreviates a term and `define` abbreviates a formula. The latter introduces no new kernel axiom. See [functions as data](examples/code.px) and [factorial](examples/numbers.px).

## Logic

Base PX implements intuitionistic natural deduction over trees. [`step`](src/Kernel/Thm.hs) computes a sequent from the sequents of the premises. Hypotheses form a set, discharged by formula. Binders use indices for bound variables and names for free ones. [Abstraction and instantiation](src/Kernel/Formula.hs) and eigenvariable freshness matter when the proof being checked also contains names. The rules include falsity elimination, substitution of equals, pair injectivity, clashes, decidable **tree equality**, and induction. To prove `∀t. P(t)` prove it for every non-pair and for `x :: y` from `P(x)` and `P(y)`.

Three predicate families have [fixed clauses](src/Kernel/Definition.hs). `Fold` and `Unfold` connect a correctly applied predicate to a disjunction of the forms

```text
∃ clause variables. actual₁ = pattern₁ ∧ … ∧ actualₙ = patternₙ ∧ premises
```

The arities are 4 for `Eval`, 2 for `SameType n` and 3 for `SameMember n`. Evaluation has eleven clauses for eight instructions. The kernel also accepts a successful closed computation via `EvalRun` at its reported depth. The equations alone give no general induction on proofs of a predicate and no least-fixed-point axiom. Much of the development finds a different tree to induct on.

### Markov as a premise

Write `S(c) = ∃k. Eval k Nil c Nil`. The [definition](theories/Markov/Checking/markovnil.px) `markovNil()` abbreviates `∀c. ¬¬S(c) → S(c)`. With premises `mp` of this form and `possible` of type `¬¬S(c)`, use `exact mp[c] possible`. The [example](examples/WithMarkov/Continuity/markovrule.px) shows how to discharge `mp`. [Reductions in PX](examples/Conditional/Continuity/diagonal.px) connect it to other search principles. [Coordinate and prefix continuity](examples/WithMarkov/Continuity/markovkernel.px) use those reductions.

### Types as data

Write `Tₙ(A,B)` for `A = B type at n` and `Mₙ(A,x,y)` for `x = y in A at n`. Typehood and membership abbreviate the diagonal cases. A type code is just a tree. The [model](agda/Shared/Semantics/Types.agda) interprets a well-formed code by a partial equivalence relation (PER). Its domain consists of the values related to themselves. This lets the logic express extensional equalities even though programs can distinguish the underlying trees.

| Type code | What relates two members |
| --- | --- |
| `Tree` | Identical trees |
| `Nat` | The same unary numeral |
| `Pi D F` | On related arguments the two functions return related results in the fibre computed by `F`. |
| `Isect D F` | The same two values are related in every such fibre. No argument is passed to the values. |
| `Sigma D F` | Pairs with related first components and related seconds in the fibre at the first component |
| `Set D F` | Related elements of `D` with an inhabited fibre. The witness is forgotten. |
| `Id D a b` | `Refl` related to `Refl` exactly when `a` and `b` are related in `D`, given formation |
| `U i` at `n > i` | Type equality at `i` |

For each binder, equal domains and families returning equal types on related arguments give equal types. `Id` compares endpoints by membership **or** literal equality. Thus `Id D a b` can be a type even when its endpoints are outside `D`. This is crucial for expressing assertions that may be false. The `lower` clause lifts both judgments from the preceding level. At level 0 there is no universe clause.

Two hazards recur. The premise `Mₙ(D,x,y)` occurs to the **left** of an implication, and a computed fibre `F(x)` can be larger than the whole type code. Naive positive induction and structural recursion on the code both fail here. Also, PER laws and coherence proved about the model in Agda do not automatically become derived rules of PX.

### From a script to a checked theorem

A `theorem … proof … qed` script builds an abstract `Thm` through `by`, which calls `step` and records a `Proof`. The kernel can replay that tree with `check`. [Clause tactics](src/Tactic/Clause.hs) derive introduction and inversion rules from the equations. [Evaluation tactics](src/Tactic/Eval.hs) construct or decompose evaluation proofs. On closed code `evaluate` asks the kernel for `EvalRun` within $10^7$ steps, and `evaluate within N` within `N`. `symex` exposes branches of a run with symbolic inputs. `opaque` can stop at a helper whose specification has already been proved. A short script may thus stand for a very large proof.

With [Truth/disquote](theories/Shared/Truth/disquote.px) imported, `disquote` proves that a closed unary level-zero formula has a code whose level-one truth agrees with the formula in both directions. The [rank extension proof](theories/Shared/BusyBeaver/rankpredicate.px) uses the resulting proposition family to [iterate operations at arbitrary finite orders](astra-notes/RANK-TOWERS.md). The tactic constructs an ordinary replayable derivation.

## What self-hosts

The evaluator, formula operations, clause generator and proof checker all have executable PX counterparts. The parser, compiler, tactic engine, import system and command line are in Haskell. There are three different objects to keep in view.

| Object | How it is checked | What follows |
| --- | --- | --- |
| Haskell `Proof` and `Bundle` | [`by`, `step`, `checkBundle`](src/Kernel/Thm.hs) build proofs and replay an ordered table followed by its root. | Each reference uses the entire sequent of an earlier entry, including its hypotheses. |
| Raw PX tree | [`check` (also called `checkBase`) or the extended `checkMarkov`](self/check.px) checks earlier entries, then the main proof via `checkGiven`. A `Cite` looks up a prior verdict. | A program result `Proved hyps conclusion` or `Refused reason`. Termination, shape and fragment soundness are separate [internal theorems](astra-notes/RESULTS.md). |
| Agda `ProofFor` and `Bundle` | [`Bundle.exact`](agda/Shared/Kernel/Bundle.agda) proves table replay agrees with [`Step.replay`](agda/Shared/Kernel/Step.agda) after expanding citations. | Neither checker accepts `Bot` without hypotheses. Ordinary-model validity for the extended checker assumes external Markov. [Extraction](agda/Markov/Kernel/Results.agda) for the supported goals is constructive. |

`bundleOf t` quotes the complete input to the PX checker, `[table, root]`. [Encoding](src/Encode.hs) assigns binary indices starting at zero in dependency order. Theorem names stay in the source. `proofOf t` discharges references to closed lemmas by implication introduction and application. `statementOf t` exposes the formula. [This example](examples/Shared/Checking/bundle.px) proves by evaluation that `checkBase` accepts both `bundleOf twice` and `[Nil, proofOf twice]` with the same conclusion. It also passes the ordinary bundle through [`numberBundle`](self/numbered.px), a PX program that assigns free variables binary identifiers, and checks the result in PX. Quotation alone produces data. This distinction matters for [second incompleteness](astra-notes/RESULTS.md#what-is-still-conditional).

[Replay](src/Recheck.hs) uses the Haskell evaluator to run the PX checker, comparing verdicts up to hypothesis order. The PX checker must handle malformed input, including out-of-scope variables, bad rule arities, noncanonical terms and missing references. For instance [formula operations](self/formula.px) collapse closed pairs into `Const` and must do so again after substitution. [Lists](self/lists.px) implement the set operations and [definitions](self/definitions.px) reconstruct unfolded formulas as trees.

There is no all-input commuting theorem from compiled Haskell to both other checkers. [Agreement tests](test/AgdaSpec.hs), [self-checker tests](test/SelfSpec.hs) and [theory tests](test/TheorySpec.hs) cover different parts of that gap. Even a proof of agreement of all three kernels would leave the separate question of whether the displayed statement is the one the author intended.
