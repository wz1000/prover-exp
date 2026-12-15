# How much of a sequence can a PX program depend on?

Write `B` for `Nat → Nat`. A member of `B` is a program that produces a numeral on every numeral. A member of `B → B` can inspect that program's representation. Its membership proof guarantees that replacing the input by an extensionally equal program gives an extensionally equal output.

**The continuity question** asks for a finite amount of input that already settles a finite amount of output. Write `f ≡ₙ g` when the two sequences agree at every index strictly below `n`. For a fixed output coordinate `j` put

```text
Mod(F,f,j,n) = ∀ g ∈ B.  f ≡ₙ g  →  F(f)(j) = F(g)(j).
```

[The PX development](../examples/Conditional/Continuity/continuity.px) proves the following at level 0. These proofs check in base PX. The last two rows take Markov as an explicit premise. The [worked example](../examples/WithMarkov/Continuity/markovkernel.px) derives that premise from `markovNil()` and exports the implication.

| Theorem | Conclusion for every `F ∈ B → B` and `f ∈ B` |
| --- | --- |
| `a_modulus_cannot_be_ruled_out` | For each numeral `j`, we have the actual answer `a = F(f)(j)` and `¬¬∃n ∈ Nat. Mod(F,f,j,n)`. |
| `continuity_with_markov` | Assuming `markovForEvaluation()`, for each `j` there is a numeral `n` satisfying `Mod(F,f,j,n)`. |
| `prefix_continuity_with_markov` | Under the same assumption, for each `k` there is one `n` such that `f ≡ₙ g` implies `F(f) ≡ₖ F(g)` for every `g ∈ B`. |

The last proof combines finitely many bounds by induction. The bound can depend on `F`, `f` and the desired precision. For example, if `F(f)(j) = f(f(0))`, the first `1 + f(0)` inputs suffice. No fixed length works for every `f`. Given any proposed length, choose two sequences with the same sufficiently large value at zero and a difference at the index named by that value. Even for the identity, no finite input fixes the entire infinite output.

All quantifiers over `B` range over total PX programs. The result concerns the computable points of Baire space. It makes no claim about an arbitrary set-theoretic map on all sequences or about a modulus selector that respects equality of programs as functions.

## Why the obvious proof fails

If the only operation on `f` were to ask for `f(i)`, we could list the finitely many indices queried during the computation of `F(f)(j)`. Replaying the run on another input giving the same replies would suffice.

PX can also compare or split the tree for `f`. Consider a program that returns zero immediately on the exact tree for `identity` and otherwise returns `f(0)`. This computes the extensional operation `f ↦ f(0)`. Its execution on `identity` makes **no calls** to the argument. The empty set of queried indices fails to determine the answer. [Two extensionally equal programs with distinct trees](../theories/Shared/Types/types.px) make this distinction concrete.

The reasoning below adapts the Kreisel–Lacombe–Shoenfield theorem on effective operations. See [van Oosten, Computability Theory, Theorem 3.3.5](https://webspace.science.uu.nl/~ooste110/syllabi/compthmoeder.pdf#page=47). Here the program, search, depth and fixed point are all PX objects.

## The self-referential program

Fix `F, f, j` and the observed numeral `a = F(f)(j)`. Abbreviate `F(x)(j)` by `H(x)`. Define `seen(d,i)` to mean that the actual program for `H(d)` gives `a` within application depth `i`.

```text
Eval i Nil (App (App (Quote F) (Quote d)) (Quote j)) a
```

The [bounded evaluator](../theories/Shared/Evaluation/deciding.px) decides this question even for an arbitrary tree `d`. The [fixed-point theorem](../theories/Shared/Computability/recursion.px) gives a program `d` behaving as follows, for any chosen search program `p`.

```text
d(i) = if seen(d,i) then (p d)(i) else f(i)
```

This is a bounded simulation inside `d`. Directly calling `H(d)` to decide the branch could loop. The [proof of the diagonal observation](../examples/Conditional/Continuity/continuitycore.px) establishes two facts.

1. **`¬¬∃n. seen(d,n)`.** Suppose no numeral depth succeeds. Then `d` always copies `f` on numerals. This proves `d = f` in `B`, so `H(d) = a`. A successful evaluation has some tree depth. `every_depth_is_within_a_numeral` puts it within a numeral depth, contradicting the supposition.
2. **A successful search cannot contradict the observation.** Suppose `seen(d,n)` and `p d` returns a total `g` agreeing with `f` below `n`. Wherever the test succeeds, `d` uses `g`. Wherever the test fails the input index is less than `n`, by depth monotonicity. There it uses `f`, which agrees with `g`. Thus `d = g` in `B` and `H(g) = a`.

These are conditional arguments establishing membership of `d` where needed. Assuming `d ∈ B` in advance would be circular. When the search is fruitless, the branch using it may diverge.

## What the search actually enumerates

[The concrete implementation](../examples/Conditional/Continuity/continuity.px) uses [search over a finite stock of atoms](../theories/Shared/Search/search.px). It never tries to enumerate all total programs. Each trial takes an arbitrary pair `b :: xs`, reads a natural `n` from the length of the right spine of `b`, and decodes `xs` as a table of naturals with zero beyond the end. Even malformed trees yield total tables. A non-pair is skipped.

```text
if seen(d,n):
    s = table(xs)
    g(i) = f(i) if i < n else s(i)
    if H(g) differs from a: return g as a successful candidate
```

Every individual trial terminates because `g` is total. The search need only terminate if some trial succeeds. For a particular `d` it always searches in the same order, independently of which input `i` forced the search. The returned candidate may use a different successful depth from the one that triggered the branch.

If a table matches `f` below some successful depth and has a different answer, using that depth and table as the trial leaves the represented sequence extensionally unchanged. Hence the search succeeds. The second diagonal fact rules this out at **any** successful depth. This proves the bound for tables.

To extend the bound `n` to a total `g` with `f ≡ₙ g`, suppose `H(g) = b ≠ a`. Run the same argument centred at `g`. Any successful depth `m` there gives a table bound for `b`. A finite table copying `g` up to both bounds must then have answers `a` and `b`, contradicting determinism. This refutes every possible `m`, contradicting the first diagonal fact for `g`. Numerical equality is decidable, so `H(g) = a`. This use of density needs no assumption of continuity and no second use of Markov's principle.

## Where the logical question remains

`markovForEvaluation()` is the following principle for closed code `c` and a specified result `v`.

```text
∀ c v.  ¬¬(∃n ∈ Nat. Eval n Nil c v)  →  ∃n ∈ Nat. Eval n Nil c v
```

The proof uses it to get a successful depth for the first diagonal computation. It never asks for a decision of unbounded halting or for double-negation elimination on the whole modulus formula, which quantifies over all total programs.

It remains open here whether base PX can prove the positive existence result without this premise. The [countermodel for the Markov premise](MARKOV-MODEL.md) leaves the independence of continuity itself open. [Beeson's analysis of effective operations](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/derived-rules-of-inference-related-to-the-continuity-of-effective-operations/74E4806E41B4E867DADF070B3EEBFE5A) distinguishes sufficiency from necessity in Heyting arithmetic. There, Markov's principle suffices for the continuity theorem, the base theory alone does not prove it, and continuity does not imply the full principle. PX has additional predicates and different rules. Transferring a nonderivability result requires a separate argument.

A useful next experiment is to isolate just the evaluations produced by `the_diagonal_observation`. A termination argument for those particular calls would suffice. Another route is to define a restricted interface where the client can only query `f` and prove a finite replay theorem by induction on traces. Extending that result to arbitrary current PX members would still require proving that all extensional clients admit such a representation.

## Would it be sound to assume Markov's principle?

For a decidable test `P` on naturals, Markov's principle allows the inference

```text
¬¬∃n. P(n)
──────────
  ∃n. P(n)
```

Think of an infinite sequence of test results. We can read any individual bit. We have a proof that an all-zero sequence leads to a contradiction. Markov's principle lets us conclude that some bit is one. The witness search tries successive positions until it sees a one. The logical issue is the justification that this search terminates. See the [Stanford Encyclopedia of Philosophy on constructive mathematics](https://plato.stanford.edu/entries/mathematics-constructive/).

PX uses the test “at depth `n`, does this code return this particular value?” The bounded test always terminates. The principle gives no way to decide in general whether the premise holds. In particular it cannot be applied to arbitrary looping code to obtain a successful depth. Conversely, a search for any PX-computable decidable predicate can be programmed to return a fixed success value when it finds a witness. The [checked PX reductions](../examples/Conditional/Continuity/markov.px) prove the equivalence for searches for a zero of any total PX sequence.

The extension has a precise relative soundness argument in [Continuity.agda](../agda/Conditional/Continuity/Continuity.agda).

* `classical-markov` derives Markov's principle from excluded middle in the metatheory.
* `sound-with-markov` takes Markov's principle for decidable predicates on Agda naturals. For any context Γ and conclusion A, a derivation of A from Γ and the PX evaluation principle then gives semantic validity of A under Γ alone.
* `consistent-with-markov` specializes this to ruling out a derivation of falsity from just that extra hypothesis.

Thus the extension is sound in the intended classical interpretation. The direct proof of full ordinary semantic validity takes a parameter. A [second model in safe Agda](MARKOV.md) now proves consistency of the full extension and recovers ordinary witnesses for a class of goals without that parameter. It does not derive the uniform principle in bare Agda or PX. The distinction matters even for familiar foundations. [Coquand and Mannaa](https://arxiv.org/abs/1602.04530) prove nonderivability of the general principle for a particular dependent type theory with one universe. Their result does not decide the status of the PX formula.

For now keep `markovForEvaluation()` as a named hypothesis. A proof of `markovForEvaluation() → A` can already be checked and reflected with the existing rules. To conclude A from that implication inside a higher-level soundness argument, the higher level must justify the premise. A new trusted proof rule would also need an interpretation in each checker and its soundness proof. No new evaluator instruction is needed.

## Termination and uniformity

[`sequences_return_numbers`](../examples/Conditional/Continuity/continuity.px) and `total_numeric_programs_are_sequences` prove both directions of the level-0 characterization

```text
f ∈ B    ↔    ∀ i ∈ Nat. ∃ v ∈ Nat. ∃ k. Eval k Nil (App (Quote f) (Quote i)) v.
```

One membership proof covers every input. In Agda, `Sequences.total` consumes such evidence and an ordinary natural `i` and produces a natural result and evidence for the run. The depth and the evaluation derivation may vary with `i`. A recursive countdown that returns zero after making one recursive call for every successor in the input has unbounded depth despite having a constant result.

There is a difference between proving membership, possessing a program that happens to be total in the intended model, and checking particular inputs. Checking the first million runs supplies a finite test. The type judgment quantifies over all numerals. The raw programming language admits divergence, and the kernel does not decide membership by running a program on all its inputs.

This distinction also explains the diagonal argument. The hypothesis on `F` lets us use totality on a **known member** of `B`. We initially have only the code of `d`. Hence a direct appeal to the totality of `F` on `d` would assume the missing fact.

## What type does Ω have?

Let `Ω = (λx. x x)(λx. x x)`. The source language evaluates expressions and the logic classifies trees. It matters which question we ask.

* **Running Ω** never yields a value. [`omega_diverges`](../theories/Shared/Computability/computability.px) excludes every depth, environment and result. A successful run of the body would require a successful run of that same body at smaller depth. There is no result to classify at any type.
* **Quoting Ω** gives a finite syntax tree with outer tag `App`. It belongs to `Tree`. It is neither a numeral nor a closure that could take an argument from `Nat`.
* **Vacuous functions** are a real corner case. Let `E = Id Tree A B` for the distinct atoms `A` and `B`. The domain `E` is empty. The `Pi` membership clause only asks about related domain inputs. Every tree, including the code of Ω, belongs to `E → Nat`. This says nothing about what happens if we execute Ω.

## Standard numerals and other models

In the [Agda model](../agda/Conditional/Continuity/Continuity.agda), `canonical-numbers` takes evidence of `x = y in Nat` at any level and returns an Agda natural `i` together with proofs that `x` and `y` are literally its numeral. `numeral-member` proves the converse. Thus the intended `Nat` has precisely the finite trees `Z`, `S :: Z`, `S :: S :: Z` and so on. An arbitrary tree can serve as a depth bound without belonging to `Nat`. The [PX number inversion theorem](../theories/Shared/Types/members.px) and tree induction support ordinary numeral induction internally.

At function types many distinct trees can implement the same function. The domain still matters. A member of `Nat → Nat` may diverge on nonnumerals. Unlike `Nat`, a function type identifies different representations by their behaviour.

There is a separate model-theoretic sense of “nonstandard”. Take the ordinary classical first-order theory of the intended structure. Add a fresh constant `c`, the assertion `c ∈ Nat`, and `c ≠ numeral(i)` for every external natural `i`. A sufficiently large standard numeral satisfies any finite collection of these requirements. [First-order compactness](https://plato.stanford.edu/entries/modeltheory-fo/) gives a model satisfying them all. This applies even if every first-order induction instance is retained. Such a model has an enlarged domain. It does not exhibit an extra finite PX tree, and it is distinct from the specified Agda interpretation.

## What Agda checks

[`Continuity.agda`](../agda/Conditional/Continuity/Continuity.agda) is a safe module. It proves the facts about numerals, totality, Ω and empty-domain functions directly. It also transcribes the formula of `continuity_with_markov` and proves two conditional theorems, `coordinates` and `prefixes`.

1. Supply a derivation of that formula with no hypotheses in Agda's `Rules`, and Markov's principle for decidable predicates on Agda naturals.
2. [`Decision.evaluates?`](../agda/Shared/Evaluation/Decision.agda) supplies decidability at each depth. Numeral canonicity relates the two conventions for natural witnesses.
3. [`Consistency.sound`](../agda/Base/Consistency/Consistency.agda) interprets the derivation in the model. The proof translates lookup in the numeral spine to ordinary `i < n` and takes finite maxima for output prefixes.

The Haskell kernel has checked the PX scripts. The Agda theorem takes the corresponding derivation as a parameter. A complete transfer still needs a checked import or reconstruction of that proof in Agda, or a direct Agda version of the program argument. The question concerns PX programs interpreted in Agda. It requires no principle saying that every Agda function of higher type is continuous. The [witness extraction theorem](MARKOV.md#what-this-changes-for-continuity) and [checked split of the diagonal proof](DIAGONAL.md) explain what else can be recovered constructively.

## Checking the files

From the project root, run the following with Cabal and Agda configured for the project.

```sh
cabal run -v0 prover-exp -- --statements examples/Conditional/Continuity/continuity.px
cd agda
agda --library-file=../vendor/libraries Everything.agda
```
