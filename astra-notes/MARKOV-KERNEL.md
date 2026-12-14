# One closed axiom for Markov search

[The kernel](../src/Kernel/Thm.hs) accepts one new proof leaf with no arguments. `WithMarkov` is the default. Use `--no-markov` for base PX. Both modes parse the same scripts. Only the enabled mode admits the leaf.

```haskell
data Rule r = … | MarkovNil

stepWith WithMarkov MarkovNil = Right (Sequent mempty markovNil)
stepWith Base       MarkovNil = Left (Error "MarkovNil: disabled" [])

markovNil :: Fm0
markovNil = All "c" (Imp (Imp (Imp success Bot) Bot) success)
  where
    success :: Fm1
    success = Ex "k" (Eval (bound IZ) Nil (bound I1) Nil)
```

Under the existential, index zero is the depth k and index one is the code c. The depth is a tree. There is no numeral premise, type predicate or universe level in the axiom.

Write `S(c) = ∃k. Eval k Nil c Nil` and `M = ∀c. ¬¬S(c) → S(c)`. A proof d of `Γ ⊢ ¬¬S(t)` is enough to use the leaf under arbitrary hypotheses.

```text
MarkovNil                    ⊢ M
AllE t MarkovNil             ⊢ ¬¬S(t) → S(t)
ImpE (AllE t MarkovNil) d    Γ ⊢ S(t)
```

Ordinary substitution and implication elimination check the whole instance, including the environment, the result and both negations. The kernel never receives a proposed axiom formula. In a [script](../examples/WithMarkov/Continuity/markovrule.px) write `exact MarkovNil` for the whole principle, or `exact MarkovNil[c] possible` for the last two steps. The evaluator, `EvalRun`, predicate clauses and witness rules are unchanged.

## Why this particular leaf

The [diagonal example](../examples/Conditional/Continuity/diagonal.px) already proves `raw_from_nil` and `nil_from_raw`. The wrapper `Let c (Quote Nil)` tests halting. A second wrapper tests a chosen answer by looping on mismatch. The [reductions](../examples/Conditional/Continuity/markov.px) then give numeric depth and zero search for total sequences. Keeping them in PX lets us audit the entire cost of the stronger-looking principles.

For example, given a theorem `mp : markovNil()` the following proof gives a modulus at every input and output coordinate. The [working example](../examples/WithMarkov/Continuity/markovkernel.px) also gives a single input bound for a whole output prefix.

```px
exact continuity_with_markov (any_depth_gives_numeric_markov (raw_from_nil mp))
```

This leaves [the conditional theorem](../examples/Conditional/Continuity/continuity.px) available to the base logic. The axiom asserts existence. Its proof contains no depth, computation trace or procedure for deciding failure.

## Where the flag matters

[Haskell](../src/Kernel/Thm.hs) offers `stepWith`, `byWith` and `checkWith`. The first inspects one rule on sequents. The second creates an abstract theorem and records the least logic its proof uses. The third checks a whole proof recursively. All three use the same test on the leaf.

A proof containing `MarkovNil` still depends on Markov after discharging an identical hypothetical formula. Conversely `Assume M` still has hypothesis M and makes no use of the primitive. A proof of `M → M` by assumption and discharge works in base PX. This distinction is why the mode cannot be implemented just by deleting M from every theorem's hypotheses.

The [loader](../src/Script/Load.hs) shares parsed source across modes and caches checked imports by mode, path and level. The [driver](../app/Main.hs) labels a dependent theorem `[MarkovNil]` with `--statements`. A theorem proved in enabled mode using only base rules remains usable in base mode.

## The checker written in PX

[The encoder](../src/Encode.hs) represents the primitive by `Cite [MarkovNil]`. The key is a list. A Haskell theorem named `MarkovNil` uses the atom key `Cite MarkovNil`. Even a proof made standalone needs the built-in entry when it uses the axiom.

[The self-checker](../self/check.px) has two starting tables. `checkBase` starts empty. `checkMarkov` starts with just `[MarkovNil] ↦ Proved [] M`, constructed in PX, before checking any user citations. A raw input can shadow the key only with the verdict the checker computes for a submitted proof. The trusted entry has no user-supplied formula. The driver selects the matching checker for `--recheck`. The raw `check` definition is the enabled entry point.

A fragment test accepts citations on the understanding that the table will be justified separately. The original theorems explicitly use `checkBase`. The [table lemma](../theories/Markov/Checking/markovtable.px) exposes how `checkMarkov` checks the cited proofs before the final one. Four steps connect this fact to reflection.

1. [Termination and level selection](../theories/Markov/Checking/markovtermination.px) need only a shaped verdict in the starting table. Both results hold in base PX.
2. [Truth at zero](../theories/Conditional/Reflection/markovtruth.px) assumes M. Tarski's laws identify truth of the coded existential with an actual run. The negative half turns a purported impossibility of a run into the internal negation of the existential. M then gives a run. The positive half puts its depth back under the encoded existential.
3. [The evaluation fragment](../theories/Conditional/Reflection/markovchecker.px) can now use the old proof that checking each subsequent citation preserves a sound table. [At higher levels](../theories/Conditional/Reflection/markovhigh.px), truth of M transfers from the preceding level because its only predicate is evaluation.
4. [Evaluation reflection](../examples/WithMarkov/Reflection/markovevaluation.px) and [reflection at levels one and two](../examples/WithMarkov/Reflection/markovreflection.px) use the kernel leaf in the reflecting theory to supply M. The proofs retain their original restrictions on the rules in the input and its cited proofs. The same proof works when the [selector](../theories/Conditional/Reflection/markovselection.px) supplies the bound. A [plain proof](../theories/Base/Reflection/consistency.px) never consults the new entry, so its consistency requires no Markov assumption.

## What the new checker cannot prove

Take the fragment with evaluation and Markov. In [the search proof](../theories/Conditional/Incompleteness/markovincomplete.px), `searchMarkov u p` enumerates trees made from the atoms of `u`. It returns only upon finding a bundle that passes the fragment tests and makes `checkMarkov` report `Proved Nil p`. The opposite implication needs termination of the test even on malformed trees. Otherwise one bad candidate could hide a good proof later in the enumeration.

For each stock `w`, the program `g = markovGoedel(w)` searches for a proof of `itLoops(g)` with stock `u = w :: g`. If it halted, its own search would refute that run by soundness. A stocked proof that it loops would make it halt. The [result](../examples/WithMarkov/Incompleteness/markovincomplete.px) rules out both answers over that stock. A separate theorem excludes any PX function finding proofs settling halting for every program, with unrestricted output atoms.

The stock limits names alone. Proof size is unbounded. [One fixed sentence](../examples/WithMarkov/Incompleteness/unrestricted.px) escapes all proofs and refutations in this fragment. It says that for every stock the corresponding Markov diagonal does not halt. Instantiate a purported proof at a stock containing that very proof and the two tags needed to instantiate it. This would contradict the result for that stock. For [a single closed program](../examples/WithMarkov/Incompleteness/packetresult.px), M rules out every proof of nonhalting in either evaluation fragment. [Base proofs remain accepted](../theories/Markov/Checking/markovextension.px) when the Markov entry is supplied. [The proof of nonhalting itself](RENAMING.md#two-directions-with-different-assumptions) and the exclusion of halting proofs use the unused atom premise verified separately in Agda.

Now let `b` search for a proof of `Bot` with the same stock. The [second-incompleteness proof](../theories/Conditional/Incompleteness/markovsecond.px) distinguishes two claims.

* **The implication.** Base PX proves that if `g` halts, so does `b`, given the stock of rule tags. A run of `g` supplies a stocked refutation of halting and returns `True`. [The same run](../theories/Base/Incompleteness/stockedrun.px) also supplies a proof of halting accepted under any citation table. Combine them to get a stocked proof of `Bot`. The search for `b` finds it.
* **A proof tree for the implication.** To rule out a stocked proof of `itLoops(b)`, the theorem asks for a stocked proof tree of `itHalts(g) → itHalts(b)` that `checkBase` accepts with no citations. This ensures that it works in the table of any purported refutation. An empty user list for `checkMarkov` alone would still allow the built-in citation. The theorem also requires the tags and `b` itself to use only atoms of `u`.

The consistency sentence is true under M independently of the second premise. The unprovability conclusion remains conditional. The [original quoted proof](../theories/Base/Incompleteness/stockedproof.px) is about the base programs. It does not supply the required tree for these new programs.

## What Agda checks

The index of [`ProofFor`](../agda/Shared/Kernel/Step.agda) determines if a proof can contain the leaf. Ordinary rule checking is shared. `check` takes base proofs and `checkMarkov` takes proofs that may use Markov. Successful replay yields a [derivation](../agda/Shared/Kernel/Rules.agda) with the corresponding index.

[`conditional-proof`](../agda/Markov/Kernel/Discharge.agda) takes an accepted proof of A with no hypotheses and returns a base derivation of `M → A`. Replace each leaf by `Assume M`. Induction tracks where extra copies of M have been inserted among the hypotheses. Joining two contexts can duplicate M, and discharging a formula can delete copies. Closedness of M preserves the two freshness checks. One final `ImpI M` deletes every remaining copy. In the other direction, `extend` lifts any base derivation to the enabled logic and `apply-markov` uses `ImpE` with the leaf. Thus Agda checks both directions of the equivalence for closed theorems.

[`kernel-consistent` and `extract-checked`](../agda/Markov/Kernel/Results.agda) reuse the constructive model through this translation. The latter gives ordinary witnesses for conclusions in `Goal`. The separate theorem `kernel-sound` assumes Markov's principle for decidable predicates on Agda naturals to interpret arbitrary sequents in the ordinary model. [The fresh-predicate bound](../agda/Markov/Ordinals/MarkovBounds.agda) instead embeds the leaf by a fixed classical derivation. The full bound retains the excluded-middle parameter.

For the [first-order fragment](../agda/Shared/Reflection/FirstOrder.agda) alone, the empty interpretation of every predicate validates M constructively. A supposed run proves falsity, which contradicts the double negation of the existence of a run. This model excludes the three rules that run code or use predicate definitions.

These results concern the Agda transcription. [Agreement tests](../test/AgdaSpec.hs) compare concrete proof terms and sequents. A general Haskell-to-Agda proof translation remains open.

## Running the examples

```sh
cabal run -v0 prover-exp -- --no-markov examples/Conditional/Continuity/diagonal.px
cabal run -v0 prover-exp -- --recheck self/check.px examples/WithMarkov/Continuity/markovrule.px
cabal run -v0 prover-exp -- --statements examples/WithMarkov/Continuity/markovkernel.px
cabal run -v0 prover-exp -- --no-markov theories/Markov/Checking/markovtermination.px
cabal run -v0 prover-exp -- examples/WithMarkov/Reflection/markovevaluation.px
cabal run -v0 prover-exp -- examples/WithMarkov/Reflection/markovreflection.px
cabal run -v0 prover-exp -- --no-markov theories/Conditional/Incompleteness/markovsecond.px
cabal run -v0 prover-exp -- examples/WithMarkov/Incompleteness/markovincomplete.px
```

The last four checks load the larger theories. For a small rejection test, run the second command with `--no-markov`. It fails at the explicit leaf.
