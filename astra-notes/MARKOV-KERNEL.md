# Markov as a premise

The [kernel](../src/Kernel/Thm.hs) checks a single logic. Let `S(c) = ∃k. Eval k Nil c Nil` and `M = ∀c. ¬¬S(c) → S(c)`. The [PX definition](../theories/Markov/Checking/markovnil.px) names M as `markovNil()`. The [example](../examples/WithMarkov/Continuity/markovrule.px) uses it like any other hypothesis.

```px
theorem recover_nil :
  markovNil() -> forall c. not (not evaluates(Nil, c, Nil)) -> evaluates(Nil, c, Nil)
proof
  intro mp c possible
  exact mp[c] possible
qed
```

For a derivation d of `Γ ⊢ ¬¬S(t)`, these are the relevant kernel steps.

```text
Assume M                       M ⊢ M
AllE t (Assume M)              M ⊢ ¬¬S(t) → S(t)
ImpE (AllE t (Assume M)) d     Γ, M ⊢ S(t)
ImpI M (…)                     Γ ∖ {M} ⊢ M → S(t)
```

A citation carries its hypotheses. To export a theorem, discharge them. A proof of `M → A` can be applied to a proof of M, or used under a new assumption M. The statement alone tells the reader what is needed. Neither a source name nor a command-line setting can make M a theorem.

The depth k is a tree. M has no numeral premise, type predicate or universe level. Under the existential, index zero is k and index one is the code c.

## Why this particular formula

The [diagonal example](../examples/Conditional/Continuity/diagonal.px) already proves `raw_from_nil` and `nil_from_raw`. The wrapper `Let c (Quote Nil)` tests halting. A second wrapper tests a chosen answer by looping on mismatch. The [reductions](../examples/Conditional/Continuity/markov.px) then give numeric depth and zero search for total sequences. Keeping them in PX lets us audit the entire cost of the stronger-looking principles.

For example, given a hypothesis `mp : markovNil()` the following proof gives a modulus at every input and output coordinate. The [working example](../examples/WithMarkov/Continuity/markovkernel.px) also gives a single input bound for a whole output prefix.

```px
exact continuity_with_markov (any_depth_gives_numeric_markov (raw_from_nil mp))
```

This leaves [the conditional theorem](../examples/Conditional/Continuity/continuity.px) available to the base logic. M asserts existence without supplying a depth, a computation trace or a procedure for deciding failure.

## The checker written in PX

[The self-checker](../self/check.px) defines `check = checkBase` with an empty initial table. The driver runs `check` for `--recheck`. Haskell's [encoder](../src/Encode.hs) uses binary citation indices and has no special case for M.

The same file defines `checkMarkov`, an ordinary PX program for studying the stronger theory. It starts with one entry `[MarkovNil] ↦ Proved [] M`. The key is a list. A later entry with that key shadows it. A theorem about this checker, such as its termination, can be proved without assuming M. Proving that its conclusions are true in the intended interpretation calls for a justification of M.

### Converting a shared proof

Given a raw PX bundle `[entries, root]`, [dischargeMarkov](../self/discharge.px) constructs

```text
[ ([MarkovNil] :: Assume M) :: entries, ImpI M root ]
```

The old citations now point to a checked assumption. Putting it first preserves shadowing. The new entry and outer implication leave all prior entries and the old root intact. The converter does constant work on the bundle structure. Checking still visits the proofs and may carry the extra hypothesis through unions, removals and freshness tests.

[Safe Agda](../agda/Shared/Kernel/Discharge.agda) proves the exact law for **every typed bundle**. Let `grant(P, k, b)` check b with one initial citation `k ↦ Proved [] P`. For a closed P the following equation holds, including when the input fails, retains other hypotheses, or reuses k.

```text
checkBase (discharge k P b) = apply ImpI P to the verdict of grant(P, k, b)
```

Both sides refuse together. A success `Γ ⊢ A` on input becomes `Γ ∖ {P} ⊢ P → A`. The proof relates the two tables entry by entry. A successful lookup has the same conclusion, with [extra copies of P](../agda/Shared/Kernel/Assumptions.agda) possibly interspersed among its hypotheses. The final `ImpI` removes them. No expansion of the shared proof is involved.

**Closedness is also necessary** for this equation to hold for every b. Suppose x occurs free in P. Under the grant, `AllI x (Cite k)` succeeds because the citation has no hypotheses. Under the assumption, x is free in an undischarged hypothesis and `AllI` fails. The restriction is on the uniform conversion. Many individual proofs still work with an open P. A theory that intends a schema can use an explicit universal closure and instantiate it where needed.

[PX constructs this counterexample](../theories/Shared/Checking/discharge.px) for every well-formed P with such an x. It also proves the checking equation given the intermediate table and root runs. [The Markov example](../theories/Markov/Checking/discharge.px) verifies the conversion end to end for every length of a chain in which each step cites its predecessor twice. The initial user key can be `[MarkovNil]` itself.

The general Agda result uses natural keys, typed syntax and a single failure verdict. The raw PX program accepts arbitrary tree inputs, validates syntax and caches known formulas. General preservation for all raw inputs remains open.

A fragment test accepts citations on the understanding that the table will be justified separately. The original theorems explicitly use `checkBase`. The [table lemma](../theories/Markov/Checking/markovtable.px) exposes how `checkMarkov` checks the cited proofs before the final one. Four steps connect this fact to reflection.

1. [Termination and level selection](../theories/Markov/Checking/markovtermination.px) need only a shaped verdict in the starting table. Both results hold in base PX.
2. [Truth at zero](../theories/Conditional/Reflection/markovtruth.px) assumes M. Tarski's laws identify truth of the coded existential with an actual run. The negative half turns a purported impossibility of a run into the internal negation of the existential. M then gives a run. The positive half puts its depth back under the encoded existential.
3. [The evaluation fragment](../theories/Conditional/Reflection/markovchecker.px) can now use the old proof that checking each subsequent citation preserves a sound table. [At higher levels](../theories/Conditional/Reflection/markovhigh.px), truth of M transfers from the preceding level because its only predicate is evaluation.
4. [Evaluation reflection](../examples/WithMarkov/Reflection/markovevaluation.px) and [reflection at levels one and two](../examples/WithMarkov/Reflection/markovreflection.px) take M as an explicit premise. The proofs retain their original restrictions on the rules in the input and its cited proofs. The same proof works when the [selector](../theories/Conditional/Reflection/markovselection.px) supplies the bound. A [plain proof](../theories/Base/Reflection/consistency.px) never consults the new entry, so its consistency requires no Markov assumption.

## What the new checker cannot prove

Take the fragment with evaluation and Markov. In [the search proof](../theories/Conditional/Incompleteness/markovincomplete.px), `searchMarkov u p` enumerates trees made from the atoms of `u`. It returns only upon finding a bundle that passes the fragment tests and makes `checkMarkov` report `Proved Nil p`. The opposite implication needs termination of the test even on malformed trees. Otherwise one bad candidate could hide a good proof later in the enumeration.

For each stock `w`, the program `g = markovGoedel(w)` searches for a proof of `itLoops(g)` with stock `u = w :: g`. If it halted, its own search would refute that run by soundness. A stocked proof that it loops would make it halt. Under M, the [result](../examples/WithMarkov/Incompleteness/markovincomplete.px) rules out both answers over that stock. A separate theorem excludes any PX function finding proofs settling halting for every program, with unrestricted output atoms.

The stock limits names alone. Proof size is unbounded. Under M, [one fixed sentence](../examples/WithMarkov/Incompleteness/unrestricted.px) escapes all proofs and refutations in this fragment. It says that for every stock the corresponding Markov diagonal does not halt. The quotation of the exported theorem is now `M → G`. The example isolates the consequent G and proves the exact equation with that quotation. Instantiate a purported proof at a stock containing that very proof and the two tags needed to instantiate it. This would contradict the result for that stock. For [a single closed program](../examples/WithMarkov/Incompleteness/packetresult.px), M rules out every proof of nonhalting in either evaluation fragment. [Base proofs remain accepted](../theories/Markov/Checking/markovextension.px) when the Markov entry is supplied. [The proof of nonhalting itself](RENAMING.md#two-directions-with-different-assumptions) and the exclusion of halting proofs use the unused atom premise verified separately in Agda.

Now let `b` search for a proof of `Bot` with the same stock. The [second-incompleteness proof](../theories/Conditional/Incompleteness/markovsecond.px) distinguishes two claims.

* **The implication.** Base PX proves that if `g` halts, so does `b`, given the stock of rule tags. A run of `g` supplies a stocked refutation of halting and returns `True`. [The same run](../theories/Base/Incompleteness/stockedrun.px) also supplies a proof of halting accepted under any citation table. Combine them to get a stocked proof of `Bot`. The search for `b` finds it.
* **A proof tree for the implication.** To rule out a stocked proof of `itLoops(b)`, the theorem asks for a stocked proof tree of `itHalts(g) → itHalts(b)` that `checkBase` accepts with no citations. This ensures that it works in the table of any purported refutation. An empty user list for `checkMarkov` alone would still allow the built-in citation. The theorem also requires the tags and `b` itself to use only atoms of `u`.

The consistency sentence is true under M independently of the second premise. The unprovability conclusion remains conditional. The [original quoted proof](../theories/Base/Incompleteness/stockedproof.px) is about the base programs. It does not supply the required tree for these new programs.

## What Agda checks

The index of [`ProofFor`](../agda/Shared/Kernel/Step.agda) determines if a proof can contain the leaf. Ordinary rule checking is shared. `check` takes base proofs and `checkMarkov` takes proofs that may use Markov. Successful replay yields a [derivation](../agda/Shared/Kernel/Rules.agda) with the corresponding index.

[`conditional-proof`](../agda/Markov/Kernel/Discharge.agda) takes an accepted proof of A with no hypotheses and returns a base derivation of `M → A`. Replace each leaf by `Assume M`. Induction tracks where extra copies of M have been inserted among the hypotheses. Joining two contexts can duplicate M, and discharging a formula can delete copies. Closedness of M preserves the two freshness checks. One final `ImpI M` deletes every remaining copy. In the other direction, `extend` lifts any base derivation to the extended logic and `apply-markov` uses `ImpE` with the leaf. This gives the equivalence for derivations with empty hypotheses.

[Certificate construction](../agda/Shared/Kernel/Certificates.agda) turns every derivation back into a proof tree that replays to exactly its sequent. [The two translations](../agda/Markov/Kernel/Certificates.agda) therefore yield actual accepted certificates in both directions. They also take accepted typed bundles as input via [expansion](../agda/Shared/Kernel/Bundle.agda). These translations handle a dedicated leaf and construct trees. The separate `discharge-citation` result specializes the sharing-preserving theorem above to M, represented by an initial table entry. User entries can shadow a citation. They cannot shadow a dedicated leaf.

[`kernel-consistent` and `extract-checked`](../agda/Markov/Kernel/Results.agda) reuse the constructive model through this translation. The latter gives ordinary witnesses for conclusions in `Goal`. The separate theorem `kernel-sound` assumes Markov's principle for decidable predicates on Agda naturals to interpret arbitrary sequents in the ordinary model. [The fresh-predicate bound](../agda/Markov/Ordinals/MarkovBounds.agda) instead embeds the leaf by a fixed classical derivation. The full bound retains the excluded-middle parameter.

For the [first-order fragment](../agda/Shared/Reflection/FirstOrder.agda) alone, the empty interpretation of every predicate validates M constructively. A supposed run proves falsity, which contradicts the double negation of the existence of a run. This model excludes the three rules that run code or use predicate definitions.

These results concern the Agda transcription. [Agreement tests](../test/AgdaSpec.hs) compare concrete proof terms and sequents. A general Haskell-to-Agda proof translation remains open.

## Running the examples

```sh
cabal run -v0 prover-exp -- theories/Shared/Checking/discharge.px
cabal run -v0 prover-exp -- theories/Markov/Checking/discharge.px
cabal run -v0 prover-exp -- examples/Conditional/Continuity/diagonal.px
cabal run -v0 prover-exp -- --recheck self/check.px examples/WithMarkov/Continuity/markovrule.px
cabal run -v0 prover-exp -- --statements examples/WithMarkov/Continuity/markovkernel.px
cabal run -v0 prover-exp -- theories/Markov/Checking/markovtermination.px
cabal run -v0 prover-exp -- examples/WithMarkov/Reflection/markovevaluation.px
cabal run -v0 prover-exp -- examples/WithMarkov/Reflection/markovreflection.px
cabal run -v0 prover-exp -- theories/Conditional/Incompleteness/markovsecond.px
cabal run -v0 prover-exp -- examples/WithMarkov/Incompleteness/markovincomplete.px
```

The last four checks load the larger theories. To migrate a script, remove the old mode flag, add `markovNil() ->` to its statement, introduce `mp` and pass it wherever the axiom or a dependent theorem was used. Check quotations of changed statements for the new outer implication.
