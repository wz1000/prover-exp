# Sharing a proof

Suppose `d` proves `p`. Make a conjunction from two copies of `d`, then project its left half. The result proves `p` again. At depth 20 the fully expanded proof contains 1,048,576 copies of `d`. The conclusion can be as small as `A = A` throughout.

This separates two costs. The first is traversing the same proof repeatedly. The second is building multiple copies in the first place. They need different remedies.

## One proof, two quotations

[The example](../examples/Shared/Checking/bundle.px) uses `swap` twice. PX proves the following by actually running its checker.

```text
checkBase (bundleOf twice)                        ⇓ Proved Nil (statementOf twice)
checkBase [Nil, proofOf twice]                    ⇓ Proved Nil (statementOf twice)
checkNumberedBase (numberBundle (bundleOf twice)) ⇓ Proved Nil (statementOf twice)
```

The first quotation is an ordered table and a root. Omitting the ordinary rules around the citations gives this picture.

```text
0   proof of swap
1   … AndI (… Cite 0 …) (… Cite 0 …) …
    root = Cite 1
```

The second quotation introduces each closed lemma as a hypothesis and discharges it by implication introduction and application. A proof with open dependencies can use the table form. `proofOf` requires hypothesis-free cited lemmas. Existing results involving a single proof tree, including restrictions on the atoms of that tree, still have their original subject.

The third line runs a [PX program](../self/numbered.px) on the first quotation. It keeps the table and [numbers the free variables](ATOMS.md#numbered-proof-variables) throughout it and the root. `Free Nil` refers to variable zero even when `Cite Nil` refers to theorem zero. The tags distinguish the two uses. Both PX checkers support each table format.

## What a citation means

[Haskell](../src/Kernel/Proof.hs) keeps `Cited name proof` as a way for a proof builder to indicate sharing. `share` produces a `Bundle`. Its entries have successive natural numbers starting at zero, with dependencies before their uses. [Encoding](../src/Encode.hs) writes binary indices using `Nil`, `O` and `I`, disjoint from the special list key `[MarkovNil]`. See [fresh keys](ATOMS.md#fresh-keys-in-the-present-logic) for the case of a table supplied by someone else.

Two declarations named `lemma` might prove different things. Even equal conclusions could hide different hypotheses. The builder first checks for the same immutable proof object. On a miss it resolves the children and compares entire bodies under that label. Different bodies receive separate indices. Pointer identity is optional for correctness. A missed opportunity can cost time.

[Kernel replay](../src/Kernel/Thm.hs) follows [the PX checker](../self/check.px). Each entry sees the preceding table and saves its verdict, including hypotheses or failure. A later entry with the same key shadows the earlier verdict. It cannot change the answer already saved under another key. A refusal in an unused entry is harmless. An unresolved citation fails when used, even if a later entry supplies the key. In particular, `Cite i` in an entry for `i` can only refer to an earlier binding of `i`.

The Haskell table uses ordered maps. PX uses an association list. Both avoid rechecking cited bodies. Searching the list can still cost linear time per citation. The builder shares named subproofs. It does no global search for common unnamed subtrees.

## What is proved

**Safe Agda.** [Bundle](../agda/Shared/Kernel/Bundle.agda) gives the same traversal two interpretations. One table stores expanded proof trees and the other stores sequents. Both can store failure. For every typed bundle `d` and either mode `m`, `exact` states

```agda
(expand m d >>= replay) ≡ checkBundle m d
```

The invariant relates the two answers at *every* key. An ordinary rule preserves it because checking all the children and then applying `step` is how the tree checker works. For a failed reference, expanding the tree can fail before replay starts. For a malformed inference, expansion may succeed and replay fail. Both give the same final `nothing`. Extending both tables under the same number preserves the invariant, including when the number is rebound.

[Discharging a citation](MARKOV-KERNEL.md#converting-a-shared-proof) keeps the table intact. Prepend a checked assumption and wrap the root with implication introduction. [Agda](../agda/Shared/Kernel/Discharge.agda) proves that this works uniformly exactly for closed premises. [PX](../theories/Markov/Checking/discharge.px) proves the result for arbitrary chains of diamonds with Markov.

By expansion, an accepted bundle has an accepted ordinary proof of the very same sequent. [Base consistency](../agda/Base/Consistency/Consistency.agda) and [extended consistency](../agda/Markov/Kernel/Results.agda) transfer without assuming external Markov. Agda treats all failures alike.

**Inside PX.** [Sharing](../theories/Shared/Checking/sharing.px) constructs the repeated-conjunction example for every tree `n`, using its right spine to count the repetitions. The first entry gives the original proof the key `n`. Each tail supplies the next key. Induction shows that, starting with any table and any proof which checks there with empty hypotheses, `checkFrom` returns the same closed result for the whole bundle. Each round cites the preceding entry twice. More generally any hypotheses `g` for which `union g g = g` survive, and the checker's cache of known formulas can be arbitrary. This is what lets the same argument work with a singleton assumption after discharge. This result concerns an unbounded family of actual checker inputs. The Agda equality covers arbitrary typed bundles.

**Agreement.** [Generated examples](../agda/Shared/Agreement/Agreement.agda) compare Haskell and Agda. [Replay tests](../test/SelfSpec.hs) compare Haskell and raw PX. Proving a commuting theorem for all three implementations would additionally require relating hypothesis sets and lists, syntax validation, name representations, evaluation and error conventions.

## Cost

Single measurements using GHC 9.10.3. Allocated and live bytes are different metrics. MB and GB here use powers of ten.

* The [diamond test](../test/KernelSpec.hs) starts with `Refl "A"`. Each step is `Cited i (AndE1 (AndI previous previous))`. With `+RTS -s -M512m`, replay at depth 20 allocated 427.9 MB before sharing and 0.146 MB with numbered entries. The earlier checker hit the heap limit at depth 24. The new checker completed depth 10,000 with 35.3 MB allocated and 3.23 MB maximum residency. The test suite checks the entry count and sequent at depth 1,000.
* Normal script loading benefits from [reusing closed tactic lemmas](../src/Tactic.hs) across declarations within one [loader](../src/Script/Load.hs). Clause introduction, evaluation by code form and variable lookup each have reusable proofs. Generate them in an empty local scope and reject open results.

| Base script | Allocated GB before → after | Maximum residency MB before → after | Elapsed seconds before → after |
| --- | ---: | ---: | ---: |
| [Enumeration](../theories/Shared/Search/enumeration.px) | 22.98 → 16.61 | 541 → 321 | 8.42 → 6.06 |
| [Three-state Busy Beaver](../theories/Shared/BusyBeaver/three.px) | 506.00 → 486.51 | 1,575 → 813 | 75.40 → 65.87 |

The latter two runs used the base checker with `+RTS -s -M5000m -A8m -F1.4`. They measure construction, with no interpreted PX replay. The large amount of transient allocation in the three-state calculation remains. Clause specialization is a separate experiment.

[Theory tests](../test/TheorySpec.hs) replay the sharing, discharge and fresh-key proofs and the nine enumeration proofs in Haskell, checking both hypotheses and conclusions. In a separate base run, loading the enumeration script and replaying each of its nine roots took 7.43 seconds with 321 MB maximum residency. The largest table had 99 entries. Dependencies shared between different roots were replayed separately.

Checking the [general discharge examples](../theories/Shared/Checking/discharge.px) in Haskell took 3.85 seconds with 188 MB maximum residency. The [Markov diamonds](../theories/Markov/Checking/discharge.px) took 1.20 seconds with 14.3 MB maximum residency. Both measurements used `+RTS -s -M1300m -A8m -F1.4`. Interpreted replay of the discharge equation and diamond proofs together through `self/check.px` took about 28 minutes. That replay checks proofs about the checker itself. Adding an assumption entry to an existing bundle is much cheaper.
