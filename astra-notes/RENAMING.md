# Proof search up to renaming

The spelling of an auxiliary name matters only through the equality tests the prover can make. A search program can enumerate the possible answers to those tests by numbering names as it encounters them. It never has to manufacture a fresh string.

[One closed program](#one-program-in-the-empty-environment) escapes **both** evaluation fragments. Neither the base fragment nor its Markov extension can prove that this program has no result, even with arbitrary names in the proof. This common example uses Markov in the reflecting logic. There is also a base-only construction for the base fragment. Both proofs of unprovability are independent of any assumption about fresh atoms.

[The packet diagonal has no result](../theories/Shared/Search/demand.px) if no tree covers every atom. To turn a hit into an actual proof, the original argument uses a spare atom for every tree. [Safe Agda](../agda/Shared/Agreement/SpareAgreement.agda) verifies that premise in the string model. Combining the two kinds of diagonal gives [incompleteness without an alphabet assumption](ATOMS.md#what-proof-search-actually-needs).

## Which names can move?

Fix a goal `P`. The object theory is either the evaluation fragment `E` or the same fragment with the Markov entry `E+M`. Its test is [`acceptsProof checker P`](../self/packets.px). It asks for a bundle `[proofs,d]` whose table and main proof pass [the fragment filters](../self/firstorder.px) and whose [checker](../self/check.px) returns `Proved [] P`. The table is checked before `d`. This is about the raw proof relation used in the incompleteness proofs.

Take the atoms in the entire test closure, its expected answer and the evaluator's instruction tags as fixed. In particular this fixes the goal, rule names, built-in table, constants embedded in programs, and anything captured by a helper. The rest of the names can be permuted **simultaneously throughout the bundle**. This includes citation keys, free variables, data, environments, quoted code and code inside `EvalRun`. Two bundles related this way are in the same orbit.

For instance, with `A` fixed and the other names movable, all three examples below have the same tree shape.

| Bundle fragment | Representative | Reason |
| --- | --- | --- |
| `[p, A, q, p]` | `[₀, A, ₁, ₀]` | Two new names, then reuse the first |
| `[q, A, p, q]` | `[₀, A, ₁, ₀]` | The same equality pattern |
| `[p, A, q, q]` | `[₀, A, ₁, ₁]` | The last two positions agree |

The subscripts stand for new atoms. They are distinct from the ordinary PX numerals. This is more general than changing binder spellings. An observed equality between a citation key and a quoted atom must also survive. Conversely, moving a name in `P` would change the question.

Try the [two-binder example](../examples/orbits.px).

```sh
cabal run -v0 prover-exp -- examples/orbits.px
```

It searches the possible equality patterns for the two names in `AllI x (AllI y (Refl (Free x)))`. Reusing the name makes the **inner** binder capture both occurrences, yielding `∀x. ∀y. y = y`. Introducing a second name produces the target `∀x. ∀y. x = x`. The returned packet uses `Slot :: 0` and `Slot :: 1`. Ordinary checking of this packet fails at `Refl` because the raw checker expects an atom there.

## A finite search in Agda

There is one choice for a previously unseen name. At a leaf, either reuse any name in the current stock, or introduce the next fresh one and extend the stock. For a pair, the right subtree starts with the stock **after** the left subtree. Starting them independently would lose distinctions across the two halves. With `b` fixed names and `j` names introduced so far there are `b + j + 1` choices.

For a fixed shape with `n` leaves, choose which `j` positions hold extra names, partition those positions into classes of equal names, and fill the remaining positions from the fixed vocabulary. If `B(j)` counts partitions of `j` elements, this gives

```text
Σⱼ binomial(n,j) × B(j) × b^(n−j).
```

With no fixed names the counts for one through four leaves are 1, 2, 5 and 15. Up to height two there is one tree shape with one leaf, one with two, two with three and one with four. This predicts `1 + 2 + 2×5 + 15 = 28` representatives.

[`AtomRenaming`](../agda/Shared/Search/AtomRenaming.agda) transports an evaluation through an injective change of atoms. It preserves the depth and maps environment, code and result together. The two decisive cases are `Split`, which observes whether its argument is a pair, and the unequal branch of `Eq`, which needs injectivity. The proof applies to any PX closure. No separate induction on the rules of the checker is needed.

[`AtomSearch`](../agda/Shared/Search/AtomSearch.agda) supplies the missing construction and search theorem.

* `spare` tries strings `A`, `AA`, and so on. Each failed attempt removes an occurrence from a finite list. Injectivity of Agda's string constructor suffices. This is an external operation on strings.
* `canonical` processes leaves from left to right. When an unseen atom `a` needs to become `b`, swap `a` and `b` in the pending renaming. Simply replacing `a` by `b` would collapse them if `b` occurred later. Each swap fixes earlier choices. `rigid` proves that two representatives related by a permitted renaming coincide.
* `trees n Γ` lists the representatives of height at most `n` with their resulting stocks. `ordered` verifies the order of introductions in generated trees. `listed` proves coverage. `Search.representative` transports a successful run to a representative at the **same** depth.
* `Search.round? n` decides whether some listed tree gives the requested answer at numeric application depth `n`. Each round is finite even for a partial checker. `Search.complete` obtains a successful round from any successful run. Normalize the depth to a numeral, then use the maximum of that depth and the representative's height. `Search.genuine` returns a concrete representative and an actual run from a hit.

In symbols, for a fixed checker closure `F` and verdict `V`,

```text
(∃t k. Eval k Nil (App (Quote F) (Quote t)) V)
    ↔
(∃n. Search.Hit F V n).
```

For proof search take `F = acceptsProof checker P` and `V = True`. The theorem is about running an arbitrary tree as a PX closure in Agda's evaluation relation. It does not identify the Haskell kernel, Agda's typed proof checker and the raw PX checker. The result gives a semidecision procedure. Failure at any finite stage leaves open what a later stage will find.

## What PX itself can check

[`self/packets.px`](../self/packets.px) uses a single list of names for the whole bundle. `recode` looks up each leaf in the list. `restore` goes back given the same list. The order is unrestricted.

| Concrete object | Representation |
| --- | --- |
| Movable name in position `i` | `Slot :: i` |
| Literal atom `Slot` outside the table | `Slot :: Slot` |
| Any other literal atom | Itself |
| Pair | Pair of the two representations |

No encoded subtree is the bare marker `Slot`. Thus a real pair cannot be confused with a coded atom. The [simulation proof](../theories/Shared/Search/orbits.px) establishes a left inverse on concrete inputs even if a table contains duplicates. Consequently distinct trees have distinct codes. Arbitrary malformed packets have no such guarantee.

`slotEval` executes the encoded checker. Two operations require special treatment. `Split` must take the atom branch for a slot. Variable lookup must stop when it reaches a slot in an environment, even if a malicious input supplied that environment as the captured part of a closure. Equality uses ordinary equality of encoded trees. The simulated checker itself runs the original `EvalRun` implementation, so the user's step budget still counts a coded atom as one leaf.

The main invariant is [`agreesAt`](../theories/Shared/Search/orbits.px). Suppose a concrete evaluation gives `v` at depth `k` and the table leaves the twelve instruction tags unchanged. Write brackets for recoding with that table.

```text
slotEval k [env] [code] = Some [v]
∀m. slotEval m [env] [code] = None  or  Some [v].
```

The second line matters. The search can report success at a different depth from the one used to establish that the concrete test returns. Determinism at a single depth would leave a gap. The proof inducts first on application depth, then on code and its list entries. An application spends one level. At any other instruction, recursive evaluations are on parts of the code. The proof also tracks the untaken branches, since their code is part of the input being recoded.

[`recoding_preserves_both_proof_tests`](../theories/Shared/Search/orbitproof.px) discharges the termination premises for the two checkers and the fragment filters. In base PX, for either checker, a table fixing the instruction tags and `True`, and the recodings of the entire test and bundle, we have

```text
the concrete bundle proves P in the selected fragment
    ↔
∃k. slotCall k [acceptsProof checker P] [bundle] = Some True.
```

The table may even move a name in the goal if the test is recoded consistently. For searching a **fixed** goal we exclude all test names from the table, so the test only needs literal escaping. No use of Markov is needed to prove that the two ways of checking agree, even when the object checker allows Markov.

## One program in the empty environment

Take `C = checkBase` for the evaluation fragment or `C = checkMarkov` for its Markov extension. [The program](../self/packetsearch.px) constructs a tree once, before quantifying over any proposed proof.

```text
f = packetRefuter C
g = App (Quote f) (Quote f)
```

[PX proves](../theories/Shared/Search/packetdiagonal.px) that for **every** value `v`, evaluating `g` in `Nil` gives `v` exactly when `searchProofs C (itLoops g)` gives `v`. The self-application supplies the code to be mentioned in the goal. There is no input for a name stock, proof or environment.

Write `Pr_C(P)` for existence of a table and proof accepted by `C` for `P`, with the evaluation filters on **both**. Write `H(g)` for `∃k v. Eval k Nil g v`. Here is the scope of [the checked result](../theories/Conditional/Incompleteness/packetresult.px), using `itHalts` and `itLoops` for the corresponding formula trees.

```text
∃g. packetGoedel C returns g
    ∧ ¬Pr_C(itLoops g)
    ∧ (spareAtoms → ¬H(g) ∧ ¬Pr_C(itHalts g))
```

Base PX proves this for `checkBase`. It also proves the implication from `markovNil()` to this result for `checkMarkov`. [The joint PX proof](../examples/WithMarkov/Incompleteness/packetresult.px) takes that premise explicitly. These are proofs **about** two restricted proof relations. Neither result rules out a proof using the stronger reflection principles of the surrounding PX development.

```sh
cabal run -v0 prover-exp -- theories/Conditional/Incompleteness/packetresult.px
cabal run -v0 prover-exp -- examples/WithMarkov/Incompleteness/packetresult.px
```

Both commands check the derivations without running the diagonal.

### Two directions with different assumptions

1. Suppose a concrete bundle proves `itLoops g`. [Coverage](../theories/Shared/Search/packetsearch.px) makes the search return, so `g` halts. Soundness applied to **that very bundle** gives `¬H(g)`. This contradiction rules out every proof of nonhalting immediately. The names we need for the simulation are already present in the proposed proof.
2. Suppose `g` halts. [Inverting its search](../theories/Shared/Search/packetcorrect.px) gives a successful symbolic test. To turn this into a concrete bundle we now need names for the slots. Given `spareAtoms`, [realization](../theories/Shared/Search/realize.px) and the converse simulation supply an accepted proof of `itLoops g`. Part 1 rules this out. Hence `¬H(g)`, and soundness excludes every proof of `itHalts g`.

For part 2 alone we can weaken the supply hypothesis. [A hit needs only finitely many names](../theories/Shared/Search/packetcorrect.px). Since the goal is a contradiction, we need only refute failure of this request. [PX proves](../theories/Shared/Search/demand.px) this assuming that no single tree covers all atoms. With a cover, the [original diagonal at that stock](../theories/Base/Incompleteness/alphabet.px) escapes arbitrary proofs directly.

### Why one program works for both fragments

Choose the program that searches for a Markov proof. [The joint theorem](../examples/WithMarkov/Incompleteness/packetresult.px) takes `C = checkMarkov` and excludes `Pr_base(P) ∨ Pr_M(P)` in both places where the displayed formula excludes `Pr_C(P)`. The same `g` occurs in both claims. We do not need to run two searches.

[Base PX proves](../theories/Markov/Checking/markovextension.px) that any accepted base evaluation proof stays accepted under the Markov checker, using the **same table, proof and conclusion**. This takes more than comparing the final checkers because each cited proof is checked in the presence of earlier ones.

[The invariant](../theories/Base/Incompleteness/tableextension.px) says that every lookup yielding `Proved hyps p` still yields that exact sequent in the second table. It holds initially because the base table is empty. When both runs add a user entry, two cases suffice. A different key keeps its earlier answer. For the new key, if the base entry proved a sequent, [preservation for a single proof](../theories/Base/Incompleteness/citing.px) keeps that sequent in the extended run. The new entry shadows older ones in both tables, even when it uses the built-in key `[MarkovNil]`. A refused entry may become accepted. Only successful lookups matter.

### What the search actually enumerates

The simplification is to allow **redundant numberings**. The search needs at least one way to encode each successful proof. Uniqueness and first-use order can be dropped. It reuses [the original search](../self/search.px) over a fixed alphabet containing the test, the instruction tags, `True` and `Slot`. A trial inspects a tree of the form

```text
outerDepth :: width :: innerDepth :: encodedTable :: encodedProof
```

* [Coverage](../theories/Shared/Search/packets.px) builds one list of extra names for the entire proof bundle. Each leaf is already protected, already in the list, or can be added. A bound on positions in this finite list supplies the width. The original test needs only literal escaping because its own names are protected. All the resulting data can be built using the fixed alphabet.
* [The packet check](../self/packets.px) accepts only slots below the declared width, escaped markers, ordinary literal leaves and pairs of valid encodings. For instance, a proof can introduce slot 2 and then slot 0 at width 3. Slot 1 need never occur. The candidate needs no evidence that 2 was the next available number.
* `innerDepth` bounds the simulated proof test. [Dovetailing](../theories/Shared/Search/dovetail.px) bounds the execution of the entire candidate check by `outerDepth` using `evalAt`. Both depths are enumerated along with the data. Even a candidate that would diverge cannot prevent an eventual success. A proof of totality for every operation on arbitrary malformed packets is unnecessary. The converse simulation still uses termination of the **concrete** checkers and fragment tests.
* A hit supplies two fitting packets. Choose names outside the test **and both packets** so that literal leaves stay literal. The same list realizes both packets. The atoms in a citation key must keep their identities when the proof uses the key. Induction on the packet shows that recoding the resulting concrete tree recovers the packet exactly.

### Where the supply comes from

The hypothesis is a sentence of the existing logic.

```text
spareAtoms() = ∀u. ∃x. atomic(x) ∧ ¬returns2(occurs, x, u, True)
```

Repeatedly include each chosen name in the next tree to avoid. [PX proves](../theories/Shared/Search/realize.px) this gives as many distinct positions as a packet can address. The argument never extracts a PX function choosing a name. [PX refutes such a chooser](../theories/Shared/Search/support.px) by applying it to itself.

[Safe Agda](../agda/Shared/Search/SpareAtoms.agda) takes an actual string outside the leaves of `u` and constructs an evaluation of the compiled `occurs` closure returning `False`. At a pair, raise the two child runs to a common depth. Determinism then rules out `True` at any depth. [The Haskell test](../test/TheorySpec.hs) extracts the premise from `two_fitting_packets_share_one_supply`. [The generated Agda module](../agda/Shared/Agreement/SpareAgreement.agda) embeds that formula, including the closure, and checks its validity at every assignment by applying the Agda proof.

This verifies the premise for the string model. PX still displays it as an implication. There is no new kernel rule, no PX derivation of that premise here and no general verified translation of Haskell proof objects to Agda. For ordinary model validity of the Markov extension the usual [external Markov assumption](MARKOV-KERNEL.md) still applies.

## Returning a witness

[`findInput`](../self/dovetail.px) returns a successful input of a partial test. [PX proves](../theories/Shared/Search/dovetail.px) both that the returned input passes and that any success over the stock suffices for the search to return. [`findPacket`](../self/packetsearch.px) uses this loop for both interfaces. The diagonal needs only `True`. [`proofOrbit`](../self/orbits.px) drops the width and depth and returns the encoded table and proof. [Its self-application equation](../theories/Shared/Search/orbitdiagonal.px) still holds.

The [tests](../test/SelfSpec.hs) round-trip all 404 trees of height at most two over four names using two opposite numberings. Both give the same set of packets. Other cases exercise citation keys, capture, escaped markers, depth limits, gaps in the numbering, a diverging test, `EvalRun` and both PX checkers. Agda's canonical enumeration remains a separate result about eliminating redundant candidates.

A practical implementation could enumerate valid proof templates by size and stream only the choices of names, as in the two-binder example. A new primitive that observes the spelling or ordering of strings would also require revisiting [which renamings preserve the verdict](FRESH.md#when-names-may-be-changed).

## One undecided sentence without any bound on names

A different argument already removes the restriction on proofs for **one fixed universal sentence**. For each fragment, take its original stock-dependent diagonal `g(w)` and form

```text
G = ∀w. ¬halts(g(w)).
```

Use the [base proof](../theories/Base/Incompleteness/unrestricted.px) or the [Markov proof](../examples/WithMarkov/Incompleteness/unrestricted.px). Both use `statementOf`. In the Markov case the quotation is `M → G`. The example isolates its consequent `G` and proves the equality with the quotation. The stronger reflecting logic proves the universal and proves that its code is true under every assignment. The searched fragment cannot prove it or its negation.

Suppose a bundle `[proofs,d]` proved `G`. Choose

```text
w  = [proofs,d] :: [AllE,Const]
d′ = AllE (Const w) d.
```

The [stock lemma](../theories/Base/Incompleteness/diagonalstock.px) proves that every atom of `[proofs,d′]` occurs in `w :: g(w)`. The extra rule and term tags are explicitly present, and inserting `w` as a constant adds no names outside `w`. The citation table is unchanged. Universal elimination would therefore supply precisely the stocked proof of `¬halts(g(w))` excluded by the earlier theorem. Soundness and truth exclude a proof of `G → Bot`. The [Markov version](../theories/Conditional/Incompleteness/markovstock.px) uses the corresponding table and the Markov premise for soundness.

The quantifier over `w` is doing essential work in this argument. The proof can choose `w` **after seeing the alleged proof**. A single program has to be fixed before seeing it. The separate [consistency proof obligation](MARKOV-KERNEL.md#what-the-new-checker-cannot-prove) also remains.
