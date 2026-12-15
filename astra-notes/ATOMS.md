# Which names does PX need?

A string has a finite description. Haskell can list all the strings. A PX program can compare two leaves for equality but cannot inspect their spelling or manufacture an arbitrary leaf from a number. We can separate the places where PX needs a fresh **identifier** from the places where the choice of **leaf** is observable.

## Separate tags, names and data

The same three symbols `Nil`, `I` and `O` serve for both theorem references and free variables. Their positions in the syntax tell us which they are. A bound variable needs no fresh identifier at all.

| Use | Representation | Status |
| --- | --- | --- |
| Instructions and distinguished values | Dedicated, finite tags | [23 spellings](../src/Kernel/Atom.hs) have dedicated constructors. Other leaves still exist. |
| Bound variables | Distance to the binder | Already used by terms and compiled variables. Source spelling is a hint. |
| Cited theorems | Local number in dependency order | [Implemented](../src/Kernel/Proof.hs). On the wire, 0 is `Nil`, 1 is `I :: Nil`, 2 is `O :: I :: Nil`. A source name authorizes no inference. |
| Free proof variables | Local number in order of first use | [Implemented for numbered bundles](../src/Encode.hs). The original format and native proof builder still use names. |
| Arbitrary data literals | For a finite core, tagged binary strings | A semantic change for existing PX. Scripts use literals as leaves, including in quoted programs. |

The distinction between a variable and its value matters here. Coding the identifier in `Free x` as a number places no restriction on the tree substituted for it. Replacing a literal in `Const x` changes the very value being discussed.

### Fresh keys in the present logic

[Base PX proves](../theories/Shared/Search/keys.px) for every tree `table` that `freshKey table` returns a canonical positive binary number which `pairedWith` fails to find. Extending the table under this key preserves every successful lookup. Both claims concern the actual lookup program, including what it does on malformed lists. They require no supply of spare atoms.

The construction is diagonal. Count entries from zero. Starting from a final high bit `I`, build the answer backwards. At row `i`, the later bits `r` are already chosen. Try `I :: r`. If it equals the suffix of the row's key after dropping `i` bits, use `O :: r` instead. Either choice differs at this row and preserves every later suffix. For example, take keys 7 and 1, with little-endian bits `III` and `I`. Row 1 has empty suffix after dropping one bit, so we keep `II`. Row 0 rules out `III`, giving `OII`, the number 6.

This witnesses freshness even for tables supplied from outside. It uses one bit per traversed entry plus the final bit. When building a new bundle, the next unused position is known and takes only logarithmically many bits. Neither method supplies a fresh **leaf**.

### Numbered proof variables

In a script, quote a theorem with `numberedBundleOf`. The [encoder](../src/Encode.hs) visits the entries in order and then the root, allocating one number per distinct free name. It reuses that number in terms, hypotheses, motives and the eigenvariable fields of `AllI` and `ExE`. The following two proofs give exactly the same numbered certificate.

```text
AllI x (Refl (Free x))       ↦ AllI Nil (Refl (Free Nil))
AllI y (Refl (Free y))       ↦ AllI Nil (Refl (Free Nil))
```

Numbering each entry independently could turn two distinct hypotheses into the same one. The driver uses the very same table to compare open sequents, sorting the encoded hypotheses again and refusing to invent a number for a missing variable. Bound indices, literal trees, evaluation inputs and citation numbers stay put.

The [numbered PX checker](../self/numbered.px) recognizes [canonical binary indices](../self/keys.px) in the three variable positions. It accepts any such index, even a sparse one. Density is a property of the encoder. The original checker remains available because existing PX proofs inspect its program tree, down to the leaf count. PX builds the new checker by replacing direct quotations of the relevant functions in the old one. It leaves other quotations opaque, including the atom tests inside `clash`. A [test](../test/SelfSpec.hs) compares both resulting checker trees with a separate compilation changing exactly the guards in `Free`, `AllI` and `ExE`.

### Why replay survives

[Safe Agda](../agda/Shared/Kernel/ReplayNames.agda) proves the following equation for **every typed bundle** in either logic and every injective renaming of free variables.

```agda
checkBundle m (rename d) ≡ (sequent <$> checkBundle m d)
```

Thus a refusal stays a refusal, and a proof of a closed sentence from no assumptions gives back precisely that sentence. The equation covers shadowed keys, failed references and unused bad entries. [Identifiers](../agda/Shared/Search/Identifiers.agda) instantiates it with the position of the first occurrence in any list of names. A name on the list has an index below its length. The proof extends that map injectively to names off the list so that the induction works under arbitrary binders. The host encoder only allocates numbers it uses.

Two details matter in the proof.

* [Renaming](../agda/Shared/Kernel/Renaming.agda) reflects equality of formulas. This makes deleting a discharged hypothesis commute with renaming. Otherwise a collision could silently discharge a different assumption. The same injection preserves every test of freshness.
* A numerical name in Agda can itself be a definition slot. [Parameters](../agda/Shared/Kernel/Parameters.agda) proves that **any** substitution for free variables commutes with unfolding at the right arity, including all universe clauses. The temporary slots have already been filled when the substitution acts. At a wrong arity, replay refuses without needing that lemma.

Agda reasons about typed syntax and a single failure result. The Haskell traversal, raw PX syntax validation, refusal labels and agreement between implementations are tested separately. The internal soundness results about the original checker continue to refer to that checker.

### What disappears from proof search?

[Base PX proves](../theories/Shared/Checking/variables.px) that `freshKey` on any table yields an unused identifier accepted by `checkNumberedBase` in the example above. All certificates `[Nil, AllI x (Refl (Free x))]` with valid numerical `x` together use only six leaves, `AllI`, `Refl`, `Free`, `Nil`, `I` and `O`. With atom names, covering the same family requires every atom.

Now fix the sentence `∃x. x = x`. For **every** tree `a`, the numbered checker accepts

```text
[Nil, ExI (Equal (Bound 0) (Bound 0)) (Const a) (Refl (Const a))]
```

Choosing `a` to be an arbitrary leaf forces any stock covering all proofs of this one sentence to contain that leaf. Conversely, a stock containing every leaf covers every proof.

[The stream theorems](../theories/Shared/Search/numbered.px) turn this distinction into a computational one. A total numerical stream can cover all the numbered generalizations. A stream can cover all accepted certificates of the existential exactly when some finite tree contains every atom. It may produce extra outputs. The necessity direction works even for partial streams. Finding **one** proof is easy, since `Nil` already works as a witness.

### When even one direct proof needs a new leaf

For a finite list of literal atoms `L = [a₁,…,aₙ]`, form the sentence

```text
∃x. x ≠ a₁ ∧ … ∧ x ≠ aₙ ∧ (∀l r. x ≠ l :: r)
```

**Inside PX**, [outsideLeaves](../theories/Shared/Search/witnesses.px) constructs the body of the sentence using the leaves of any input tree in order, with repeats. Given a spare leaf, `outsideProof` constructs a certificate. Each inequality follows by assuming equality, applying `Clash` and discharging the assumption. Two numbered generalizations give the last conjunct. Base PX proves by tree induction that the generator succeeds and `checkNumberedBase` accepts the result. The induction extends a proof of the remaining conjunction by the inequalities for each subtree, processing the right subtree first.

**In [safe Agda](../agda/Shared/Search/Witnesses.agda)**, `provable` constructs a checked proof for every finite list. Here we can supply the spare leaf ourselves by picking a string outside the list. This is an external family of finite proofs, each with its own finite sentence.

More precisely, a term `t` can serve as the witness in a hypothesis-free bundle with `ExI` at the root **if and only if** `t` is a literal atom outside `L`. Arbitrary citations and intermediate lemmas are allowed in the premise. If `t` is a pair, instantiate the last conjunct with its halves and use reflexivity. If `t` is a free variable, generalize it and specialize to `Nil :: Nil` to get the same contradiction. If it is on the list, an earlier conjunct contradicts reflexivity. Only consistency is needed for this direction. Both [Base](../agda/Base/Search/Witnesses.agda) and [Markov](../agda/Markov/Search/Witnesses.agda) supply it constructively.

This gives a concrete problem missed by **each PX generator** `f`. Use the leaves of `S :: Z :: f` as the list, in traversal order with repeats. By [evaluation support](../agda/Shared/Search/Support.agda), a call can only return leaves from the function and its input. Agda checks two versions of the obstruction.

* `no-stream` rules out any output of `f n` containing a witness for a direct proof of this particular sentence.
* `no-search` still rules it out if we give `f` the whole tree `S :: Z :: f` paired with `n`. Both results allow partial functions and arbitrarily large `n`.

The criterion `Reports` only asks that the actual literal occur somewhere in the output. This covers an explicit witness or a certificate carrying it. A symbolic slot interpreted later by someone with a supply of atoms avoids that requirement. This is exactly where [search up to renaming](RENAMING.md) still helps.

The [internal stream theorem](../theories/Shared/Search/witnesses.px) makes the distinction explicit. Given a spare leaf for `S :: Z :: f`, it proves that a solution exists and that `f` misses every solution, even allowing a table of lemmas. A solution here includes evidence that its witness is a spare leaf and that the raw checker accepts the proof. Agda derives the freshness condition from typed acceptance alone.

**Open.** Could an indirect proof avoid mentioning any new leaf? A useful test would be to prove soundness relative to a finite leaf set containing the instruction symbols and every literal in a derivation. Choosing that same set for `L` would falsify the sentence in the restricted model and exclude even indirect proofs over that set. The current argument makes no normalization assumption and only excludes direct proofs.

## How small can the alphabet be?

Take two derivations that the current checker accepts, each consisting of `Assume` followed by `Clash`.

```text
a = b       ⊢ ⊥       for distinct atoms a, b
a = x :: y  ⊢ ⊥       for free variables x, y
```

Suppose a translation keeps ordinary equality, maps a pair to a pair of translations, and allows variables to range over all target trees. The first sequent forces different atoms to have different images. The second forces each image to be a leaf. If the image of `a` were a pair, assign its halves to `x` and `y`.

[Safe Agda](../agda/Shared/Search/Alphabet.agda) states the premise using `check` on those actual proof trees. It proves the necessity of an injection into the target **leaves**, its sufficiency for these refutations, the impossibility of every finite alphabet for the whole signature, and an injection into natural numbers. This tests preservation of these sequents. It gives neither a translation of the whole checker nor verification of the Haskell number representation.

For any one finite collection of these examples, enough distinct leaves for the names in use suffice. For a genuinely one-leaf foundation we could encode both constructors, say `leaf i ↦ 0 :: encode i` and `pair l r ↦ 1 :: (encode l :: encode r)`. Use distinct tree codes for `0` and `1`. Then change pairing, `Split`, induction and the interpretation of variables together. In particular, restrict quantification to well-formed codes or prove a decoding theorem for arbitrary inputs. A parser change alone would invalidate the second sequent.

### How much decidable equality?

The [PX derivation](../theories/Shared/Mathematics/equality.px) takes as its sole logical premise

```text
∀ x y. leaf(x) → leaf(y) → (x = y ∨ x ≠ y)
```

and derives `∀ x y. x = y ∨ x ≠ y`. Here `leaf(x)` means `∀ l r. x ≠ l :: r`. Induct on the first tree. Split the second by its shape, using induction with unused hypotheses. A mismatch is ruled out by the leaf premise of induction. In the pair case compare corresponding halves by the first induction hypotheses and use pair injectivity to refute mismatches.

[The test](../test/TheorySpec.hs) checks the formula and traverses the generated derivation, including citations. It excludes `EqDec`, `Clash`, `Fold`, `Unfold`, `EvalRun` and `MarkovNil`. Thus we could use a single closed decidable-leaf axiom and specialize the derived theorem twice wherever `EqDec s t` occurs. The existing rule gives the same conclusion cheaply. A change to the primitive proof format would also need a compatibility argument for the self-checker.

## What follows inside PX?

Write `supp(t)` for the leaves occurring in a tree, ignoring multiplicity. [PX proves](../theories/Shared/Search/support.px) the following by induction on application depth, then on code, with a separate variable lookup lemma.

```text
Eval k r c v      ⇒ supp(v) ⊆ supp(r) ∪ supp(c) ∪ {Clo}
returns1(f,a,v)   ⇒ supp(v) ⊆ supp(f) ∪ supp(a)
```

`Lam` can produce `Clo`. A successful function call already has `Clo` in the function. Now suppose `f` always returns a leaf absent from its input. Run it on `f` itself. Every possible answer occurs in `f`. This refutes the existence of a chooser even though the [Agda string model](../agda/Shared/Agreement/SpareAgreement.agda) validates the statement that **each** tree has a spare atom.

The same lemma bounds every result of a numerical stream `f` by the leaves of `S :: Z :: f`. Conversely, for each tree `u`, [enumeration](../theories/Shared/Search/enumeration.px) constructs a total numerical stream with range exactly the trees supported by `u`. Decode the argument as a size bound and a position. Look up a candidate in a bounded list, returning `u` itself on failure or bad support. This is a coverage proof. The exhaustive listing would be costly to run.

Two constructive consequences distinguish a negative from a positive claim.

* A total PX numerical stream lists every tree **iff** some tree covers all atoms.
* Every tree has a spare atom **iff** every total PX numerical stream misses some atom. Given spare atoms, even a partial stream misses an atom.

Negating the first enumeration claim alone does not provide a missing atom for a given stream.

## What proof search actually needs

[Packet search](RENAMING.md) tests finite patterns of equal names. One successful test gives a particular slot count and a tree whose names must stay fixed. [Realization](../theories/Shared/Search/packetcorrect.px) now isolates exactly that finite request. A supply for it yields a concrete proof.

Suppose **no** tree covers all atoms. [Finite demand](../theories/Shared/Search/demand.px) gives `¬¬supply(width,fixed)`. For a successor width, suppose no supply worked. For any atom outside `fixed` the induction hypothesis would rule out failure for the remaining slots outside `atom :: fixed`. Consequently there can be no such atom. Occurrence is decidable, so `fixed` covers every atom, a contradiction. The proof only has to refute a run of the diagonal. Such a run would give a request that no supply could meet, since a concrete proof of its nonhalting is impossible. Double negation suffices.

[Base PX](../theories/Base/Incompleteness/alphabet.px) can now dispense with **all** alphabet assumptions for a negative completeness result. Write `E` for the evaluation fragment of `checkBase` with the fragment test on the table and main proof. An unsettled program runs in the empty environment, never halts, and has no `E` proof either way, allowing arbitrary names.

1. If `u` covers all atoms, `goedel(u)` is unsettled. Every proof is already supported by that stock.
2. If there is no cover, the packet diagonal is unsettled.
3. Suppose there were no unsettled program. The first case rules out a cover and the second then gives a contradiction.

Thus base PX proves `¬¬∃c. unsettled(c)` and directly refutes `∀c. ¬halts(c) → ∃p. p proves in E that c loops`. There is no excluded-middle split, Markov rule or uniform proof finder here. This concerns a weaker proof relation inside base PX. The argument supplies a particular witness once either alphabet hypothesis is supplied.

The size of an unsettled program is a [cutoff for provable Busy Beaver bounds](BUSY-BEAVER-THRESHOLDS.md#a-checked-threshold-for-px-programs) in the same fragment. The general cutoff inherits the double negation. If no tree covers every atom, the packet diagonal gives the explicit cutoff of 13,508,462 leaves.

## Representation and cost

[Kernel.Atom](../src/Kernel/Atom.hs) gives the 23 common symbols dedicated constructors. The codes 0 through 13 follow the [Agda program alphabet](../agda/Shared/Difference/Omega/PX/Codes.agda). The rest of the names retain their exact text. Textual order, the printed syntax, evaluation costs and the number of leaves in a program are unchanged.

A pure conversion to and from `Natural` uses bijective base 1,112,064 over Unicode scalar values. It swaps the first 23 ranks with the ranks of the reserved spellings, keeping the displaced strings available. [Tests](../test/KernelSpec.hs) cover large codes, the scalar gap, the empty string, NUL, and distinct Unicode spellings. Proof checking does not construct the big integers, expand names to unary trees or retain a process-wide intern table.

The preservation argument for existing proof trees is by inspection of the Haskell representation. Replace each leaf by `Symbol (fromText name)`, leaving pairs and variables alone. Reading the spelling recovers the input in both branches of `fromText`. The private fallback constructor prevents a second representation of a reserved name. Thus equality and ordering agree recursively, including the order of hypotheses. Every opcode pattern tests the same spelling, and the evaluator charges the same steps. Substitution and clause instantiation commute with the replacement, so the same rule applications give the same sequents. This argument concerns replay on finite inputs within resource limits. It is separate from the Agda results.

Single runs of the base CLI with GHC 9.10.3 and `+RTS -s -M5000m -A8m -F1.4` gave the following measurements. Maximum residency is live heap as reported by the RTS, in MiB.

| Proof | Text leaves | Compact tags | Live heap before | Live heap after |
| --- | ---: | ---: | ---: | ---: |
| [Three-state Busy Beaver](../theories/Shared/BusyBeaver/three.px) | 92.5 s | 75.4 s | 1,510 | 1,502 |
| [Stream enumeration](../theories/Shared/Search/enumeration.px) | 8.8 s | 9.4 s | 499 | 516 |

The three-state script was unchanged. The enumeration comparison includes moving the cover lemma to a shared import. These runs suggest a benefit for instruction dispatch, with little evidence of a general memory improvement.

For the separate free-variable experiment, the following single runs used `--no-markov` and `+RTS -s -M2300m -A8m -F1.4`. The replay columns include loading the checker and building all four [computability proofs](../theories/Shared/Computability/computability.px).

| Certificate format | Load checker alone | Full replay | Allocated during full run | Peak live heap |
| --- | ---: | ---: | ---: | ---: |
| `--recheck self/check.px` | 0.047 s | 1.92 s | 17.37 GB | 11.97 MB |
| `--recheck-numbered self/numbered.px` | 0.369 s | 2.35 s | 20.80 GB | 11.87 MB |

Here GB and MB are decimal. Most of the extra elapsed time appears in loading the numbered checker, which constructs the variant once in PX. This small sample gives little information about very large proofs. Ordinary kernel replay uses neither interpreted checker.

There is also a [mathematical cost of choosing the alphabet](OMEGA.md#pairs-and-bits). For the fourteen-symbol Agda program numbering, four bits suffice for a leaf label. The checked serialization uses `6n + 5` bits for `n` pairs. Even a clever compiler preserving just the answers cannot always manage `n + c` bits. The difference matters when transferring a theorem between machines.

### What if programs could read the codes?

A surjective `atomAt` for the string model would contradict the stream bound above. Even extending `Eval` on previously malformed trees can invalidate old universal statements, which quantify over *all* code. A clean experiment would keep the old relation and define an extended one separately. Prove simulation for old executions and track which numeric atoms the new instructions read. Arbitrary permutations cease to preserve those executions. Cost would need to account for indices, especially in size-bounded program search. For obtaining the negative incompleteness theorem there is no need to pay that price.
