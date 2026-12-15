# Which names does PX need?

A string has a finite description. Haskell can list all the strings. The difficulty is that a PX program can compare names for equality but cannot inspect their spelling or turn a number into a name. Changing the representation in the checker leaves this distinction intact.

## Separate tags, names and data

For a new core I would fix a small enumeration of instruction tags. Give each kind of name its own representation. A program can then manufacture a name without manufacturing a new instruction or having to know a spelling.

| Use | Representation | Status |
| --- | --- | --- |
| Instructions and distinguished values | Dedicated, finite tags | [23 spellings](../src/Kernel/Atom.hs) have dedicated constructors. Other leaves still exist. |
| Bound variables | Distance to the binder | Already used by terms and compiled variables. Source spelling is a hint. |
| Cited theorems | Local number in dependency order | [Implemented](../src/Kernel/Proof.hs). On the wire, 0 is `Nil`, 1 is `I :: Nil`, 2 is `O :: I :: Nil`. A source name authorizes no inference. |
| Free proof variables | A separate sort of numerical identifiers, with distinct slots for definition parameters | Proposed. [Agda](../agda/Shared/Kernel/Names.agda) already separates slots. PX still tests `isAtom` in [Free](../self/formula.px), [AllI and ExE](../self/check.px). |
| Arbitrary data literals | For a finite core, tagged binary strings | A semantic change for existing PX. Scripts use literals as leaves, including in quoted programs. |

The distinction between a variable and its value matters here. Coding the identifier in `Free x` as a number places no restriction on the tree substituted for it. Replacing a literal in `Const x` changes the very value being discussed.

### Fresh keys in the present logic

[Base PX proves](../theories/Shared/Search/keys.px) for every tree `table` that `freshKey table` returns a canonical positive binary number which `pairedWith` fails to find. Extending the table under this key preserves every successful lookup. Both claims concern the actual lookup program, including what it does on malformed lists. They require no supply of spare atoms.

The construction is diagonal. Count entries from zero. Starting from a final high bit `I`, build the answer backwards. At row `i`, the later bits `r` are already chosen. Try `I :: r`. If it equals the suffix of the row's key after dropping `i` bits, use `O :: r` instead. Either choice differs at this row and preserves every later suffix. For example, take keys 7 and 1, with little-endian bits `III` and `I`. Row 1 has empty suffix after dropping one bit, so we keep `II`. Row 0 rules out `III`, giving `OII`, the number 6.

This witnesses freshness even for tables supplied from outside. It uses one bit per traversed entry plus the final bit. When building a new bundle, the next unused position is known and takes only logarithmically many bits. Neither method supplies a fresh **leaf**.

### Migration

For free variables I would first compare the current checker with a version accepting tagged numerical identifiers alongside legacy atoms. Translate a whole certificate under one injective map on free identifiers, leaving all constants alone. Prove commutation with binding, instantiation, freshness and definition expansion before changing the search alphabet. An extra case of `Free` in the syntax validator by itself would leave the introduction and elimination rules out of sync.

For an entirely finite data alphabet the corresponding experiment is different. One must represent arbitrary literals and simulate the old observations on them. If a finite set of leaves is exhaustive, include a proof of that fact in the logic. A finite implementation alone gives no internal case analysis. Free-variable numbering alone also leaves the stock question for programs that quote unrestricted data.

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

There is also a [mathematical cost of choosing the alphabet](OMEGA.md#pairs-and-bits). For the fourteen-symbol Agda program numbering, four bits suffice for a leaf label. The checked serialization uses `6n + 5` bits for `n` pairs. Even a clever compiler preserving just the answers cannot always manage `n + c` bits. The difference matters when transferring a theorem between machines.

### What if programs could read the codes?

A surjective `atomAt` for the string model would contradict the stream bound above. Even extending `Eval` on previously malformed trees can invalidate old universal statements, which quantify over *all* code. A clean experiment would keep the old relation and define an extended one separately. Prove simulation for old executions and track which numeric atoms the new instructions read. Arbitrary permutations cease to preserve those executions. Cost would need to account for indices, especially in size-bounded program search. For obtaining the negative incompleteness theorem there is no need to pay that price.
