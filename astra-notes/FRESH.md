# Fresh atoms and proof search

What would `fresh : () → Atom` buy us? For the [incompleteness argument](MARKOV-KERNEL.md#what-the-new-checker-cannot-prove) we want one program to find *some* accepted proof whenever one exists. It can suffice to enumerate representatives of proofs under renaming. Generating an atom different on every call is a separate question about the semantics of programs.

## Why the present search takes a stock

[The current search](../self/search.px) starts with the leaves of a tree `u`. It repeatedly adds every pair of trees seen so far. This enumerates arbitrarily large trees over those leaves. A larger stock can introduce a new proof of size three, even when we have enumerated all trees of size a million over the old stock.

[Agda](../agda/Shared/Semantics/Boundaries.lagda.md) and [PX](../theories/Shared/Search/support.px) show that a run produces only atoms present in its code, its environment or the special closure tag `Clo`. Even a counter of unbounded value only adds `S` and `Z`. [PX characterizes exactly when one numerical stream can list every tree](ATOMS.md#what-follows-inside-px). The checker can number the names, but those numbers are opaque to the program.

## A new name on each call

Compare two expressions, in hypothetical syntax.

```text
fresh() == fresh()
let a = fresh() in a == a
```

An allocator that never repeats a name makes the first false and the second true. An ordinary deterministic PX function applied twice to the same input has the same result whenever both calls finish. [PX](../theories/Shared/Evaluation/determinism.px) and [Agda](../agda/Shared/Evaluation/Evaluation.agda) prove this even at different successful depths. With ordinary equality of atoms, a function on a one-element domain cannot give two observably different answers.

If allocation is the goal, pass a supply explicitly or extend the evaluation judgment to thread it.

```text
allocate : Supply → Atom × Supply
Eval k supply env code value supply′
```

The first option can keep the current evaluator if we already have a representation of the supply and an operation for choosing names. A finite list by itself runs out. With implicit state the definition must say which names are initially reserved and in which order subexpressions draw names. Replay needs the same initial state. The proofs of determinism, bounded evaluation, the self-interpreter and function equality would all need to account for this state. A hidden process-wide counter in `EvalRun` would make replay depend on unrelated evaluations.

## A smaller interface for proof search

One deterministic option is `freshOutside : Tree → Atom`. Choose the first atom absent from the argument in a fixed effective listing of all atom names. Repeating the call on the same tree gives the same answer. The caller grows its own stock.

```text
U₀     = atoms of the checker, fragment tests, target and instruction tags
Uₙ₊₁   = Uₙ extended by freshOutside(Uₙ)
round n tests all bundles of height at most n over Uₙ
```

Every concrete name eventually occurs because it has a finite index. For any fixed proof take a round past both its height and the indices of all its atoms. [Termination of each candidate test](../theories/Conditional/Incompleteness/markovincomplete.px) ensures the enumeration reaches it unless it has succeeded already. A single pure `atomAt : Nat → Atom` with a proved surjectivity law would also suffice. Extending the evaluator and internalizing this law are real proof obligations. Mere freshness allows a generator to skip, for example, every name starting with `Q`.

The [fixed diagonal](RENAMING.md#one-program-in-the-empty-environment) now gets coverage using the original evaluator. It searches for equality patterns. A primitive capable of printing new names would be useful if we needed to return a concrete named proof. The separate [proof-tree premise](../theories/Conditional/Incompleteness/markovsecond.px) for second incompleteness remains.

## When names may be changed

Suppose a bundle proves a fixed statement using two extra atom names. Map them to two unused names available to the search. Repeated occurrences must stay equal and distinct names must stay distinct. Fix all names of the statement, the expected verdict, the checker, its fragment tests and the evaluator's instruction tags.

[AtomRenaming.agda](../agda/Shared/Search/AtomRenaming.agda) establishes three facts for the current Agda evaluation relation.

* `Rename.run` transports a run through an injective renaming fixing the instruction tags. Quoted code, captured environments and the result are renamed together. Injectivity preserves the unequal branch of a tree comparison.
* `Rename.same-verdict` specializes this to calling a fixed checker on a renamed bundle, when the verdict is fixed. Apply it also to the fragment tests with fixed result `True`. The theorem uses the fact that the self-checker is itself a program. It needs no induction over the proof rules.
* `Rename.fixed-output` uses determinism. If the function and its argument are fixed, a returned atom must be fixed as well.

The third fact explains a constraint on extensions. Suppose a deterministic operation chose a name `a` outside a finite set of names containing the instruction tags and all names of the operation. Swap `a` with another unused name. The swap fixes the input and the operation but moves the result. Thus a deterministic choice of this kind cannot respect all such renamings. Choosing the least unused string introduces an observable ordering. In particular, a proof using `EvalRun` on such a choice might cease to check after renaming its claimed answer.

[Proof search up to renaming](RENAMING.md) develops this idea. [Agda](../agda/Shared/Search/AtomSearch.agda) proves that finite rounds over canonical representatives suffice. [PX](../theories/Conditional/Incompleteness/packetresult.px) allows redundant numberings and proves that every proof leads to a hit. To go from a hit to a proof it assumes `∀u. ∃x. atomic(x) ∧ ¬occursIn(x,u)`. [Agda verifies this formula](../agda/Shared/Agreement/SpareAgreement.agda) for string atoms. The assumption occurs only in the reasoning about hits. The executable search has no allocator.

Markov's principle leaves all these algorithmic questions intact. It can turn a proof that search cannot fail to terminate into an existence theorem for a successful run. It supplies no choice of names and no test for whether a search will run forever.
