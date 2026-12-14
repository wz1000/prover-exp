# How many Busy Beaver values can a theory determine?

[PA, PX and ZFC thresholds](BUSY-BEAVER-THRESHOLDS.md) · [Busy Beaver experiments](BUSY-BEAVER.md) · [PX program](../examples/Shared/BusyBeaver/consistency.px) · [Binary compiler](BINARY-BUSY-BEAVER.md#what-the-compiler-must-preserve) · [PX incompleteness](METATHEORY.md#the-program-that-searches-for-its-own-refutation)

A champion and a limit on provability have different jobs. A champion must halt. A successful limit argument can use a machine that, under consistency, never halts.

Here $BB(n)$ is the **maximum number of transitions before and including halt** on a blank two-way binary tape with $n$ working states. The start state is 0. The halt state is separate. Write $U(n,b)$ for “every such machine which halts does so within $b$ transitions”. The numbers in a proof of $U(\bar n,\bar b)$ are specific standard numerals. A proof that **some** bound exists need not produce any one of these proofs. Classical set theory can take a finite maximum by cases on halting.

## Two executable routes

Both entries are first-order PX programs compiled from the same file. The theory searched is a Hilbert presentation of ZFC written in PX. No new rule has been added to the PX kernel.

| Entry | Working states | Sole halt slot | Trigger |
| --- | ---: | --- | --- |
| `contradiction` | 2,305 | (2024,0) | A derivation of falsity |
| `diagonal` | 3,382 | (3103,0) | A derivation of a numerical ceiling for 3,382-state machines |

The counts are measured on the emitted tables. The following arguments are **external mathematics**. They depend on the correctness of the program, the [lowering and table construction](BINARY-BUSY-BEAVER.md#what-the-compiler-must-preserve) and the stated relationship between the proof presentation and the target theory. These correspondences have tests and paper arguments here, with no end-to-end formalization in PX, Agda or ZFC. The smaller published ZF constructions [below](#transferring-the-obstruction-to-the-higher-games) are a separate line of work.

### Ask for the ceiling itself

Take the proof system implemented by `conclude` as $T$. Assume it is consistent and can verify ordinary finite computations in its set language. The program `diagonal` does the following.

1. Enumerate pairs $(b,d)$ of a unary bound and a candidate proof.
2. Check whether the conclusion of $d$ is the exact formula `ceiling b`. Its state budget is the **fixed** binary number `110100110110`, or 3,382. Count the machine including those digits and check that it fits.
3. On success return $b$. The blank-tape machine must take **more than** $b$ steps to halt. Its returned tree has at least $b$ right-spine forks. Each requires a one on the result stack, each one requires a separate write, and the final transition to halt is additional.

Suppose $T$ proves even one of these ceilings. Completeness of the enumeration implies that the machine halts. It might find a different proof **first**. Call the bound in that proof $k$. We now have a $T$-proof of $U(3382,k)$ and a particular 3,382-state halting computation of length greater than $k$. Its finite history supplies a $T$-proof refuting that very ceiling. This contradicts consistency.

The first success argument matters. No fastest proof, correct numerical guess, reflection rule or decision about an infinite run is required. **Only the external argument has to relate the proof search to the machine.** Inside $T$ we need to be able to check the one finite counterexample. It need not know that the machine is a proof search. This is a useful way to avoid an internal compiler correctness theorem.

Consequently, under the stated hypotheses, there is no provable numeral upper bound at 3,382 or at any larger state count, by padding. For a different formalization of ZFC we also need a translation of its proposed bound into this presentation. Forbidding proofs of these ceilings does not by itself exclude a proof that this particular diagonal machine runs forever.

### Ask for a contradiction

The smaller machine $M$ returns precisely when the search finds a contradiction. For this route one needs the implication

$$
T\vdash \operatorname{Pr}_T(\ulcorner\bot\urcorner)\ \longrightarrow\ \operatorname{Halt}(M).
$$

Here $\operatorname{Pr}_T$ is the ordinary provability predicate for $T$. The implication says within $T$ that **any proof of falsity would make this table halt**. Proving the predicate equivalent to the one actually searched, showing that each proof is reached, and preserving returns through compilation are part of this obligation. A single general compiler theorem would suffice, as would a verified simulation just for this table.

Externally, consistency and the reverse direction ensure $M$ never halts. If $T$ proved $U(2305,b)$ for a particular numeral, it could combine that theorem with a finite check of the first $b$ steps and deduce that $M$ never halts. With the displayed implication it would prove its own consistency. [Gödel’s second incompleteness theorem](https://plato.stanford.edu/entries/goedel-incompleteness/) rules this out for a consistent $T$ with the usual derivability conditions. The 2,305-state result here is **conditional on that internal implication**. See also [Aaronson, Proposition 3](https://www.scottaaronson.com/papers/bb.pdf#page=5) and the earlier [Yedidia–Aaronson construction](https://arxiv.org/abs/1605.04343).

This explains why running the search for a long time proves little. The finite run needed in this argument has whatever length the alleged proof supplies. It only has to **exist** as a finite, verifiable derivation. There is no suggestion that we can afford to construct it.

### How much independence follows?

Let $k$ be the actual value at a budget with no provable numeral ceiling. $T$ cannot prove $BB(n)=k$ because equality implies a ceiling. For the other direction there is a concrete champion witnessing $BB(n)\ge k$. A proof of $BB(n)\ne k$ would therefore give a proof of $BB(n)>k$, a false existential assertion about a finite halting run. **$\Sigma_1$-soundness suffices** to exclude it. Bare consistency alone in the argument above has not excluded false existential theorems. For higher games the recurrence conditions are more complicated, and the same soundness argument does not automatically apply.

## What the proof search actually checks

The only values used by the source are Nil and pairs. A little-endian binary counter runs through the natural numbers. `readTree` treats the bits as preorder code, zero for a leaf and one for a fork, with implicit trailing zeros. Each tree occurs by taking its word and dropping final zeros. Unused high bits can give repetitions. Decoding terminates since every fork consumes an explicit bit. For the direct search the tree splits into the proposed bound and proof, so every pair occurs.

Formulas use falsity, membership of two variables, implication and universal quantification. A variable is any tree. `formula` retracts arbitrary data to this grammar, fixing each well-formed formula. `conclude` recursively generates the conclusion of a proof tree. A missing proof or a failed rule yields the theorem $\bot\to\bot$. The three constructors are axiom instantiation, universal generalization and modus ponens with an exact antecedent match.

* The logic has K, S, double-negation elimination, capture-free universal instantiation and $\forall v(P\to Q)\to(P\to\forall v\,Q)$ when $v$ is absent free from $P$. Generalization is unrestricted on theorems. `rename` returns an optional formula and uses one flag to detect capture. Starting blocked tests absence of free occurrences.
* The fixed axioms cover extensionality, pairing, union, power set, infinity, foundation and choice for pairwise disjoint families of nonempty sets. Infinity already supplies an empty set. Equality abbreviates having exactly the same members. Extensionality provides substitution in the **element** position of membership. Substitution in the other position follows from the definition. Congruence for formulas follows by induction with fresh binders.
* Separation and partial functional replacement take arbitrary formula parameters. Separation excludes the output variable free in the predicate. Replacement also excludes the second output witness and checks substitution for capture. The antecedent asserts uniqueness whenever an output exists. The consequent collects the outputs from the given set. Total replacement is a special case. Conversely separation of the defined inputs followed by total replacement gives this version. The displayed variable names are fixed positions. Rename parameters and bound variables fresh before instantiation, then generalize and instantiate to recover other names.

Induction on proof trees gives derivability of every generated conclusion. Conversely choose the indicated constructor for each axiom or rule of a derivation and expand shared subproofs. This gives completeness for finite derivations of the displayed presentation. PX is implementing this object logic. The [existing diagonal for PX’s own evaluation fragments](RENAMING.md#one-program-in-the-empty-environment) searches different, much richer proof objects. The binary backend does not yet accept those self-interpreters.

## The exact ceiling formula

`ceiling n` says that every valid history lacks a chain of $|n|+1$ distinct increasing moments. Length is the right-spine length. Each row describes the configuration immediately before a transition, including the halting transition. Thus a machine halting on its first step has one row. The formula has free variables for the history and its state labels. As with any theorem of this calculus they can be universally closed.

| Formula | What it enforces |
| --- | --- |
| `linear`, `ends` | Membership restricted to the time set and to the cell set gives linear orders. There is a greatest time. Foundation gives irreflexivity. |
| `row` | Exactly one state label belongs to the moment. Exactly one cell shares a member of the head relation with it. Cell membership in the moment gives the tape bits. |
| `history`, `step` | The first row is blank. Every other row has an immediate predecessor. The head moves to an adjacent cell, the scanned cell gets its prescribed bit and all other cells keep their contents. |
| `deterministic` | Equal state and scanned bit imply identical halt status. Two continuing occurrences have the same write, direction and next state. The final row is the halt. |
| `small` | Twelve free sets give each state a 12-bit colour by membership. The codes are injective and strictly below 3,382. `inRange` compares from the most significant bit with equality rejected at the end. |
| `later` | Starting from an existentially chosen moment, each fork on the proposed bound’s right spine demands a later moment. Alternating two bound names is enough. |

**From a history to a machine.** By well-founded induction on moments, the initial segment through each moment is finite. The first is a singleton, and at a later moment we extend the initial segment through its immediate predecessor by one. Apply this at the greatest time. Take just the cells actually visited by the head. They form a finite contiguous interval since each move is to an immediate neighbour. Lay it out on the integer line, with the first head position at zero. All other cells can stay blank. Fill the table from the observed actions, name the initial state 0, and fill unvisited slots arbitrarily without adding halts. Determinism ensures agreement, including that the final slot has never previously continued. Padding completes a 3,382-state machine.

**From a machine to a history.** Use disjoint nonzero finite ordinals for the visited cells in order and for the states. The set for moment $i$ contains all earlier moments, its one state and all the cells currently storing one. It omits the empty set, distinguishing it from all the labels. Use the unordered pair of each moment with its head cell as an element of the head relation. The disjoint sorts give the right orientation. Two more subsets of times give the writes and directions. The colour sets encode state numbers. This gives an explicit hereditarily finite witness for any overlong run. The verification reduces to bounded quantifiers over these sets. For instance, equality by membership can be checked by the two bounded inclusions. A theory with the stated elementary set reasoning can verify each such instance.

[HistorySpec](../test/HistorySpec.hs) evaluates the actual formula generated by PX over the transitive closure of the finite assignment. On blank tape A0 writes one and goes right to B, B0 goes back left to A, and A1 halts. It refutes a ceiling of two and satisfies a ceiling of three. Removing the first write and updating the tape makes the final slot A0, which previously continued. That history is rejected. The test also exercises missing head information, wrong movement, wrong tape contents, coincident state names and the boundary codes 3,381 and 3,382.

## Transferring the obstruction to the higher games

Write $D$ for the [one-beep, one-boop game](BINARY-BUSY-BEAVER.md). Redirect a halting transition to write back its scanned bit and move right into a fresh state. Both slots of that state preserve the bit and go left to the old halt slot. Mark the old slot as boop and one fresh slot as beep. For a machine with one halting slot, a halt at step $h$ becomes a constant sequence of intervals, all of count zero or all of count one. The score is **exactly $h+2$**. If the old machine runs forever there is no boop. Multiple halt slots can be reduced to one for this comparison by retaining the one used in the given finite run and filling the others.

Thus a provable bound on $D(n+1)$ yields a provable bound on $BB(n)$ in a theory that verifies this elementary conversion. The direct argument gives an obstruction at 3,383 states. For the single-slot beeping game, marking the halt itself gives the obstruction with no extra state when a marked halt counts. For the marked-state version a single new state can be visited once on the way to halt.

### Published tables that need no extra state

The [155-state construction](https://github.com/jamesyc/BusyBeaver/tree/main/ZF155) reports a Lean proof of both directions of independence of its halting sentence in first-order ZF. The [141-state PA argument](https://github.com/elliotglazer/busy-beaver/blob/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/December-11-bounds.md#pa141) is a paper proof. The [172-state ZF project](https://github.com/FireflySentinel/busy-beaver-llm-experiment#what-is-proved) and [173-state cryptids project](https://github.com/google-deepmind/cryptids/blob/main/artifacts/zf_173/README.md) report Lean proofs relating halting to O’Rear’s Hilbert predicate for ZF, including formalized provability of the equivalence in PA. The [optimization catalogue](https://teorth.github.io/optimizationproblems/constants/14a.html) flags the 172-state submission as self-archived. I checked the rows and incoming transitions in the tables below. I did not replay the external Lean builds.

| Original table, zero-based states | Only incoming action to the state with the halt | Replace the sole halt | Boop | Beep |
| --- | --- | --- | --- | --- |
| [141 rows, PA](https://github.com/elliotglazer/busy-beaver/blob/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/pa141-20261210/machine141.tm#L143-L146) | 72/1 writes 1 and moves left to 71 | 71/0 becomes `0R72` | 71/0 | 72/1 |
| [155 rows, ZF](https://github.com/jamesyc/BusyBeaver/blob/main/ZF155/data/zf155.tm#L102-L103) | 102/1 writes 1 and moves left to 101 | 101/0 becomes `0R102` | 101/0 | 102/1 |
| [172 rows](https://github.com/FireflySentinel/busy-beaver-llm-experiment/blob/main/ZF172/data/zf172.tm#L121-L122) | 121/1 writes 1 and moves left to 120 | 120/0 becomes `0R121` | 120/0 | 121/1 |
| [173 rows](https://github.com/google-deepmind/cryptids/blob/main/third_party/jamesyc_busybeaver/machine.txt#L123-L124) | 123/1 writes 1 and moves left to 122 | 122/0 becomes `0R123` | 122/0 | 123/1 |

On first entering the former halt slot, the right neighbour is necessarily one. Returning to it triggers exactly the incoming action again, restoring both bits and the head position. Beeps before the first boop are irrelevant. The first complete interval closes at $h+2$ with count one, and all subsequent counts are one.

There is a four-step version for the [130-state NF table](https://github.com/wlad-svennik/notes/blob/main/nf-bb130/Pure_NF_130.tm) and the [149-state NF+CS table](https://github.com/wlad-svennik/notes/blob/main/nf-cs-bb149/NFCS149.tm). The sole halt is 44/0. The only way to enter 44 is 43/1 writing 0 leftwards, and the only way to enter 43 is 46/0 writing 0 leftwards. Both neighbours to the right must therefore hold zero. Change the halt to `0R125` and mark it as boop. Mark 125/0 as beep. The segment is now

```text
44/0 → 0R125    125/0 → 1R46    46/0 → 0L43    43/1 → 0L44
```

The three cells are again all zero with the head on the first and the control back at 44. This gives score $h+4$ on a halt at $h$. The [numerical comparisons](https://github.com/wlad-svennik/notes/blob/b09ba648e2c780902baed22d7158aa87188dd950/nf-efa-bounds-20261214/NF_EFA_numerical_bounds.md) explain the accompanying proof assumptions.

For **any** target theory unable to prove nonhalting of the original nonhalting table and able to reason about this local change, no numerical upper bound on $D$ at the very same state count is provable. Otherwise a finite prefix check and the two-step loop would prove nonhalting. Applying this to a named theory still requires identifying the consistency statement for its proof predicate. In particular, moving from a ZF predicate to ZFC needs the appropriate formalized consistency comparison. Redirecting a single transition leaves that question open.

## Reproduction and why the broken example halts quickly

```sh
cabal run -v0 prover-exp -- --no-markov examples/Shared/BusyBeaver/consistency.px
cabal run -v0 px-machine -- --halt examples/Shared/BusyBeaver/consistency.px contradiction
cabal run -v0 px-machine -- --halt examples/Shared/BusyBeaver/consistency.px diagonal
cabal run -v0 px-machine -- --halt --table examples/Shared/BusyBeaver/consistency.px diagonal
cabal test spec --test-options='--num-threads=1 -p "/binary backend/"'
```

The first command loads definitions without running either infinite search. The two summaries count the tables. In the standalone JSON a target of −1 denotes halt. SHA-256 including the newline is `2c7ed9cf5487551c469948b1a67bab99599bfd73c9580d87517146dcc14c620c` for `contradiction` and `88a9e9c8212b0e44d29b61df022d917016e092ef3b8cb1a5fc3097d56311bce9` for `diagonal`.

[MachineSpec](../test/MachineSpec.hs) changes the **example source in memory**. The kernel and the saved theory stay as they are.

* Replace K, $p\to(q\to p)$, by $\bot$. Counter zero decodes to Nil and supplies $\bot\to\bot$. Counter one decodes to `[] :: []`, selecting the first axiom with default arguments. Normally the conclusion would be $\bot\to(\bot\to\bot)$. With the substitution it is $\bot$ immediately. The corresponding blank-tape binary table halts at step **596,653**.
* Replace K by $\neg(\bot\to\bot)$. A proof now needs modus ponens. The PX evaluator first finds it at counter **199**, whose low bits first are `11100011`. The decoded tree is `two :: ([] :: []) :: []`. The left subproof supplies the negation and the right supplies $\bot\to\bot$. A separate replay of this 2,299-state table took **50,761,747,893** transitions.
* Supply a ceiling of two in place of the proof conclusion to test the other search loop. It returns a tree of length two. This is an artificial positive example.

The large count is outside the regression suite. For a fast independent check I memoized the exit of a fixed-width tape segment by its initial word, entry side and state. Within a segment, recursively run its left or right half until the machine crosses an outside boundary or halts. At one cell, execute a single table transition. The returned data include the new word, exit side, state and elapsed steps. The counts agreed at widths 32 and 64. The ordinary `--halt --replay 51000000000` option on the modified source can instead run every transition individually. I stopped that slower replay after 12.5 billion steps.

There is no general tractability claim. Reaching a proof whose last explicit one is at bit $r$ already requires at least $2^r$ counter values. Most raw trees are useless and the same subproof can occur many times. For state minimization this enumerator is attractive precisely because the search can be absurdly slow. For practical proof discovery, directed proof construction and sharing are much more useful.
