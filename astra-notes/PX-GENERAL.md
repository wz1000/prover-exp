# One PX compiler for finite lists of blocks

[Catalogue](RESULTS.md) · [Numerical ω](PX-OMEGA.md) · [Two blocks](PX-BLOCKS.md) · [Effective presentations](PRESENTATIONS.md) · [Induction and consistency](RANK-REFLECTION.md)

The stopping point for the ordinal examples is a proof by induction on the **description of the test**. We can now change the order, the number of blocks and the arithmetic used inside a block without changing the program that translates tests. At $\omega^2$ the description has one entry. At $\omega+1$ it has two.

## What PX proves

[`uniform_forward_for_finite_blocks`](../theories/Shared/Difference/General/forward.px) and [`uniform_reverse_for_any_presentation`](../theories/Shared/Difference/Presentation/reverse.px) are closed theorems in PX with Markov disabled. The forward theorem has the following quantifiers, with the data layout abbreviated.

```text
∀ layers lt paint p. ∃ f.
  compileBlocks(layers,lt,paint,p) returns f
  ∧ ∀ base d t. presentation(layers,lt,paint) → bit(t)
    → presentedIndex(lt,paint,base,p,d,t)
    → presentedFamily(lt,paint,base,f,d,t)
```

The compiler sees no proof, point, answer or default. The same output works at all points where the input specification holds. The reverse compiler already works with arbitrary comparison and colouring programs. It needs no block data.

* A point is given by a partial PX enumerator `d`. Its names agree on which trees are ever enumerated. The reporter `p` can use the code of a name `e` and a numerical input `i`. A numeral returned on `[e,i]` is a rank. Divergence and nonnumerical results contribute nothing.
* [Index correctness](../theories/Shared/Difference/Presentation/interface.px) quantifies over **all** names of the point. Each least reported rank must have colour `t`. If there are no reports, `t` must equal `base`.
* Give `f` an atom stock and a tree-height bound. Whenever the slice contains some name of the point, it must produce an open test `h`. A ticket over the fixed atoms `S` and `Z` can make `h` return a rank and a list of required positive observations. It counts at `d` if every observation occurs there. The same least-rank and silence implications apply.
* Neither direction promises to pick a least report, to decide silence or to preserve the exact ranks. Even on the natural numbers, asking for a decision across all reporters adds [a logical principle](PX-BLOCKS.md#what-a-selector-would-cost). On a descending order there may be reports and no least one.

The [Agda proof for blocks](../agda/Shared/Difference/Translation.agda) takes traces as input. Here PX builds the traces from a raw partial program, including the self-application and the finite simulation. The independent [Agda construction at numerical ω](OMEGA.md) uses a different concrete numbering. No theorem here identifies the two numberings.

## The interface for a block

Every rank is a numeral. [`linear`](../theories/Shared/Difference/General/order.px) asks for terminating comparison on these codes, irreflexivity, transitivity and a reversed weak bound after a failed comparison. Colouring must return `Odd` or `Even`. These are laws of programs. No ordinal type or transfinite induction occurs in the statement.

The [stack](../theories/Shared/Difference/General/stack.px) lists the highest block first. The head of each nonempty suffix supplies

```text
((project :: valid :: cheaper :: combine) :: mode :: emit)
```

The [local conditions](../theories/Shared/Difference/General/boundary.px) compare two adjacent upper cuts, $B$ and $Z$. The new block consists of ranks in $B$ outside $Z$. The top cut contains all ranks, and the cut beneath the last entry is empty.

1. `project` returns `None` outside $B$ and `cost :: vote` inside. Each cost passes `valid`. Ranks already in $Z$ vote `Even` at this cut.
2. [`combine`](../theories/Shared/Difference/Costs/algebra.px) terminates on valid costs and returns a valid cost. A strictly cheaper replacement on either side makes the product strictly cheaper. The proof requires no unit, associativity or commutativity.
3. In `Power` mode the projected vote inside the block is the rank colour. Every rank beating an interior rank projects to a strictly cheaper cost, even across the lower boundary. `emit` maps a cost and a vote back into the block above the lower cut. Binary votes have the requested colour. A cheaper cost wins regardless of either vote.
4. In the other mode the mode itself gives the constant colour. Every improvement of an interior rank has to be in $Z$. A linear order therefore allows at most one interior rank. The emitter can ignore its cost and vote.

The compiler can use nonnumerical costs. It never has to compare two abstract costs at run time to find the best one. The order on costs enters the proof of what a minimal product implies.

## Why the induction goes through

**A leaf.** [`orderedScan`](../theories/Shared/Difference/General/scan.px) tries all numerical inputs below stage $s$ with evaluation depth $s$. Its answer is genuine, improves weakly at later stages, and eventually bounds every actual report. A [self-referential enumerator](../theories/Shared/Difference/General/machine.px) runs the reporter on its own name and copies the assigned source for the current rank. It has a separate initial source before the first report.

A [record](../theories/Shared/Difference/General/tickets.px) contains the projected cost and vote, together with the observations already emitted. Suppose it is compatible with the point, has the wrong colour, and that wrong colour assigns the true name as the source. A later compatible improvement would contradict cost minimality, or in a singleton would have to cross the lower cut. If these are excluded, the copier keeps copying the true name. Each next stage stays compatible. The resulting enumeration is a name for the point, so index correctness forces the colour. [The argument](../theories/Shared/Difference/General/trace.px) uses induction on stages. It never assumes that an arbitrary decreasing run settles.

**The difficult step.** One completion of the source assignments may give evidence at rank $7$, another at $\omega+3$, both below the current cut. Requiring the two completions to agree on a lower block would lose the argument. The [recursive result](../theories/Shared/Difference/General/solution.px) returns two programs together.

* `g` is the open test for the ranks already solved. Its hits stay below the cut and every least hit there is correct.
* `y` takes a cut and gives a ticket program. A witness at that cut combines compatible records for **all** remaining completions. The records can use different ranks. If `g` is silent, there is no such witness at the solved cut. The same `y` preserves obligations for the higher cuts.

When two children are joined, [their lower tests are unioned](../theories/Shared/Difference/General/union.px). [Their evidence at a requested cut is paired](../theories/Shared/Difference/General/join.px). In particular, absence of a pair of lower witnesses does not give a decision about which child is silent. The [vote proof](../theories/Shared/Difference/General/votes.px) instead uses a hypothetical witness from one child to exclude a witness from the other. For an odd answer, a failed OR vote rules out a lower witness on the left, since such a witness would force the right vote to succeed. The absence of a left witness now forces the left vote to succeed. For an even answer each relevant vote is already even, including records from below the cut. This is the constructive step that lets a single invariant cover every finite stack.

**Adding a block.** For each pair of candidate names $i,j$, [revise the sources](../theories/Shared/Difference/General/policy.px) to copy $i$ on an even rank and $j$ on an odd rank. For an odd answer the row with $i=d$ protects against every wrong vote. For an even answer the column with $j=d$ does so. The [table](../theories/Shared/Difference/General/matrix.px) takes AND within rows and OR between rows. [Publishing](../theories/Shared/Difference/General/publish.px) its scores above the lower union preserves every correct lower answer. The [builder](../theories/Shared/Difference/General/builder.px) repeats this operation over the stack. At the top, [the union over initial sources](../theories/Shared/Difference/General/slice.px) includes the right one. Total silence then forces the default.

The construction favours a simple proof over small output. With $N$ candidate names and $B$ entries the expanded construction has $N(N+1)^{2B}$ leaf occurrences. Each axis includes a final dummy choice, which avoids requiring a neutral cost. The outer choice uses only actual candidates. This counts branches. A ticket may take arbitrarily long to evaluate.

## Exactly what a single power needs

Fix a linear comparison and total binary colouring. [`exact_single_power_criterion`](../theories/Shared/Difference/General/transport.px) says that some single `Power` entry works **if and only if** two PX programs exist on the supplied rank codes.

* `plus(r,s)` is total on ranks, returns a rank and is strictly increasing in each argument.
* `spread(r,v)` returns a rank with colour `v` for either binary vote. When $r<s$, every spread of $r$ precedes every spread of $s$. The implementation is total even on other vote arguments, for which the colour is unconstrained.

[Sufficiency](../theories/Shared/Difference/General/criterion.px) uses the rank as its own cost. For necessity let $a(r)$ denote the cost component of the projection of a valid one-block presentation. On the original codes define

$$
\begin{aligned}
\operatorname{plus}(r,s) &= \operatorname{emit}(\operatorname{combine}(a(r),a(s)),\mathrm{Even}),\\
\operatorname{spread}(r,v) &= \operatorname{emit}(a(r),v).
\end{aligned}
$$

The projection is strict, and emission respects every strict improvement. An exotic representation for intermediate costs therefore gives no extra instances of this **one-block construction**. The theorem leaves other translations open. In particular [two blocks work](PX-BLOCKS.md) where no single strict product exists. The [classification of abstract ordinal products](PX-BLOCKS.md#exactly-when-one-cost-suffices-for-a-product) is a separate mathematical argument. It does not compute a product in an arbitrary copy of an ordinal.

## Two instances of the same program

| Order | How the codes work | What the example checks |
| --- | --- | --- |
| [ω²](../theories/Shared/Difference/General/square.px) | [Diagonal enumeration](../theories/Shared/Difference/General/grid.px) encodes every pair $(i,m)$ exactly once. [Lexicographic order](../theories/Shared/Difference/General/lex.px) reads it as $\omega i+m$. Add coordinates, then double the finite tail and insert the bit. | [Code 4](../examples/Shared/Difference/square.px) reads as $(1,1)$. Code 6 reads as $(0,3)$ and beats 4. Four copies of $(1,1)$ give cost $(4,4)$, then the odd score $(4,9)$, encoded as 95. |
| [ω+1](../theories/Shared/Difference/General/last.px) | Code 0 is the final singleton $\omega$, coloured even. Code $n+1$ denotes $n$. The default is odd. | [A delayed lower report](../examples/Shared/Difference/successor.px) gives the singleton ticket `[0]` and a finite ticket `[10]`. Code 10 denotes 9 and wins. |

The order types here are the mathematical readings of the verified operations. Neither instance requires an extra case in `compileBlocks`. The [reverse naturals](../theories/Shared/Difference/General/descending.px) also satisfy the interface. That observation leads to the [connection with reflection](RANK-REFLECTION.md).

## Checking the result

```sh
cabal run -v0 prover-exp -- --no-markov examples/Shared/Difference/square.px
cabal run -v0 prover-exp -- --no-markov examples/Shared/Difference/successor.px
cabal run -v0 prover-exp -- --no-markov examples/Shared/Difference/orders.px
cabal test -v0 spec --test-option=--num-threads=1 --test-option=-p \
  --test-option='/difference hierarchy/' --test-show-details=direct
cabal run -v0 prover-exp -- --no-markov --recheck self/check.px \
  theories/Shared/Difference/General/forward.px
```

The [regression group](../test/TheorySpec.hs) checks the final theorem name in each module, empty hypotheses and base-logic status, and the values of the executable examples. The final command replayed the entry theorem and its citations with the [PX checker](../self/check.px), and the Haskell driver compared its verdict with the kernel sequent. A run with a 2 GiB heap limit and 3 GiB address-space limit took 6 min 6 s and peaked at about 1.39 GiB resident. The instances and arithmetic criterion were checked with the Haskell kernel. This distinction concerns which checker ran on the proof objects. The proofs themselves are all written in PX.
