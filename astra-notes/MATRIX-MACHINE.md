# A binary machine with matrix feedback

[Source](../machine/Matrix.hs) · [Tests](../test/MatrixSpec.hs) ·
[PX recurrence](MATRIX-PROGRESSION.md#what-survives-compression)

The machine has **121 working states**, two symbols and one halt arm.
It starts on blank tape. One pass expands a matrix until nothing is
left. Its output determines the height of the next matrix. Once, the
machine also copies that same output into a repetition counter.

This retains the two uses of the first answer in the PX program
[`matrixcore.px`](../theories/Shared/BusyBeaver/matrixcore.px). The
matrix work within a pass uses fixed-index descent. It replaces the
inner stack of repeated races. The machine neither runs a proof checker
nor computes exactly the PX function.

## Reproduction

```sh
cabal run -v0 px-machine -- --matrix
cabal run -v0 px-machine -- --matrix --table
cabal test spec --test-option=--num-threads=1 --test-option=-p --test-option='/matrix feedback/'
```

Each row has a transition for 0 followed by one for 1. Each transition
is `[write, move, target]` with rightward move +1. The initial state is
0 and the first transition writes 1, moves right and enters 1. State
37 on 0 halts via target −1. The drawings below run in the opposite
direction to the physical tape.

The address table in `groups` is a certificate. On an overlapping read,
the logical phases must agree on the bit, direction and **physical**
target. Thus even callers with different logical continuations can
share an instruction if those continuations can themselves share.
The assembler checks coverage and compatibility. A missing logical
arm still requires a tape invariant.

The tests replay both initial seeds, the second at step 3,840,886.
They exercise refill and halt on constructed tapes and compare
complete cut boundaries, including the untouched counter, against a
list calculation. They also compare the projected prefix with the
actual PX `matrixCut`. These finite checks do not prove halting.

## Sources

* The positive cut adapts the **numerical transition data** of
  [hzyhhzy's bb68 field kernel](https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb68/kernel.txt). The startup paths are
  absent and the output goes back to a new controller. The
  [description of the slot argument](https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb68/README.md) and
  [fixed-index comparison](https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb68/lemmas/fixed-index.md) supply the mathematical
  ingredients for using a fixed copy count.
* [Maxilism's adaptive construction](https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/adaptive-one-y-141-milestones/PROOF.md)
  (© 2026 maxilism, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/))
  supplies the idea of accumulating deletions in a blank gap and
  using a result for further passes. The width copier, seed generation,
  gap accounting, return protocol and packing here are different.
* Well-foundedness is external, by [Rachel Hunter, Theorem 2.7](https://arxiv.org/pdf/2307.04606#page=8).
