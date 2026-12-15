# Making a listed machine take longer

These are comparisons against **particular transition tables** on the
[Busy Beaver Wiki](https://wiki.bbchallenge.org/wiki/Champions) on 16 December
2026. For each pair, either both machines run forever or both halt with the
same tape and head, and the new machine takes strictly more steps. We count
the final transition to `Z`. This changes the step score, leaving the number
of ones and the underlying growth construction unchanged.

## A hand check for 25 states

In maxilism's `LPRSS25_F2` make exactly these two edits.

| Read | Original | Replacement | Path back to the old endpoint |
|---|---|---|---|
| `O0` | `0LQ` | `1RP` | `O0 P0 T1` |
| `K1` | `1RJ` | `0LV` | `K1 V1 X0` |

Only `M0` and `P1` enter `O`. Both write zero and move left. Thus on `O0`
the cell to the right always contains zero. Write a temporary one, go
right, use `P0 = 0LT` to come back, and use `T1 = 0LQ` to erase it and
finish exactly where the original move would have finished.

Only `J0 = 1RK` enters `K`, so the left neighbour on `K1` is one. Write a
temporary zero, go left, use `V1 = 1RX` to return, then `X0 = 1RJ`. Both
three-step paths restore every bit and neither uses the other edited entry.

If the original halts in $T$ steps, the new time is exactly
$T+2(N_{O0}+N_{K1})$ with counts on the original run. The first `O0` is
after 34 moves. The first 4096 moves use those entries 16 and 170 times.
The improvement is therefore at least 372 steps. This comparison uses no
estimate of $T$.

## Eleven reproducible comparisons

[Originals](../examples/Shared/BusyBeaver/references.tsv) and
[candidates](../examples/Shared/BusyBeaver/candidates.tsv) have the same
number of working states in each row. State names preserve the old labels
to expose the edits. `Z` means halt, and `a` follows `Y`.

| States | Extra steps by the 4096th old boundary | States | Extra steps |
|---:|---:|---:|---:|
| 24 | 466 | 31 | 852 |
| 25 | 372 | 32 | 850 |
| 26 | 342 | 33 | 850 |
| 28 | 610 | 34 | 772 |
| 29 | 620 | 35 | 788 |
| | | 36 | 446 |

```sh
cd examples/Shared/BusyBeaver
runghc -Wall Detours.hs
runghc -Wall Detours.hs --search
```

[Detours.hs](../examples/Shared/BusyBeaver/Detours.hs) checks the saved pairs
by default. The second command searches again. For each visited instruction
it tries each single replacement with a working target and tests all
subsets of the successful single edits, excluding duplicate slots. It
maximizes the certified prefix gain in this restricted search.

1. Start with `A` and three zeros. Saturate the original state and three-bit
   windows under the old transitions. After a move, both possible bits
   entering the window are admitted. By induction every real old window
   occurs in this finite set of at most $8n$ windows.
2. For each edited instruction and every such window simulate the entire
   candidate until the state, displacement and three bits match the endpoint
   of one old move. Reject if it reads outside those cells, halts early or
   fails to match within nine moves. All other cells are untouched. An
   unchanged instruction takes one move. Checking edits together matters.
   For example `O0 = 1RP` and `T1 = 0RM` separately work on the 25-state
   reference but together make a cycle.
3. Concatenate these positive finite paths, inductively from the blank
   tape. A halt can occur only at the corresponding final endpoint.
   Separately replay the first 4096 old transitions on the full tape and
   compare at every boundary. This witnesses strictness and gives the
   table above. Later paths can only increase the gain.

## Sources and scope

The 25, 26, 28, 29, 31, 32, 34 and 35 state tables are by
[maxilism](https://github.com/maxilism/busy-beaver-research/tree/main/support/verification/bb-x-2/lprss-reflect-25-32),
© 2026 maxilism, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
See the [halting argument and its formalization boundary](https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/bb-x-2/lprss-reflect-25-32/PROOF.md).
The wiki credits hzyhhzy and GPT for 24 and 67 for 33 and 36. Whitespace
inside displayed tables has been removed. The wiki flags these three rows
as lacking independent verification. The transfer check by itself supplies
no proof that a reference halts.

An earlier example of slowing a machine by a local return path appears in
[maxilism's runtime notes](https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/runtime/other-times/NOTE.md).
Here the changes are the listed transition replacements and the search and
verification procedure. There is no claim of optimality or priority.
