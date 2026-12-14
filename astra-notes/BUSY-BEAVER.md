# Busy Beaver candidates from proof search and changing answers

[Research directions](DIRECTIONS.md) · [Induction and consistency](RANK-REFLECTION.md)

## A five-state example

In [Beeping Booping Busy Beaver](https://wiki.bbchallenge.org/wiki/Beeping_Busy_Beaver#Beeping_Booping_Busy_Beavers), count the beeps strictly between successive boops. The score is the step completing the **first** interval whose count occurs infinitely often. I use [the one-beep, one-boop convention](https://github.com/calr3/bbbb/blob/main/lean/Bbbb/Defs.lean), counting the initial transition as step 1.

Change the unused continuation of the [Marxen–Buntrock five-state winner](https://wiki.bbchallenge.org/wiki/BB(5)_champion). Replace its halt at E reading 0 by `0RB`. Mark E0 as the boop and B1 as the beep.

```text
1RB1LC_1RC1RB_1RD0LE_1LA1LD_0RB0LA
```

The [standalone verifier](../examples/Shared/BusyBeaver/booping.mjs) checks the following finite facts by direct simulation.

* The first boop is transition 47,176,870. Just before it, the state is E, the whole tape left of the head is blank and the ten cells starting at the head read `0010010010`.
* Starting there, 985 transitions execute exactly one boop at the start and 399 beeps. The head never reads beyond the tenth cell on the right, counting the starting cell.
* The head ends 45 places to the left with exactly the same state, blank left side and ten-cell prefix.

Determinism now repeats this segment forever. Every cell the segment can inspect agrees with the previous starting configuration after translation. Data farther right is irrelevant. Every completed interval therefore outputs 399. The second boop gives a score of **47,177,855**. If every non-boop transition beeps instead, each interval outputs 984 with the same score.

```sh
node examples/Shared/BusyBeaver/booping.mjs
```

This is a lower-bound witness and an example of how to repurpose a known machine. It makes no claim of novelty or optimality. The finite replay is JavaScript and the extension to all time is a mathematical argument. No PX or Agda verification is claimed.
