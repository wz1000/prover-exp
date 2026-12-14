# A binary beeping-booping machine from PX

[PX recurrence proofs](HIGHER-BUSY-BEAVER.md) · [Binary games](BUSY-BEAVER.md) · [Source](../examples/Shared/BusyBeaver/amplifier.px) · [Tests](../test/MachineSpec.hs)

The blank-tape machine has **1,182 working states**. It runs a contest, takes its first answer as a proposed iteration count, then runs that many more contests. It never decides which answer is correct.

Let $B(n)$ maximize the time of the last beep among binary machines with $n$ working states and finitely many beeps. Count the first transition as step 1, including a marked halting transition. Either a single marked transition or a single marked working state is covered. Let $D(n)$ be [Beeping Booping Busy Beaver](https://wiki.bbchallenge.org/wiki/Beeping_Busy_Beaver#Beeping_Booping_Busy_Beavers) with [one marked slot of each kind](https://github.com/calr3/bbbb/blob/main/lean/Bbbb/Defs.lean). A slot is a state and scanned bit. An interval counts the beeps strictly between two consecutive boops. Score the **closing step of the first interval whose count recurs infinitely often**.

With superscripts denoting iteration, the construction gives

$$
D(1182) > B^{B(m)+1}(m),\qquad m=2^{335}-1,
$$

and a family of machines gives $D(N)>B^{B(N)+1}(N)$ for every $N\ge1182$.

These are **paper arguments** about the executable construction. The state and slot counts are measured. The [internal PX theorems](HIGHER-BUSY-BEAVER.md) use another game with a different size measure and prove the composition principle with explicit tags. The binary compiler, the argument for dropping tags here and the classical existence argument have no machine-checked proof here.

## Reproduce the table

Run at the repository root.

```sh
cabal run -v0 px-machine -- examples/Shared/BusyBeaver/amplifier.px stream
cabal run -v0 px-machine -- --table examples/Shared/BusyBeaver/amplifier.px stream
cabal run -v0 px-machine -- --replay 3 50000000 examples/Shared/BusyBeaver/amplifier.px catalogue
cabal run -v0 prover-exp -- --no-markov examples/Shared/BusyBeaver/replay.px
cabal test spec --test-options='--num-threads=1 -p "/binary backend/"'
```

State 0 starts on a two-way zero tape. The stream marks **(989,0)** for beep and **(25,0)** for boop. JSON rows in state order hold the actions on 0 and 1. An action is `[write, direction, target]`, with −1 for left and +1 for right. The complete stream table has no halt. Its SHA-256 including the trailing newline is `353cb38e32f221061b9a4d1c61cc4178999859a917570869041842b2ca3f4a3a`.

The smaller `catalogue` entry gives (closing step, count) equal to (4,136, 1), (581,948, 2), (15,039,950, 5). This replays the raw table. The full contest is beyond simulation. The tests also compare the PX guest simulator with all $9^4$ two-state tables through eight steps for two fixed marked slots, and replay small recency and iteration examples all the way to binary output.

## Spending height twice

Length $|h|$ counts forks down the right spine. `catalogue h` lists all Nil-and-pair trees of height at most $|h|$, once each. Each new list contains Nil and all ordered pairs of entries in the preceding list. Thus $C_0=1$ and $C_{k+1}=1+C_k^2$. From a four-element input we get **677** entries. We use this list as the height argument for the next catalogue. Its heads can be anything.

A guest is a pair of an initial state path and a binary trie of rows. Each row has actions for 0 and 1. Each action is a right-nested tuple (beep, write, direction, next path). Nil means zero or right, any pair means one or left. Projecting either field of Nil yields Nil. Thus even malformed trees have a deterministic total simulation at every finite fuel. `rings` with fuel $f$ tests the event at step $|f|+1$.

For a height budget $h\ge677$, take $d=\lfloor(h-6)/2\rfloor$. Every binary machine with $q(h)=2^d-1$ working states fits. Use one of the $2^d$ paths for a silent sink after halt, preserving a possible beep on the final action. The simulator allows an independent beep flag for each slot, so it covers both choices of $B$. The path height is at most $d+1$ using Nil and `[[]]` for bits. An action has height at most $d+4$, a row at most $d+5$, and the whole guest at most $2d+6$.

Only steps strictly after $h$ are reported. Let $G(h)$ be the latest finite guest beep. A chain of $q(h)$ states ending in a marked halt and a permanent beeper are both present. In particular

$$
G(h)\ge B(q(h))\ge q(h)>h.
$$

Extra guests can increase this maximum. They do not endanger the comparison.

## Getting a unique recurring answer

At each round visit guests in a fixed order. Keep the visited guests in recency order with their timestamps. When a guest beeps, report the timestamp of its **next older neighbour before moving it to the front**. Use the current time if the guest is new or has no older neighbour. Every report exceeds $h$.

Classically, split the finite guest list into finite and infinite beepers. After the last finite beep, wait until every infinite beeper has beeped once more. They now form an active prefix. The frozen suffix starts with timestamp $G(h)$. The oldest active guest stays oldest until it beeps again. At that event it exposes $G(h)$. This happens arbitrarily late. All other reports now come from active timestamps, whose minimum tends to infinity. Ties within a round do not matter.

`observe` returns a guess and the number of previous equal guesses. For this input, timestamps are exactly the original height tree prefixed by copies of Nil, so tree equality agrees with length equality. The correct guess receives indices $0,1,2,\ldots$ in order. Every fixed wrong guess gets just finitely many. This is the [occurrence argument](../theories/Shared/BusyBeaver/composition.px).

## Why the transcript can disappear

`amplify` takes a first guess of length $x$ and requests $x$ **more** rounds, passing the occurrence index to the next round. For fixed $x$ the depth is finite. The unique recurrent full path follows $G$ at each step, by induction on this depth. A wrong first guess is used only finitely often.

Erasing the path could in general turn many one-off answers into one recurrent answer. Here every step strictly increases length. Any fixed final length bounds the whole increasing sequence, leaving only finitely many paths. All heights on a path are Nil prefixes of the same seed. Hence an infinitely repeated final length must come from some infinitely repeated path. The unique recurring count is

$$
Y=G^{G(677)+1}(677).
$$

The first application yields at least $B(m)$ for $m=q(677)$. Subsequent applications dominate $B$ at their own inputs. Padding makes $B$ monotone and the chain gives $B(s)\ge s$ for positive $s$. Therefore $Y\ge B^{B(m)+1}(m)$. Even the first interval with $Y$ beeps must take strictly more than $Y$ steps to close.

## Larger state budgets

Replace the four `succ` calls in `seed` by $4+k$. The lowered body pushes a leaf, calls `succ` that many times, then calls `catalogue`. Each added call has a new suffix and thus one more return address for `succ`, which already has several. The unary writer and the decoder each gain one state. The initial push merely changes its continuation. No other call family gains an address, and the number of initial decoders packed into writers is unchanged. This gives $1182+2k$ states. The test checks seven seed sizes up to 40 calls.

Take $k=\lfloor(N-1182)/2\rfloor$ and pad one unused state if needed. The guest budget $q(C_{4+k})$ starts above 1183 and more than doubles at each increment, so it exceeds $N$. Apply the same argument with the larger seed and monotonicity of $B$.

## What the compiler must preserve

[Compiler.hs](../machine/Compiler.hs) accepts closed lists of first-order definitions with saturated calls, Nil, pairs, structural equality tests, local bindings, recursion and exhaustive pair/Nil cases. The examples use terminating constant definitions. Each expression leaves one value above its environment, with arguments placed in reverse evaluation order so the first formal is on top. Evaluation is pure. `Pick` copies a binding and restores the intervening trees, `Slide` removes old bindings beneath the result, and `Equal` consumes two trees by structural comparison. A tree is its preorder word with 0 for a leaf and 1 for a fork. The two scratch stacks store reversed words using a marker bit per bit so trailing zeros survive.

[Binary.hs](../machine/Binary.hs) represents three bit stacks on the right of an origin. A live row has a one followed by the three lane bits. All later unallocated rows are zero. Pushing shifts a lane outward until a zero carry reaches unallocated space. Popping scans to the end and shifts inward with a zero fill. Retaining unused live rows is harmless. A zero header at the origin stops the reverse scan.

To the left, return addresses are nonempty unary runs separated by one blank. Two blanks delimit the stack at the origin. A call writes leftwards, skips a separator and enters the procedure. Returning crosses the separator and erases the run rightwards, selecting the continuation by its length. A lane operation travels to the origin and back before decoding its own frame. Calls with one possible return need no frame. Self tail calls can jump directly. A frame writer always reads zero and the initial decoder always reads one, so the two transitions can share a state.

The stream driver opens with a boop, calls the entry on successive unary indices, beeps once per right-spine fork of each answer and closes with the next boop. The [proof searches](PROVABLE-BUSY-BEAVER.md) use a separate `--halt` driver that calls a unary entry on Nil once and halts upon return. In that format a target of −1 denotes the external halt, excluded from the working-state count. The [replayer](../machine/Replay.hs) operates on the emitted rows alone.
