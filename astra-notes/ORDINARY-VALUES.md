# Exact values of the ordinary Busy Beaver function in PX

[Catalogue](RESULTS.md) · [First unprovable values](BUSY-BEAVER-THRESHOLDS.md) · [Machines](../theories/Shared/BusyBeaver/machines.px) · [Two states](../theories/Shared/BusyBeaver/two.px) · [Three states](../theories/Shared/BusyBeaver/three.px)

PX proves its own programs correct and then runs them. The kernel rule `EvalRun` turns a successful closed run into a theorem. Here a search over partial machines is proved sound once, for every input, and its run on the empty table is the evidence for the upper bounds. This is the architecture of the [Coq proof of the fifth value](https://arxiv.org/abs/2509.12337), on a much smaller scale.

## What is proved

The machines are the classical ones: $n$ working states and a halting state, two symbols, a tape infinite both ways, started in state 0 on the blank tape. $S(n)$ counts the steps of the longest halting run, the step into the halting state included, and $\Sigma(n)$ the ones it leaves, the symbol written by that step included.

| Theorem | Statement |
| --- | --- |
| `the_two_state_busy_beaver` | Every two-state machine that halts in exactly $k$ steps leaving the configuration $d$ has $k\le6$ and at most 4 ones in $d$. One halts after exactly 6 steps leaving 4 ones. |
| `the_three_state_busy_beaver` | The same with 21 and 6. One machine halts after exactly 21 steps, another leaves exactly 6 ones. |

So $S(2)=6$, $\Sigma(2)=4$, $S(3)=21$ and $\Sigma(3)=6$ are theorems of base PX. They require no Markov hypothesis.

**Machines as trees.** `machine(n, m)` says that for every state $q<n$ and symbol $s\in\{0,1\}$ the slot `tmSlot m q s` holds an action `Act w d t` with $w\in\{0,1\}$, $d\in\{L,R\}$ and $t$ either `H` or a state below $n$. The step function only ever consults slots of states it has reached, and those lie below $n$; it reads any symbol other than 0 as 1, but these machines only write 0 and 1. So the runs of such a tree are those of the classical machine with the same table, and conversely a classical table written as a list of $n$ rows `[a0, a1]` is such a tree. The quantifier is over all trees with this property, rows or anything else.

**Runs.** `tmRun m k c` takes $k$ steps and returns `Going` the configuration reached, `Stops` the final configuration when the $k$-th step is the one into `H`, and otherwise `Early` or `Stuck`. `haltsAfter(m, k, d)` is the second case from the start. [Machines](../theories/Shared/BusyBeaver/machines.px) proves that a machine halts at one time in one configuration, that runs compose, and that a run that ends passes through the end of every run from the same configuration.

## The search

[`explore`](../theories/Shared/BusyBeaver/exploration.px) grows tables of slots from the empty one. It runs the table from the blank tape. When the run reaches a slot the table leaves undefined, it tries all $4(n+1)$ actions there. A branch closes in one of three ways.

* The run halts. Then every machine extending the table halts at the same time in the same configuration, and the program compares both with the bounds.
* When a slot has just been filled, a closed set of states holds the current state: every slot of every state in it acts without halting and stays in the set. Then the run goes on for ever ([states](../theories/Shared/BusyBeaver/states.px)).
* At the time bound a closed tape language holds the configuration ([languages](../theories/Shared/BusyBeaver/languages.px)). Two automata read the cells left and right of the head from the far end inwards. A finite set of (state, left automaton state, scanned bit, right automaton state) contains the abstraction of the configuration and is closed under a step: the checker enumerates, for a move, every state and bit the automaton on the side being entered could have come from. Every configuration reached then has its abstraction in the set, and no step halts or gets stuck.
* Or, at the bound, a closed set of n-grams holds every configuration from the blank tape ([grams](../theories/Shared/BusyBeaver/grams.px)). Cells are run with a history: each written cell keeps the last $h$ (state, symbol) pairs in which it was written, and dropping the histories gives the plain run. The certificate lists the windows of $n$ cells that may occur on each side and the local configurations (state, left window, scanned cell, right window). From the blank tape the local configuration and every window of each side are listed, and every listed local configuration steps, for every listed window that extends the side the head moves into, to a listed one. With $h=0$ this is the closed position set of n-grams; the histories are those of the fifth-value project's augmented variant.

Only the checkers are proved. The certificates come from an unverified search: for automata, a fixed list of pairs, here windows of the nearest one, two or three cells with a flag for a one further out, and for three states also a few small pattern automata (a block of ones at the head, no two adjacent ones, ones in pairs, ones at every second cell and so on); for n-grams, a PX program that grows the windows and local configurations from the blank tape until nothing new appears.

`exploring_covers_the_node` is the soundness theorem. If `explore` accepts a node, every machine satisfying `machine(n, m)` that extends the node's table halts, if at all, within the bound and leaves at most the stated number of ones. Extensions run as the table does while it is defined ([extension](../theories/Shared/BusyBeaver/extension.px)), and the machine's own action at an undefined slot is among those tried.

**Renaming states.** When a slot is filled with an action going to a state that neither the table nor the current state uses, only the first such state gets a child. A machine can be another with two states exchanged ([symmetry](../theories/Shared/BusyBeaver/symmetry.px)); it runs, halts and counts its ones as the original does with the two states exchanged in each configuration, so the child for any other unused state is covered by the first one's. The first move is still tried in both directions: mirroring the tape is not used.

## Measurements

| | tables | running at the bound | evaluator steps |
| --- | --- | --- | --- |
| two states, bound 6 | 445 | 68 | about $3\times10^6$ |
| three states, bound 21 | 113,361 | 10,672 | between $2\times10^9$ and $4\times10^9$ |

The first two columns count the tables of a model of the same search outside PX, without renaming states. A simulated step costs about 300 evaluator steps. The `evaluate` tactic runs a closed evaluation within $10^7$ steps, enough for two states. The three-state run needs more, and `evaluate within N` runs it within `N` steps. The kernel rule is the same `EvalRun`, which takes the budget as part of the proof. With a budget given the tactic does not fall back to evaluation clause by clause. With states renamed, checking [three](../theories/Shared/BusyBeaver/three.px) takes about a minute and a half and 3.6 GB, almost all of it the one run; the other theories take seconds.

## Four states

Nothing is proved yet about $S(4)$. A model of the same search outside PX, measured but not checked, gives the following.

* **The tree.** With states renamed as above the model has 9,987,549 tables; 933,080 branches are still running at step 107, after 96 million simulated steps. Mirroring the tape would halve all three numbers.
* **The deciders suffice.** On every 20th branch running at the bound of the mirrored tree, 23,327 in all, windows of one to three cells settle 22,554, n-grams with histories ($n\le3$, $h\le6$) settle 772 and one is left. On all 9,410 branches that the windows and the three-state pattern automata leave, n-grams with $n\le4$ and $h\le10$ leave two machines, `1RB1LA_1LA0RC_1LD1RC_---0LA` and `1RB0RB_1LC1RB_---0LD_1RA1LD`. For each, a PX search that branches on the transitions a closure needs finds a closed tape language read through one five-state automaton on both sides, and the checker of [languages](../theories/Shared/BusyBeaver/languages.px) accepts it: from the far end, zeros and pairs of ones, then possibly a single one, a zero and ones up to the head. These are the same two machines the [fifth-value project](https://arxiv.org/abs/2509.12337) settles with its repeated-word-list decider.
* **Time.** In PX a subtree of 123,888 tables with 12,967 branches at the bound takes about 190 seconds to walk and 250 more for the window automata. At that rate the whole tree takes some nine hours. A simulated step costs about 16 microseconds, the renaming test of a child 126 and its closed state set test 179.
