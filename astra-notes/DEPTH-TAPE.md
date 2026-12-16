# Variable reflection depth in 99 binary states

[Growth argument](DEPTH-CLOCK.md) ·
[Transition generator](../machine/DepthClock.hs) ·
[Executable PX recurrence](../examples/Shared/BusyBeaver/reflectionclock.px) ·
[Tests](../test/ClockSpec.hs)

The first pass starts with depth 8 and input 6. If its result is $Y$,
the second starts with depth $2Y$ and input 6. The machine writes its
own initial data on blank tape, has two symbols and has one halting
transition. Every pass uses the same control table.

## What a stack means

A word $w$ of natural numbers names a unary program $P_w$. The
first number names the outermost operation. With $k^j$ denoting
$j$ copies of the letter $k$ and juxtaposition denoting concatenation,

$$
\begin{aligned}
 P_{[]}(x)&=x+2,\\
 P_{0w}(x)&=1+P_w^r(r),\quad r=P_w(x),\\
 P_{(k+1)w}(x)&=1+P_{k^{x+1}w}(x).
\end{aligned}
$$

The powers of a program denote function iteration. The powers of a
letter insert instructions. Each of the $x+1$ copies acts on the
program built by the remaining copies. [PX proves](../theories/Shared/BusyBeaver/reflectionclock.px)
that one level $k$ on a stack implements $A_k$, and that the procedure
works for any number of calls. The same PX proof covers words in
arbitrary order. The tape only needs nondecreasing words, an invariant
preserved by all three rules.

### Encoding differences

Fix an upper endpoint $d$ for a pass. For a word
$k_1\le\ldots\le k_m\le d$, set $k_0=0$, $k_{m+1}=d$. For each
$i=1,\ldots,m+1$ write $1^{1+k_i-k_{i-1}}$. Separate the blocks
by single zeros. Call the result $U$. The final block is a sentinel.
A single block, however long, represents the empty word.

For example, at $d=8$ the instruction `[8]` is `111111111 0 1`.
Its expansion on input 2 is `[7,7,7]`, encoded `11111111 0 1 0 1 0 11`.
In general a positive level changes

$$
 1^{k+2}\,0\,U \longmapsto 1^{k+1}\,0\,(10)^x\,1U .
$$

The extra one joins the *first block* of the suffix $U$. That block
may be the sentinel. This accounts for the increase in the next
difference, since the preceding level went down by one. The suffix
can be recovered without remembering $x$. After the first block,
skip all singleton blocks and remove one bit from the first block
of length at least two. That block always exists. There is no need
to copy an arbitrary depth for every new instruction.

## Boundaries

Write $E(P,w,x)$ for entry and $V(P,w,x)$ for return. Here $P$
is a frame stack, separate from the program word. The physical
configuration in either case is

```text
P 00 U 00 X
```

$X=1^{2x+1}$. The head is on the first bit of $U$. Entry uses
state 19 on a one and return uses state 4 on a one. The opposite
reads in those states do other work. Frames are appended on the
right of the stack.

| Frame | Bits | Use |
| --- | --- | --- |
| $W$ | `00` | The answer of the first call becomes a count |
| $R_j$, $j\ge1$ | $0010(10)^j$ | This result completes one of $j$ remaining calls |
| $L$ | `1` | Restore the level and increment the answer |
| First bottom | `110` with a blank to its left | Start the second pass |
| Final bottom | `110` with a one to its left | Halt |

For any stack prefix $P$, the transitions between boundaries are

| Before | After |
| --- | --- |
| $E(P,[],x)$ | $V(P,[],x+2)$ |
| $E(P,0w,x)$ | $E(PW,w,x)$ |
| $E(P,(k+1)w,x)$ | $E(PL,k^{x+1}w,x)$ |
| $V(PW,w,r)$ for $r>0$ | $E(PR_r,w,r)$ |
| $V(PR_{j+1},w,z)$ for $j\ge1$ | $E(PR_j,w,z)$ |
| $V(PR_1,w,z)$ | $V(P,0w,z+1)$ |
| $V(PL,k^{x+1}w,z)$ | $V(P,(k+1)w,z+1)$ |

### Local decisions

`Scan` skips the first rank block and `Sense` tests for a second
separator bit. On zero, only the sentinel remains. `Plus4` through
`Plus` append four ones to $X$ and the reverse scan returns at $V$.
Otherwise the head goes back to test the second bit of the first
block. If the block is a singleton, `Drop` erases its one. The old
`10` becomes two zeros, making room for $W$.

With a longer block, `Raise` through `AdvanceK` turn
$P\,00\,1^{k+2}$ into $P1\,00\,1^{k+1}$. `CrossK` reaches the
suffix after the block. The shared copy routine starts there.

On return, `Tag` sees one for $L$. Otherwise `Bottom` sees zero
for $W$. On the remaining paths `Stop` sees zero for a repetition
and one for a bottom marker. The long sequence of `10` pairs in a
repetition count is never searched to find its start during a pop.

### One copy routine

At `Copy` the head is on the first bit of the suffix $U$ still to
be moved. At a lift let $A=P1\,00\,1^{k+1}\,0$. At a waiting
frame let $A=P\,0000$. After $j$ completed transfers the invariant
is

$$
 A\,(10)^j\,U\,00\,1^{2(x-j)+1}\,0\,1^{2j}.
$$

The trailing separator and empty copy at $j=0$ are blanks. Each
pass shifts $U$ right by two positions, writing two zeros where
it began. `Move01`, `Move10` and `Move11` remember the last two
input bits. Two consecutive input zeros end $U$ and put the head
on the first bit of the remaining argument. `Take` erases it.

* If the next bit is one, erase it too. These two zeros are the
  new separator after $U$. Cross the remaining argument, skip the
  copy separator and append two ones. Rewind over both arguments,
  then through $U$ to the first double zero. Write `10` over that
  pair, giving the invariant for $j+1$.
* If the next bit is zero, $j=x$. That bit is the copy separator.
  `Last` appends one to the copy, restoring $X$.
  `FinalRank` finds the pair of zeros opened at the front. The
  layout is now $A(10)^x\,00\,U\,00\,X$.

The control identifies the caller by scanning left through the
alternating bits. A pair of ones lies in the shortened first block
of a lift. If the first block is a singleton, the two zeros before
it have a one immediately to their left, the $L$ frame. After $W$
there are four zeros before the alternating bits. The count is
positive, so there is at least one pair to inspect.

For $W$, `NewCount` changes the initial `0000` to `0010` and
`Count` finds the entrance to $U$. For $L$, `KForward` finds the
newly opened gap. `KZero` fills its first zero and `GrowK` through
`ShortX` shift the suffix $U\,00\,X$ left once. Each unary block
gains a bit at the front and loses its last bit. This yields exactly
the required $1U$, with $X$ unchanged.

### Restoring a program

`Pop` erases the last one of the repetition count. There are now
five zeros before $U$. If more calls remain, the three bits ending
at the preceding one are `101`. For the last call they are `001`.
In that case the preceding one is already the first bit of the level
zero we must restore.

On a return to $L$, `Tag` through `AddK` turn $P1\,00\,1^{k+1}$
back into $P\,00\,1^{k+2}$. `OverK` reaches the delimiter.
`Erase` and `EraseTest` remove the $(10)^x$ and the extra leading
one of $1U$, leaving a gap of $2x+2$ zeros. The preceding block
ends in `11`.

`Shrink` through `TrimX` shift $U\,00\,X$ left once per pass.
The scan back to the gap stops at the first double zero within
the rank region. At least two zeros remain throughout this loop.

* At three zeros with `101` immediately before them, one trailing
  zero belongs to the count. The other two separate it from $U$.
  `Again` returns to $E$.
* Otherwise continue to two zeros. `Finish` shifts the suffix
  left one final time. This leaves a single delimiter within the
  restored word. `FinalNext` fills the bit before $X$ and `Plus`
  appends one at its end. These two bits implement the increment
  on return to $V$.

The count case starts with five zeros and takes one shift before
the first gap test. A lift enters the gap test directly, which also
works at $x=0$.

### Moving from input to depth

Starting in state 0 on blanks, `B0` through `B30` write

$$
 110\,00\,1^9\,0\,1\,00\,1^{13}.
$$

The last write turns left. `BackE` positions the head at
$E(110,[8],6)$. When the first pass returns, `Switch` sees a blank
to the left of `110`, writes one and turns right. `High` and
`CutOld` change $1^9\,0\,1$ to $1^{10}\,0$. Its last four bits
are `1110`, the new bottom with a one to its left. The original
separator `00` is still there. The old $X=1^{2Y+1}$ is now the
first rank block. `Reboot` crosses it and reuses `B15` through `B30`
to finish the layout

$$
 \underbrace{111000\,1^{10}\,0}_{\text{prefix including the new bottom}}\,
 00\,1^{2Y+1}\,0\,1\,00\,1^{13}.
$$

This is $[2Y]$ at input 6. When it returns `Switch` sees one and
halts. Earlier data to the left of the new bottom are never read.

## Termination and running time

Induct on the finite evaluation of the stack program supplied by
[the PX proof](../theories/Shared/BusyBeaver/reflectionfeedback.px).
For a positive level use the subcomputation on its expansion and
the $L$ return. At zero, the first answer $r$ exceeds the argument.
The waiting frame therefore creates a positive count. Induction on
the remaining repetitions applies the suffix exactly $r$ more times,
then restores the zero level. Thus every entry reaches its matching
return with the word unchanged. The two bottom actions give a
halting run. Its final argument block alone contains $2Z+1$ ones.

For an upper bound on the number of binary transitions let $M$ be
the answer of either pass. Each call eventually adds one or two to
the current argument. All other rows preserve it. There are at most
$M$ calls and as many returns. The program length is at most $M$,
since $P_w(x)\ge x+|w|+2$ by induction on this same call tree.
For the positive-level rule the expansion has at least the original
length. The endpoint $d$ is at most $M$ by the power bound at
input 6. The rank word has length $d+2|w|+1$ by telescoping.

Only a constant number of frame bits are inspected on a pop, and
a new count uses at most $2M+4$ bits. Including two copies of $X$,
rank blocks, temporary gaps and separators, every scan stays within
$20(M+10)$ cells. A copy passes once per pair of argument bits plus
the last single bit. Closing a gap takes at most $2M+5$ passes.
Allowing setup, cleanup and both directions, $4(M+10)$ passes per
boundary row suffice. Within a pass each of the 156 logical phases
makes at most one straight scan or one visit per traversed cell.

Since $Y<Z$, there are at most $4Z$ rows across both passes.
The writer, change of pass and halt add less than $100(Z+10)$ steps.
For $Z\ge 64$ these estimates give

$$
  Z<T<100000(Z+10)^3<2^Z .
$$

The last inequality holds at 64 and persists as $Z$ increases.
[The growth comparison](DEPTH-CLOCK.md#bounding-the-whole-binary-run)
places this entire interval between the second and third iterates
of $F_{\omega^\omega}$ at 6.

## Table and checks

[The packer](../machine/Packing.hs) verifies the partition of 156
logical phases and all shared reads after renumbering targets. In
24 singleton classes the unused read of a one is filled by moving
right with that one unchanged. The construction uses 99 states
including the writer. Minimality is open.

```sh
cabal run -v0 px-machine -- --depth-clock
cabal run -v0 px-machine -- --depth-clock --table
cabal test spec --test-option=--num-threads=1 --test-option=-p --test-option='/depth clock/'
```

[The tests](../test/ClockSpec.hs) compare whole tapes across the
boundary rows, with nested frames, repeated levels, gaps in the
levels and two choices of endpoint. They exercise the handoff for
all putative first answers from 0 through 64 and check the sole
halt. Complete small executions are compared to `depthCalls` in PX,
including single levels 1 through 12 at zero.

For a longer independent replay, begin in state 19 on the first
rank bit of `1110 00 10101 00 1`, with blanks everywhere else.
This runs the word `[0,0]` at zero on the second pass. With
$q(x)=3x+7$, the expected result is $1+q^7(7)=22961$. Direct
simulation of the exported rows halted after 1,846,546,847 transitions
with 45,923 ones in the final block and the original prefix intact.
Neither complete blank pass is feasible to replay.

The columns give state, action on zero, action on one. An action
gives the bit to write, move direction and next state. State 00
starts the blank run and `H` is the halt.

```text
00  1R01  1L27    33  0L02  1L33    66  0L95  1L66
01  1R02  0L66    34  0L35  0R10    67  0L68  1L67
02  0R03  1L33    35  0R36  1L36    68  0L69  1L67
03  0R04  0R10    36  0R37  1L07    69  0L70  1R96
04  0R05  1L24    37  0R10  0R38    70  0R62  1L71
05  1R06  1R05    38  0R26  1R63    71  0L63  1R26
06  1R73  0R36    39  0R13  1L67    72  0L14  1R72
07  1R08  1R H    40  0R17  0R16    73  1R07  1R02
08  1R74  1R73    41  0R47  0R42    74  1R75  0R94
09  1R10  1L46    42  0R43  1R42    75  1R76  1R75
10  0R11  1R10    43  1R87  1R43    76  1R09  1R76
11  1R12  0R40    44  0L45  1L44    77  1R78  1R77
12  0R13  1R12    45  0L88  1L45    78  1R79  1R78
13  0R14  0R39    46  0L09  1L46    79  1R80  1R79
14  1R77  0R98    47  1L48  1R47    80  1R81  1R80
15  1R84  0R91    48  0L89  1L48    81  1R82  1R81
16  1R17  1R16    49  0L50  1L49    82  1R83  1R82
17  1R18  1R40    50  0L31  1L49    83  1R15  1R83
18  1L60  0R41    51  0L52  1R54    84  1R16  1R84
19  1R64  1R20    52  0L53  1L51    85  0L22  1R85
20  0R21  1R20    53  0R93  1R22    86  1R29  1R86
21  0R28  1L85    54  0R55  1R54    87  1L44  1R87
22  0R23  1L22    55  1R90  1R54    88  0L46  1R88
23  0R54  1R24    56  0L15  1R56    89  0L49  1R89
24  0L25  1L00    57  1R58  1L90    90  1R56  1R90
25  0L34  0R26    58  0L59  1R58    91  0R57  1R91
26  0R19  1R62    59  0R63  0L60    92  0L61  1R92
27  0L01  1R27    60  0L92  1L60    93  1R59  1R93
28  1R86  1R28    61  0L62  1L61    94  0R65  1R94
29  1R30  1L97    62  0R26  1L61    95  0L67  1R95
30  1L31  1R30    63  0R38  1R63    96  0R97  1R96
31  0L32  1L31    64  0L74  1R64    97  1R72  1R97
32  0L33  1L51    65  1R27  1L19    98  0R29  1R98
```
