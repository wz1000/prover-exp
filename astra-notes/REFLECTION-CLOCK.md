# A 68-state binary machine for the PX reflection clock

[Transition generator](../machine/Clock.hs) ·
[Tests](../test/ClockSpec.hs) ·
[PX program](../examples/Shared/BusyBeaver/loopclock.px) ·
[Source of the recurrence](LOOP-REFLECTION.md)

Starting on blank tape the machine halts with a final block of
$\mathrm{clock}(4)$ ones. With the [PX hierarchy conventions](LOOP-REFLECTION.md#fast-growing-lower-bound)
its running time $T$ satisfies

$$
  \mathrm{BB}(68)\ge T>\mathrm{clock}(4)>F_{\omega\cdot4+4}(4)\ge F_{\omega^2}(4).
$$

The scans also give $T<F_{\omega^2}(5)$. Our 65-state Climb
machine finishes before this machine has written its final result.
The [branching clock](BRANCH-CLOCK.md) outlasts this machine
in 61 states by resetting the height to $x+1$.

There are two parts to the argument. PX proves [the search reduction](../theories/Shared/BusyBeaver/loopclockproof.px)
and [the fast-growing lower bounds](../theories/Shared/BusyBeaver/loopbound.px).
The simulation of the PX recurrence by the tape is the pen-and-paper
argument below, supported by executable tests. The blank run is far
too long to replay. The time comparisons concern our two constructions.
They give no record claim.

## What the binary program keeps

For the recorded successor guest the entire recurrence is

$$
\begin{aligned}
 C(0,0,x)&=x+2,\\
 C(i+1,0,x)&=1+C(i,x,x),\\
 C(i,h+1,x)&=1+C(i,h,-)^r(r),\qquad r=C(i,h,x),\\
 \mathrm{clock}(n)&=C(n+1,0,n).
\end{aligned}
$$

The new operation compared with [Climb](COMPRESSED-CLIMB.md) is
a reset of the inner height to the current input whenever the outer
stage drops. It implements one more layer of exhaustive loop search.
At run time there are no proof terms or lists of alternatives.
The machine specializes this one recurrence. It does not compile
arbitrary PX programs or implement the two-guest construction.

At the call and return boundaries write the finite tape as

```text
P 0 H 0 I 0 X
```

$H=1^{h+1}$, $I=1^{i+1}$, $X=1^x$. The head is on the last bit of
$H$. State 66 on a one enters a call, and state 38 starts a return.
The control in 66 on a zero belongs to initialization. On a return,
$X$ contains the answer. The stack $P$ begins with `101` and grows on
the right. The most recent frame is adjacent to the separator before $H$.

| Frame | Bits appended to $P$ | Meaning on return |
| --- | --- | --- |
| $W$ | `0` | The first result gives the repetition count |
| $R_j$, $j\ge1$ | $0\,1^{j+1}$ | This result completes one of $j$ calls |
| $L$ | `001` | Restore the previous stage and height zero |
| Bottom | `101` | Halt |

## Boundary transitions

Write $E$ for enter and $V$ for return. The arguments below are
the stack, stage, height and value. Each row takes finitely many
ordinary transitions.

| Before | After |
| --- | --- |
| Blank, state 0 | $E(101,5,0,4)$ |
| $E(P,0,0,x)$ | $V(P,0,0,x+2)$ |
| $E(P,i,h+1,x)$ | $E(PW,i,h,x)$ |
| $E(P,i+1,0,x)$ | $E(PL,i,x,x)$ |
| $V(PW,i,h,r)$, $r>0$ | $E(PR_r,i,h,r)$ |
| $V(PR_{j+1},i,h,x)$, $j\ge1$ | $E(PR_j,i,h,x)$ |
| $V(PR_1,i,h,x)$ | $V(P,i,h+1,x+1)$ |
| $V(PL,i,h,x)$ | $V(P,i+1,0,x+1)$ |
| $V(101,i,h,x)$ | Halt, tape unchanged |

Here is a way to verify the rows against the named phases of
[Clock.hs](../machine/Clock.hs). Spaces in a bit string have width zero.

* States 0 through 16 on zeros write `101 0 1 0 111111 0 1111`.
  The return scan skips $X$ and $I$. On entry, `MoreH` reads the bit
  before the last bit of $H$. If it sees a one, `Down` runs to the
  start of $H$ and `Drop` erases its first bit, creating the waiting
  frame. Otherwise `MoreI` checks for a second bit of $I$. If it
  sees a zero, `Plus` and `Plus2` append two ones.
* With positive stage and height zero, write $I'$ for $I$ shortened
  by one. `EraseI` through `KeepGap` change `P 0101` $I'0X$ to
  `P 0010` $I'0X$. The new `001` is $L$. `Shift` through `RewindX`
  insert another zero by shifting $I'0X$ right once. They remove
  the first bit of $I'$, fill its trailing delimiter, then either
  encounter a blank or erase the first bit of $X$ and append a one.
  This preserves the separating zero when $X$ is empty too.
  `RestartH` now starts the copy described below with $U=I'$.
* `Returning` crosses $H$ and the separator. `Frame`, `Top`,
  `Third` and `Inspect` read the frame from the right. A final zero
  signals $W$. Two or more trailing ones signal $R_j$, with the third
  bit distinguishing $j=1$ from $j>1$. One trailing one gives $L$
  or the bottom marker. Only the leftmost one of `101` takes the
  halt edge. It is rewritten as a one.
* On $W$ the copy starts at the separator after the frame with
  $U=H0I$. Its count becomes the $j+1$ ones of $R_j$, $j=x$.
* For $j>1$, `Dec2` erases the final counter bit. `Dec3` through
  `Trim` then shift $H0I0X$ left one place. For each block fill
  the preceding zero and erase its last one. When $X$ is empty
  the erased bit is the one just written.
* For $j=1$, `Last3` fills the separator in $P\,0\,11\,0\,H\,0\,I\,0\,X$.
  The result has three extra ones on $H$. At each of the next two
  separators, the phases beginning at `GrowH` and `SkipI` replace
  the final `110` by `011`. This moves two ones from $H$ into $I$,
  then two from $I$ into $X$. `CutX` trims one, leaving $H$ and $X$
  each one longer and $I$ unchanged.
* On $L$, `RestoreH` through `Join` change $P\,0010\,H\,0\,I\,0\,X$
  to $P\,010\,K\,0\,I\,0\,X$ with $K=1H$. `Take` examines the bit
  before the separator of $I$. While it sees a one, erase it and
  shift $I0X$ left once as above. This shortens $K$ by one. When it
  sees zero we have $P\,010\,0\,I\,0\,X$. Fill the **second** zero
  to extend $I$ and append one to $X$. The restored $H$ is a singleton.

### The two copies

In both places we need the operation

$$
  0\,U\,0\,1^x\longmapsto 1^{x+1}\,0\,U\,0\,1^x.
$$

In the stage reset the extra gap has already been inserted.
For a waiting frame the zero of $W$ itself stays to the left of
the displayed input. The two copies differ by how many blocks
they skip on the way out and back.

At `SplitI` or `SplitH`, with the head on the first bit of $U$,
the suffix after $j$ completed transfers is

$$
  1^{j+1}\,U\,0\,1^{x-j}\,0\,1^j .
$$

For $j=0$ the first one was written by `RestartH` or `MakeCount`.
Shift the block or blocks of $U$ right once by erasing each first
one and filling each trailing delimiter. If the next bit is one,
erase it, cross the remaining input and the separator, append a one
to the accumulating copy, and retrace both blocks to the erased
bit. Cross $U$ to the newly opened gap and write another count bit.
This gives the invariant at $j+1$. When $j=x$, the next bit is zero
and the shift has already produced the requested layout. `BackI`
crosses $I$ to the last bit of the new or retained $H$.

### Termination and time

Induct on $(i,h)$ in lexicographic order, for every $P$ and $x$.
A call reaches $V(P,i,h,C(i,h,x))$, and the answer exceeds $x$.
The stage reset decreases $i$ even though the new height is unbounded.
In the other recursive case the first call decreases $h$ and returns
$r>x$, so the copy always creates a positive repetition count.
Induction on this count gives exactly $r$ further lower-height calls.
The last adds one and restores the height. The bottom marker then halts.

At termination the tape contains $\mathrm{clock}(4)+9$ ones, counting
two in the bottom marker, one in $H$ and six in $I$. Each binary step
can increase the population by at most one. This gives the time bound
without estimating the cost of copying.

## Bounding the whole run

Here are two further **external** consequences of the boundary
transitions. Put $Y=\mathrm{clock}(4)$. Each call either adds two
at the base or eventually adds one on its last return. All other
rows preserve the current argument. Thus there are at most $Y-4$
calls and as many returns, including intermediate returns to $W$
and $R_j$. Each return belongs to exactly one completed call.

At each boundary $x,h\le Y$ and $i\le5$. The only way to increase
the current height on descent is to copy the current argument.
During a row the head stays within $5(Y+10)$ cells. To see this,
include the last three bits inspected on the stack, both ranks,
the argument, a second copy of the argument, and the delimiters
and temporary bits. No scan crosses the rest of the stack. The
only repeated passes within a row transfer one bit of $X$ or
delete one bit of $K$, hence at most $Y+2$ such passes. Between
passes, each of the 110 named phases is visited at most once
apart from its own straight scan. Counting the setup and finish
separately therefore bounds each row by $110\cdot5(Y+10)(Y+4)$
steps. The writer and initial reverse scan take fewer than 40.
In particular,

$$
 T < 2000(Y+10)^3 < 2^Y .
$$

The last inequality holds at 64 and is preserved on incrementing
$Y$. Here $Y>F_{\omega^2}(4)\ge F_4(4)\ge F_2(4)=159$.
The [source upper bound](LOOP-REFLECTION.md#how-much-faster-can-it-be)
gives $Y<B(4)$ for $B=F_{\omega\cdot5+1}$. Since
$B(Y)\ge F_{\omega\cdot5}(Y)=F_{\omega\cdot4+Y}(Y)\ge F_2(Y)>2^Y$,

$$
 F_{\omega^2}(4)<T<B^2(5)\le F_{\omega\cdot5+5}(5)=F_{\omega^2}(5).
$$

### Comparison with our 65-state machine

Write $D(x)=C(0,x,x)$, $r=D(4)$, $A=D^r(r)$. The
[Climb scan count](COMPRESSED-CLIMB.md#an-upper-bound-for-our-actual-machine)
gives $T_{65}\le19+80A^3$. Here $A\ge64$, already from
$C(0,2,4)$, so $T_{65}<2^A$. The first block has
$C(0,1,x)=3x+7$, whence $D(A)\ge C(0,2,A)>2^A$.

Now $p(x)=C(1,0,x)=1+D(x)$ is nondecreasing, and
$C(1,1,4)=1+p^{r+1}(r+1)>D(A)$. The first $r$ iterations
reach at least $A$ and one more remains. Increasing height
increases the score, and at input 4 each next stage starts above
height 4 of the preceding stage. Consequently

$$
 T_{65}<D(A)<C(1,1,4)<Y<T .
$$

This comparison uses the extra iteration of $p$ and only elementary
bounds on the scans. It avoids converting between the two notes'
different fast-growing hierarchy conventions.

## Packing and reproduction

The [packing check](../machine/Packing.hs) requires the 110 nonhalting
phases to occur exactly once. It verifies agreement on every shared
read after targets are renumbered. A blank writer can share a state
with a phase that only reads ones. Even phases reading the same symbol
can share if their writes, directions and target states agree.

The first phase of each group forms a set of 68 pairwise incompatible
phases. For each pair the test finds a common sequence of reads that
forces a different write, direction or halt decision. Consequently
this fixed phase graph cannot shrink further by merging alone.

```sh
cabal run -v0 px-machine -- --clock
cabal run -v0 px-machine -- --clock --table
cabal run -v0 prover-exp -- theories/Shared/BusyBeaver/loopbound.px
cabal test spec --test-option=--num-threads=1 --test-option=-p --test-option='/reflection clock/'
```

The tests replay the blank prefix, compare whole tapes at each
boundary for stages and heights 0 through 5 and inputs 0 through 8,
and compare small complete runs with `loopClock` in PX. The table
below gives each state followed by the actions on zero and one,
in write, move, target order. `H` is the unique halt.

```text
00  1R01  0L67    17  0L18  1L17    34  0L18  0R35    51  1L52  1R51
01  0R02  1R47    18  0L66  1L18    35  0R36  1R35    52  1R58  0R53
02  1R03  1R22    19  0R21  1L03    36  1L37  1R36    53  0L08  1R53
03  0R04  1L03    20  0L66  1R20    37  0L32  1L37    54  0L67  1R54
04  1R05  0R20    21  0R21  1R01    38  0L12  1L38    55  1R56  0L25
05  0R06  1R H    22  0R23  1L00    39  0L05  1L21    56  0L10  1R56
06  1R07  0R29    23  1R24  1R23    40  1R41  1R40    57  1R59  1R52
07  1R08  0R57    24  1L25  0R40    41  0L18  0R42    58  0L55  1R58
08  1R09  0L17    25  0L26  1L25    42  0R43  1R42    59  0L27  1R59
09  1R10  0R61    26  0L38  1L26    43  1L44  1R43    60  1L09  1R60
10  1R11  1L07    27  0R50  0R28    44  0L45  1L44    61  0L11  1R61
11  1R12  0L62    28  1R60  1R05    45  0L46  1L45    62  0L63  1L62
12  0R13  1L39    29  1R30  1R29    46  0L13  1L46    63  0L27  1L63
13  1R14  1L13    30  0L15  0R31    47  1R54  0R48    64  0R65  1R64
14  1R15  0R23    31  1L32  1R31    48  1R49  1R55    65  1L25  1R65
15  1R16  1L15    32  0L15  1L32    49  1L50  1R49    66  0L17  1L19
16  1R66  0R33    33  1R34  1R33    50  1R64  0R51    67  1L27  1L47
```
