# The branching clock in 61 and 68 states

[Binary generator](../machine/BranchClock.hs) ·
[PX recurrence](../examples/Shared/BusyBeaver/branchclock.px) ·
[Tests](../test/ClockSpec.hs) ·
[Competitions](CHOICE-OVERHEAD.md#a-link-back-to-the-two-rank-clock)

A single extra unit of height implements a whole tree of compiled
competitions. The old [reflection clock](REFLECTION-CLOCK.md) copied
the argument $x$ into the height register. The branching clock copies
$x+1$ instead. Storing $x$ as $x+1$ ones makes that copy cheaper.

| Blank-tape machine | Input $n$ | Depth | Running time |
| --- | ---: | ---: | --- |
| Original, 68 states | 4 | 5 | $T_{\rm old}$ |
| Branching, 61 states | 4 | 5 | $T_4$ |
| Branching, 68 states | 8 | 9 | $T_8$ |

With the [PX conventions for $F$](LOOP-REFLECTION.md#fast-growing-lower-bound),
the comparison of the **whole runs** is

$$
 F_{\omega^2}(4)<T_{\rm old}<T_4<F_{\omega^2}(5)
   <F_{\omega^2}(8)<T_8<F_{\omega^2}(9).
$$

In particular $\mathrm{BB}(61)\ge T_4$ and $\mathrm{BB}(68)\ge T_8$.
These are comparisons within the project. PX proves the statements
about programs below. The tape simulation and running time bounds are
paper proofs with executable checks of the finite control.

## What is being maximized?

Start each leaf with the same total PX guest $f$. Its record $p$
keeps a running maximum with a successor at every input. For the
guest $f(x)=x+1$ this gives $p(x)=x+2$. At a node, the two child
programs become the choices available to a new loop search.

Write $C_h(p)$ for the complete loop of height $h$ over a seed $p$,
and $J(p)(x)=1+C_x(p)(x)$ for a jump. The composition that replaces
two alternatives by one program is

$$
 (p\star q)(x)=1+q^r(r),\qquad r=p(x).
$$

Depth counts edges to the deepest leaf. A complete tree here has two
identical subtrees at every fork. The two evaluations behave differently.

* **Exhaustive search.** [PX proves](../theories/Shared/BusyBeaver/choicedepth.px)
  that every shape of depth $d$ gives $J^d(p)$. At a fork, the deeper
  child wins on every argument. Always choosing it meets the scheduling
  condition for greedy evaluation, even when a loop asks for an answer
  at a greatly increased argument.
* **Compiled counter.** A fork with children $a,b$ gives $J(a\star b)$.
  The order of the children matters. [PX proves](../theories/Shared/BusyBeaver/branchmaximum.px)
  that the complete tree attains the maximum over all shapes up to
  depth $d$. Pairing preserves order in both arguments, including the
  effect of the left answer on the right iteration count. Jumping
  preserves order too. A shorter complete child can therefore be
  extended to the depth of its sibling by pairing it with a copy of
  itself and jumping. This proof works for any common total guest.

The identity $p\star p=C_1(p)$ is the key. After $h$ more doublings,
the two sides still agree, so $C_h(p\star p)=C_{h+1}(p)$. Thus the
maximum compiled answer satisfies

$$
 K_0=p,\qquad K_{d+1}(x)=1+C_{x+1}(K_d)(x).
$$

For successor, [the checked reduction](../theories/Shared/BusyBeaver/branchclockproof.px)
eliminates the tree and the generated programs. Write $B(i,h,x)$ for
$C_h(K_i)(x)$, and $b$ for `branchDiagonal`. Then

$$
\begin{aligned}
 B(0,0,x)&=x+2,\\
 B(i+1,0,x)&=1+B(i,x+1,x),\\
 B(i,h+1,x)&=1+B(i,h,-)^r(r),\qquad r=B(i,h,x),\\
 b(n)&=B(n+1,0,n).
\end{aligned}
$$

The code `branchClock (i :: h) j x` iterates $B(i,h,-)$ exactly $j$
times. The proof carries a continuation law so a single matched call
can be prefixed to any remaining number of calls. At $n=8$ the complete
competition has 512 leaves. Its entire shape is represented by stage 9.

The original recurrence $C(i,h,x)$ uses height $x$ on a stage change.
Write $o(n)=C(n+1,0,n)$. The two diagonals already differ at zero.
Exhaustive search gives $o(0)=3$. Pairing the seed with itself gives
$1+p^2(2)=7$, so $b(0)=8$. For every numeral $n$, PX proves

$$
 o(n)<b(n)<o(n+1).
$$

The upper comparison uses the one-input bound for a whole hierarchy
and then one more jump. In particular the extra height improves the
value within the same growth scale.

The [depth clock](DEPTH-CLOCK.md) uses the entire branching
progression as the starting point for another lift. Its single
interpreter covers every finite number of lifts.

### How much the extra height buys

Let $r=o(n)-1=C(n,n,n)$ and $z=C(n,n,-)^r(r)$.
[The PX bound](../theories/Shared/BusyBeaver/branchbound.px) is

$$
 F_{\omega n+n+1}(n)<1+z=C(n,n+1,n)<b(n).
$$

The old stage is bounded by the complete counter at that stage.
Lifting the comparison through $n+1$ doublings leaves one more
finite successor available in the old fast-growing lower bound.
This also identifies the repeated computation $z$ precisely enough
to compare against the old machine's running time.

The maximum here concerns **outputs of the compiled evaluator**.
It assumes a common guest and a depth budget. It does not maximize
over arbitrary PX programs, a fixed number of leaves or all binary
machines with the same state count.

## Binary simulation

Both tables have the same calling convention. At a boundary the tape is

```text
P 0 H 0 I 0 X
```

Here $H=1^{h+1}$, $I=1^{i+1}$ and $X=1^{x+1}$. The head is on
the last bit of $H$. Write $E$ for state 15 **on a one** and $V$
for state 31 at the start of a return. The stack $P$ starts at
`11` with a blank to its left. Append frames on the right.

| Frame | Bits | Next action |
| --- | --- | --- |
| $W$ | `0` | Copy the answer to obtain the iteration count |
| $L$ | `01` | Restore the stage and height zero |
| $R_j$ for $j\ge1$ | $0\,1^{j+2}$ | Finish one of $j$ remaining calls |

The following rows apply to any legal stack prefix $P$. The tuple
order is stack, stage, height, argument.

| Before | After |
| --- | --- |
| Blank, state 0 | $E(11,n+1,0,n)$ |
| $E(P,0,0,x)$ | $V(P,0,0,x+2)$ |
| $E(P,i,h+1,x)$ | $E(PW,i,h,x)$ |
| $E(P,i+1,0,x)$ | $E(PL,i,x+1,x)$ |
| $V(PW,i,h,r)$ for $r>0$ | $E(PR_r,i,h,r)$ |
| $V(PR_{j+1},i,h,x)$ for $j\ge1$ | $E(PR_j,i,h,x)$ |
| $V(PR_1,i,h,x)$ | $V(P,i,h+1,x+1)$ |
| $V(PL,i,h,x)$ | $V(P,i+1,0,x+1)$ |
| $V(11,i,h,x)$ | Halt, extending `11` to `111` on the left |

### Calls and copies

The writer puts $11\,0\,1\,0\,1^{n+2}\,0\,1^{n+1}$ on the tape.
`Start` writes the final one and turns left. `Seek` and `BackI`
return across $X$ and $I$. If `MoreH` sees a second height bit,
`Down` and `Drop` erase the first one of $H$, pushing $W$. Otherwise
`MoreI` tests for a second stage bit. On zero, `Plus` and `Plus2`
append two ones to $X$ and return.

The saving on a stage change comes from reinterpreting the existing
delimiters. With $I'$ the stage block shortened by one,

$$
  P\,0\,1\,0\,1I'\,0\,X = PL\,0\,1\,I'\,0\,X.
$$

The old height bit is part of $L$. The first stage bit starts the
new height. The head is already on the first bit of $I'$, so `MoreI`
on a one performs the first `SplitI` directly. This eliminates a
pass that shifted the entire suffix right to open a gap.

There are two copies. At a reset put $U=I'$. After $W$, leave the
zero of $W$ in place and let `MakeCount` fill the separator to start
a count, with $U=H0I$. In both cases, at `SplitI` or `SplitH` the
head is on the first bit of $U$ and the local layout after $j$
transfers is

$$
  1^{j+1}\,U\,0\,1^{x+1-j}\,0\,1^j .
$$

Shift each unary block of $U$ right by one, erasing its first bit
and filling the zero after it. If the next bit is a one, erase it,
cross the remaining ones and the separator, append one to the copy
and retrace the path. Fill the gap at the left of $U$ to get the
invariant for $j+1$. If the next bit is zero, $j=x+1$ and the shift
has given $1^{x+2}\,0\,U\,0\,X$. This encodes height $x+1$ on a
reset and $R_x$ after $W$. `BackI` finds the last bit of $H$.

### Returns

`Returning` crosses $H$ and the separator. `Frame`, `Top`, `Third`
and `Fourth` inspect up to four bits from the right. A trailing zero
means $W$, one trailing one means $L$, two mean the bottom, three
mean $R_1$, and at least four mean $R_j$ with $j>1$. Only the blank
before the bottom takes the halt edge.

* **More iterations.** `Dec2` erases the last count bit. `Dec3`
  through `Trim` shift $H0I0X$ left once. Each block gains a leading
  one and loses its final one. `Seek` and `BackI` return to $E$.
* **Last iteration.** `Last3` fills the separator after the three
  ones of $R_1$, giving $H$ four extra ones. `GrowH` and `SkipI`
  replace the final `1110` by `0111` at the next two separators.
  This passes three ones from $H$ to $I$ and then from $I$ to $X$.
  `CutX` and `CutAgain` remove two. Both $H$ and $X$ have grown
  by one.
* **Stage return.** `EraseH` changes $P\,010\,H\,0\,I\,0\,X$ to
  $P\,010\,K\,00\,I\,0\,X$ with $K=1^h$. `CheckK` looks just left
  of the double zero. On a one, erase the last bit of $K$, skip
  one zero, then reuse `FillI` through `Trim` to shift $I0X$ left
  once. The double zero survives. Now `BackI` reaches state 15 on
  **zero**, which steps left to `CheckK` again. When $K$ is empty,
  the head is on the separator after `01`. `Finish` and `RestoreI`
  fill the following two zeros. `Increment` through `EndX` move the
  trailing `10` of the enlarged stage and separator to `01`. This
  extends $I$ and $X$ by one each, with the former frame bit as a
  singleton height.

Induct on $(i,h)$ in lexicographic order, uniformly in $P$ and $x$.
The base case adds two. A reset decreases $i$. A fork first decreases
$h$, giving $r>x$ and hence a valid positive count. Induction on that
count gives exactly $r$ further calls at the lower height before the
increment on return. Thus the entry reaches $V(P,i,h,B(i,h,x))$,
and the bottom frame halts.

## From an answer to a running time

Put $Y=b(n)$ for $n=4$ or $8$. At halt the population is
$3+1+(n+2)+(Y+1)=Y+n+7$. Every binary step adds at most one
to the population. For the other direction, every call eventually
adds one on return or two at the base. Each return belongs to one
call, giving at most $2Y$ boundary transitions.

The current height is at most $Y+1$ because a reset copies $x+1$
and a return only restores an earlier height. The stage is at most
9. All scans stay within $5(Y+12)$ cells, counting the four bits
inspected on the stack, both ranks, two copies of the argument,
delimiters and temporary bits. Even a long $R_j$ needs only its
last four bits. Each repeated pass copies one argument bit or
removes one bit of $K$. Allowing setup and finish gives at most
$Y+5$ passes per row. Within a pass each of the at most 109
nonhalting phases makes at most one straight scan. The writer and
initial scan take fewer than 60 steps. Consequently

$$
 Y<T_n<2000(Y+12)^3<2^Y .
$$

The final inequality holds from 64 onward by induction, and
$Y>F_{\omega^2}(4)\ge F_2(4)=159$.

### Fewer states and a longer run at 4

Take $r=o(4)-1$. The [old scan bound](REFLECTION-CLOCK.md#bounding-the-whole-run)
gives $T_{\rm old}<2^{r+1}$. For $x\ge1$, raising height increases
the score, and a stage change in the original clock resets to at
least height one. Hence $C(4,4,x)\ge C(0,1,x)=3x+7$. The extra
height bound above gives

$$
 T_4>b(4)>C(4,4,-)^r(r)>3^r>2^{r+1}>T_{\rm old},
$$

where $r\ge2$. The comparison counts every old tape movement,
including its copies and shifts.

### Upper bound for both new runs

Use $A_{i,h}=F_{\omega i+h}$. As in the [original upper bound](LOOP-REFLECTION.md#how-much-faster-can-it-be),
these functions strictly increase in the input, are nondecreasing
in $h$, and satisfy $A_{i,h}(x)\ge F_h(x)$. We have

$$
 B(i,h,x)<A_{i,2h+1}(x)\qquad(x\ge2).
$$

Induct on $i$ and then $h$. At the base $x+2<2x+1$. For a fork set
$a=A_{i,2h+1}$, $v=a^{x+1}(x)$ and $r=B(i,h,x)<v$. The fork value
is at most $1+a^r(r)<a^{v+1}(v)$. The latter takes just two calls
of $A_{i,2h+2}$ at $x$. The only change at a stage reset is the
height we must cover. Set $u=A_{i+1,0}(x)=A_{i,x}(x)$. Here
$u\ge F_2(x)>2(x+1)+1$, so

$$
 A_{i+1,0}(u)=A_{i,u}(u)>A_{i,2x+3}(x)\ge 1+B(i,x+1,x).
$$

Again two calls suffice. Now $Y<G(n)$ for $G=A_{n+1,1}$.
Since $G(Y)\ge A_{n+1,0}(Y)=A_{n,Y}(Y)\ge F_2(Y)>2^Y$,

$$
 F_{\omega^2}(n)<Y<T_n< G^2(n+1)
   \le A_{n+1,n+1}(n+1)=F_{\omega^2}(n+1).
$$

## Packing and reproduction

[The packer](../machine/Packing.hs) checks a partition of the 101
or 109 nonhalting phases, including the writer. Shared reads must
write the same symbol and move to the same side and target group.
`RestoreI` always sees zero. Its spare arm is filled with the action
of `EraseH` on a one. At input 8 the first phase of each group gives
68 pairwise incompatible phases, checked by following common read
sequences until their actions differ. This proves minimality under
merging for this fixed graph at 8. No minimality claim is made for
the 61-state packing or for other encodings.

```sh
cabal run -v0 px-machine -- --branch-clock 4 --table
cabal run -v0 px-machine -- --branch-clock 8 --table
cabal run -v0 prover-exp -- theories/Shared/BusyBeaver/branchbound.px
cabal test spec --test-option=--num-threads=1 --test-option=-p --test-option='/reflection clock/'
```

Tests compare entire tapes at call and return boundaries for
$i,h=0,\ldots,n+1$ and $x=0,\ldots,8$, including nested stacks
and counts one through six. They also check initialization, the
unique halt, and complete small executions against PX. The full
blank runs are too long to replay. Each table starts in state 00
on zeros. The actions for zero and one give write, move and target.
`H` halts.

### Input 4, 61 states

```text
00  1R01  0L13    16  0L15  1R16    32  0R47  1L33    48  1L44  1R48
01  1R02  1L59    17  0R18  0R32    33  1R H  1L34    49  0L00  1R49
02  0R03  1L02    18  1R60  1R19    34  0R50  1R42    50  0R54  1R42
03  1R04  0R16    19  0R20  0R24    35  1R36  1R35    51  0L01  1R51
04  0R05  1L32    20  1R21  1R20    36  0L14  0R37    52  0L56  1R52
05  1R06  1L05    21  1L22  0R35    37  0R38  1R37    53  0L57  1R53
06  1R56  0R20    22  0L23  1L22    38  1L39  1R38    54  0L60  1R54
07  1R08  0R47    23  0L31  1L23    39  0L40  1L39    55  1L11  1R55
08  0R09  1L02    24  1R25  1R24    40  0L41  1L40    56  1R57  1L10
09  1R10  1R17    25  0L14  0R26    41  0L05  1L41    57  1R58  0L58
10  1R11  1L12    26  0R27  1R26    42  1R52  1R43    58  1R07  0L22
11  1R59  0R22    27  1L28  1R27    43  1R53  1R44    59  1R12  1L07
12  1L13  0R34    28  0L29  1L28    44  1R51  0R45    60  1R55  0L17
13  0L14  1L13    29  0L30  1L29    45  1R46  1R49
14  0L15  1L14    30  1R19  1L30    46  0L07  1R46
15  0L17  1L08    31  0L04  1L31    47  1R48  1R50
```

### Input 8, 68 states

```text
00  1R01  1L00    17  0L15  1R17    34  1R35  1R34    51  0L07  1R51
01  1R02  0R25    18  0R19  0R32    35  0L14  0R36    52  1L66  1R52
02  0R03  1L02    19  1R67  1R20    36  0R37  1R36    53  1R54  1R09
03  1R04  0R17    20  0R21  0R25    37  1L38  1R37    54  1R07  0R41
04  0R05  1R53    21  1R22  1R21    38  0L39  1L38    55  1R56  0R43
05  1R06  1R46    22  1L23  0R34    39  0L40  1L39    56  1R08  0R57
06  1R53  1L23    23  0L24  1L23    40  0L11  1L40    57  1R09  1R45
07  1R55  0L18    24  0L31  1L24    41  1R42  1R05    58  1R59  0L13
08  1R57  1R18    25  1R26  1R25    42  0L55  1R42    59  1R60  1L64
09  1R10  1R54    26  0L14  0R27    43  1R44  1R66    60  1R61  0R05
10  0R11  1L32    27  0R28  1R27    44  1L56  1R44    61  1R62  1L65
11  1R12  1L11    28  1L29  1R28    45  0L58  1R45    62  1R63  0L63
12  1R58  0R21    29  0L30  1L29    46  1R50  1R47    63  1R64  0L23
13  0L14  1L13    30  0L00  1L30    47  1R49  1R65    64  1L13  1L60
14  0L15  1L14    31  0L10  1L31    48  0L59  1R48    65  1R48  1L54
15  0L18  1L16    32  0R43  1L33    49  0L61  1R49    66  0R51  0R06
16  0R08  1L02    33  1R H  1L04    50  0L62  1R50    67  1R52  0L18
```
