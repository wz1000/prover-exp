# When a stronger theory computes a bigger number

[The original reflection argument](REFLECTED-BEAVER.md) ·
[The growing theories](../theories/Base/BusyBeaver/ladder.px) ·
[The binary machine](../machine/Climb.hs) ·
[Exact elimination of loop searches](LOOP-REFLECTION.md)

The program introduced at stage $i+1$ beats the preceding program
**on every numeral**. It also beats every numerical answer from an
earlier proof that fits in the search. PX proves this with the real
self-checker. A separate 65-state binary machine runs the part of the
recurrence that remains when we drop the search. PX proves that this
simpler recurrence gives a lower bound even when the two programs use
different results to decide how many more calls to make.

There are two measures of compression here.

| What we count | Before | After | What survives |
| --- | ---: | ---: | --- |
| Forks in the first explicit PX request over `Nil` | 61,060,130 | 2 | The same program on all inputs. The dispatcher still accepts arbitrary proofs. |
| Working states on a binary blank tape | 100 | 65 | The reduced recurrence, including feedback. No checker on the tape. |

The first line prices the request as a tree. Real storage may share
subtrees. The fixed dispatcher has a cost of its own. The second line
prices the whole machine, including initialization.

## A theorem with a numerical consequence at each step

The [original progression](../theories/Base/BusyBeaver/progression.px)
separates consecutive proof systems by diagonalization. Its separating
program returns successor on numerals. There was no reason for its
numerical answers to grow with the number of stages.

Fix a tree $u$ supplying the atoms for a search. Use the same selector
zero and the same PX base checker as before. Write $T_i$ for the
certificates it accepts of the form $H_i\Rightarrow\mathrm{Tot}(f)$,
with $\mathrm{Tot}$ asserting termination on all trees. The initial
hypothesis $H_0$ is $\mathrm{Nil}=\mathrm{Nil}$ and $P_0(n)=n+1$.
From there the hypotheses differ from the original progression.

Let $G_i(t,x)$ execute the program in a valid ticket $t=f::ps::d$ at
stage $i$ and return zero on rejection. Let $L(u,n)$ contain the trees
of height at most $n$ over the atoms of $u$. Write $s(y)$ for the
numerical value of a numeral and zero otherwise. For numerical inputs set

$$
 C_i(n)=1+\max\bigl(\{n,P_i(n)\}\cup
               \{s(G_i(t,n)):t\in L(u,n)\}\bigr).
$$

$$
 r=C_i(n),\qquad P_{i+1}(n)=C_i^r(r),\qquad
 H_{i+1}=H_i\land\mathrm{Tot}(P_{i+1}).
$$

The superscript counts iterations. Each new answer supplies both
the next input and the next catalogue height. The first result also
sets the number of iterations. The [PX implementation](../theories/Shared/BusyBeaver/coupled.px)
includes $P_i(n)$ in the score of **each** row. Every stock has a leaf,
so this works before the catalogue can hold a single proof. It also
means a literal interpreter can repeat a great deal of work.

On other trees $x$, the [same closure](../theories/Base/BusyBeaver/boost.px)
returns $1+\max(s(x),s(G_i(x,x)))$. Any purported ticket for this
closure starts with the closure itself and cannot be a numeral. On
its own ticket the closure would have to beat its own answer. This
argument puts no restriction on the atoms or size of the alleged proof.

[`the_new_theorem_beats_the_programs_of_the_previous_theory`](../theories/Base/BusyBeaver/ladder.px)
is a single internal theorem for arbitrary $i$ and $u$.

* An explicit proof transformation carries every old certificate across.
  Projecting the right conjunct proves the new totality claim at stage
  $i+1$. No proof at stage $i$ certifies that claim.
* $P_{i+1}(n)>P_i(n)$ for every $n$. If $T_i$ certifies $f$ and its
  packet fits at $n$, then $P_{i+1}(n)>f(n)$ whenever $f(n)$ is
  numerical. The **first** call already wins at $n$. The remaining calls
  increase the running result. We need no monotonicity of $f$.
* $P_{i+1}(n)>f_{i+1}(n)$, using the project's
  $f_0(n)=n+1,\ f_{j+1}(n)=f_j^n(n)$. The predecessor supplies the
  inductive bound even when no competing proof fits.

The ambient PX logic proves these statements by induction and its
soundness proof for the evaluation fragment. All the stages use that
one fragment with changing hypotheses. The kernel, selector ceiling and
Markov setting are unchanged. The index on the fast functions is a
lower bound chosen by the iteration rule. It does not identify the
proof-theoretic ordinal of $T_i$. The result about certificates on all
trees is unconditional. The numerical comparison depends on which atoms
are available in $u$.

### The price of the original proof is enough

Put $D_u(n)=1+P_n(n)$. [`earlier.px`](../theories/Base/BusyBeaver/earlier.px)
proves in PX that **all** later stages beat a ticket at its original
price. Suppose $T_i$ accepts $t$, and $t$ fits at $n$. Stage $i+1$
beats the answer on $n$. Each subsequent stage beats the preceding
score on the same $n$. There is no need to fit a chain of ever larger
translated proofs into the same catalogue.

Consequently for every $T_i$ ticket over $u$, $D_u(n)>f(n)$ whenever
$n>i$, $t$ fits and $f(n)$ is numerical. For example, take
$n\ge\max(i+1,\mathrm{forks}(t))$. Even a different implementation
with that kind of certificate cannot agree with $D_u$ on all large
numerals. This is a separation by numerical behavior within the given
alphabet. It uses the fact that the input selects the theory.

## Compressing a claim without trusting a new rule

[`climbFrom`](../theories/Base/BusyBeaver/ladder.px) returns
$u::H_i::P_i$. Each new closure captures a fixed builder and $u::i$.
Applying the closure reconstructs the previous context. Storing the
whole preceding hypothesis inside the program would put it inside its
own successor hypothesis a second time. Rebuilding trades running time
for description size.

[`packedTrial`](../theories/Base/BusyBeaver/packed.px) reads a description
and an input. If the description starts with a pair $u::t$, count the
forks in $t$ to obtain $i$.

| Description | Execution |
| --- | --- |
| `(u :: t) :: Nil` | Call $P_{i+1}$ directly. |
| `(u :: t) :: f :: ps :: d` | Check the full packet under $H_i$ and execute it on success. |
| `Nil :: j :: f :: ps :: d` | Use the original progression's `omegaTrial` at $j$. |

PX proves that every shortcut has a full certificate, that the shortcut
has exactly the same evaluations as the certified program, and that
even malformed descriptions terminate. The shortcut avoids constructing
the outer proof. The program it invokes still performs its inner races.
The full dispatcher is available as a guest family to the existing
proof race. Adding the shortcut to its *own* predecessor search would
need a separate argument against circular calls.

For $u=t=\mathrm{Nil}$ the first description is
`(Nil :: Nil) :: Nil`. The [execution test](../test/TheorySpec.hs)
also constructs the literal stage-one program and its proof
`ImpI H₁ (AndE2 (Assume H₁))`. The raw request has height 859,
61,060,130 forks and 86 distinct atoms. The shortcut has height 2, two
forks and one atom. Both return 6 on input zero. With this tiny stock
there are no useful competing proof packets. The test exercises the
full certificate in the outer dispatcher.

There is also a height advantage. With $u=\mathrm{Nil}$, height $h\ge2$
permits $t$ of height $h-2$. Such trees realize **every** fork count
from zero through $2^{h-2}-1$. Induct on height and distribute the
remaining forks between the two subtrees after paying for the root.
Thus the shortcuts reach stages 1 through $2^{h-2}$. A fixed larger
$u$ works once its height is at most $h-2$ and the search alphabet includes its
atoms and `Nil`. This counting argument is external. Exhaustively
materializing a catalogue remains impractical.

The [balanced tree proof](../theories/Shared/BusyBeaver/balanced.px)
and the [packed race theorem](../theories/Base/BusyBeaver/powers.px)
give the upper endpoint **internally**. Given a catalogue alphabet $v$
containing `Nil`, and $u$ already available in its catalogue at $d$,
PX constructs a description at height $d+2$ for $P_{2^d}$. The formal
calculation uses `addPower d n`, which adds one at zero and composes the
preceding operation with itself at each successor. The induction tracks
the fork count with an arbitrary offset and with its successor.

For every $n\ge d+2$, PX proves

$$
 f_{2^d}(n) < P_{2^d}(n) <
 \mathrm{amplifyChallenge}(\mathrm{packedTrial},v,n).
$$

This last race has all the original packets as well. For example, at
height 12 a balanced description names the newly certified program of
stage 1024. The theorem gives a lower bound without ever running that
search. Increasing the strength of the decoder can change this scale.
Any comparison of machine sizes must include that decoder.

## What remains on a binary tape

Drop every arbitrary guest from $C_i$ but retain the predecessor. Since
it already beats its numerical input, one challenge becomes just the
preceding program followed by successor. Counting that extra successor
in the return value gives the [reduced PX program](../examples/Shared/BusyBeaver/erased.px)

$$
 Q_0(x)=x+2,\qquad b=Q_i(x),\qquad Q_{i+1}(x)=1+Q_i^b(b).
$$

Put $D(x)=Q_x(x)$. The two closed computations are

| Program | First result | Final answer |
| --- | --- | --- |
| `coreEntry Nil` | $r=D(4)$ | $A=D^r(r)$ |
| `fullEntry u` | $s=D_u(4)$ | $B=D_u^s(s)$ |

For example $Q_1(0)=1+Q_0^2(2)=7$. The corresponding $P_1(0)$
over the one-atom stock returns 6, as in the ticket test. After the first
result both programs keep choosing **new stage indices** from the
numbers just computed. On the full side the last call alone competes
against the programs of every strictly earlier stage whose original
tickets fit its argument.

The [simulation proof](../theories/Shared/BusyBeaver/erasure.px)
and [feedback proof](../theories/Base/BusyBeaver/feedback.px) handle
the delicate part. A comparison on identical inputs is insufficient
because the programs can give different answers after one step.
PX proves

$$
 k\le i,\quad n\le m \quad\Longrightarrow\quad Q_k(n)\le 1+P_i(m).
$$

A joint challenge has at least one row containing the predecessor.
The full computation can spend more calls and start them on a larger
argument. Match calls until the smaller counter reaches zero, then
use the fact that extra calls never reduce the answer. Apply the same
argument again to the outer loop. PX proves both entries terminate and
$r\le s,\ A\le B$ for every $u$.

There is an independent [growth proof](../theories/Shared/BusyBeaver/coregrowth.px)
for the reduced computation. Write $F(x)=f_x(x)$. PX proves

$$
 i\le k,\ n\le m\quad\Longrightarrow\quad f_i(n)<Q_k(m),
 \qquad r>f_4(4),\qquad A>F^r(r).
$$

At a successor, $Q_k(m)$ is both a bigger initial argument and a bigger
iteration count. This lets the proof compare a whole row of fast
functions with the next reduced rank. The mixed indices then justify
iterating the diagonal even after the two answers have separated.
With $f_\omega(x)=f_x(x)$ and the same successor rule for the next
index, this says $A>f_{\omega+1}(r)$. The bound is on a particular
value. It does not specify the exact complexity of either function.

## From the recurrence to 65 working states

[`Climb.hs`](../machine/Climb.hs) specializes the recurrence directly.
The 15 seed-writing states and 85 control states have 140 specified
transitions. A missing transition means that read is impossible in that
phase. Rows can share a state when they read opposite bits. Even on
the same bit they can share if they write and move identically and
their successors share a state too. For instance `Seek` and `Ret` agree
after `Rank` and `Cross` share a state. The latter two read opposite bits.
The assembler checks agreement on every shared read. The resulting
table uses 124 of 130 entries, filling six unused entries with arbitrary
moves. Its first transition is `1RB`. The sole halt is state 50 reading
zero, numbering from zero.

The following is a hand proof of the tape algorithm. The PX results
above concern the programs over trees. The conversion to a binary
machine has differential tests, with no formal compiler correctness
theorem.

At call and return boundaries the tape, up to translation, is

$$
 \text{frames}\;0\;1^{k+1}\;0\;1^x.
$$

The head is on the final one of the rank, entering `Rank` on a call
and `LeftRank` on a return. The outer frame is initially `1001`, later
$O_a=1^a01$ for $a$ more diagonal calls. Each pending computation
appends either a zero $W$ to await its first result, or
$R_j=0\,1^{j+1}$ for $j\ge1$ calls including the one now returning.
A single one at the top indicates the outer frame. Its preceding bits
distinguish the initial case, a positive counter, and the end.

| Boundary | Next boundary | Steps |
| --- | --- | ---: |
| Blank | Call $(4,4)$ with initial frame | $19$ |
| Call $(0,x)$ | Return $(0,x+2)$ | $2x+8$ |
| Call $(k,x)$, $k>0$ | Append $W$, call $(k-1,x)$ | $2k+4$ |
| Return $(k,x)$ to $W$ | Replace by $R_x$, call $(k,x)$ | $2x^2+7x+7+2k(x+1)$ |
| Return $(k,x)$ to $R_j$, $j>1$ | Replace by $R_{j-1}$, call $(k,x)$ | $2k+2x+15$ |
| Return $(k,x)$ to $R_1$ | Pop, return $(k+1,x+1)$ | $2k+2x+18$ |
| First outer return $(k,x)$ | Install $O_{x-1}$, call $(x,x)$ | $4x^2+12x+21+2k$ |
| Return $(k,x)$ to $O_a$, $a>0$ | Install $O_{a-1}$, call $(x,x)$ | $2x^2+5x+(2a+10)k+4a+29$ |
| Return $(k,x)$ to $O_0$ | Write one and halt | $k+6$ |

The costs include the transition into the next boundary. The rows can
be checked by counting the following scans.

* `Down` erases the first rank bit, leaving the extra zero for $W$.
  At rank zero, scan across the argument, append two ones and return.
* On the first result $x>0$, `Push` and `Restart` move the rank right.
  After $j$ copies, the suffix starting at the waiting frame is
  $0\,1^j\,0\,1^{k+1}\,0\,1^{x-j}\,0\,1^j$.
  Each pass moves one bit from the remaining argument to the copy
  and adds one bit to the frame. The final pass finds a blank, uses
  the copied argument and leaves $x+1$ ones in the frame.
* For $j>1$, `Dec2` erases a counter bit. `Shift` moves the rank one
  place left and `Next` trims the extra argument bit. For $j=1$,
  `Last3` joins the last two counter bits to the rank. `Reduce` cuts
  the new gap and `StopAtEnd` trims the surplus, leaving both rank
  and argument larger by one.
* On the first outer return, wipe the old prefix and rank. `Take`
  copies the answer to form $1^x0001^x$. `Mark` turns the prefix into
  $O_{x-1}00$. On subsequent positive returns, `Consume` slides the
  counter through the old rank, preserving $a$ until `Finish` removes
  one. The suffix is now $O_{a-1}00\,1^x$.
* Both routes use `ReadRank`. After $j$ copies the suffix following the
  outer frame is $0\,1^j\,0\,1^{x-j}\,0\,1^j$. The last pass writes
  the extra rank bit. This starts the diagonal call $(x,x)$.

For the quadratic rows these counts break down as follows. The blank
cells at the end of each scan are included.

* A waiting return reaches `Split` in $k+4$ steps. Each of $x$ passes
  back to `Split` takes $2k+2x+7$, since the shrinking source and
  growing copy have constant combined length. The exit takes $k+3$.
* The first outer return reaches `Take` in $2k+12$ steps, copies
  each of $x$ bits in $2x+7$ steps, then takes six to reach `ReadRank`.
* A positive outer return reaches `Consume` in $k+8$ steps. Sliding the
  counter past each of $k+1$ bits takes $2a+9$, as does the last pass
  from `Consume` to `ReadRank`.
* From `ReadRank` both outer cases take $x$ passes of $2x+5$ steps
  and a three-step exit.

These operations realize $Q_k$ by induction on $k$ with a finite loop
over the new count. A second finite loop executes the diagonal exactly
$r$ times. All returns to a waiting frame or an outer restart have
strictly positive arguments. Each scan ends at a known delimiter or the blank
after a finite run.

### A step bound from the scans

Let $v$ be the input to the final diagonal call, so $A=Q_v(v)$.
The halt restores the initial outer pattern, leaving
$1001\,0\,1^{v+1}\,0\,1^A$ with $A+v+3$ ones. The runtime also pays
for the scans over a growing argument. Use the potential $x^2/2$.
A base call increases it by $2x+2$ and costs $2x+8$. The last return
from a repetition increases it by $x+1/2$ and costs $2k+2x+18$.
Every other row preserves the argument. Initialization costs 19, more
than the starting potential 8. Summing gives

$$
 \Sigma(65)\ \ge\ A+v+3,\qquad S(65)\ >\ A^2/2.
$$

These are lower bounds from this particular machine. There is no claim
of a record or of a binary implementation of full PX reflection.

## Comparison with the records

The [saved table](CHAMPIONS.md#2-symbols) is from
[BusyBeaverWiki revision 13003](https://wiki.bbchallenge.org/w/index.php?title=Champions&oldid=13003).
The machine here has 65 working states. Its **entire running time** $T$
sits between the *reported lower bounds* for seven and eight states.
These are benchmarks, not exact values for either champion.

With $F(x)=f_x(x)$, $J(x)=F^x(x)=f_{\omega+1}(x)$ and superscripts
denoting iteration, the external comparison is

$$
 J(30)<T<J^2(7)<J^2(38)<f_{\omega+2}(7)\le F_{B_8}(7).
$$

The seven-state row is marked as a claim. The
[eight-state proof](https://github.com/maxilism/busy-beaver-research/blob/bcea68f723331b92d13e0522fc91298fb720d553/proofs/bb8/g12-return/README.md)
uses the same $f$ as PX and reports a runtime above $J^2(38)$.
The [65-state BMS-65-x7 construction](https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb64-65/README.md)
reports more than $F_{B_8}(7)$ steps. The wiki flags that construction
as awaiting independent verification. This comparison does not check
its transition table.

### An upper bound for our actual machine

For $x\ge4$, $Q_k(x)\le f_{2k+2}(x)$. Here we use that $f_j$ is
increasing in its argument, exceeds the argument and is nondecreasing
in the finite index on this range. These facts follow together by
induction from the iteration rule. The base case uses $f_2(x)=x2^x$.
For the step put $j=2k+2$ and $b=Q_k(x)$. Then

$$
 Q_{k+1}(x)=1+Q_k^b(b)
 \le f_j^{b+1}(b)
 \le f_{j+1}^2(b)
 \le f_{j+1}^3(x)
 \le f_{j+2}(x).
$$

The second application of $f_{j+1}$ covers the extra iteration. The
next inequality uses $b\le f_j(x)\le f_{j+1}(x)$.
Since $F(x)\ge 2x+2$ for $x\ge4$,

$$
 D(x)\le f_{2x+2}(x)\le F^2(x),\qquad
 r\le f_{10}(4)\le F(10),\qquad A\le F^{2r}(r).
$$

Count calls across the entire run. Each base call adds two to the
argument and each completed non-base call adds one on its final
return. No other operation changes that argument. Hence there are
at most $A-4$ calls, each with one call row and one return row in
the cost table above. Ranks and outer counters never exceed $A$.
Each row costs at most $40A^2$, so

$$
 T\le 19+80A^3 < A2^A \le F(A)\le F^{2r+1}(r).
$$

Here $A>r>f_4(4)>30$. Set $u=J(7)$. Since $F(7)>10$,
$F^2(7)>r$ and $u>2r+1$. Consequently $T<F^u(u)=J^2(7)$.
The lower bound follows from $T>A>J(r)$. Finally $J(7)>38$ gives
$J^2(38)<J^7(7)=f_{\omega+2}(7)$.

### What the BMS limit means

The [matrix progression](MATRIX-PROGRESSION.md) uses these same cuts
to select both numerical calls and totality claims. It includes a PX
program at the full limit. PX proves totality through the two-row
seed unconditionally and through the [three-row seed](LABELLED-FORESTS.md)
under classical comprehension.
The [111-state matrix machine](MATRIX-MACHINE.md) implements the outer
feedback using a fixed-index descent within each pass.

[Bashicu Matrix System, version 4](https://arxiv.org/abs/2307.04606)
uses finite matrices as ordinal notations. A limit notation tells the
evaluator how to choose a smaller notation using the current argument.
Write $B_h$ for the two columns $0^h$ and $1^h$ side by side. The
[record's convention](https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb68/README.md)
takes $\Lambda=\lim(\mathrm{BMS})$ with $\Lambda[x]=B_{x+1}$.
Thus $F_\Lambda(7)=F_{B_8}(7)$. The eight is the **height** of a
matrix with just two columns. It is unrelated to the finite level
$f_8$. Capital $F$ with a matrix subscript uses $x+1$ iterations at a
successor, whereas the project's $f$ uses $x$.

For a concrete comparison, the
[BM4 expansion rule](https://arxiv.org/pdf/2307.04606#page=1)
gives $B_1[x]$ as $x+1$ zero columns. Thus $B_1$ denotes $\omega$
and $F_{B_1}(x)\ge f_\omega(x)$ for $x\ge 7$. Expanding $B_2$ at $x$
gives the single row $0,1,\ldots,x$. These rows correspond to towers
of $\omega$ of increasing height, approaching $\varepsilon_0$.
In general $B_h[7]$ for $h\ge2$ starts with $B_{h-1}$, ignoring
all-zero padding rows.

Why does this prefix suffice even at the fixed argument 7? Every
nonempty index gives a function above its argument. At a limit,
expanding at a positive input retains the prefix through the penultimate
column and appends at least one column. A successor deletes a final
zero column and iterates the resulting function. By well-founded
induction, extending a prefix cannot decrease its value at any $x\ge7$.
More precisely, an extension of $B_1$ by at least $j$ columns gives
at least $f_{\omega+j}(x)$. A limit expansion keeps the length bound.
For $j>0$ a successor leaves at least $j-1$ extra columns and iterates
the resulting bound at least $x$ times. For $j=0$ use the prefix
comparison. Thus $B_2[7]$ already has more than the two extra columns
needed to reach $f_{\omega+2}(7)$, and all higher $B_h$ retain that
bound at 7.

The comparison concerns the reduced machine. It gives no upper bound
on the full PX computation that runs arbitrary certified programs.

## Keeping one more proof on the tape

A useful next experiment is to retain a selected competitor in addition
to the predecessor. The comparison above specifies exactly what would
justify the optimization. At stage $i$, choose a certified $g_i$ and a
small numerical routine $l_i$. Require that whenever $m\ge n$ and
$l_i(n)>0$, the ticket for $g_i$ fits at $m$ and $g_i(m)$ is a numeral
at least $l_i(n)$. Set $l_i$ to zero where this is unavailable. In
particular, the threshold has to pay for the proof. A lower bound on
$g_i(n)$ alone would be insufficient for a nonmonotone guest.

There is a direct paper argument for this version. Replace the reduced
recurrence by

$$
 R_0(n)=n+2,\qquad E_i(n)=\max(R_i(n),1+l_i(n)),\qquad
 b=E_i(n),\quad R_{i+1}(n)=1+E_i^b(b).
$$

If $R_i(n)\le1+P_i(m)$ for all $n\le m$, then $E_i(n)\le C_i(m)$.
The comparison of unequal iteration counts gives the same property
for $R_{i+1}$. The strict increase of $P_i$ in its stage index supplies
the comparison across different ranks. So the feedback loop still
gives a lower bound. The existing machine is the case $l_i=0$.

The interesting target is a proof whose *consequence* has a much smaller
binary implementation than its derivation, with a growth advantage
large enough to pay for the extra states. This variant has no PX
formalization or state count yet.

## Reproduction

```sh
cabal run px-machine -- --climb
cabal run -v0 px-machine -- --climb --table
cabal run prover-exp -- theories/Shared/BusyBeaver/coregrowth.px
cabal run prover-exp -- theories/Base/BusyBeaver/earlier.px
cabal run prover-exp -- theories/Base/BusyBeaver/powers.px
cabal test spec --test-option=--num-threads=1 --test-option=-p \
  --test-option='/binary backend/||/two-fork shortcut/||(/BusyBeaver/&&(/coupled.px/||/boost.px/||/ladder.px/||/erasure.px/||/feedback.px/||/earlier.px/||/coregrowth.px/||/packed.px/||/balanced.px/||/powers.px/))'
```

[`MachineSpec`](../test/MachineSpec.hs) compares complete small runs
against the PX evaluator. It checks the tape, count and head position
at the boundaries for ranks 0 through 5, arguments 0 through 8,
several stack shapes and a range of repetition counts. It also checks
the blank start, the final tape and the single halting transition.
The run from blank to halt is far too long to execute.
