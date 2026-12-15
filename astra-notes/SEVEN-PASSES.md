# Seven passes in 33 binary states

[Machine in first-visit order](../examples/Shared/BusyBeaver/seven-33.txt) ·
[Finite verifier](../examples/Shared/BusyBeaver/Seven.hs) ·
[Reference tables](../examples/Shared/BusyBeaver/references.tsv)

The comparator is the 33-state entry credited to **67** on the
[Champions page](https://wiki.bbchallenge.org/wiki/Champions) on 16 December
2026. The comparison is with that particular table, even if the page changes.
Both machines start in state A on a blank two-way tape, with 33 working states
and one halt Z.

**Claim.** The new machine halts, takes strictly more steps and leaves strictly
more ones than the reference. In the conventions below its output exceeds
$F_{\varphi_4(0)}^{\,6}(9)$. The superscript denotes iteration. The wiki
lists five iterations at 78. The direct comparison below works without
inferring an ordering of machines from an ordering of lower bounds.

This is a mathematical argument with executable finite checks. It uses the
binary block simulation and termination theorem of
[hzyhhzy, ``1–3](https://github.com/hzyhhzy/busy-beaver-results/blob/e003bff313bb43732f23c32fc07896c8fc6106b6/bb24-27-30/README.zh-CN.md)
and the reflection construction of
[maxilism, `2](https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/bb-x-2/lprss-reflect-25-32/PROOF.md).
The hierarchy estimate additionally uses their stack simulation. The new
comparison has not been formalized in PX, Agda or Lean or independently
reviewed. No optimality claim is intended.

## How to get the seventh pass

Keep the wiki state names before renumbering. All six changes are shown.

| Read | Old | New |
|---|---|---|
| `C0` | `0LL` | `1LI` |
| `L0` | `0LI` | `0Lf` |
| `f0` | `1LC` | `0Rg` |
| `f1` | `0Rg` | `0LI` |
| `g0` | `1LX` | `1LC` |
| `h0` | `1Lg` | `1LX` |

The expensive part is returning to the evaluator after changing a higher
counter bit. The old return path also sets a lower bit, skipping a counter
value. The new path borrows the existing `I0 J0` instructions and routes
through `L0 f1`. In particular, the state that starts the reflection sweep
on a one is also useful on a zero inside the counter. No new states are
needed. The price is that the blank-tape startup uses `L0` too.

Number logical positions increasing to the **physical left**. A pass of final
width $H$ exits in `W` at $-2$. The two cells at $-2,-1$ are zero. The data
starting at 0 are $(10)^K$ followed by zeros, $K=H+1$. The counter is
$c=t[-3]+2t[-4]+4t[-5]$. Here are the complete counter paths, including
the last visit.

| Machine | Successive counter values on entry | Steps on those visits |
|---|---|---|
| Listed | 0, 1, 2, 3, 6, 7 | 4, 6, 4, 8, 4, 4 |
| New | 0, 3, 2, 5, 4, 7, 6 | 8, 6, 10, 6, 8, 6, 4 |

Each nonfinal visit restores the two zeros, leaves the new counter and
enters `I` at 0. The final visit clears the counter and halts. All reads
are confined to $[-5,-1]$. For example, the third new visit executes
`W0 f0 g1 h0 X0 C0 I0 J0 L0 f1`. The verifier checks the entire frame at
each return.

For either machine the sweep on $(10)^K$, $K\ge2$, takes $8K-1$ steps.
Three four-cell calculations suffice. The offsets are relative to the
displayed four cells.

| Start | Input | End | Output | Steps |
|---|---|---|---|---:|
| `I` at 0 | 1010 | `K` at 4 | 0101 | 10 |
| `K` at 2 | 0110 | `K` at 4 | 0101 | 8 |
| `K` at 2 | 0100 | `G` at −1 | 0010 | 5 |

Use the middle row $K-2$ times. The new input is
$(01)^{K-1}\,00\,10$ with the head at $2K-3$. Each pass therefore builds
the next program out of its own output. The core accesses no counter bits
during a pass. `Seven.hs` verifies both versions against the 38 internal
two-bit actions and the exit action of the $d=4$ LPrSS machine. A block
action never reads beyond its own two cells. The sentinel `00` either
sends the head back into the data or takes the exit.

## The mathematical program

Write $Q_m=(0,4,\ldots,4(m-1))$. A program is a nonempty list $v$ with
$a_0=0$ and $0\le a_{i+1}\le a_i+4$. Its vertices sit at strictly increasing
block positions $s_i=5i-a_i$. Its width $h$ satisfies $s_{\rm last}<h$.
The sweep above gives exactly $(Q_K,K)$.

A zero at the end is deleted without changing width. Otherwise let the
last value be $x$, let $p$ be the last earlier index with $a_p<x$, and put
$\delta=x-a_p-1$. Remove the last entry, retaining $U B$ where $B$ begins
at $p$. Append $B+\delta,B+2\delta,\ldots$ term by term. The first vertex
whose position exceeds $h$ determines the next width. That crossing vertex
is **excluded**. The empty list ends a pass.

The cited descent proves each pass finite by a Veblen ordinal assigned to
the ordered forest of nearest smaller predecessors. Deleting a root
decreases the forest value. A positive step replaces the affected subtree
by finite copies with a smaller last edge weight or by a finite horizontal
repetition when the old weight was one. Even complete copies decrease the
ordinal. Truncation preserves the decrease. Thus both tables halt after
the indicated finite number of passes.

The executable checks these checkpoints. Width refers to the mathematical
program, and binary steps are cumulative from blank.

| Machine and boundary | Steps | Vertices | Width |
|---|---:|---:|---:|
| Listed, pass 1 starts at $Q_2$ | 53 | 2 | 4 |
| Listed, 400 rounds later | 1,641,261 | 71 | 445 |
| Listed, 20,000 rounds from start of pass 1 | arithmetic only | 456 | 2,370 |
| New, pass 1 starts at $Q_2$ | 46 | 2 | 3 |
| New, first exit | 477 | 0 | 10 |
| New, pass 2 starts at $Q_{11}$ | 572 | 11 | 11 |
| New, 400 rounds into pass 2 | 383,176 | 251 | 1,213 |

The last row starts with $Q_{10}$ followed by 35. The binary checks replay
the two 400-round segments, comparing the tape, counter, head and state
at every round with an independent sequence update. The old first pass
therefore finishes with width at least 2370.

## Comparing the actual runs

Three facts about a single pass do the work.

1. **Waiting for a prefix.** Every prefix is eventually reached exactly.
   Only the last vertex can disappear and the run terminates. From $U x$
   for positive $x$ one can also wait for $U(x-1)$. The first new value
   is $x-1$, and its position is only one greater, hence at most $h$.
   In particular, if the only zero of $U$ is its first vertex, then
   from $U1$ one step repeats $U$ horizontally. The parent is at index
   zero and the shift is zero.
2. **Width comparison.** Starting at greater width with the same list
   gives at least the original final width. Follow one step of the smaller
   run. The larger cutoff retains a list extending the smaller successor,
   and its new width is at least the smaller new width. Wait for that
   exact successor, then induct on the remaining smaller run. The same
   argument allows a longer initial list extending the smaller one.
3. **Independent suffix.** With $p$ vertices to the left of a suffix
   beginning at zero, the suffix runs independently until it disappears,
   with available width $z=h-5p$. A positive last vertex has a parent in
   the suffix, and all suffix positions are translated by $5p$. Deleting
   the last zero simply returns to the earlier prefix. This gives an
   exact way to reserve a computation for later.

**A four-vertex estimate.** At available width $z\ge40$, erasing $Q_4$
or any tree extending it returns at least
$$
  z\,2^{\lfloor z/450\rfloor}.
$$
Indeed $Q_2=(0,4)$ gains at least four. Waiting successively for
$(0,3),(0,2),(0,1),(0,0)$ takes at least four positive steps, each of
which strictly increases width. At width $u\ge20$, $Q_3$ can wait for
$Q_2 1$, giving at least $\lfloor u/10\rfloor$ copies of $Q_2$. Take
that prefix and erase the copies from right to left. This gives at least
$u+4\lfloor u/10\rfloor\ge(6/5)u$. Similarly $Q_4$ gives at least
$\lfloor z/30\rfloor$ copies of $Q_3$ by waiting for $Q_3 1$. These copies
fit because every position among $m$ vertices is below $5m$. For each,
at most $z/2$ is reserved on its left. Each multiplication applies to
the available width of the current suffix. More explicitly, it gains
at least $(h-5p)/5$ at current local width $h$ with $p$ still-reserved
vertices. To multiply without charging the same reserve twice, first
set aside a **fixed** $z/2$ for all these copies. The surplus grows by
at least $6/5$ per copy. This gives
$$
 h_{\rm out}\ge z/2+(z/2)(6/5)^{\lfloor z/30\rfloor}.
$$

For $r=\lfloor z/450\rfloor\ge1$ there are at least $15r$ copies and
$(6/5)^{15}>4$, so this is at least $z\,2^r$. For $r=0$ use monotonicity
of width along a run.

**One pass beats another.** Suppose a new pass can reach $Q_m 1$ with
width at least $20m$, where $m\ge4$. Suppose the old pass starts on a
prefix of $Q_m$ at width at most $5m$ and ends at width $H\ge2370$.
Then the new final width is greater than $2^{4H}$.

Take exactly four copies of $Q_m$ by horizontal repetition and prefix
waiting. The rightmost copy has available width at least $5m$. By width
comparison it finishes with available width at least $H$. Each remaining
copy has at least the available width left by the previous one. The
four-vertex estimate gives successive factors of at least 32, then at
least 64, then at least $2^{4H}$, since
$\lfloor2370/450\rfloor=5$ and $\lfloor2048H/450\rfloor\ge4H$.
The size of the last factor alone exceeds what we need.

**Aligning the passes.** Compare new pass 2 with old pass 1. From the
383,176-step checkpoint take $m=4$, wait for $Q_4 1$ and use $1213>80$.
For each subsequent pair set $m=H+1$, the input length and width of the
next old pass. The next new pass starts with a maximal chain of length
and width greater than $2^{4H}>20m$. It reaches $Q_m 1$ by prefix waiting
and lowering. Every later old final width is at least 2370. By induction,
if $H$ is the **last** old width, the seventh new pass ends above $2^{4H}$.

**Converting width to time.** The old machine's entire computation fits
in $L=2H+20$ cells. To see the space bound, number the data blocks from
zero. The last occupied block of each pass exit is the final width of
that pass. Within a pass, a nonzero block cannot disappear from the
right edge without a replacement at or further right. The only erasures
of nonzero blocks in the macro table are by `K` and `T` (macro names).
`T` has just left a nonzero block to its right. `K` on 01 is immediately
followed by $P_1$ on the next block, which always writes a nonzero
block. Thus even a temporary rightmost mark lies at or before the final
right edge. The only right-going entry on a fresh blank that leaves
it blank is `F`, reached from a nonzero write just to its left. Hence
the largest block touched is at most $H+1$. This also covers the sweep's
one blank lookahead. The leftmost counter cell is $-5$, the origin is
fixed between passes, and the finite startup fits with room to spare.

There can be no repeated complete working configuration in a halting
deterministic run. Its time is therefore at most
$33L\,2^L < 2^{4H}$ for $H\ge2370$. The new machine leaves one mark per
output block and starts blank. Its number of ones already exceeds this
bound on the old **time**. This proves both strict comparisons.

## A hierarchy bound for the new table

Use $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{x+1}(x)$ and
$F_\lambda(x)=F_{\lambda[x]}(x)$, with the
[specified Veblen sequences](https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/bb-x-2/lprss-reflect-25-32/PROOF.md).
Write $F=F_{\varphi_4(0)}$. Here $\varphi_0(\alpha)=\omega^\alpha$
and $\varphi_4(0)[x]=\varphi_3^{\,x}(0)$.

The imported quantitative statement is the stack simulation of
[hzyhhzy, §§5–6](https://github.com/hzyhhzy/busy-beaver-results/blob/e003bff313bb43732f23c32fc07896c8fc6106b6/bb24-27-30/README.zh-CN.md)
with the arbitrary-input observation of
[maxilism, §3, equations 6–7](https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/bb-x-2/lprss-reflect-25-32/PROOF.md).
For $x\ge 3$ take $Q=Q_{x+1}$, $Y=Q\,(Q+1)$, $M=2(x+1)$ and $b=2x+3$.
If the pass reaches $Y$ at
$
 h\ge \max(8192,32b^2(M+4)),
$
it ends at width at least $128(F(x)+2)^2$. The chain in the second
half embeds the starting Veblen stack, with the first half providing
the root margin. The square comes from the maintained budget just before
the last stack pop. This is the substantial imported theorem behind the
hierarchy label. The strict runtime comparison above only needed the
single-pass semantics and termination.

To obtain this premise, wait for $Q$ followed by the single vertex 2.
Its parent is the initial zero, so the next expansion begins with $Y$
followed by 2. Lower this next vertex to 1. Since only the first entry
of $Y$ is zero, take a prefix of three copies of $Y$. These operations
fit at $h\ge15M$. The two extra copies both begin with $Q_4$.

* For pass 2 take $x=9$. The checkpoint has the required prefix followed
  by 35. Here $M=20$ and $b=21$. The last copy has available width
  at least $1213-10M=1013$. The four-vertex estimate first gives a
  factor of at least 4 and then at least 256. At the first copy the
  width exceeds $32\cdot21^2\cdot24=338688$.
* For each remaining pass choose the **exact** next argument $x$ to be
  the preceding target $F(x_{\rm prev})$. Its initial maximal chain has
  length and width $K\ge128(x+2)^2$. It contains $Q$ and a further vertex
  of height at least 2. Now $K-10M\ge100(x+2)^2\ge450(x+1)$. Even one
  extra copy gives width at least $100(x+2)^2 2^{x+1}$, exceeding the
  required budget since $2^{x+1}\ge3(x+3)$ for $x\ge9$.

Thus passes 2 through 7 supply six successive applications, giving
$
 BB(33)\ \ge\ \Sigma(33)\ >\ F_{\varphi_4(0)}^{\,6}(9).
$
Choosing exact prefixes avoids replacing one very large argument by
another inside a hierarchy function. The comparison to the wiki's
displayed expression presumes the same convention for fundamental
sequences and successor iteration.

## Reproduction and provenance

```sh
cd examples/Shared/BusyBeaver
ghc -Wall -O2 -outputdir /tmp/px-seven-obj -o /tmp/px-seven Seven.hs
/tmp/px-seven
```

The verifier applies the six edits to row 33, reconstructs the first-visit
renaming, and checks the result against `seven-33.txt`. It does not run
either machine to completion. It checks the bounded parts of the proof.
The waiting, width amplification, space bound and imported descent are
mathematical arguments.

The base block algorithm is hzyhhzy's. The reflection method, port
assignments and verification approach build on
[maxilism's published work](https://github.com/maxilism/busy-beaver-research/tree/main/support/verification/bb-x-2/lprss-reflect-25-32)
(© 2026 maxilism, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)).
The reference three-bit counter is 67's as transcribed on the wiki.
Here the counter schedule, altered startup, finite checks, and comparison
by reserving earlier copies concern the new table. The
[local detours](CHAMPION-DETOURS.md) give a separate, much smaller
improvement to the same reference.
