# How many loop programs can win?

[Single-leaf construction](LOOP-REFLECTION.md) ·
[One extra input for nested competitions](CHOICE-OVERHEAD.md) ·
[Alternating winners](SCHEDULED-LOOPS.md) ·
[PX program and theorem for two stages](../theories/Shared/BusyBeaver/choicetwo.px) ·
[Busy Beaver guide](BUSY-BEAVER-GUIDE.md)

When every leaf means the same thing, one complete binary tree wins
at every input. Allowing different leaves changes the question. Can
we generate a few programs in advance so that at least one is optimal
on each input?

| Leaf library | Number of fixed programs sufficient at height $h$ |
| --- | ---: |
| One leaf | 1 |
| A fixed stage of the PX loop hierarchy and its diagonal limit | 2 |
| Alternating proof budgets with even scores | Exactly 2, even above any cutoff |
| One leaf wins from input $k$ onwards | At most $k+1$ |
| Arbitrary monotone, advancing leaves, even just two | $2^{2^h}$ can be necessary with two labels |

The upper bounds are internal PX results. The last row is a paper
proof below. PX checks the two programs used in it are total,
monotone and advancing. A fixed program here is one labelled tree,
chosen before it runs. A short algorithm can describe an enormous
family or choose a different tree on each input.

There is a useful relaxation. [PX proves](CHOICE-OVERHEAD.md) that
one fixed tree at height $h+1$ can beat **all** two-label trees at
height $h$. This gives a search-free counter even when there are
too many exact winners to list. One extra input still covers the
counter when these competitions are nested.

## What the program is allowed to do

A leaf $a$ denotes a nondecreasing function on natural numbers with
$a(x)>x$. The label selects the function. The height budget bounds
the longest root-to-leaf path in edges. Write $ab$ for a fork.

$$
(ab)(x)=1+b^r(r),\qquad r=a(x).
$$

The left child runs once. Its answer supplies both the initial
argument and the repetition count for the right child. The same
right child runs on every iteration. The [PX evaluator](../theories/Shared/BusyBeaver/choiceorder.px)
takes either a literal tree (`Tree`) or a height and distinguished
leaf (`Height`). The latter represents a complete tree of just that leaf.

For a first example take $A(x)=x+2$. Let $B(x)=x+1$ below four and
$x+3$ from four onwards.

| Input | $A$ | $B$ | $AA$ | $AB$ | $BA$ | $BB$ | Winner |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| 0 | 2 | 1 | 7 | 5 | 4 | 3 | $AA$ |
| 1 | 3 | 2 | 10 | 11 | 7 | 5 | $AB$ |
| 2 | 4 | 3 | 13 | 17 | 10 | 11 | $AB$ |
| 3 | 5 | 4 | 16 | 21 | 13 | 17 | $AB$ |
| 4 | 6 | 7 | 19 | 25 | 22 | 29 | $BB$ |

On zero, choosing the best leaf on every call gives $0\to2$ on
the left, then $2\to4\to7$ on the right and a final increment to
**8**. The largest legal score is **7**. On two, the mixed tree
$AB$ achieves **17**. Keeping just the two pure trees would lose.

[PX checks](../theories/Shared/BusyBeaver/choiceexample.px) both
phenomena, the cutoff at four and the sufficiency of height-one
prefixes. The table also gives a lower bound. Three different trees
are uniquely optimal on inputs 0, 2 and 4. These three suffice since
$BB$ wins from four onwards.

## The exact recurrence

Let $T_h$ be the actual `shortPrograms` catalogue and $M_h(x)$ its
maximum. It includes shorter trees. For every library as above,

$$
 M_0(x)=\max_a a(x),\qquad
 M_{h+1}(x)=1+\max_{b\in T_h} b^r(r),\qquad r=M_h(x).
$$

For each fixed $b$, increasing $r$ increases the initial value and
adds iterations. Therefore every $b$ prefers the largest possible
left result. Appending any such right program also beats every
retained shorter entry. Pairing the two actual maximizers witnesses
the bound. This [fork proof](../theories/Shared/BusyBeaver/choicefork.px)
uses only the local order and termination conditions.

A subtlety in the [trial proof](../theories/Shared/BusyBeaver/choicetrials.px)
is that `trials` includes the input itself as a default result.
It proves the score is the default or comes from a listed row. Since
the list is nonempty and every power at least preserves the input,
even a tie with the default has a real witness. The proof requires
no assumption about programs outside the catalogue.

## When the search stops

Suppose some listed leaf $p$ dominates all leaves at every $x\ge k$.
Let $B_h$ be the complete tree of $p$ at height $h$. Above the same
cutoff, $B_h$ dominates every member of $T_h$ and all their fixed
powers. The [induction](../theories/Shared/BusyBeaver/choicecatalog.px)
compares two runs even when the second starts higher and iterates
more times. Every intermediate value stays above the cutoff.

The executable [`choiceSearch`](../theories/Shared/BusyBeaver/choicesearch.px)
uses the recurrence above. If $r<k$ it enumerates only the right
catalogue. If $r\ge k$ it computes $1+B_h^r(r)$ by a counter.
A competing fork might start its right program below $k$. First
raise its starting value and count to $r$, keeping the program
fixed. Only then is it legitimate to replace it with $B_h$.

PX proves equality with exhaustive `trials` for every height and input.
It also proves $M_h(x)>h$, so every catalogue used for a right
search has $h+1<k$. A sharper paper estimate follows from
$b^r(r)\ge 2r$ and induction,

$$
 M_h(x)\ge 2^{h+1}(x+1)-1 .
$$

This bounds the height of the search. Generating even the bounded
catalogue may be expensive.

### Freezing the winners

Choose any prefix height $d$ with $M_d(0)\ge k$. The checked linear
bound permits $d=k$. The zero-input test can certify a much smaller
$d$. In the example, $d=1$ works because $7\ge4$.

1. At height $d$, [`prefixChoice`](../theories/Shared/BusyBeaver/choiceprefix.px)
   finds a real winning tree for each input $i<k$. Slot $k$ holds
   the complete $p$ tree. Look up slot $\min(x,k)$.
2. For every higher level $j+1$, append the complete tree $B_j$
   as the right child of the previous program. The result at input
   $x$ is now $1+B_j^r(r)$ where $r$ is the previous result.
3. [`extendChoice`](../theories/Shared/BusyBeaver/choiceextend.px)
   runs this construction with a height counter. Its arguments are
   the leaf implementation, $p$, the prefix height, a selected prefix,
   the target height and the input. It has no catalogue argument.

The selected prefix is fixed **before** quantifying over all target
heights $h\ge d$. The score at zero and monotonicity justify every
extension. For $h<d$, the same slot selection at height $h$ suffices
without any extensions. The count is an upper bound on slots, with
possible duplicates. With $k=0$ there is just the complete winner.

## Two shapes from the structure of totality proofs

Start with any advancing nondecreasing $p$. Form the stages of
[loop reflection](LOOP-REFLECTION.md#reflecting-the-new-language),

$$
 p_0=p,\qquad p_{i+1}(x)=1+B_{p_i,x}(x),\qquad L(x)=p_{x+1}(x).
$$

Now give programs two genuinely different instructions. For a fixed
$k$ they can invoke $P=p_{k+1}$ or $L$. The stage depends on the
argument **at that call** to $L$. Freezing that argument at the input
of the whole program would change the problem.

PX proves [two facts about stages](../theories/Shared/BusyBeaver/choicestages.px).
Each stage improves on the preceding one, and $p_i(x)>i$ even at
$x=0$. Consequently

* If $x<k$, the fixed stage wins the first comparison. Its answer
  already exceeds $k$.
* If $x\ge k$, the diagonal wins or ties. Its answer exceeds $k$ too.

So the number of exceptional inputs can be arbitrarily large while
the number of candidate shapes stays at **two**. Let $D_h$ denote the
complete tree of $L$ and put $E_0=P$, $E_{h+1}=E_hD_h$. These
complete trees differ only at their leftmost leaf. The winner is
$E_h$ for $x<k$ and $D_h$ otherwise. Equivalently,

$$
\begin{aligned}
 r_0 &= p_{1+\max(k,x)}(x),\\
 r_{j+1} &= 1+D_j^{r_j}(r_j),\\
 M_h(x)&=r_h.
\end{aligned}
$$

[`twoShapes`](../theories/Shared/BusyBeaver/choicetwo.px) computes this
with one comparison. Its PX theorem gives both equality to the actual
exhaustive race and an attaining tree in the catalogue for every input,
height and stage. No prefix table needs to be built. A generic tree
interpreter and PX closures remain in this version of the evaluator.

### Where the proof checker enters

For an arbitrary licensed program $f$, set $p=R_f$, its running
[record score](LOOP-REFLECTION.md#bringing-in-a-px-certificate).
The seed has the needed order properties even if $f$ returns a tree
or its numerical results fluctuate. [PX proves](../theories/Shared/BusyBeaver/choiceseed.px)
the winning score covers the seed and strictly beats each numerical
answer of $f$ at the same input.

The [Base theorem](../theories/Base/BusyBeaver/certifiedchoices.px)
assumes the hypothesis is well formed and true, and `checkBase`
accepts a proof of totality under that hypothesis at selector zero.
That one certificate suffices for the entire construction. The
successive loop and iteration rules supply the other totality proofs.
The executable `twoShapes` takes the seed, stage, height and input.
It never receives the certificate.

At every step of the separate [proof progression](../theories/Base/BusyBeaver/ladder.px),
take $q$ to be the newly licensed guest. The previous stage cannot
license $q$. The two-shape program seeded by $R_q$ beats $q$ and
every numerical answer on input $n$ of a previously licensed guest
whose **whole packet** fits the height-$n$ catalogue over the chosen
stock. This holds for all choices of the loop stage and loop height.
The unavailability claim concerns $q$. It does not automatically
transfer to arbitrary implementations with larger scores.

In particular, the two uses of “stage” are independent. One index
changes which proofs are accepted. The other changes the iteration
programs a tree can call. Any proof search inside $q$ still runs.
The reduction gives no binary state count or execution-time comparison.

### What does the competition buy in growth?

For fixed $k$, the maximum agrees exactly with the pure diagonal tree
on every $x\ge k$. The competition improves small inputs. Adding an
outer loop hierarchy over $L$ supplies the asymptotic increase.

For the recorded successor seed $p(x)=x+2$, $L$ is the
[first-order clock](LOOP-REFLECTION.md#the-small-first-order-program).
Using its [hierarchy conventions](LOOP-REFLECTION.md#fast-growing-lower-bound),
a paper corollary is

$$
 M_h(x)\ge D_h(x)>F_{\omega^2+h}(x).
$$

The checked clock bound supplies $h=0$. At the next height
$r=D_h(x)\ge x+1$. Starting from $r$, the first $x+1$ applications
of the monotone $D_h$ dominate the $x+1$ applications of
$F_{\omega^2+h}$ from $x$. Extra iterations preserve the comparison,
and the final increment makes it strict. This argument applies even
if we throw away the fixed stage.

## Why totality and monotonicity alone cannot give a small list

Here is a single pair of computable leaves that forces **every**
complete labelling to win somewhere at every height. The counting
argument and the interpretation of the trace generator are external.
[The PX file](../theories/Shared/BusyBeaver/choicepaint.px) implements
the pair and proves both always return, are nondecreasing, and give
either $x+1$ or $x+2$.

### Assign a preferred label to each argument

For a colouring $c:\mathbb N\to\{A,B\}$, give each label $t$ the rule

$$
 t(x)=
 \begin{cases}
 x+2 &\text{if }c(x)=t,\\
 x+1 &\text{otherwise.}
 \end{cases}
$$

Either function is nondecreasing however often the colour switches.
The one-step upper bound at $x$ equals the one-step lower bound at
$x+1$. Let $U(x)=x+2$ and write $U_h$ for the complete height-$h$
tree with every leaf interpreted as $U$.

Enumerate all perfectly balanced trees with $A,B$ labels in order of
height. Begin at argument zero. For each tree, simulate it with every
leaf adding two. When a leaf is called on $x$, set $c(x)$ to that
leaf's actual label. Start the next tree at the previous tree's
output. Use $A$ at any unused position.

There is never a conflict. The arguments at leaf calls increase
strictly along the execution. A leaf consumes two positions. The
final increment of a fork consumes one. The left result starts the
first right run, and each further right run starts at the previous
output. Thus every call site in every run can prescribe its label,
including repeated uses of the same right subtree.

### Uniqueness

Every candidate $t$ of height at most $h$ has $t(x)\le U_h(x)$.
More precisely, equality requires a complete height-$h$ tree and
agreement with the prescribed colour at **every leaf call** in its
all-$U$ trace from $x$.

At height zero this is the definition. For a fork at height $h+1$
let $s$ be its actual left answer and $r=U_h(x)$. By induction
$s\le r$. If $s<r$, then even the upper bound $1+U_h^s(s)$ is
strictly smaller than $1+U_h^r(r)$, since the latter gets more
iterations of an advancing map. For $s=r$, a strict loss on any
right iteration persists through all later ones because $U_h$ is
strictly increasing. This strict increase follows inductively from
the same fork comparison. Equality therefore requires equality on
the left and at every repetition on the right. A leaf with unused
height cannot tie, since $U_{h+1}(x)>U_h(x)$. This proves the claim.

At each assigned starting input the designated tree attains the
upper bound by construction. Every leaf is visited since the
repetition counts are positive. The all-$U$ trace of any complete
tree of that height visits the same leaf positions at the same
arguments, independently of its labels. Changing even one label
therefore loses. The winner is unique.

There are $2^h$ leaf positions, hence **$2^{2^h}$ necessary trees**
in any collection of fixed competitors that is exact on every input.
That many also suffice for two labels. Complete a shorter tree by
replacing each shallow leaf with a fork whose left child is the
original leaf. This increases the leaf's result everywhere, and
both arguments of the fork operation are monotone in pointwise order.

This lower bound concerns a collection of fixed witnesses. No time
or description-length lower bound follows from the count. On inputs
outside the designated starts, the uniform trace may demand different
colours for successive visits to the same leaf. The proof of
attainment applies at the assigned starts.

### The executable trace

`paintTape` advances one numerical position at a time. Its stack
holds the remaining trees of a level and pending calls. `Visit`
descends through left children, `Begin` saves the current argument
as the repeat count, and `Times` schedules each right call. A
finished count consumes the fork increment. `Skip` accounts for
the second position of a leaf. `Rows` builds the next level with
`pairsOf` when the previous level runs out.

The administrative transitions at position $n$ have fuel $n+4$.
At height $h$ a new tree may need a level change, a row selection,
$h$ left descents and one leaf. A right repetition needs at most
`Begin`, `Times`, $h$ descents and a leaf. Existing `Skip` and
exhausted `Times` frames emit immediately. Each preceding level
has consumed at least two positions, so $h\le n$ when a tree starts.
The intended runs therefore never use up the fuel before emitting.

The first two trees call $A$ at zero and $B$ at two. At height one
the upper bound is $U_1(x)=3x+7$. The [evaluator tests](../test/TheorySpec.hs)
check all six eligible trees at each of these starting positions.

| Input | Unique winner | Output |
| ---: | :--- | ---: |
| 4 | $AA$ | 19 |
| 19 | $AB$ | 64 |
| 64 | $BA$ | 199 |
| 199 | $BB$ | 604 |

The same phenomenon can be arranged up to any chosen finite height
and followed by a permanent leader. Stop colouring after that height
and use $A$ forever. This explains why the $k+1$ bound can depend
on the cutoff even with two labels.

There is also a paper variant with strictly increasing **record
scores**. Use $2x+3$ for the preferred label and $2x+2$ for the
other. Paint the same disjoint traces with the new upper function
$U(x)=2x+3$. Both functions $g$ now increase strictly. Taking
$f(x)=g(x)-1$ gives $R_f=g$ by induction, since
$g(x-1)\le g(x)-1$ at a successor. Recording arbitrary guests by
itself therefore cannot yield the two-shape theorem.

## Rechecking

```sh
cabal run -v0 prover-exp -- theories/Shared/BusyBeaver/choicetwo.px
cabal run -v0 prover-exp -- theories/Shared/BusyBeaver/choiceexample.px
cabal run -v0 prover-exp -- theories/Shared/BusyBeaver/choicepaint.px
cabal run -v0 prover-exp -- theories/Base/BusyBeaver/certifiedchoices.px
```

The last file loads the Base reflection development. It is the
expensive check. All other proofs above are in Shared PX and do
not depend on Markov's principle. No kernel rules were added.
