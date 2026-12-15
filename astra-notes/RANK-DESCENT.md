# From Veblen induction to a 560-state candidate

[Program](../examples/Shared/BusyBeaver/descent.px) · [PX score proofs](../theories/Shared/BusyBeaver/ranklower.px) · [Other Busy Beaver bounds](BUSY-BEAVER.md)

The runnable program uses only pairs, the empty tree and recursion. Its termination proof uses the fourth Veblen tower over the natural numbers. The machine never builds the order or checks a proof.

Write $G(n)$ for `fourfoldGrowth n`. With the project's convention $f_0(x)=x+1$ and $f_{j+1}(x)=f_j^x(x)$, PX proves

$$
 A(n,n) < f_{n+2}(n) \le G(n) \le BB_{\rm PX}(n+3925) \qquad (n\ge2).
$$

Here $BB_{\rm PX}(m)$ denotes the largest numeral output by a closed PX program with at most $m$ forks. The internal statement exhibits a program of the stated size and its output. It needs no maximum operator. The comparison with $f_{n+2}$ holds from 1, and totality and the size formula include 0.

In particular, **a 3,929-fork program scores at least $f_6(4)$**. PX proves that the blank-input entry `beaverFour` returns this same program's score in unary. [The compiler](../machine/Compiler.hs) turns the entry into a binary machine with 560 working states. That count and the small replay below are external measurements. A theorem transferring the PX result to the transition table would need compiler correctness. There is no claim of a binary record.

## Running the hierarchy

Write $u(n)$ for a list of $n$ empty trees, so $u(0)=[]$ and $u(2)=[[],[]]$. PX numerals use a different tag and terminator. [The conversion proof](../theories/Shared/Ordinals/rankvalues.px) connects them.

Use $a::x$ for a pair. Define $D(t,n)$ by `cutRank`. It returns the empty tree at zero. At $a::x$ it first builds

$$
 y = \begin{cases}
 [] & x=[] \\
 a::D(x,n) & x\ne[] .
 \end{cases}
$$

If $a=[]$ the result is $y$. Otherwise put $n$ copies of $D(a,n)$ in front of $y$. This can make the tree much larger. For example,

$$
 D([u(2)],3)=[u(1),u(1),u(1)].
$$

The call `growRank t i n` iterates the following function $i$ times starting at $n$, with both numbers supplied as unary counters.

$$
 F_{[]}(n)=n+1,\qquad F_t(n)=F_{D(t,n)}^{\,n}(n)\quad(t\ne[]).
$$

On a finite rank $D(u(k+1),n)=u(k)$. Thus $F_{u(k)}=f_k$. [PX proves equality for all iteration counts](../theories/Shared/Ordinals/rankfast.px), so `diagonalRank []` computes $f_n(n)$ on $u(n)$.

The same evaluator accepts $T_0(n)=u(n)$ and $T_{k+1}(n)=[T_k(n)]$. The generic `diagonalRank` makes one application of $F_{T_k(n)}$. The contestant specializes the height to four and spends its input again as the iteration count,

$$
 G(n) = F_{T_4(n)}^{\,n}(n).
$$

`beaverFour` takes the blank tree and supplies $n=4$. It needs neither a height loop nor numeral conversion. [The scored wrapper](../theories/Shared/BusyBeaver/rankbound.px) takes a PX numeral and converts its answer back to a PX numeral.

## Why a rewrite goes down

A PX Veblen term is a descending list of principal terms. The pair $a::x$ in that list denotes $\varphi(a,x)$. Write $\pi$ for `projectRank`. It converts a numeral to its counter and maps a nonempty Veblen sum with first principal term $a::x$ to $\pi(a)::\pi(x)$. It forgets the other summands.

This loss of information helps. In a proof that a new principal term $p$ lies below the old leading term, the two-term sum $[p,p]$ still lies below the old sum. It projects to the same tree as $[p]$. A singleton argument can trigger the Veblen normal form restriction when its index is higher than the enclosing index. The doubled argument passes the restriction for every enclosing index. The proof can always choose that witness. **The executable never tests for this exception or duplicates a summand to satisfy it.**

[The descent proof](../theories/Shared/Ordinals/rankdescent.px) establishes a simulation. Given a valid term $t$ with nonempty projection, a cut at any counter produces the projection of some strictly smaller term. Cutting the argument decreases it at the same index. Each extra nesting uses a smaller index and an argument already below the original principal term. This proves `phi_preserves_ranking`. A raw tree can have several witnesses. The proof needs only the existence of a new one at each call.

[The totality proof](../theories/Shared/Ordinals/rankgrowth.px) uses the existing Hardy family of internal propositions. At a term it asserts that a single application returns a counter on every counter input. Ordinary tree induction allows any finite number of applications at a lower term. Transfinite induction supplies that assertion for every term in the order.

[The tower proof](../theories/Shared/Ordinals/ranktower.px) constructs the ranking for **every finite height**. The theorem giving termination takes induction along the corresponding tower as a premise. For height four, [phithree](../theories/Shared/Ordinals/phithree.px) supplies it using levels through 3. These are internal PX proofs with no Markov premise. The argument leaves open a single proof of totality for all heights.

## Why it grows

An ordinal ranking by itself would allow a program that always returns zero. The quantitative proof works directly on evaluation derivations.

* [Length](../theories/Shared/Ordinals/ranklength.px) counts pairs along the right branch. A cut loses at most one such pair. With a nonzero leading index it creates at least $x$ pairs on input $x$.
* [Comparison](../theories/Shared/Ordinals/rankcompare.px) proves that a successful call with positive input $x$ and iteration count $c$ returns at least $f_k^c(x)$ whenever the rank has length at least $k$. A nonzero leading index also suffices for any $k\le x+1$. Induction on evaluation depth bounds the first recursive call and then the remaining iterations. Monotonicity of the finite iterates handles the increased input.
* At $T_4(n)$ take $k=n+1$ and $c=x=n$. This gives $f_{n+1}^n(n)=f_{n+2}(n)$. [The final comparison](../theories/Shared/BusyBeaver/ranklower.px) uses the [Ackermann inequality](../theories/Shared/Ordinals/hardyackermann.px) and combines the bound with totality and the exact fork count.

The height-four order bounds the recursion. Identifying the growth rate with a standard Veblen hierarchy would require a comparison of the actual cuts with its fundamental sequences. In particular, the smaller overhead here does not establish dominance over the earlier [Hardy candidates](BUSY-BEAVER.md#a-lower-bound-from-transfinite-induction).

## Reproducing the checks

```sh
cabal run prover-exp -- theories/Shared/BusyBeaver/ranklower.px
cabal run px-machine -- --halt examples/Shared/BusyBeaver/descent.px beaverFour
cabal run px-machine -- --halt --replay 3000000 examples/Shared/BusyBeaver/descent.px smallRank
```

The second command reports 560 states with halting slot `[400,0]`. Add `--table` after `--halt` to emit the full table. The third runs a separate small instance at height one and input one. Its PX result is $u(2)$ and the binary run halts after 2,454,009 transitions. [MachineSpec](../test/MachineSpec.hs) checks these measurements. The large table was compiled without running it to completion.
