# Busy Beaver candidates from proof search and changing answers

[Research directions](DIRECTIONS.md) · [Induction and consistency](RANK-REFLECTION.md)

The [higher PX contest](HIGHER-BUSY-BEAVER.md) now has executable programs and internal proofs of the recurrence and iteration arguments. Its beeping game counts serial rounds of a PX schedule. The [1,182-state binary entrant](BINARY-BUSY-BEAVER.md) uses the time and size conventions below.

The [provability experiments](PROVABLE-BUSY-BEAVER.md) compile a ZFC contradiction search and a direct search for a proof of a numerical upper bound. The latter can use a finite counterexample even when the target theory has no compiler correctness proof.

For closed PX programs counted by forks, PX proves a [lower bound by the Hardy function at ε₀](#a-lower-bound-from-transfinite-induction). A [smaller program using Veblen descent](RANK-DESCENT.md) scores at least $f_{n+2}(n)$ at $n+3925$ forks for positive $n$. The blank-input version compiles to 560 binary states.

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

## Getting the last finite beep as a recurring output

Let $B(n)$ be **Beeping Busy Beaver** for binary $n$-state machines with one designated beep state. This is the maximum last visit time among machines visiting the state only finitely often. Use time 1 for the initial configuration and zero for no visits. The [variant definitions](https://wiki.bbchallenge.org/wiki/Beeping_Busy_Beaver) distinguish this from marking a single transition.

Here is a reduction from that problem to the beeping-booping game. It needs only a list of the guests in order of most recent visit, together with their last visit times. It never has to decide which guests will visit again.

* Take all the $n$-state machines with every choice of beep state. Simulate one step of each per round, breaking ties in fixed order. Each guest starts with timestamp zero.
* When a guest beeps, **output the timestamp of the guest immediately behind it in the list**, using zero if it is last. Then update the beeper's timestamp to the current round and move it to the front.
* A machine printing this stream starts with a boop. It prints $v$ by executing $v$ beeps followed by one boop. The guest events are simulated data, separate from the output instructions.

**Claim.** The unique number output infinitely often is $B(n)$.

**Proof.** Reason externally and classically. Split the finite family into guests that beep infinitely often and the rest. There is at least one infinite beeper since the list includes a permanent loop in the beep state. After the last finite beep, wait until every infinite beeper has beeped again. The infinite beepers now occupy the front of the list. The remaining suffix is frozen, with timestamp $B(n)$ at its head, or zero if it is empty.

The last guest in the active prefix stays last until it next beeps. It eventually does. At that event the output is $B(n)$. This repeats indefinitely. Every other output comes from an active neighbour. Even the **least** active timestamp tends to infinity, because finitely many active guests each beep infinitely often. Hence no other fixed value recurs infinitely often. The proof never uses a bound on the gaps between beeps.

This is closely related to the [PX work on changing reports](PX-GENERAL.md). The sorted list lets an observable event expose a boundary we cannot decide. The split into finite and infinite beepers is a premise of this external argument that would need care in constructive PX.

### Small experiment

[`neighbour.mjs`](../examples/Shared/BusyBeaver/neighbour.mjs) simulates $9^4=6,561$ two-state tables with two possible state markings each. Each slot has eight ordinary instructions and one halt. The two markings can share one tape and head, since exactly one marking fires at each configuration. The script visits tables in increasing base-nine order, with slots A0, A1, B0, B1 from least to most significant. Among ordinary instructions, bits 0, 1, 2 select the written bit, rightward move and next state B respectively.

```sh
node examples/Shared/BusyBeaver/neighbour.mjs
```

| Rounds | Occurrences of 6 | Smallest other output |
| --- | ---: | ---: |
| 1–256 | 5,647 | 0 |
| 257–512 | 65 | 241 |
| 513–768 | 60 | 497 |
| 769–1,024 | 40 | 757 |

The known [two-state value is 6](https://wiki.bbchallenge.org/wiki/Beeping_Busy_Beaver#Beep_states). The table illustrates why selecting the most frequent value would be a poor strategy. This finite simulation alone cannot establish infinite recurrence.

### Iterating without an oracle

Suppose a stream has exactly one infinitely recurring value $t$. Keep a separate simulation for each distinct value $x$ observed. On each occurrence of $x$, give the simulation for $x$ **one step**. When it emits $y$, output an injective encoding of $(x,y)$ at least as large as $y$. A fixed wrong $x$ receives finitely many steps. Keeping the tag prevents the infinitely many possible wrong branches from collectively repeating one spurious answer. The true branch receives infinitely many steps.

Apply this to the guest construction. On each $x>0$, advance a copy for $x$-state guests. The unique recurrent output now encodes $(B(n),B(B(n)))$. Use a dummy branch for zero. This is a method of composition even though the true input $B(n)$ is never identified.

One can let the first output $x$ request **$x-1$ more iterations**. For each branch, retain the complete sequence of intermediate answers as a tag. Give a zero appearing on a spurious path a fixed dummy continuation. On the genuine path, every argument is positive and the depth is finite. By induction on that depth, only the genuine transcript recurs infinitely often. Use a self-delimiting tuple encoding whose numerical value exceeds its last component. In the one-beep, one-boop model the unary output itself then takes more than $B^{B(n)}(n)$ steps, where superscripts denote iteration.

The [compiled PX version](BINARY-BUSY-BEAVER.md) uses a tree catalogue to generate its own starting budget. It forces strict growth so that tags can be dropped and performs $x$ more iterations. [Alon Yuval's Lean development](https://github.com/hollygerbil/BBB-lean/blob/main/SUMMARY.md) gives a useful comparison at the preceding level. It proves that state-based Beeping Busy Beaver beats ordinary Busy Beaver iterated $BB(n)$ times starting at $n$, for $n\ge84$. Its state budget does not carry over to this construction.

## Two ways to use PX directly

**An exact last-change experiment.** Fix a finite bit encoding of closed PX programs and a length limit $n$. For each program $c$ in the finite list, form the [switched order](../theories/Shared/Difference/Reflection/switch.px). At round $s\ge1$ compare $s$ with $s-1$. By the definition of the comparison, $s <_c s-1$ precisely when $c$ has returned by depth $s$. Beep on the first reversal for each program, counting each program once. Initial quotations can be handled by a separate depth-zero trial.

The last discovery round is the maximum of the least successful evaluation depths for that finite family, taking zero for the empty maximum. This is a PX analogue of Busy Beaver for application depth. It uses [`evalAt`](../self/meaning.px), which spends depth only on application. A Turing-machine step count needs its own cost argument. In particular, re-encoding a program as a comparison does not increase the underlying discovery depth.

**An ordinary halting candidate from reflection.** The search for a contradiction runs forever under consistency, so it cannot itself supply a halting lower bound. Use the other direction of reflection. Take the base evaluation fragment $E$ and a fixed bit encoding of proof bundles, including the citation table, all names and any program data.

```text
D(n):
    best = n
    for each bundle of at most n bits:
        if the E checker accepts a closed proof that f is total from Nat to Nat:
            best = max(best, run f on n)
    return best + 1
```

Restrict the test to a fixed syntactic template asserting that the encoded program returns a numeral on each numeral. Checking must terminate on malformed bundles as well. [PX already proves soundness of the fragment](../theories/Base/Incompleteness/reflecting.px). An implementation would need to specialize the truth theorem to that template and connect the bit enumeration to the checker. Plain consistency without an appropriate soundness argument would not justify running every accepted program.

For a fixed $E$-provably total $f$ with a proof bundle of length $k$, we have $D(n)>f(n)$ for every $n\ge k$. Once the driver is proved total, one can feed its answer back as the next proof budget a large finite number of times. Force the final answer into unary to obtain a physical runtime lower bound on a blank binary tape. For the budget of an actual machine we must still exhibit the proof that fits, lower-bound its output on that particular input, and count the states of the driver including decoding. Eventual dominance cannot supply that comparison by itself.

There is close prior work. Maxilism's [358-state ZFC construction](https://github.com/maxilism/busy-beaver-research/blob/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/zfc-358-cdag-milestone/PROOF.md) describes an iterated proof-based diagonal function under an arithmetic soundness assumption. The [320-state Calculus of Constructions machine](https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bb-x-2/coc-320-milestone/README.md) uses 269 states to write the input and 51 to evaluate it. These are the authors' reported bounds. A useful first competition for PX would be to minimize the combined representation of a fragment, its evaluator and a proof generator while retaining a concrete verified lower bound. The existing checker is a reference specification and has no measured binary state count.

## A lower bound from transfinite induction

PX proves its own programs total where Peano arithmetic cannot. The [Hardy hierarchy](../theories/Shared/Ordinals/hardy.px) is one program `hardy a n` on a Cantor notation `a` below ε₀ and a numeral `n`, with $H_0(n)=n$, $H_{a+1}(n)=H_a(n+1)$ and $H_\lambda(n)=H_{\lambda[n]}(n)$. A notation is the list of its exponents from the greatest, as in [ordinals](../theories/Shared/Ordinals/ordinals.px). Only the last exponent $x$ changes in a fundamental sequence: $\omega^{y+1}[n]=\omega^y\cdot n$ and $\omega^\lambda[n]=\omega^{\lambda[n]}$. The diagonal `hardyAtEpsilonZero` is $n\mapsto H_{\mathrm{tower}(n)}(n)$ with $\mathrm{tower}(0)=0$ and $\mathrm{tower}(k+1)=\omega^{\mathrm{tower}(k)}$.

**Totality.** `hardy_returns_a_numeral_below_epsilon_zero` states that for every tree `a` with `isOrdinal a = True` and every numeral `n`, `hardy a n` returns a numeral. The proof applies `transfinite_induction_up_to_epsilon_zero` to one family of type codes. At `a` it says that for every numeral `n` some depth `k` lets the bounded self-interpreter `evalAt` find `hardy a n` to be a numeral. Halting itself is not a type, but this existential over depths is, and it holds exactly when the call returns. The family is progressive because `hardy a n` is `hardy b m` with `b` the notation `a` steps down to at `n`, which `lowering_goes_below` puts below `a`. The induction is stated once for every program that steps this way and every property of `n` and the result that the steps keep (`what_steps_like_hardy_keeps_its_property_below_epsilon_zero`). `hardy_at_epsilon_zero_returns_a_numeral` follows for the diagonal. All of this is base PX at level 0, with no Markov rule.

That Peano arithmetic does not prove the diagonal total is an external fact, used by [Cichon 1983](https://doi.org/10.1090/S0002-9939-1983-0687646-0) for Goodstein's theorem. For these sequences $H_{\mathrm{tower}(n+1)}(n)$ is the fast-growing function $f_{\varepsilon_0}(n)$, which eventually dominates every function Peano arithmetic proves total. Since $H_a$ is increasing in $n$ (proved below), $H_{\varepsilon_0}(n+1)\ge f_{\varepsilon_0}(n)$. Neither $f_{\varepsilon_0}$ nor Peano arithmetic appears in PX, so this comparison is external.

**Values.** [hardyvalues](../theories/Shared/Ordinals/hardyvalues.px) proves $H_a(n)\ge n$ for every $a$ below ε₀ by the same induction with a different property. It also proves $H_k(m)=k+m$, $H_\omega(n)=2n$, $H_{\omega\cdot k}(m)=2^k m$ and $H_{\omega^2}(n)=2^n n$ by ordinary induction.

**Growth.** In [hardygrowth](../theories/Shared/Ordinals/hardygrowth.px), $b$ is reached from $a$ at $n$ when some $j$ steps $c\mapsto c[n]$ lead from $a$ to $b$. Every notation reaches 0. Reaching is kept when the same exponents are put in front and under $\omega^{(\cdot)}$. For a limit $a$, $a[n]$ is reached from $a[n+1]$ at $n+1$. So what is reached at $n$ is reached at every $m\ge n$. With these the ε₀ induction gives two theorems.

* `hardy_is_strictly_increasing`: $H_a(n)<H_a(n+1)$ for every $a$ below ε₀.
* `hardy_dominates_where_it_reaches`: if $b$ is reached from $a$ at $n$, then $H_b(m)\le H_a(m)$ for every $m\ge n$.

[hardyreach](../theories/Shared/Ordinals/hardyreach.px) proves `what_is_below_is_reached_by_steps_at_least_its_forks`. It states that every $a$ below $b$ with at most $n$ forks is reached from $b$ at $n$. The limit case uses that a limit steps down at $n$ to a notation of at least $n$ forks. Hence `the_hardy_function_at_epsilon_zero_is_eventually_above_every_one_below_it`: if $a$ is below $\mathrm{tower}(k)$ and has $s$ forks, then $H_a(n)\le H_{\varepsilon_0}(n)$ for every $n\ge\max(1,k,s)$. Every notation is below some tower (`every_notation_is_below_a_tower`).

[hardyfast](../theories/Shared/Ordinals/hardyfast.px) proves $H_{p+q}(m)=H_p(H_q(m))$ by the ε₀ induction on $q$ (`hardy_of_a_sum_is_the_composite`). Here $p+q$ puts the exponents of $q$ after those of $p$, whatever they are. Take the fast-growing hierarchy $f_0(x)=x+1$ and $f_{k+1}(x)=f_k^x(x)$, with the program `fastIterate` for $f_k^c(x)$. The law gives $H_{\omega^k\cdot c}=f_k^c$, and so $H_{\omega^\omega}(n)=f_n(n)$ (`hardy_at_omega_to_the_omega_is_the_fast_growing_diagonal`). The diagonal $f_n(n)$ is an Ackermann function. [hardyackermann](../theories/Shared/Ordinals/hardyackermann.px) programs the Ackermann–Péter $A$ and proves it total (`ackermann_returns_numerals`). By induction on $m$ and then on $x$, $A(m+1,x)<f_m(x+2)$ (`ackermann_is_below_the_fast_growing_hierarchy`). Since $f_m^m(m+1)\ge m+3$ for $m\ge 2$ and $A(2,2)=7<8=f_2(2)$, this gives $A(n,n)<f_n(n)=H_{\omega^\omega}(n)$ for every $n\ge 2$ (`hardy_at_omega_to_the_omega_is_above_the_ackermann_diagonal`).

**The Busy Beaver bound.** [hardybound](../theories/Shared/BusyBeaver/hardybound.px) uses these conventions.

* The size of a tree is its number of forks, computed by `budget` from [catalog](../theories/Shared/Difference/catalog.px). A numeral $n$ has size $n$.
* A closed program is code evaluated in the empty environment.
* Its score is the numeral it returns.

Let $BB_{PX}(m)$ be the greatest score of a closed program of size at most $m$. Suppose a program `h` returns a numeral on every numeral. Then `every_program_total_on_numerals_bounds_the_scores` gives a numeral $c$ with the following property. For every numeral $n$, some closed program of size $n+c$ returns `h n`. The program is the call `App (Quote h) (Quote n)`. Its size is $c$ plus the size of $n$ because counting forks commutes (`budgets_commute`). For the diagonal `the_size_of_the_hardy_function_at_epsilon_zero` computes $c=5035$, and `the_hardy_function_at_epsilon_zero_bounds_the_scores` gives

$$
BB_{PX}(n+5035)\ \ge\ H_{\varepsilon_0}(n)\qquad\text{for every } n.
$$

With the growth above, [fastbound](../theories/Shared/BusyBeaver/fastbound.px) turns this into bounds by functions one knows:

$$
BB_{PX}(n+5035)\ \ge\ f_n(n)\ >\ A(n,n)\ \text{ for } n\ge 3,\qquad BB_{PX}(n+5035)\ \ge\ H_a(n)\ \text{ for } n\ge\max(1,k,s),
$$

for every $a$ below $\mathrm{tower}(k)$ with $s$ forks (`the_scores_at_size_n_plus_5035_are_above_the_ackermann_diagonal` and `the_scores_at_size_n_plus_5035_eventually_dominate_every_hardy_function_below_epsilon_zero`).

The witness is the obvious one. The content is that it halts. PX has no program for $BB_{PX}$, so the maximum is outside the statement. [TheorySpec](../test/TheorySpec.hs) checks the constant against a Haskell count of the forks of the closed value. Nothing here concerns Turing machines. No compilation to binary tables is proved, and none is measured for this program.

**Climbing past ε₀ with the same induction.** [hardyover](../theories/Shared/Ordinals/hardyover.px) defines the hierarchy over a step function $g$, with $H^g_{a+1}(n)=H^g_a(g(n))$ in place of $n+1$. `the_hierarchy_over_a_total_function_returns_numerals` states that if $g$ returns a numeral on every numeral, so does every $H^g_a$ with $a$ below ε₀. It is one theorem for all programs $g$, by the same family of type codes with $g$ as a parameter. Put $G_0=H_{\varepsilon_0}$ and $G_{k+1}(n)=H^{G_k}_{\mathrm{tower}(n)}(n)$. Ordinary induction on $k$ shows every $G_k$ total (`every_height_is_total`), and so the diagonal `climbingDiagonal` $n\mapsto G_n(n)$ is total too. [hardybound](../theories/Shared/BusyBeaver/hardybound.px) gives

$$
BB_{PX}(n+20685)\ \ge\ G_n(n)\qquad\text{for every } n.
$$

How fast $G_n(n)$ grows is an external estimate and is not proved here. With $H_{\alpha+\beta}=H_\alpha\circ H_\beta$, proved below ε₀ in hardyfast and assumed past it, $H^{H_{\varepsilon_0}}_a$ is $H_{\varepsilon_0\cdot a}$. So $G_k$ is near $H_{\varepsilon_0^{k+1}}$ and the diagonal near $H_{\varepsilon_0^\omega}$, up to shifts of index. Nor is it proved in PX that the diagonal eventually exceeds $H_{\varepsilon_0}$.

**Along the Veblen terms.** [phihardy](../theories/Shared/Ordinals/phihardy.px) gives fundamental sequences for the [terms of phi](../theories/Shared/Ordinals/phi.px). A term is a list of principal terms `a :: x`, each standing for $\varphi(a,x)$, none greater than the one before. No `x` is `[b :: z]` with `a` below `b`. As below ε₀ only the last principal term $\varphi(a,x)$ changes, and `phiOf` puts every $\varphi$ in normal form.

* $\varphi(0,0)=1$ steps down to 0.
* If $x$ is 0 or $x'+1$, then $\varphi(0,x)[n]$ is $\varphi(0,x')$ taken $n$ times. For an index $a$ other than 0, $\varphi(a,x)[n]$ applies $\varphi(b,\cdot)$ $k$ times to 0 or to $\varphi(a,x')+1$.
* A program `step` gives the index $b$ below $a$ and the count $k$. Over the numbers $b=a-1$ and $k=n$. Over the notations below ε₀, $(b,k)$ is $(a-1,n)$ for a successor $a$ and $(a[n],1)$ for a limit.
* For a limit $x$, $\varphi(a,x)[n]=\varphi(a,x[n])$.

The diagonal at φ(ω,0) is $n\mapsto H_{\varphi(n,0)}(n)$. The diagonal at φ(ε₀,0) is $n\mapsto H_{\varphi(\mathrm{tower}(n),0)}(n)$.

`the_fundamental_sequences_step_below` holds for any linear order of indices whose atoms are least and any such step. It states that every term steps down to a term below it in the term order, with no greater first principal term. `what_steps_along_an_inductive_order_keeps_its_property` restates the family argument for induction along any order (`inductionAlong` of [orders](../theories/Shared/Ordinals/orders.px)). Then:

| Theorem | Induction used | Level |
| --- | --- | --- |
| `phi_hardy_returns_a_numeral_below_phi_omega_zero` and `phi_hardy_at_phi_omega_zero_returns_a_numeral` | `transfinite_induction_up_to_phi_omega_zero` of [phiinduction](../theories/Shared/Ordinals/phiinduction.px) | Statements, families and the induction all at level 0 |
| `phi_hardy_returns_a_numeral_below_phi_epsilon_zero_zero` and `phi_hardy_at_phi_epsilon_zero_zero_returns_a_numeral` in [phihardyhigh](../theories/Shared/Ordinals/phihardyhigh.px) | `transfinite_induction_up_to_phi_epsilon_zero_zero` of [phihigh](../theories/Shared/Ordinals/phihigh.px) | The statements and the family are of level 0. The induction they use is stated for families of level 0 and proved in phihigh from induction at level 1 along the indices |

[phibound](../theories/Shared/BusyBeaver/phibound.px) computes the constants in PX:

$$
BB_{PX}(n+25737)\ \ge\ H_{\varphi(n,0)}(n),\qquad BB_{PX}(n+30713)\ \ge\ H_{\varphi(\mathrm{tower}(n),0)}(n).
$$

How these diagonals compare with $H_{\varepsilon_0}$ and with one another is external and not proved in PX. So is which theories fail to prove them total. Monotonicity in $n$ and $H_a\le H_b$ eventually for $a$ below $b$, proved below ε₀ above, are not proved along the Veblen terms. They need reaching at a fixed $n$ for every case of these fundamental sequences.
