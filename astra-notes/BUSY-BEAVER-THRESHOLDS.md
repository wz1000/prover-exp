# The first Busy Beaver value a theory cannot prove

[Machines and proof search](PROVABLE-BUSY-BEAVER.md) · [Arithmetic upper bound for PX](SIGNED-MEMBERSHIP.md) · [Ordinal results](METATHEORY.md#why-two-ordinal-calculations-coexist)

Use the same blank-tape binary step function in all theories, with the halt transition counted and the halt state free. For a consistent effectively presented theory $T$ with ordinary finite arithmetic write

$$
N_T=\min\{n\ge1:\ \forall k\in\mathbb N,\ T\nvdash BB(\bar n)=\bar k\}.
$$

Here the bar means a specific numeral in the proof language. Requiring only *some* unprovable answer would let us choose a wrong answer at 1. Requiring some provable answer also gives 1, since on blank tape a one-state machine either halts immediately or moves into fresh blanks forever.

Write $X=N_{\mathrm{PA}}$, $Y=N_{\mathrm{PX}}$ and $Z=N_{\mathrm{ZFC}}$. The comparison for the mathematical rules is

$$
X=N_E=N_{E+\mathrm{MP}}
\ \le\ N_{\mathrm{PX\,base}}\ \le\ Y
\ \le\ N_{\Pi^1_1\text{-CA}_0}\ \le\ N_{\mathrm Z_2}\ \le\ Z.
$$

Here $E$ is the evaluation-only PX fragment, $Y$ uses the default Markov rule, and $\mathrm Z_2$ is full second-order arithmetic with its usual formal comprehension scheme. The comparisons below are paper arguments. They concern existence of finite proofs using unbounded resources. They say nothing about the default command-line budget, proof sizes or finding the proofs efficiently.

## What controls the threshold

Let $H(n,t)$ be the decidable test that some $n$-state machine first halts on step $t$. It scans a finite list of tables and runs each for $t$ steps. All of this is primitive recursive. Use the arithmetic formula

$$
BB(n)=k\quad\Longleftrightarrow\quad H(n,k)\ \land\ \forall t>k.\ \neg H(n,t).
$$

Thus the only unbounded part of a concrete equality is a universal statement about finite computations, a $\Pi^0_1$ sentence. A false equality has a checkable refutation. If $H(n,k)$ fails, perform that finite scan. If the ceiling fails, exhibit one later run. Consistency suffices to exclude proofs of incorrect equalities.

The following thresholds coincide.

* The first size with no provable exact numeral value.
* The first size with no provable numerical **upper bound**, however loose. Given such a bound, do the entire finite scan up to it and prove the actual maximum by cases.
* The smallest size of an actually nonhalting machine whose nonhalting $T$ cannot prove. Given a bound, each negative verdict follows by finite replay. Conversely there are only finitely many machines at that size. Collect the nonhalting proofs and the actual runs of the remaining machines. They give a proof of a ceiling.

There is at least one missed value. Otherwise enumerate proofs until an answer for each requested input turns up. Consistency makes the resulting algorithm correct, contradicting the undecidability of halting. Padding with unreachable states shows that knowing a larger value settles all smaller ones. The provable sizes really do form an initial segment.

So $X<Y$ would mean that PX settles **every** machine at the first size PA misses, including every other hard machine at that size. One independent machine that PX can handle proves much less. The same test applies to $Y<Z$.

## Why PA and the evaluation fragment agree here

**From PA to base PX.** [Gödel–Gentzen negative translation](https://plato.stanford.edu/entries/logic-intuitionistic/) takes a PA proof to Heyting arithmetic. Use primitive recursive function symbols as definitional extensions. The Busy Beaver test matrix is decidable, so its double negation can be removed pointwise. No double-negation elimination for an unbounded existence statement is required.

Interpret HA numerals by `tick`, the test that `isNumber` returns true. The [clock lemmas](../theories/Shared/Difference/clock.px) give zero, successor and inversion. For an induction instance use [tree induction](../src/Kernel/Thm.hs) with motive `tick(t) → A(t)`. On an atom only zero survives. On a pair only `S :: k` survives, with `tick(k)`, so the right child supplies the induction hypothesis. Pair injectivity and disjointness give the successor axioms.

Interpret each primitive recursive definition by its evaluation graph. The zero, projection and successor programs are immediate. Compose graphs by using the intermediate witnesses. For a primitive recursion use the translated induction on the recursion argument to get existence and the two equations. [Evaluation determinism](../theories/Shared/Evaluation/determinism.px) gives uniqueness. [Addition](../theories/Shared/Mathematics/arithmetic.px) is a concrete example. The construction needs no type predicates or Markov rule. It gives an arithmetic proof translation in principle, without a checked translator here.

**Back to PA for $E$.** Code trees by numbers so a pair exceeds either child. Interpret `Eval` by finite derivations of the evaluation clauses. PA proves the equations by inspecting the last rule and by attaching a rule to given subderivations. Strong induction on codes gives structural induction for any translated motive. Every concrete successful primitive run is accounted for by its finite derivation. PA verifies the numeral test by induction on tree codes. The [fragment filter](../self/firstorder.px) only permits folding evaluation. Other predicate atoms can be interpreted as false, since unfolding one requires the atom as a premise. Markov is classically valid. This translates any given $E$ or $E+\mathrm{MP}$ proof of an ordinary Busy Beaver equality back to PA.

## Why full PX is below set theory for this purpose

The [signed membership argument](SIGNED-MEMBERSHIP.md) constructs a classical interpretation of each fixed level using two positive arithmetic inductive definitions. It first constructs a partial table of yes and no answers about membership. Then it constructs type equality with that table held fixed. At formed types the signs are exhaustive, so the table respects even the negative uses of membership in the actual equations. Each individual proof needs finitely many levels. This suffices to transfer its arithmetic conclusion to $\Pi^1_1\text{-CA}_0$, hence to $\mathrm Z_2$ and to ZFC.

Here ZFC can interpret second-order variables by subsets of the ordinary natural numbers. Even ZF suffices. Conversely a ZFC proof of an arithmetic sentence can be relativized to the constructible universe in ZF, which has the same natural numbers. Thus $N_{\mathrm{ZF}}=Z$.

The fresh-predicate $\varepsilon_0$ result does not identify $Y$ with $X$. The [larger represented-family induction results](METATHEORY.md#test-two--a-represented-family) do not force strictness either. These are different tests of what a theory can express and prove.

Agda now checks [agreement with signed membership](SIGNED-MEMBERSHIP.md#checked-part-of-the-argument) assuming excluded middle. The arithmetic transfer above remains a paper argument. In the other direction there is a concrete obstruction to reading a lower bound off this model. [A recursive intersection](ACCESSIBILITY.md) captures accessibility in the standard semantics, yet its induction principle for represented families is independent of both checkers. That sentence involves type predicates. Separating the Busy Beaver thresholds would require a difference on specific arithmetic statements.

[Graph induction](GRAPH-INDUCTION.md#exactly-what-is-conserved) gives a checked comparison on one side of the problem. Agda converts any proof in the transcribed rules with both Markov and graph induction that particular closed PX code halts into a base certificate of the same fact. Nonhalting proofs are sound under both extensions. Whether the base checker can prove the same nonhalting statements remains open. This is the direction relevant to a numerical upper bound.

## Bounds and the status of the evidence

As of 15 December 2026, taking the cited mathematical arguments and the usual consistency assumptions gives

$$
6\le X\le Y\le Z\le155,\qquad X\le141.
$$

* **Lower end.** The [five-state proof](https://arxiv.org/pdf/2509.12337#page=14) gives $47{,}176{,}870$ steps. The formal verification was in Rocq. The reason to put the result in PA is the arithmetic content of the individual proofs. Halting traces are finite. The automata certificates give arithmetically described closed sets of configurations and induction on time proves the invariants. The [exceptional cases](https://arxiv.org/pdf/2509.12337#page=36) use ordinary inductions on counters and finite words. Combine all the finitely many cases. A formalization author [describes this PA argument](https://scottaaronson.blog/?p=8088#comment-1981540). No PA or PX replay is claimed here.
* **PA.** [Glazer’s PA141 argument](https://github.com/elliotglazer/busy-beaver/blob/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/December-11-bounds.md#pa141) is a written proof with computational checks that rules out numeral bounds under PA consistency.
* **ZF and ZFC.** [Chang’s 155-state project](https://github.com/jamesyc/BusyBeaver/tree/main/ZF155) reports a Lean verification of nonhalting and independence of the particular halting sentence in first-order ZF. Apply the finite prefix argument above and arithmetic transfer to ZFC. The [current overview](https://wiki.bbchallenge.org/wiki/Logical_independence) distinguishes the consistency assumptions. We inspected the tables, without independently rebuilding these external developments.

**Conditional improvements.** [Gutin’s 14 December research draft, ``3 and 7](https://github.com/wlad-svennik/notes/blob/b09ba648e2c780902baed22d7158aa87188dd950/nf-efa-bounds-20261214/NF_EFA_numerical_bounds.md) gives a 130-state bound for Quine’s New Foundations, NF, and a 149-state bound for ZF/ZFC under consistency of NF plus the full Cantorian Sets axiom. The draft distinguishes the Lean-checked components from the proof transformations still on paper.

In particular, **if the 130-state argument is accepted and NF is consistent, the PX comparison gives $X\le Y\le130$**. To see the extra transfer, use the [finite-cardinal arithmetic of the NF bound](https://github.com/elliotglazer/busy-beaver/blob/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/December-11-bounds.md). Its arithmetic operations are homogeneous graphs, with all number arguments and values at the same type. Interpret second-order variables by subsets of these numbers. In the resulting formulas all number variables can receive one type and all set-of-number variables the next type. Quantifiers over sets preserve that assignment. [Stratified comprehension](https://plato.stanford.edu/entries/quine-nf/) supplies each comprehension instance, and induction applies to the resulting sets of numbers. This gives the needed translation of second-order arithmetic theorems with the same numerical interpretation. An equiconsistency assertion alone would not do this.

None of these bounds identifies the three least sizes. In particular the order of the **upper bounds** does not establish the order of the actual thresholds.

## Two limitations of the comparison

**Even a strict gain in universal arithmetic theorems can leave the threshold unchanged.** Let $T$ be sound, effectively axiomatized and extend PA. Let $A$ be the first true Busy Beaver equality missed by $T$. Then $S=T+\neg A$ is consistent. Take a [Rosser sentence](https://plato.stanford.edu/entries/goedel-incompleteness/) $R$ for $S$. Under consistency this is a true $\Pi^0_1$ sentence independent of $S$. Thus $T+R$ has gained a universal arithmetic theorem. But $T+R+\neg A$ is still consistent, so $T+R$ still misses $A$. All its earlier answers persist. This example explains why strictness requires information about the particular small machines.

**Knowing the limit is itself difficult.** If a theory can formalize the usual proof checks and explosion, the assertion “some size at most $m$ has no provable answer” implies its own consistency. From a contradiction it could prove, for instance, the answer zero for every size. Under the hypotheses of the second incompleteness theorem it cannot prove such an unconditional numerical upper bound on its own threshold. A theorem assuming its own consistency is different. For PX this observation requires internal derivability facts for the proof predicate being discussed. The [existing internal second-incompleteness work](METATHEORY.md) is about fragments with explicit hypotheses.
