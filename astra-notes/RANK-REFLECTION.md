# When rank induction is a consistency statement

[General compiler](PX-GENERAL.md) · [The checker and its fragments](RESULTS.md) · [Proof-theoretic strength](METATHEORY.md)

The [compiler](../theories/Shared/Difference/General/forward.px) uses structural induction on a finite description and on finite computations. Its order can be quite complicated. To locate a genuine question about strength, keep the order type as small as possible and ask what it would take to **justify the presentation**.

For every code $c$, PX constructs a comparison $L_c$ on numerals by finite evaluation. The following are equivalent in base PX.

1. The program $c$ has no evaluation in the empty environment.
2. The comparison $L_c$ supports induction for predicates of the form “$p(i)$ returns `True`”.
3. There exists a single `Power` certificate for $L_c$ with the ordinary numerical cost order and parity.
4. The specific certificate using the rank itself, addition and ordinary scoring works for $L_c$.

Whenever these hold, $L_c$ compares numbers in exactly their usual order. Requiring an outcome for **every** partial reporter is equivalent to also assuming LPO for total PX bit streams.

## First separate correctness from existence

Start with a fixed comparison, [the reverse natural order](../theories/Shared/Difference/General/descending.px). Addition still improves strictly in either coordinate. Scoring by $2n+b$ still puts every vote at a better cost ahead of every vote at a worse one. The general compiler applies. Nothing in these two calculations establishes that a minimum exists.

[Use this reporter](../theories/Shared/Difference/General/outcome.px) for an arbitrary program $c$. On input `[e,i]` it ignores the name and simulates $c$ in the empty environment to depth $i$.

```text
if a value was found, report i
otherwise report 0
```

Zero is always a hit, including when a quotation succeeds at depth zero. If the program never halts, zero is the sole rank. If it halts, an evaluation survives at arbitrarily large numerical depths. For every proposed least rank $r$ there is a hit $s>r$, which beats it in reverse order. Thus a least hit exists exactly when $c$ never halts. The same is true of the disjunction “least hit or no hits”.

[`compiling_without_outcomes`](../theories/Shared/Difference/General/separation.px) follows this example through the actual compiler. With default `Even` the reporter always satisfies the specification for `Even`. If $c$ halts, there is neither silence nor a least hit, so it also satisfies the specification for `Odd`. The compiler returns the same family in both proofs. On a slice containing a name, a least open hit would have to have both colours, and silence would force `Odd` to equal the default `Even`. Either is impossible. Consequently **when $c$ halts the compiled open test has no outcome either**. On the input side we proved an equivalence. On the output side we proved the implication from halting to absence of an outcome.

## Put the question into the comparison

[Mark](../theories/Shared/Difference/Reflection/switch.px) $i$ if the evaluator finds a value for $c$ at depth $i$. [Order the marked numbers](../theories/Shared/Difference/Reflection/partition.px) first in reverse order, then the unmarked numbers in ordinary order. The comparison terminates on every pair of numerals. The proof of linearity works for every total binary marking program.

* If $c$ never halts, nothing is marked. The comparison agrees with `less`.
* If $c$ halts, every rank has a predecessor. For a proposed rank $i$, use a marked $j$ numerically bigger than $i$. It comes before $i$ whether $i$ is marked or unmarked.

The comparison program uses bounded simulation only. Constructively one can prove both implications without deciding which case holds. [This example](../examples/Shared/Difference/orders.px) compares 1 and 3 using a looping self-application and a quotation.

### Induction

[`programInduction(lt)`](../theories/Shared/Difference/Reflection/measure.px) quantifies over PX programs $p$ and uses the predicate $P(i)$ given by `applies(p,i,True)`. For all numerals the rule has the form

$$
\bigl[\forall i.\;(\forall j<_{lt}i.\;P(j))\to P(i)\bigr]
\;\longrightarrow\; \forall i.\;P(i).
$$

A numerical charge that strictly decreases with the rank proves this by ordinary induction on a bound for the charge. This argument works for any comparison with such a charge. It needs neither an inverse for the charge nor an algorithm for finding a predecessor.

For the [other direction](../theories/Shared/Difference/Reflection/induction.px), suppose $c$ halts. Let $p$ be the constantly false program. To prove its induction step at $i$, assume every predecessor satisfies $P$ and pick one predecessor. The assumption contradicts the program's value there, so the step follows. Induction would now give $P(0)$, which is false. Even a single instance of induction for this predicate rules out halting.

### Certification

A [numerical power certificate](../theories/Shared/Difference/Reflection/certificate.px) can choose any projection, product and emission programs. Its valid costs are ordinary numerals with strict numerical comparison. The single-block laws yield the decreasing charge, hence induction. Conversely, when $c$ never halts we can give the explicit ordinary presentation. This proves the equivalences above.

The restriction on costs matters. The [general single-power criterion](PX-GENERAL.md#exactly-what-a-single-power-needs) allows the cost order itself to be ill-founded, as in the reverse example. It would be invalid to infer induction just from that more general certificate.

### Selecting outcomes

[`separating_induction_from_selection`](../theories/Shared/Difference/Reflection/selection.px) proves

$$
\operatorname{allOutcomes}(L_c)
\;\longleftrightarrow\;
\operatorname{programInduction}(L_c)\;\land\;\operatorname{streamLPO}.
$$

Here `allOutcomes` is a proposition quantified over reporters and names. From an outcome for the reporter that lists every rank, eliminate halting. From outcomes for arbitrary reporters, decide whether any hit exists. This gives [stream LPO](../theories/Shared/Difference/Selection/streams.px), the proposition that every total PX bit stream either has a true entry or has none. In the other direction induction implies nonhalting, so the [ordinary numerical selection proof](../theories/Shared/Difference/Selection/least.px) applies. No executable selector is obtained. This equivalence is for the displayed family of orders.

## The actual checker

Take $c$ to be [`contradictionSearch(w)`](../self/contradicting.px). Its inputs are trees over the atoms of $w$. It searches for a pair `[proofs,d]` with a citation table and a proof, both passing the [evaluation-fragment test](../self/firstorder.px), on which `checkBase` returns `Proved Nil Bot`.

[Completeness of the search](../theories/Base/Incompleteness/contradicting.px) takes a stock proof of false to a halting computation. [The converse](../theories/Base/Incompleteness/found.px) recovers **the same stock bound** from the returned tree, using [the search invariant](../theories/Shared/Search/finding.px). These are facts about the search and the checker. Neither direction needs an appeal to their soundness.

[The PX specialization](../theories/Base/Difference/consistency.px) gives the following statements, where $C_w$ means no such proof over the stock and $L_w$ denotes the comparison for this search.

| Assertion about $L_w$ | Equivalent statement |
| --- | --- |
| Induction for program predicates | $C_w$ |
| Existence of a numerical single-power certificate | $C_w$ |
| An outcome for every reporter and name | $C_w \land \operatorname{streamLPO}$ |

The proof of `removing_the_stock_bound` quantifies over **all** $w$. Any proposed counterproof and its citations can serve as their own stock. So existence of the certificates for every stock is equivalent to consistency of the whole base **evaluation fragment**. The final theorem applies `compileBlocks` with the explicit ordinary stack under $C_w$.

Full base PX already [proves that this search never halts](../theories/Base/Incompleteness/inconsistency.px) by interpreting the weaker fragment. The equivalences here expose which premise is doing the work. They do not give a proof by that fragment of its own consistency, a new second incompleteness theorem for the full checker, or a change in the proof-theoretic ordinal. In particular the [separate proof-replay premise](RESULTS.md#what-is-still-conditional) in the existing second incompleteness argument remains.

## Why a proof search can miss ordinary ω

[`every_sound_test_misses_a_standard_order`](../theories/Shared/Difference/Reflection/diagonal.px) is a further PX theorem. Let $f$ be **any partial PX program**. The only soundness assumption is that whenever $f$ returns `True` on $L_c$, the order supports program induction. There is no requirement that $f$ decide anything or say anything about other inputs.

The implementation uses quoted self-application. Define a closure $W_f$ by the following pseudocode.

```text
W_f(x) = case f (switchOrder (App (Quote x) (Quote x))) of
           True -> True

D_f = App (Quote W_f) (Quote W_f)
```

The argument passed to `switchOrder` is the *code* of an application. Constructing the comparison makes a closure containing that code. It does not run the application. Thus $D_f$ returns exactly when $f$ approves $L_{D_f}$.

1. Approval makes $D_f$ halt. Soundness gives induction, which excludes halting. Hence approval is impossible.
2. A halting computation of $D_f$ would contain the approval. So $D_f$ never halts.
3. Its order agrees with ordinary numerical comparison and the fixed ordinary certificate satisfies the compiler laws. The test still misses it.

In particular any program that approves only orders admitting a numerical power certificate satisfies the soundness hypothesis, since a numerical charge gives induction. This rules out even semidecision of the *existence* of those certificates. A sound search for derivations of a specified certificate can also miss a true instance. This is compatible with checking a supplied finite derivation. It is a limitation on completeness of search, even among programs comparing the very same order.

The natural endpoint for this investigation is the separation between a uniform compiler, justification of a rank presentation, and total selection. A stronger question would identify exactly which reflected proof principles allow a particular fragment to certify larger **families of presentations**. Merely increasing the ordinal printed on a test does not answer it.
