# When can PX infer termination from a type?

[Recursive intersections](ACCESSIBILITY.md) · [Results](RESULTS.md) · [Busy Beaver thresholds](BUSY-BEAVER-THRESHOLDS.md)

**For each closed proof of formation of a graph node, Agda constructs a base PX certificate that a particular program terminates. Neither existing PX checker can prove the corresponding general implication, even for linear graphs.** The difference is between transforming a finished proof and using a hypothesis inside a proof.

The experiment adds one explicit premise $G$ to ordinary proofs. It gives induction on a particular recursive intersection. Two [optional checkers written in PX](../self/graph.px) discharge it. The executable kernel, its proof format and the default Markov setting are unchanged.

## What the program does

At a node $x$, ask the program $s$ about key $i$ by calling `s (x :: i)`. A pair `y :: tag` gives an edge to $y$. An atom ends this branch. A call can also fail to return. The recursive type and the walker make different uses of these replies.

```text
node(s,x) = Isect Tree (fun i ->
  case s (x :: i) of
    y :: tag -> node(s,y)
    atom     -> Nat)

walk(s,x) =
  case s (x :: Nil) of
    y :: tag -> walk(s,y)
    atom     -> Nil
```

These equations describe finite closures. The [node](../self/graphnode.px) rebuilds its code at a child. The [walker](../theories/Shared/Accessibility/walk.px) actually calls itself. Forming a node requires replies at every key. Walking needs just one key at each visit.

Take the identity step. It returns `x :: i` immediately. Its node at `Nil` is the [repeating type](ACCESSIBILITY.md#the-smallest-example) $A$. Each individual fibre returns $A$ and the walker loops. Base PX proves the divergence by induction on a hypothetical evaluation depth. Unfolding $A$ merely repeats the question of whether $A$ forms.

## The rule and its consequences inside PX

Write $F(s,x)$ for `node(s,x) type at 0`. Write $E_s(y,x)$ for existence of a key and payload giving an edge to $y$, and $D_s(x)$ for an answer at every key. For a property $P$ define

$$
\operatorname{Step}_s(P)=
  \forall x.\ D_s(x)\to (\forall y.\ E_s(y,x)\to P(y))\to P(x).
$$

[Graph accessibility](../theories/Shared/Accessibility/intersectionhigh.px) means that $P(x)$ holds for every such progressive property **represented by a program** returning a level-one proposition on every input. A proposition holds when it relates `Refl` to itself. The program has to produce the proposition even when the proposition is false.

Base PX proves $\operatorname{GraphAcc}(s,x)\to F(s,x)$. The motive says that zero belongs to the node at level zero. The [level change](ACCESSIBILITY.md#a-genuine-px-proof-from-accessibility) lets us ask this before knowing that the node forms. The experiment takes the converse as its [one premise](../theories/Shared/Accessibility/induction.px).

$$
G=\forall s,x.\ F(s,x)\to\operatorname{GraphAcc}(s,x).
$$

The progress hypothesis includes the requirement that every key has an answer. Consequently a proof using $G$ needs no separate hypothesis that $s$ terminates everywhere. It also needs no second program to decide the edges. If another relation $r$ has all its edges covered by $s$, then a formed node gives induction along $r$ under $G$ at that node. PX derives the [earlier converse](ACCESSIBILITY.md#the-standard-model-and-the-missing-converse) and rules out every [programmed infinite descent](../theories/Shared/Accessibility/descent.px) starting there.

### How little induction suffices?

These implications are checked **in base PX**. Each letter stands for a closed sentence.

| Sentence | Conclusion from formation at $x$ |
| --- | --- |
| $G$ | Every represented progressive level-one property holds at $x$. |
| $T$ | Any program $p$ terminates at $x$ if termination of $p$ satisfies $\operatorname{Step}_s$. |
| $W$ | The fixed walker on $s$ terminates at $x$. |
| $L$ | The same walker terminates at $x$ when $s$ is linear. |

$$
G\ \Longrightarrow\ T\ \Longrightarrow\ W\ \Longrightarrow\ L
\quad\Longleftrightarrow\quad G\text{ restricted to linear graphs}.
$$

* [Termination as a motive](../theories/Shared/Accessibility/termination.px) proves $G\to T$. Run $p(x)$ and, if it returns $v$, produce `Id Tree v v`. Wrap this partial computation in `holdsLow`. Its level-one proposition always forms and holds exactly when the computation returns. Directly running $p$ to construct the motive would assume the conclusion.
* [The walker](../theories/Shared/Accessibility/walk.px) proves $T\to W$. Ask for the answer at `Nil`. A pair lets us use the induction hypothesis on the selected child. An atom ends the computation.
* [Linear graphs](../theories/Shared/Accessibility/linear.px) require two things. An answer at `Nil` implies answers at every key. Every child is also returned at `Nil`, possibly with a different payload. Just having at most one child would allow a different key to hide it. Induction on the depth of a successful walk now gives graph accessibility. Thus $L$ recovers all the represented motives on these graphs.

The linear result also gives an unconditional arithmetic theorem in PX. If the walker terminates, so does any program whose termination is progressive on the same linear graph. On a branching graph a terminating walk can miss an infinite branch. The converse implications between the unrestricted principles remain open here.

## Three ways to encode a computation

Take any code tree $c$. The [search program](../theories/Shared/Accessibility/halting.px) runs `evalAt k Nil c`. A failed depth test returns a child with index `S :: k`. A successful one returns the atom `Nil`. Each step answers at every key, independently of the key. The resulting graph is linear.

Starting at any tree $n$, base PX proves

$$
\operatorname{halts}(c)
\ \longleftrightarrow\ \operatorname{walk}(\operatorname{searchStep}(c),n)\downarrow
\ \longleftrightarrow\ \operatorname{GraphAcc}(\operatorname{searchStep}(c),n)
\ \longrightarrow\ F(\operatorname{searchStep}(c),n).
$$

A run at depth $k$ succeeds at every sufficient depth. The proof works backwards through the search, including when $n$ is a malformed numeral. In the other direction, a completed walk must contain an atom reply, which supplies an actual successful test. Assuming just $L$ reverses the last arrow too. Independence of $L$ alone does **not** settle whether that particular last arrow can be reversed in base PX.

[Ordinary intersections](../theories/Shared/Accessibility/observations.px) show why the encoding matters. All three equivalences below hold at level zero in base PX.

| Type code | Exactly when it forms |
| --- | --- |
| `totalType(p)` | $p$ returns on every tree. |
| `waitType(c)` | $c$ halts in the empty environment. |
| `ifHalts(c,b)` | If $c$ halts in the empty environment then $b$ forms. |

`totalType(p)` intersects the results of `fun x -> let v = p x in Nat` over `Tree`. The evaluator is strict, so obtaining the answer `Nat` already entails a run of $p(x)$. Taking $p$ to be the search walker gives `waitType(c)`. Here the unbounded work happens during a fibre call. In the recursive search graph each fibre call is bounded and the unbounded work lies in following the returned types.

`ifHalts(c,b)` has one fibre for each depth. It returns `Nat` on failure and $b$ on success. All calls finish. Choosing `U 0` for $b$ gives **exactly nonhalting**, since PX proves that this universe cannot form at level zero. Choosing the loop $A$ instead isolates the missing assumption. PX proves

$$
\big(\forall c.\ \operatorname{Forms}_0(\operatorname{ifHalts}(c,b))
        \to\neg\operatorname{halts}(c)\big)
\ \longleftrightarrow\ \neg\operatorname{Forms}_0(b).
$$

To see why the condition is necessary, take `Quote Nil`. It halts, so if $b$ forms, the conditional intersection forms. With $b=A$ the uniform inference needs exactly the exclusion of this one loop. For `U 0` the inference goes through immediately. None of these translations decides whether a given type forms.

## What Agda proves about the checkers

[The generated formulas](../agda/Shared/Agreement/Accessibility.agda) for $G,T,L$ come from the PX scripts. The [regressions](../test/TheorySpec.hs) check the common premise and compare it with the actual PX checker constant. Agda checks the following results with `--safe`.

1. **Validity.** In the [ordinary model](../agda/Base/Accessibility/Induction.agda), invert formation to get inductive evidence that all calls answer and all children are ready. Induct on that evidence. In the [Markov interpretation](../agda/Markov/Accessibility/Induction.agda) each fibre is supplied through a search plan. Select a path through the plan, use determinism to identify the child, and recurse on the smaller piece of type evidence. The interpretation works for any answer type. It proves consistency and supports the usual [extractable goals](../agda/Markov/Kernel/Results.agda) without assuming Markov's principle in Agda.
2. **Independence.** Neither the base nor the Markov rules derive or refute $G$, $T$ or $L$. In the [alternative interpretation](ACCESSIBILITY.md#why-the-independence-proof-needs-a-second-model) the repeating type forms by an initial case. For $G$, use a constant false proposition. For $T$ and $L$, use the [divergent walker](../agda/Shared/Accessibility/Walk.agda) itself. Its progress at the self-loop follows by asking the premise for the very same node. The standard interpretations rule out refutations.
3. **An admissible rule for closed proofs.** [Termination](../agda/Markov/Accessibility/Termination.agda) chooses the existence of a run as the answer type of the Markov interpretation. [Conservation](../agda/Markov/Accessibility/Conservation.agda) turns the run into a base certificate. This works for arbitrary branching $s$. No linearity assumption is needed in this direction.

In particular, the following is an Agda function, with concrete trees $s,x$. The conclusion includes a proof tree and an equality saying that the transcribed base checker accepts it.

```text
      a closed proof of F(s,x), even with Markov and G
     --------------------------------------------------
         a base certificate that walk(s,x) terminates
```

It consumes a *finished* proof. Under an open hypothesis $F(s,x)$, the initial-case model can supply evidence of formation for the loop. There is then no terminating run to extract. This explains why the transformation coexists with the independence theorem.

### Exactly what is conserved

[Evaluator completeness](../agda/Shared/Evaluation/Completeness.agda) converts each inductive evaluation into a budget for the transcribed executable evaluator. To compose two evaluations, first budget the second, then arrange for the first to leave exactly that many steps. The proof tracks the evaluator's separate nesting limit. It may report a smaller depth than the original bound.

[Certificate construction](../agda/Shared/Evaluation/Certificate.agda) uses one `EvalRun` with that budget and one or two `ExI` rules. For any fixed trees, proofs with Markov and $G$ of these assertions therefore yield **base-checkable proofs of the same assertions**.

* `∃ k. Eval k env c v` for a specified value and environment.
* `halts(c)`, which quantifies over both depth and value.
* `terminatesAt(f,x)`, which makes the particular call with quoted arguments.

The reverse direction follows by including the base rules and introducing the unused premise. For a proof of totality, `pointwise` supplies a base certificate for each chosen input. Whether there must be a single base proof quantified over all inputs remains open here. For nonhalting, `nonhalting-sound` excludes actual runs. It supplies no conversion of nonhalting proofs to base proofs.

That last gap matters for [Busy Beaver](BUSY-BEAVER-THRESHOLDS.md#what-controls-the-threshold). A fixed halting example has finite evidence. A numerical upper bound needs to rule out every later halt. The results give no new numerical threshold, no strict comparison with PA, and no proof of general arithmetic conservativity. A useful next target is whether adding just $\neg\operatorname{Forms}_0(A)$ preserves closed nonhalting theorems. The conditional intersection above gives a minimal example on which to test a proof translation.

## How to use the experiment

Write a PX theorem with conclusion `graphInduction() -> P`. It is an ordinary theorem in [base PX](../theories/Shared/Accessibility/induction.px) if its proof uses only base rules. Given its usual encoded proof bundle, `checkGraphBase` or `checkGraphMarkov` runs the corresponding [original checker](../self/check.px). The wrapper accepts only a verdict `Proved [] (Imp graphStatement p)` and returns `Proved [] p`.

[checker.px](../theories/Shared/Accessibility/checker.px) proves the exact acceptance condition of both programs, preservation of termination and the identity of the encoded premise by `statementOf`. These are internal base proofs, including the proofs *about* the Markov wrapper. The Haskell test exercises a genuine proof excluding the loop, a Markov-only leaf, a wrong premise, an open proof and a non-implication. The Agda results concern the transcribed rules. A universal correspondence between Haskell, the raw PX checker and Agda remains open.

```sh
cabal run -v0 prover-exp -- --no-markov theories/Shared/Accessibility/observations.px
cabal run -v0 prover-exp -- --no-markov --recheck self/check.px theories/Shared/Accessibility/checker.px
cabal test spec --test-options='--num-threads=1 -p /accessibility/'
cd agda
agda --safe Everything.agda
```
