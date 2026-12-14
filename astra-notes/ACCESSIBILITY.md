# What a recursive intersection can prove about termination

[Results](RESULTS.md) · [Signed membership](SIGNED-MEMBERSHIP.md) · [Proof strength and Busy Beaver](BUSY-BEAVER-THRESHOLDS.md)

Let a program describe the children of each tree. There are two ways to say that a starting tree is safe for induction. One quantifies over progressive families of propositions. The other builds a recursive intersection and asks whether PX recognizes the resulting tree as a type.

**PX proves a forward implication. The converse is true in the standard Agda model and independent of both PX checkers.** The independence proof concerns the [actual quantified formula](../agda/Shared/Agreement/Accessibility.agda) from [loop.px](../theories/Shared/Accessibility/loop.px). It uses neither excluded middle nor a metatheoretic Markov principle.

## The smallest example

Suppose every node has itself as its only child. If a property follows at each node from its truth at every child, we call it progressive. The always-false property is progressive here. Given that it holds at each child of `x`, take the child `x` itself. So `x` cannot belong to every progressive property.

Now choose a closure `F` such that for every tree `i` the call `F i` returns the literal tree

```text
A = Isect Tree F
```

This needs no infinite syntax. The closure stores a copy of its body as data and rebuilds itself when called. Each call to `F` terminates. The loop appears when one tries to justify **formation** of the returned tree.

Unfolding asks whether `Tree` forms and whether related inputs give equal types. At `Tree` the related inputs are identical. Every output is `A`. The test comes back to `A type`. The member test likewise comes back to the original pair of values in `A`, once formation is assumed.

In the ordinary Agda model a proof of formation has smaller proofs for the fibres. Following the `Nil` fibre forever is impossible. PX can unfold the same equation but has no induction rule on evidence of formation. The model construction below shows this difference cannot be removed by a more ingenious use of the existing rules.

## What PX proves about a relation

In [accessibility.px](../theories/Shared/Accessibility/accessibility.px), `child(r,y,x)` means the program `r y x` returns `True`. Other replies and divergence give no edge. Write $H_f(x)$ for the assertion that `f x` produces a proposition with `Refl` as a member. The eligible `f` are programs producing a proposition on every tree. At level $i$ a proposition is a type at that level in which any related pair implies that `Refl` is a member.

$$
\begin{aligned}
\operatorname{Prog}_r(f)&=\forall x.\,(\forall y.\,r(y,x)\to H_f(y))\to H_f(x),\\
\operatorname{Acc}_i(r,x)&=\forall f.\,\operatorname{Props}_i(f)\to
  \operatorname{Prog}_r(f)\to H_f(x).
\end{aligned}
$$

These are PX formulas. The quantifier ranges over trees representing programs. It does not range over arbitrary external subsets. In particular the definition alone gives no program representing $\operatorname{Acc}_i$ as a proposition at level $i$.

* **Both directions of the recursion at level zero.** If every child is accessible, progress proves accessibility of the parent. Conversely, for a progressive `f` form a new family saying “`f` holds at every child”. It is progressive too. A direct implementation that first runs `r` can get stuck. Instead the new family quantifies over pairs `(y,k)` and uses the total bounded evaluator at depth `k` to test the alleged edge. Every real edge has some such depth. This is the hard part of `children_of_accessible_nodes_are_accessible`.
* **[Traps](../theories/Shared/Accessibility/traps.px).** If every node of a represented family has a child in it, its complement is progressive. Hence accessible nodes avoid it. The singleton case rules out a self-loop.
* **[Infinite descent](../theories/Shared/Accessibility/descent.px).** The range of a program tracing an infinite descent is a trap. Represent a visit by a numeral and an evaluation depth. The path only needs to answer on numerals. PX excludes every such program from an accessible start. No converse from absence of a programmable descent is claimed.
* **[Changing levels](../theories/Shared/Accessibility/intersectionhigh.px).** `accessibleHigh` implies `accessible`. The existing [`holdsLow` construction](../theories/Shared/Reflection/lifted.px) expresses a lower-level assertion as a higher-level proposition. This avoids assuming that an arbitrary member at the higher level descends to the lower one.

## The program that returns a type

[PX](../theories/Shared/Accessibility/intersection.px) and [Agda](../agda/Shared/Accessibility/Encoding.agda) use the same builder. A key is any tree. Run `s (x :: i)`. A pair response `y :: payload` describes child `y`. An atom ends that branch. The program synthesizes a closure with this behaviour.

```text
node(s,x)      = Isect Tree (fibres(s,x))
fibres(s,x) i  = case s (x :: i) of
                   y :: payload -> node(s,y)
                   atom         -> Nat
```

`node` constructs the next closure without traversing the graph. The argument `s` may diverge. PX proves the following equivalence at level zero even then.

$$
\operatorname{Forms}(s,x)\iff
  (\forall i.\,s(x,i)\text{ returns})\ \land\
  (\forall y.\,\operatorname{Edge}_s(y,x)\to\operatorname{Forms}(s,y)).
$$

The right-to-left direction builds the family. For the other direction, inversion gives a successful call of each fibre. Inspecting its evaluation recovers an actual reply from `s`, and determinism identifies the type of each child. Members descend to every child, and a single terminating branch to `Nat` forces the pair to be equal numbers.

### A genuine PX proof from accessibility

Suppose `s` answers on every node and key, and every enumerated child is an `r`-child. The enumeration may omit some `r`-children. Then [intersectionhigh.px](../theories/Shared/Accessibility/intersectionhigh.px) and [exact.px](../theories/Shared/Accessibility/exact.px) prove in base PX

$$
\operatorname{Acc}_1(r,x)\ \Longrightarrow\
\left(\operatorname{Forms}_0(s,x)\ \land\
 \forall a,b.\ M_0(\operatorname{node}(s,x),a,b)\leftrightarrow M_0(\mathrm{Nat},a,b)\right).
$$

Here $M_0$ is **member equality**, including its formation guard. The two type codes have different outer constructors. The conclusion concerns their members.

The key is to ask a question about a type that might not form. Fix `a,b` and use the level-one proposition

```text
holdsLow(always(Id node(s,x) a b), Nil)
```

It always forms. It holds exactly when the node forms and relates `a,b` at level zero. Merely using `Id node(s,x) a b` as the motive would require the very formation evidence we are seeking. When `a,b` are equal naturals, the displayed family is progressive by the node equation. Taking `a=b=0` gives formation.

For the reverse member implication, the motive says “if this pair belongs to the node, it belongs to `Nat`”. Formation extracted from the premise gives an answer at key `Nil`. An atom proves the desired fact immediately. A pair gives a child, which inherits the membership and supplies the induction hypothesis. This direction only requires soundness of the enumerated edges. No global totality assumption is needed.

## The standard model and the missing converse

The external [`Ready`](../agda/Shared/Accessibility/Encoding.agda) is inductive evidence of replies at every key and readiness of every child. In the standard model it is equivalent to formation at **every** finite level. With total answers it is equivalent to ordinary Agda `Acc`. [Presentation](../agda/Shared/Accessibility/Presentation.agda) transfers this to any relation presented by programs on tree codes. Totality is needed only on the codes, and the coding need not be injective.

[Three examples](../agda/Shared/Accessibility/Loop.agda) separate the hypotheses. The identity step gives the repeating type above. A step that always diverges has no successful edges, so its graph is accessible, yet no node forms. A third program has a root with arbitrarily long finite descents which still forms and contains zero at every level. A single finite depth bound for the whole tree would exclude this last example.

The precise converse tested in [loop.px](../theories/Shared/Accessibility/loop.px) is

$$
C=\forall s,r,x.\ \operatorname{Exact}(s,r)\to
  \operatorname{Forms}_0(s,x)\to\operatorname{Acc}_0(r,x).
$$

`Exact` now includes totality and both directions of the edge correspondence. The conclusion asks only for the **weaker** level-zero accessibility. The [ordinary model proof](../agda/Shared/Accessibility/Converse.agda) takes formation to `Ready` and inducts on it. Each requested `r`-child is covered by an enumerator response.

### Why the independence proof needs a second model

A circular equation by itself establishes no independence result. Other rules might force one solution. [Types](../agda/Shared/Semantics/Types.agda), [Typing](../agda/Shared/Semantics/Typing.agda) and [Consistency](../agda/Base/Consistency/Consistency.agda) validate the full rules with an optional initial case in the **model**. The deployed kernel and its inference rules are unchanged.

1. Pick a closure with the self-return property and a partial equivalence relation $R$ on values. Allow initial evidence that `A` equals itself as a type, with members related by $R$, at every level. The ordinary model disables this case.
2. A comparison of `A` with another type might also be obtained by the ordinary intersection rule. To show the relations agree, descend through the evidence for that comparison. In one direction supply the same $R$ evidence at every fibre. In the other select `Nil`. Determinism identifies each computed left fibre with `A`. This establishes coherence with arbitrary alternative derivations.
3. Check symmetry, transitivity, transport between levels, and both directions of every predicate equation. The extra evidence unfolds as an ordinary intersection using the self-return property. The checker soundness proof therefore applies to the new models too.

[Countermodels](../agda/Shared/Accessibility/Countermodels.agda) instantiates this with the actual graph program. The [base](../agda/Base/Accessibility/Independence.agda) and [Markov](../agda/Markov/Accessibility/Independence.agda) proofs exclude closed derivations of both `A type` and its negation at every level. Even assuming formation, neither membership nor nonmembership of any specified pair is forced. Take $R$ empty and then universal.

For $C$ itself, use the identity step and literal tree equality as the child relation. The constant family returning `Id Tree Nil 0` is progressive and empty. The model with initial evidence forms the node and refutes its accessibility. The [Markov proof](../agda/Markov/Accessibility/Converse.agda) constructs both interpretations using the [search plans](MARKOV.md) for Markov's rule. It carries $R$ evidence inside a plan and requests a path when following a fibre comparison. The result excludes **both** a proof and a refutation of $C$ in both checkers, constructively.

The [Haskell test](../test/TheorySpec.hs) uses [AgdaSpec](../test/AgdaSpec.hs) to compare both sides of the PX implication `C → ¬Forms₀(A)` to the generated [Agda fixture](../agda/Shared/Agreement/Accessibility.agda). Agda checks the right side against the actual looping type by definitional equality. The independence proof reasons directly about the left side. This is a comparison of specific syntax and a theorem about the transcribed checkers. General Haskell-to-Agda checker equivalence remains open.

## What the signs detect

[Signed.agda](../agda/Shared/Accessibility/Signed.agda) proves the following without excluded middle, for arbitrary lower tables. These are [raw signs](SIGNED-MEMBERSHIP.md), before the guard requiring a formed type.

| Query on `node(s,x)` | Exact condition |
| --- | --- |
| Formation | `Ready x` |
| Positive raw answer for `a,b` | `Ready x` and `Natural a b` |
| Negative raw answer for `a,b`, given a total step | Some finite route to an atom reply and `¬ Natural a b` |

A positive test must meet every key. A negative test chooses one. Totality lets us turn a negative test into an actual route, since a failed call could otherwise discharge a universal condition about possible replies. On the pure self-loop neither sign is available. In the mixed example atom keys loop and pair keys exit. The raw test rejects `Tree,Tree` but gives neither answer for `0,0`. In either example the node is unformed in the standard interpretation.

## Consequences for the design

A type code can describe an inductively generated class in the standard model even when the logic cannot use the corresponding induction principle. So obtaining an external interpretation of well-foundedness is insufficient for a lower bound on the arithmetic strength of PX. The independence sentence uses type predicates. It yields no separation of PA and PX on halting questions and no strict inequality of Busy Beaver thresholds.

One small experiment would give the particular graph builder an elimination rule. Under the hypotheses of $C$, allow induction on a formed node against a represented progressive family. At level zero this is exactly the missing implication. Permitting level-one motives would also recover the opposite direction of the internal theorem for exact enumerations. The standard model validates such induction by `Ready`. A general rule for arbitrary computed types would need to account for the dependence of family formation on the members of the domain. The two [positive inductive definitions](SIGNED-MEMBERSHIP.md) suggest separating those induction principles.

A useful next test is to formalize one arithmetic consequence of that proposed rule and ask whether base PX can already derive it by a different route. The self-loop is a regression case for the proposed semantics. It gives no reason by itself to increase the trusted kernel.

## Reproducing the comparison

Run the [example](../examples/Shared/Accessibility/nodes.px) to see the leaf and self-loop. The accessibility test group checks every new theorem for empty hypotheses and base logic and compares the generated formula with the committed Agda fixture. The replay command sends the relevant proofs through the checker written in PX.

```sh
cabal run -v0 prover-exp -- --no-markov examples/Shared/Accessibility/nodes.px
cabal test spec --test-options='--num-threads=1 -p /accessibility/'
cabal run -v0 prover-exp -- --no-markov --recheck self/check.px theories/Shared/Accessibility/exact.px
cabal run -v0 prover-exp -- --no-markov --recheck self/check.px theories/Shared/Accessibility/loop.px
cd agda
agda --safe Everything.agda
```
