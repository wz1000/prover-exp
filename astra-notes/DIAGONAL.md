# Naming the diagonal and choosing a Markov primitive

The [worked example](../examples/diagonal.px) uses the existing kernel. It splits the continuity argument into two PX theorems that refer to the very same program. It also derives the evaluation form of Markov's principle from a version with one argument and one designated success value.

## A run that certifies a prefix

Let `B = Nat → Nat`, take `h ∈ B → B`, `f ∈ B` and a numeral j, and suppose `h(f)(j) = a`. Write `H(x) = h(x)(j)`. We want an n such that every sequence agreeing with f on positions `0,…,n−1` gets the same answer a.

It would be tempting to measure the depth of `H(f)`. That depth has no such interpretation. In PX, h can take apart f's code. The useful depth comes from running H on a specially constructed program d.

```text
d(i) =
    if the bounded evaluator sees H(d) return a at depth i
    then (p d)(i)
    else f(i)
```

Here p is the particular [table search](../examples/continuity.px) called `selectTable(h,f,j,a)`. It tries to find a total g and a numeral m such that H(d) returns a within depth m, g agrees with f below m, and H(g) differs from a. Its trials use finite tables spliced onto prefixes of f. The test in d always finishes. The search can diverge.

**Why does a successful depth mean anything?** Suppose the test succeeds at n. Then it succeeds at every `i ≥ n`. If p were to find a counterexample g at depth m, d would agree with g everywhere. Where the test succeeds, d uses g. Where it fails, the index must be below m, so f and g agree there. Thus d would be total in this case and extensionality would give `H(g) = H(d) = a`. That contradicts the search specification. Consequently no table counterexample exists at n. The [density argument](CONTINUITY.md#what-the-search-actually-enumerates) extends this to all total g. This reasoning requires no Markov axiom.

**Why expect a successful depth?** Suppose there were none. Then d would follow f on every numeral. In that case it is a total sequence equal to f. Therefore `H(d) = a` and some finite evaluation witnesses that answer. This is a contradiction. What follows intuitionistically is `¬¬∃n. seenAt(h,d,j,a,n)`. This is where Markov enters the positive proof. Neither argument presumes that d is total unconditionally.

## What was hidden

The [original theorem](../examples/continuitycore.px) constructs p and d within its proof. Its conclusion has the form

```text
∃d. ¬¬∃n. Seen(d,n)  ∧  ∀n. Seen(d,n) → Mod(n).
```

Within a single proof we can open the existential once and retain both facts about d. The difficulty arises when we want to use **two interpretations of the proof**. The witness extractor can read a positive existence statement. The ordinary model can read the universal correctness argument. If we simply keep `∃d n. Seen(d,n)` in the first, it could give us d equal to f. Nothing identifies that d with the one in the second argument.

In [the new example](../examples/diagonal.px) the following notation expands to a finite tree determined by the four inputs.

```text
diag(h,f,j,a) = fixCode(switchStep(h,f,j,a,selectTable(h,f,j,a)))
```

For a step program s, `selfArg(s)` encodes `λx. λi. s (x x) i`. The closure `fixCode(s)` saves s and that finite program as x. Its body computes `s (x x) i` when given i. Evaluating `x x` recreates the saved closure. This supplies self-reference with no cyclic tree or extra evaluator instruction. The theorem `explicit_fixed_point` proves the two directions for successful applications.

The resulting theorems share that exact tree.

| Theorem | What it provides |
| --- | --- |
| `explicit_certificate` | Without Markov, the double negation of existence of a successful depth and the fact that every such depth is a modulus. |
| `explicit_run` | With the Markov premise, an a, an n, a run giving `H(f) = a` and a run giving `H(diag(h,f,j,a)) = a` at depth n. |
| `explicit_modulus` | Without Markov, those two runs and the typing premises imply that every competing sequence agreeing below n has the same answer. |

For a fixed h with an ordinary PX proof of membership, use that proof to discharge the higher-order premise before extraction. [`identity_runs_the_diagonal`](../examples/diagonal.px) does this for the identity. Its conclusion under `markovAtAnyDepth()` now fits [`Goal`](../agda/Markov/Results.agda). It has universal inputs, a sequence premise, a numeral premise and a positive existential conclusion. With the corresponding derivations available in Agda, `conditional` can extract the runs and ordinary soundness can interpret `explicit_modulus`. The same h, f, j and a determine the code in both.

The Haskell kernel checks this split. A checked import or reconstruction of those proofs in Agda is still needed for an end-to-end Agda result. The argument for a provably typed h does not automatically apply to every h that happens to be a member in the ordinary model.

## A concrete calculation

Let h be the identity on sequences and f the identity on naturals. At index 5 the answer is 5. The PX script checks all four statements without a Markov hypothesis.

| Check | Outcome |
| --- | --- |
| `Eval 54 Nil observe(identity,diag(identity,identity,5,5),5) 5` | Refuted |
| The same evaluation at depth 55 | Proved |
| Agreement on the first 55 entries suffices | Proved by `explicit_modulus` |
| Agreement on the first 6 entries suffices | Proved by reading index 5 directly |

The larger number measures the depth of a particular self-referential computation. It bounds the necessary prefix and need not be optimal.

## A one-argument Markov principle

PX already defines `evaluates(r,c,v)` as `∃k. Eval k r c v`. Use a fixed environment and result.

```px
define markovNil() :=
  forall c. not (not evaluates(Nil, c, Nil)) -> evaluates(Nil, c, Nil)
```

This defines a formula. It introduces no proof. Its only nonlogical predicate is `Eval`. In particular no type predicate, universe, general truth predicate or quantification over predicates is required.

Why is one result enough? The wrapper `Let c (Quote Nil)` returns `Nil` whenever c returns anything. To test for a particular v, the [acceptance wrapper](../examples/markov.px) runs c, compares its result with v, returns `Nil` on equality and loops on mismatch. Theorems `nil_from_raw` and `raw_from_nil` check both directions with the raw evaluation principle. The [other reductions](MARKOV.md#how-much-search-is-covered) connect this to numeric depths, halting and zero search for total sequences.

### Three places to put it

1. **A named hypothesis.** Derive `markovNil() → A`. This is what the example does. A front end could offer the assumption automatically and expose it on export. Proof replay, quotation and reflection can all use the current rules.
2. **A trusted logical axiom.** Add one nullary proof constructor `MarkovNil`. Its checker always produces the fixed closed theorem `⊢ markovNil()`. Ordinary universal elimination instantiates the code and implication elimination consumes the proof of double negation. The checker constructs the formula itself. It must never accept an arbitrary formula supplied as the axiom.
3. **An equivalent inference rule.** For `S(c) = ∃k. Eval k Nil c Nil`, check the step below for a well-scoped c. Match the whole premise and keep Γ.

```text
Γ ⊢ (S(c) → ⊥) → ⊥
───────────────────
Γ ⊢ S(c)
```

The last two choices have the same logical strength if c can contain free variables and Γ can contain assumptions. To recover the axiom from the rule, assume the premise at a fresh c, apply the rule, discharge the assumption and generalize. A metatheoretic operation restricted to assumption-free proofs of closed instances would not justify this derivation.

For a permanent extension I would use the fixed axiom and offer the inference rule as a derived tactic. There is no new evaluation case. In contrast to [`EvalRun`](../src/Kernel/Thm.hs), the axiom does no computation, supplies no literal depth in its proof node, and cannot determine whether a program halts. The existing elimination rule for existence lets the proof reason with a witness. Actual execution can still require unbounded search.

A primitive proof node would need a representation in the Haskell kernel and proof encoding, a matching case in [the self-checker](../self/check.px), an explicit policy for [which fragments allow it](../self/firstorder.px), and corresponding [Agda rules](../agda/Rules.agda) and [checker cases](../agda/Step.agda). To reuse the old development, translate each use back to a derivation from the fixed hypothesis and discharge it at the boundary. An internal soundness theorem for a fragment admitting the new axiom must justify its truth in the reflecting theory or retain that truth as a premise. The external consistency argument alone cannot discharge it inside PX.

Run `cabal run -v0 prover-exp -- examples/diagonal.px` to check the example.
