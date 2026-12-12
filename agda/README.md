# The kernel's logic is sound, proved in Agda

`Consistency.agda` ends in these theorems about the checker of
`src/Kernel/Thm.hs`:

```agda
checked     : check π ≡ just (g ⊦ p) → Valid g p    -- what an accepted proof proves holds wherever its hypotheses do
never-false : check π ≡ just ([] ⊦ Bot) → ⊥         -- no proof of what is false is accepted

sound       : g ⊢ p → Valid g p                     -- the same, of the rules as a relation
consistent  : [] ⊢ Bot → ⊥
distinct    : [] ⊢ EqType l TNat TTree → ⊥
```

Nothing is postulated, and every module is checked with `--safe`.

## Checking it

With Agda 2.8.0 and its standard library 2.4:

```
cd agda && agda Everything.agda
```

## How it goes

| Module | What is in it |
| --- | --- |
| `Names`, `Syntax`, `Equality` | Trees, terms, formulas and substitution: `Kernel.Tree`, `Kernel.Code`, `Kernel.Formula`. |
| `Definition` | The clauses of the three predicates and `unfold`: `Kernel.Definition`. |
| `Evaluator` | `eval`: `Kernel.Eval`. |
| `Step` | `step` and `check`, as the functions they are: `Kernel.Thm`. What they accept is derivable. |
| `Rules` | `g ⊢ p`: derivable, with one way of deriving for each case in which `step` gives a sequent. |
| `Semantics` | What a formula means, given a relation for each predicate; what substitution means. |
| `Soundness` | One lemma for each rule: it takes sequents that hold to one that holds. Those of a predicate and of running a program ask that each predicate be a fixed point of its clauses and that the evaluator return evaluations; the others ask nothing of the predicates. |
| `Evaluation`, `Evaluates` | Evaluation as the least relation closed under its clauses; it is deterministic, the evaluator is sound for it, and it is a fixed point. |
| `Types` | The model of the type predicates, and that it is made of partial equivalence relations. |
| `Model`, `Typing` | The two type predicates are fixed points of their clauses in the model. |
| `Consistency` | The theorems. |
| `Agreement` | The definitions held to the kernel's, by computing. |
| `Examples` | A few of the kernel's own test derivations, made with these rules. |
| `Passed`, `Plain` | The rules of the connectives and of equality prove nothing false, with no model: by a truth that is a program. |
| `FirstOrder` | The rules of the connectives, the quantifiers, equality and induction prove only what is true, with no model of the predicates: by truth as a recursion on the formula. |
| `Cantor` | The ordinals below ε₀ in Cantor normal form: an order that can be decided and is well-founded, addition, and powers of ω. |
| `Tait` | Infinitary derivations of closed formulas, with the ω-rule, a bound on the height and one on the rank of the cuts; weakening and inversion. |
| `Closing` | A formula with a tree put for each name, as a closed formula of the calculus; this commutes with substitution. |
| `Embedding` | Every proof of that fragment is an infinitary derivation, below ω². |
| `CutElimination` | The cuts of an infinitary derivation can be eliminated, below ε₀. |
| `UpperBound` | Hence that fragment is consistent with no model, and proves transfinite induction along no order as long as ε₀. |

The clauses of the type predicates are not an inductive definition:
a family of types is asked for at the members of its domain, so
membership occurs to the left of an implication. The model is built
level by level instead, and at each level the ways for two trees to be
the same type are defined together with the relation each gives its
members, by induction-recursion. The clauses then hold only because
those relations are symmetric and transitive, and membership depends
only on the type; proving that is most of `Types`.

`Plain` is apart from this. For proofs that use only the rules of the
connectives and of equality, whether a formula holds can be computed,
and consistency is by induction on the proof with nothing stronger than
that. It is the argument the language makes about its own checker in
`theories/consistency.px`, here made about this one, and it is the
first step of proving consistency fragment by fragment, each with a
definition of truth for its formulas (S. Artemov, "Provability of
Consistency", arXiv:2611.31591). `Step.Using` is the induction it goes
by: over the proofs the checker accepts that are made with some of the
rules only.

`FirstOrder` is the next step, and the counterpart of
`theories/firstorder.px`: all the rules but those of a predicate and of
running a program. With quantifiers truth is no longer a program, but
it is still a recursion on the formula, with every predicate read as
holding of nothing; so this fragment too is sound without the model of
the types, which is the only part of the development that needs
induction-recursion.

```agda
first-order-true       : first-order π ≡ true → check π ≡ just ([] ⊦ p) → ∀ η → ⟦ p ⟧ η
first-order-consistent : first-order π ≡ true → check π ≡ just ([] ⊦ Bot) → ⊥
```

## An upper bound: ε₀

A model shows that the fragment is sound, but not how strong it is. The
modules from `Cantor` to `UpperBound` measure it by the ordinal analysis
of arithmetic with the ω-rule, done for trees: the fragment proves
nothing that needs induction as long as ε₀.

The ordinals are the terms ω^ a + b in Cantor normal form (`Cantor`),
compared by exponent first; the order can be decided, and it is
well-founded on the terms in normal form. Ordinary addition `_⊕_` is
enough: it is strictly increasing on the right, and a sum of two
ordinals below a power of ω stays below it.

The calculus (`Tait`) is classical and one-sided: a sequent is a list of
closed formulas in negation normal form, read as their disjunction. An
equation between closed trees is an axiom when it is true; a predicate
atom is an axiom only together with its negation. A universal formula
is proved by proving each of its instances, one for every tree. A
derivation `⊢[ α ∣ ρ ] Γ` has height below α and every cut formula of
rank below ρ. A classical bound is a bound for the intuitionistic
fragment too.

A proof of the fragment proves a sequent of the logic; with a tree put
for each name (`Closing`), the formula it proves and the negations of
its hypotheses are a closed sequent, and that has a derivation
(`Embedding`). Generalising, eliminating an existential and induction
become the ω-rule: the instance of induction at a tree is proved by
cuts at a height that grows with the depth of the tree, so the height
stays below ω². The height and the rank of the cuts depend on the
proof, not on the trees.

Cut elimination (`CutElimination`) is the usual one: a cut on a
formula of the greatest rank is replaced by cuts on its parts, by
inverting the side where it is a conjunction or a universal and following
the other side up to where its dual was introduced; every such cut goes
at once, raising the height from α to ω^α. From rank ρ the height is a
tower of ρ ω's on the first height.

```agda
embedding          : first-order π ≡ true → check π ≡ just (g ⊦ p)
                   → Σ[ h ∈ O ] h < ω² × Σ[ ρ ∈ ℕ ] (∀ η → ⊢[ h ∣ ρ ] close η p ∷ negs η g)
cut-free           : ⊢[ α ∣ ρ ] Γ → ⊢[ tower ρ α ∣ 0 ] Γ
cut-free-embedding : first-order π ≡ true → check π ≡ just (g ⊦ p)
                   → Σ[ h ∈ O ] h < ω² × Σ[ ρ ∈ ℕ ] (∀ η → ⊢[ tower ρ h ∣ 0 ] close η p ∷ negs η g)
```

Two things follow (`UpperBound`). No rule applies to a false equation
alone, so with no cut falsity has no derivation, and the fragment is
consistent: this uses no model, only that the cuts go.

```agda
consistent : first-order π ≡ true → check π ≡ just ([] ⊦ Bot) → ⊥
```

The second is the boundedness theorem. Let `Prec` be a formula of two
bound variables and `p₀` a predicate; `TI Prec p₀` says that if `p₀`
holds of a tree whenever it holds of every tree below it, the nearer
bound variable of `Prec` being below the other, then it holds of every
tree. A closed formula `Holds` when its negation can be refuted with no
atom counted false: equations as they are, atoms never, the connectives
and quantifiers as Tarski said, and an implication when what it assumes
is refuted or what it concludes holds. The order is `u ≺ t` when
`Prec ⟨ u , t ⟩` holds (`order-reads`). `Out nobody β s` says that from
`s` there are steps down in this order to every rank below β: that the
rank of `s` is at least β.

```agda
ti-bounded   : first-order π ≡ true → check π ≡ just ([] ⊦ TI Prec p₀)
             → Σ[ α ∈ O ] ∀ η s → ¬ Bounded.Out p₀ (form (↑ (↑ ⟪ η ⟫)) Prec) nobody (ω^⟨ α ⟩) s
not-along-ε₀ : first-order π ≡ true → check π ≡ just ([] ⊦ TI Prec p₀)
             → ∀ η (f : O → Tree) → ¬ (∀ {β γ} → β < γ → Holds (close η (Prec ⟨ f β , f γ ⟩)))
```

So if the fragment proves transfinite induction along an order, every
tree has rank below ω^α in it, for the α below ε₀ that cut elimination
gives the proof; and no order into which the ordinals below ε₀ can be
laid in order has it proved. The proof reads the atom, in a derivation
of height α, as false of the trees out of reach in ω^α steps down from
those the derivation has so far assumed, and shows by induction on the
cut-free derivation that the formulas of the sequent other than the
negated progressiveness cannot all be refuted. Where progressiveness is
used on a tree, at a premise of height β, the tree is within reach in
ω^β ⊕ 𝟙, and assuming it costs ω^β more; that stays below ω^α.

What this does not say:

- It is about the fragment only. Its formulas speak of trees through
  equations and pairing; the predicates are atoms with no meaning. The
  orders the kernel's own notations use are defined by programs and
  types, through rules outside the fragment, and the bound says nothing
  about them or about the whole logic.
- The order is the one a formula of the fragment defines, read as it
  holds outright in the calculus. That this is its truth in the sense
  of `FirstOrder` is not proved; for an implication it asks for more.
- There is no lower bound here, and no claim that ε₀ is reached.
- The bound on the rank is `¬ Out`, a negation: that no tree has a
  descent as long as ω^α. It is not a function from the trees to the
  ordinals.

## What it rests on

**Agda.** The proof is in Agda's type theory with induction-recursion,
which is far stronger than the logic it is about.

**The Agda being the kernel.** `Step`, `Definition`, `Evaluator` and
`Syntax` are the Haskell written again by hand, to be read side by side
with it. They differ where it does not matter to what is accepted:

- Hypotheses are a list here and a set there.
- Binders carry no hints.
- A clause's placeholders are names of their own kind here; there they
  are the names `$0`, `$1`, ...
- The evaluator is bounded in how deep it nests as well as in its
  steps, by the same number, which is what lets Agda accept it. A step
  is spent on the way into each nesting, so the bound is never met
  first.
- A level is any integer here and an `Int` there, and the two part at
  the least `Int`. A level under the lowest has no universes below it;
  but at the least `Int` the kernel's `n - 1` wraps around, and it has
  a clause for each of some 2⁶³ universes. That level is not covered.

`Agreement.agda` closes part of this gap by computing. It is written by
the kernel's tests (`test/AgdaSpec.hs`) from what the kernel returns,
and Agda checks that its own definitions return the same:

- each predicate unfolded, at a level with the clauses for universes
  and for the level below and at one without;
- the evaluator on some programs, with just enough steps and with one
  too few;
- the checker on some proofs: ones it accepts, with every rule among
  them, and ones it refuses, for every way it has of refusing.

The tests fail if the file is not what they would write;
`ACCEPT=1 cabal test` writes it again. Beyond these instances the copy
is compared by reading.

**The Haskell doing what it says.** Nothing here is about the code
that runs: that sets of formulas, equality of trees held whole, and
the rest of the kernel compute what their definitions say is assumed.
What is outside the kernel needs no trust, since a theorem is only
made by `step`.
