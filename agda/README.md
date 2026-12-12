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
| `UpperBound` | Hence that fragment is consistent with no model, and proves transfinite induction, from hypotheses that hold in a reading of the other atoms, along no order as long as ε₀. |
| `Truth` | What holds in the reading a model gives is true in it; what is true holds in it, when no implication assumes a quantified formula. |
| `Substitution`, `Derivations` | Substitutions compose; proofs of that fragment built rule by rule, with what `check` makes of them. |
| `Notations` | The notations below ε₀ as atoms of that fragment, with the equations that define them as the hypothesis. |
| `Gentzen` | From them, that fragment proves transfinite induction along the notations below each ω_k. |
| `Exact` | So the ordinal of that fragment is ε₀. |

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

## The ordinal of the fragment: ε₀

A model shows that the fragment is sound, but not how strong it is. The
modules from `Cantor` on measure it as arithmetic is measured, by the
orders along which it proves transfinite induction, and find ε₀ exactly:
it proves induction along the notations below each ω_k (ω_0 = 0,
ω_{k+1} = ω^{ω_k}), and along no order as long as ε₀. The upper bound is
the ordinal analysis of arithmetic with the ω-rule, done for trees
(`Cantor` to `UpperBound`); the lower bound is Gentzen's proof, made in
the fragment (`Notations`, `Gentzen`); `Truth` reads the orders as true,
and `Exact` puts the two together.

### The upper bound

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
tree. A reading says when an atom counts as false and when its negation
does; a `Base p₀` is one that never counts an atom both ways and says
nothing of `p₀`. A closed formula `Holds-in` a reading when its negation
can be refuted in it: equations as they are, atoms as the reading has
them, the connectives and quantifiers as Tarski said, and an implication
when what it assumes is refuted or what it concludes holds. The order is
`u ≺ t` when `Prec ⟨ u , t ⟩` holds in the base (`order-reads`).
`Out nobody β s` says that from `s` there are steps down in this order
to every rank below β: that the rank of `s` is at least β.

```agda
ti-bounded-under   : first-order π ≡ true → check π ≡ just ([] ⊦ Imp Hyp (TI Prec p₀))
                   → Σ[ α ∈ O ] ∀ η → Holds-in (base ι₀) (close η Hyp)
                     → ∀ s → ¬ Bounded.Out p₀ ι₀ (form (↑ (↑ ⟪ η ⟫)) Prec) nobody (ω^⟨ α ⟩) s
not-along-ε₀-under : first-order π ≡ true → check π ≡ just ([] ⊦ Imp Hyp (TI Prec p₀))
                   → ∀ η → Holds-in (base ι₀) (close η Hyp)
                   → (f : O → Tree) → ¬ (∀ {β γ} → β < γ → Holds-in (base ι₀) (close η (Prec ⟨ f β , f γ ⟩)))
```

So if the fragment proves transfinite induction along an order, from a
hypothesis that holds in the base, every tree has rank below ω^α in it,
for the α below ε₀ that cut elimination gives the proof; and no order
into which the ordinals below ε₀ can be laid in order has it proved.
(`ti-bounded-from` and `not-along-ε₀-from` take the hypotheses of the
sequent instead; with none, and with no atom false, they are
`ti-bounded` and `not-along-ε₀`.) The proof reads `p₀`, in a derivation
of height α, as false of the trees out of reach in ω^α steps down from
those the derivation has so far assumed, and the other atoms as the base
has them, and shows by induction on the cut-free derivation that the
formulas of the sequent other than the negated progressiveness cannot
all be refuted. Where progressiveness is used on a tree, at a premise of
height β, the tree is within reach in ω^β ⊕ 𝟙, and assuming it costs ω^β
more; that stays below ω^α.

### Holding and truth

A model of the predicates, as `Semantics` takes one, with some of the
predicates decided, gives a reading (`Truth.Model`): an atom of a
predicate decided is false when it does not hold, its negation when it
does, and the other atoms are not read. Then what holds is true, and
what is true holds when it is `ruled`: its atoms are all of predicates
decided, and what each implication assumes has no quantifier, so that
whether it is true can be told.

```agda
holds-is-true : ∀ η p → Holds-in model (close η p) → ⟦ p ⟧ (env η)
true-is-held  : ∀ η p → ruled decided p ≡ true → ⟦ p ⟧ (env η) → Holds-in model (close η p)
```

So the boundedness theorem is about truth, for ruled orders and
hypotheses: `not-along-ε₀-true` in a model with `p₀` not decided, and,
with no hypothesis, `not-along-ε₀-true-bare` in the truth of
`FirstOrder`, where no predicate holds, every predicate but `p₀` being
decided.

### The lower bound

The fragment has no recursion on trees but induction, and no function
symbols, so it cannot define the order on notations; the order comes in
as predicate atoms, with the equations that define it as a hypothesis
(`Notations`). The notations are those of `theories/ordinals.px`: the
list of the exponents of a Cantor normal form, from the greatest down,
each again a notation; of two, the lesser has the lesser exponent where
they first differ, or is continued by the other. One thing differs: the
list is built from its end, `b ∙ a` being `b` with `a` put after it, so
that `b ∙ a` is b + ω^a and Gentzen's jump b ↦ b + ω^a is pairing. With
the list built from the front, as the kernel's programs build it, the
jump would need an atom for appending and lemmas about it. There are
three atoms, all binary so that `Semantics` can read them: `N x` (x is a
notation), `L x y` (x is below y), and `E p x` (x is p with exponents
put after it). `Hyp` is the conjunction of their equations, each split
into implications whose premises have no quantifier: what a notation
is, `N (b ∙ a)` when b and a are and a is no greater than the last
exponent of b; nothing below an atom, and below `b ∙ a` what is below b,
b, and what continues b with an exponent below a; what continues p is
p and what continues it with one more exponent. They fix the three
relations on all trees, by recursion on the last argument. `Below k` is
the order of the notations below ω_k: `N x ∧ N y ∧ L x y ∧ L y ω_k`.

Gentzen's proof (`Gentzen`) is that of `theories/induction.px`, made of
formulas instead of types. From the equations, by induction on trees,
the order is transitive. The jump of a formula X of one variable says
of a: for every b, if X holds below b, it holds below b ∙ a. If X is
progressive, so is its jump, by an induction along what continues b ∙ c
for c below a. If every progressive formula holds below ω_k, then the
jump of X holds below ω_k and so at ω_k, and X holds below ω_{k+1}. The
formulas grow with k: the proof for k is made by recursion on k, with
the jump of X for X. The proofs are built rule by rule
(`Derivations`), each rule with what `check` makes of it, so they are
accepted by the checker as it is.

```agda
lower-bound : ∀ k p₀ → Σ[ π ∈ Proof ] first-order π ≡ true × check π ≡ just ([] ⊦ Imp Hyp (TI (Below k) p₀))
```

### Exact

In the notations themselves (`Exact`), the three atoms are read by
programs on trees, which decide them; the equations are true there
(`hyp-true`), and the notation of an ordinal below ε₀ (`ν`, from its
Cantor normal form) is a notation, in order. So the ordinals below ω_k
are laid in order along `Below k`, those below ε₀ along the whole order
`Notation-order`, and:

```agda
exact :
  (∀ k p₀ → Σ[ π ∈ Proof ] first-order π ≡ true × check π ≡ just ([] ⊦ Imp Hyp (TI (Below k) p₀)))
  × (∀ k η {β γ} → β < γ → γ < ω-tower k → ⟦ Below k ⟨ ν β , ν γ ⟩ ⟧ η)
  × (∀ Prec p₀ → order-atom p₀ ≡ false → ruled order-atom Prec ≡ true
     → ∀ π → first-order π ≡ true → check π ≡ just ([] ⊦ Imp Hyp (TI Prec p₀))
     → ∀ η (f : O → Tree) → ¬ (∀ {β γ} → β < γ → ⟦ Prec ⟨ f β , f γ ⟩ ⟧ (Std.env η)))
not-the-whole :
  ∀ p₀ → order-atom p₀ ≡ false → ∀ π → first-order π ≡ true
  → ¬ (check π ≡ just ([] ⊦ Imp Hyp (TI Notation-order p₀)))
```

The fragment proves, from the equations, induction along orders as long
as each ω_k, and along none as long as ε₀.

What this does not say:

- It is about the fragment only. Its formulas speak of trees through
  equations and pairing; the predicates are atoms with no meaning but
  what a hypothesis says of them. The orders the kernel's own notations
  use are defined by programs and types, through rules outside the
  fragment, and nothing here is about them or about the whole logic.
- The orders are those of the formulation: formulas over the three
  atoms, with the equations as the hypothesis of the implication proved.
  The upper bound with truth is for ruled formulas only, read in the
  model `Exact` gives, or in any model `Truth.Model` is given where the
  hypothesis is true; that every model of the equations reads the atoms
  as `Exact` does is not proved. For other formulas it is stated with
  `Holds-in`, which for an implication asks for more than truth.
- `p₀` must not be one of the three atoms of the order for the upper
  bound; the lower bound holds for any.
- There is a proof for each k, not one proof for all k.
- That nothing longer than ω_k can be laid along `Below k` is not
  proved; it is not needed for the bound to be exact.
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
