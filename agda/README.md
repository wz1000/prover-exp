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
