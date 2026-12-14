# Evaluation, equality and truth

[Language guide](../README.md) · [Self-soundness and incompleteness](METATHEORY.md) · [A smaller semantics](REFLECTION.md)

Take a closure `f`. There are three quite different questions we can ask about it.

1. What happens if we run it on this argument?
2. Does it represent the same mathematical function as another closure `g`?
3. Can a program construct a proposition saying that `f` and `g` agree, even if it cannot decide whether they do?

The first leads to `Eval`, the second to partial equivalence relations, and the third to the construction used to reason about the previous level.

## Reading Eval

`Eval k t c v` means that **code `c` in environment `t` evaluates to the value `v` within application depth `k`**. All four arguments are trees. This is a relation in the logic. The environment is a list, with the most recent binding at index zero.

```text
Eval 0 Nil    (Quote A)                      A
Eval 0 [A, B] (Var 1)                        B
Eval 0 [A, B] (Pair (Var 0) (Var 1))         (A :: B)
Eval 0 Nil    (Lam (Quote Nil) (Var 0))      (Clo Nil (Var 0))
Eval 1 Nil    (App (Lam (Quote Nil) (Var 0)) (Quote A)) A
```

Read the last line by following the three premises of the application rule.

```text
Eval k t        f    (Clo saved body)
Eval k t        a    u
Eval k (u :: saved) body v
──────────────────────────────────────
Eval (S :: k) t (App f a) v
```

The lambda constructs a closure with no saved variables. The argument gives `A`. Now `Var 0` runs in `[A]` and gives `A`. Each premise works at depth zero. The conclusion therefore works at one, and [depth weakening](../theories/Shared/Evaluation/depth.px) gives it at any larger numeral too. The implementation uses a separate expendable step budget. One depth unit can cover a lot of work.

Why put a depth in the logic? The body of the function being applied comes from a value. It can be larger than the original application, or send us back to the same computation. A recursive equation for an unbounded relation might reduce in a looping case to `R ↔ R`. That equation alone cannot exclude a spurious successful evaluation. The actual [eleven clauses](../src/Kernel/Definition.hs) force each application to spend a leading `S`. Structural induction on the bound, code and variable index supplies a way to reason about runs even though the kernel offers no general induction principle for defined predicates. [Self-application](../theories/Shared/Computability/computability.px) is the smallest example.

We recover ordinary unbounded questions by hiding the bound.

```text
evaluates(t,c,v)  ≡ ∃ k.   Eval k t c v
halts(c)          ≡ ∃ k v. Eval k Nil c v
applies(f,x,y)    ≡ ∃ k.   Eval k Nil (App (Quote f) (Quote x)) y
```

The quotes matter because `f` and `x` are already values. A stuck term and an infinite computation both fail to produce a value. An exhausted budget tells us only about that attempt. [The depth decision procedure](../theories/Shared/Evaluation/deciding.px) and [the counted self-interpreter](../theories/Shared/Evaluation/interpreter.px) answer different questions.

## How a relation can be a type

A **partial equivalence relation**, or PER, is a symmetric and transitive relation on the underlying trees. Reflexivity is required only on its domain. For a relation `R` take the domain to be the trees `x` for which `R(x,x)` holds. If `R(x,y)`, symmetry gives `R(y,x)` and transitivity gives both `R(x,x)` and `R(y,y)`. So a single relation supplies membership and equality on members.

The two kernel judgments are

```text
Tₙ(A,B)    means    A = B type at n
Mₙ(A,x,y)  means    x = y in A at n
```

`Tₙ(A,A)` is typehood. `Mₙ(A,x,x)` is membership. For a well-formed type `A` the model gives a PER `Mₙ(A,–,–)`. Equality of types entails agreement of their member relations in the model. The rules for type equality also inspect the constructors and their components. Merely observing that two relations have the same extension does not give a general type equality rule.

| Expression | Reading |
| --- | --- |
| `Hello = Hello` | Literal equality of trees |
| `Hello = Hello in Tree at 0` | True because `Tree` relates each tree to itself |
| `Hello = Hello in Nat at 0` | False because `Hello` is outside the numeral domain |
| `3 = 3 in Nat at 0` | True because both sides are the same numeral |

For functions with fixed codomain the important part of the definition, given formation, is

```text
Mₙ(A → B, f, g)  ↔
  ∀ x y. Mₙ(A,x,y) →
    ∃ u v. applies(f,x,u) ∧ applies(g,y,v) ∧ Mₙ(B,u,v)
```

Here the arrow abbreviates `Pi A (const B)`. For a dependent function space, compute the output type by applying the family to `x`. Even when `f = g` literally, the right hand side asks for totality on the domain and preservation of the input relation. A program that loops at zero cannot be a member of `Nat → Nat`.

The [actual example](../theories/Shared/Types/types.px) is

```text
def identity = fun x -> x
def rebuild = fun x -> case x of { 0 -> 0 ; S :: k -> S :: k }
```

PX proves that these closures are distinct trees and equal as functions on naturals. The input `Hello` separates them operationally. The first returns it and the second has no matching branch. The type never requires the second program to handle that input.

Now consider the observer `fun h -> h == identity`. It separates the two closures even without applying them. It is a perfectly usable tree program. It fails the extensionality obligation for a function from `Nat → Nat` into a discrete Boolean type. This is how inspectable implementations and extensional mathematics can coexist. It also explains why an optimizer needs a precise claim about what it preserves. Reordering captured variables can preserve application behaviour while changing the tree returned by a lambda.

### What is proved at which layer?

[`Types.agda`](../agda/Shared/Semantics/Types.agda) constructs type evidence and its member relation together. To see why, try defining `Pi D F` by recursion on its syntax. The computed fibre `F(x)` need not be a subtree. And the member relation of `D` occurs in the antecedent of an implication. A definition by ordinary positive inductive clauses runs into this negative occurrence. The model uses induction-recursion, then supplies the evidence changes needed when different derivations establish typehood of the same code.

There is also a [classical construction by two positive definitions per level](SIGNED-MEMBERSHIP.md). First record separate positive and negative answers to raw membership questions. Then define formation with those answers fixed. A proof on paper shows that the answers are exhaustive on formed codes.

[`members.px`](../theories/Shared/Types/members.px) proves specific PER laws and closure results under explicit hypotheses. For example, `steady` supplies a way to move membership between fibres at related arguments. Agda proves the general semantic transport. A kernel proof using that transport still needs its own derivation or an explicit premise. This distinction also matters for [the proposed stability rule](BOOTSTRAP.md#2-remove-the-premise-guard-locally-or-shrink-it-for-arbitrary-inputs).

## How a type can be a proposition

Write `Standsₙ(P)` for `Mₙ(P,Refl,Refl)`. A proposition code is a type for which any related pair implies `Standsₙ(P)`. The definition does not require all witnesses to be literally identical. It ensures that any proof of inhabitation can be used to get the same distinguished witness.

Take `Isect P (const Q)`. The same pair of values must lie in the result fibre at every related pair of arguments. No argument is passed to those values. At level zero this yields, for well-formed propositions,

```text
Stands₀(Isect P (const Q)) ↔ (Stands₀(P) → Stands₀(Q))
```

In the forward direction instantiate the intersection at `Refl, Refl` in `P`. In the reverse direction every related input pair in `P` yields `Stands₀(P)` by canonicity, so the implication supplies `Refl` in `Q`. At higher levels the `lower` branch complicates this proof. [`stability.px`](../examples/Shared/Types/stability.px) checks two ways to handle it at the first successor.

A pair in `Sigma Tree F` exposes a particular witness. A surrounding `Set trivial (const (Sigma Tree F))` keeps only the fact that a witness exists. This is the translation of existential quantification. The other connectives follow the same strategy of returning a type with a canonical assertion. See [propositions](../theories/Shared/Types/propositions.px) and [the truth laws](../theories/Shared/Truth/tarski.px).

A program can construct this code without finding the witness, deciding the quantified formula or determining whether the type has a member. That separation is the central point of the truth construction.

## Crossing a level

Suppose `C` is an arbitrary tree. We want a proposition one level up expressing that `C` is an inhabited type below. The new proposition must be well formed even if `C` is garbage. Otherwise the implication “if `C` is inhabited then …” would itself risk being ill formed just when its premise fails.

Here is the idea behind [`holdingLow`](../self/meaning.px), using a constant family for readability. Let `A` and `B` be different atoms.

```text
E  = Isect (Id Tree A B) (const Tree)
D  = Set E (const C)
L  = Id D A A
R  = Id D B A
P  = Id (U n) L R
```

1. The domain of `E` is empty. The intersection therefore relates every pair of trees, including `A,B`.
2. The subset `D` asks for a witness in `C`. A related pair in `D` supplies that witness. With a well-formed inhabited `C` we can relate `A,B` in `D`.
3. When comparing the two inner identities, the kernel permits corresponding endpoints to be related in the ambient type or literally equal. The first endpoints `A,B` are distinct. Their comparison forces membership in `D`, and the second endpoints `A,A` match literally.
4. The outer identity is a type because `U n` is a type at `n+1` and each endpoint can be compared with itself literally. Membership of `Refl` in it requires equality of `L,R` as types at `n`. This recovers the assertion from step 3.

The [general checked version](../theories/Shared/Reflection/lifted.px) uses a program and an argument. At the first successor its two directions say

```text
Stands₁(holdsLow(f,a)) ↔
  ∃ t w. applies(f,a,t) ∧ T₀(t,t) ∧ M₀(t,w,w)
```

A constant function gives the special case above. For a lower membership assertion choose `C = Id t x y`. For equality of lower types the shorter `Id (U n) x y` already suffices. The awkward construction is needed to **present a potentially failing lower assertion as an unconditionally well-formed upper proposition**. That is a concrete target for [a smaller interface](REFLECTION.md#first-experiment-with-a-derived-operation).
