# Three facts about possible simplifications

These are external theorems. The first uses just evaluation, the second uses
the model of types, and the last works for any predicates closed under four
specified introductions. None changes what the checker accepts.

```agda
{-# OPTIONS --safe #-}
module Shared.Semantics.Boundaries where

open import Data.Integer using (+_)
open import Data.Nat using (ℕ; suc; _<_; _≤′_; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (≤⇒≤′)
open import Data.Product using (_×_; _,_)
open import Data.String using (String)
open import Shared.Kernel.Syntax as Syntax using (Tree; atom; _∙_; TUniverse; numeral)
open import Shared.Evaluation.Evaluation as Evaluation using (Evalᵣ; var-here; var-there; quote′; pair; lam;
                              app; let′; split-pair; split-atom; eq-same; eq-different)
open import Shared.Semantics.Model as Model using (Typeᴹ; Memberᴹ)
open import Shared.Semantics.Types as Types using (module OfLevel; module Next)
```

## Where the atoms come from

Pick any property of atom names. If it holds throughout the environment
and code, and of the tag `Clo`, it holds throughout the result. A lambda
can introduce `Clo` even if its text never mentions that tag. Its final
`Nil` already occurs in the instruction. Application runs code obtained
from a value, so we need the property of *all* leaves of the result.

```agda
module Support (P : String → Set) (clo : P "Clo") where
  Only : Tree → Set
  Only (atom s) = P s
  Only (l ∙ r) = Only l × Only r

  preserves : ∀ {k r c v} → Evalᵣ k r c v → Only r → Only c → Only v
  preserves var-here (u , _) _ = u
  preserves (var-there p) (_ , r) (tag , (_ , i) , end) =
    preserves p r (tag , i , end)
  preserves quote′ _ (_ , v , _) = v
  preserves (pair p q) r (_ , a , b , _) = preserves p r a , preserves q r b
  preserves (lam p) r (_ , e , b , end) = clo , preserves p r e , b , end
  preserves (app p q body) r (_ , f , a , _) with preserves p r f
  ... | _ , s , b , _ = preserves body (preserves q r a , s) b
  preserves (let′ p q) r (_ , a , b , _) = preserves q (preserves p r a , r) b
  preserves (split-pair p q) r (_ , s , a , _ , _) with preserves p r s
  ... | x , y = preserves q (x , y , r) a
  preserves (split-atom _ _ q) r (_ , _ , _ , b , _) = preserves q r b
  preserves (eq-same _ _ p) r (_ , _ , _ , t , _ , _) = preserves p r t
  preserves (eq-different _ _ _ p) r (_ , _ , _ , _ , e , _) = preserves p r e
```

Take `P` to be membership in the finite set of names in the input,
the code and `Clo`. Even varying a unary counter only adds `S` and `Z`.
This explains why a search driven by such a counter cannot enumerate
all raw proofs over arbitrary strings. An external Haskell program can
construct new strings. It has operations the object language lacks.

## Moving membership down one level

The hypothesis that `A` is already a type at the lower level matters.
A high membership witness may use a different derivation of typehood.
First use `uv` to switch to the lift of the given one. Only then does
`lift-el⁻` apply.

```agda
stable : ∀ n {A x y} → Typeᴹ (+ n) A A → Memberᴹ (+ suc n) A x y → Memberᴹ (+ n) A x y
stable n p (q , e) =
  p , Next.lift-el⁻ n p (OfLevel.uv (suc n) q (Next.lift n p) e)
```

[The internal example](../../../examples/Shared/Types/stability.px) uses the instance at zero
as a *local condition on the premise* of an implication. Model validity
does not produce a kernel derivation of the general principle. In
particular this proof supplies no bounds on heights or cuts for the
staged derivations required by [`Raising`](../../Base/Levels/LevelKernel.agda).

## How many universe introductions are needed?

Write `T n A B` for equality of types and `M n A x y` for equality of
members. Assume cumulativity and the two introduction rules for the
single newest universe at each successor. We can recover both introductions
for every older universe by induction on the distance.

```agda
module Universes
  (T : ℕ → Tree → Tree → Set)
  (M : ℕ → Tree → Tree → Tree → Set)
  (upT : ∀ n {A B} → T n A B → T (suc n) A B)
  (upM : ∀ n {A x y} → M n A x y → M (suc n) A x y)
  (newT : ∀ i → T (suc i) (TUniverse (numeral i)) (TUniverse (numeral i)))
  (newM : ∀ i {A B} → T i A B → M (suc i) (TUniverse (numeral i)) A B)
  where

  Both : ℕ → ℕ → Set
  Both i n = T n (TUniverse (numeral i)) (TUniverse (numeral i))
           × (∀ {A B} → T i A B → M n (TUniverse (numeral i)) A B)

  climb : ∀ {i n} → suc i ≤′ n → Both i n
  climb {i} ≤′-refl = newT i , newM i
  climb {i} {suc n} (≤′-step le) with climb {i} le
  ... | t , m = upT n t , λ e → upM n (m e)

  inherited : ∀ {i n} → i < n → Both i n
  inherited {i} lt = climb {i} (≤⇒≤′ lt)
```

For the converse direction of an unfolding equation, an old universe
disjunct at level `n + 1` with `i < n` can therefore be replaced by the
`lower` disjunct using `inherited` at `n`. The remaining disjuncts are
unchanged. This is an argument about the equations. The formula trees
themselves change when a disjunct disappears. A translation of proof
objects or compatibility with old files is a separate obligation.
