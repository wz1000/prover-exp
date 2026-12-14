# One universe clause per successor

This compares **the formulas generated from the tables**. Assume only
the folding direction at the previous level, for these same arguments
and this assignment. The shortened formula then has the same meaning
as the kernel's formula. The interpretation of the predicates is a parameter.

```agda
{-# OPTIONS --safe #-}
module Shared.Semantics.Successor where

open import Data.Integer using (ℤ; +_)
open import Data.List using (List; []; _∷_; _++_; applyUpTo)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Any.Properties using (++⁺ˡ; ++⁺ʳ; ++⁻; applyUpTo⁺; applyUpTo⁻)
open import Data.Nat using (ℕ; suc)
open import Data.Nat.Properties using (m<1+n⇒m<n∨m≡n; n<1+n)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl)

open import Shared.Kernel.Definition as Definition
open import Shared.Kernel.Syntax as Syntax

shortTypes shortMembers : ℕ → List Clause
shortTypes n = typeFormers (+ suc n) ++ universeType n ∷ lowerTypes (+ suc n)
shortMembers n = memberFormers (+ suc n) ++ universeMember n ∷ lowerMembers (+ suc n)

module Compare (E : Tree → Tree → Tree → Tree → Set)
               (T : ℤ → Tree → Tree → Set)
               (M : ℤ → Tree → Tree → Tree → Set) where
  open import Shared.Semantics.Semantics E T M
  open import Shared.Semantics.Unfolding E T M

  private
    shorten :
      ∀ n common u lower args η
      → let ρ = fill (⟦ args ⟧ˢ η) η in
        (Some (applyUpTo u n) ρ → Some lower ρ)
      → ⟦ table (common ++ applyUpTo u (suc n) ++ lower) args ⟧ η
        ↔ ⟦ table (common ++ u n ∷ lower) args ⟧ η
    shorten n common u lower args η down =
      (λ h → proj₂ short (forward (proj₁ full h))) ,
      (λ h → proj₂ full (backward (proj₁ short h)))
      where
        ρ = fill (⟦ args ⟧ˢ η) η
        us = applyUpTo u (suc n)
        full = table-sem (common ++ us ++ lower) args η
        short = table-sem (common ++ u n ∷ lower) args η

        forward : Some (common ++ us ++ lower) ρ → Some (common ++ u n ∷ lower) ρ
        forward h with ++⁻ common h
        ... | inj₁ c = ++⁺ˡ c
        ... | inj₂ r with ++⁻ us r
        ... | inj₂ l = ++⁺ʳ common (there l)
        ... | inj₁ a with applyUpTo⁻ u a
        ... | i , lt , v with m<1+n⇒m<n∨m≡n lt
        ... | inj₂ refl = ++⁺ʳ common (here v)
        ... | inj₁ old = ++⁺ʳ common (there (down (applyUpTo⁺ u v old)))

        backward : Some (common ++ u n ∷ lower) ρ → Some (common ++ us ++ lower) ρ
        backward h with ++⁻ common h
        ... | inj₁ c = ++⁺ˡ c
        ... | inj₂ (there l) = ++⁺ʳ common (++⁺ʳ us l)
        ... | inj₂ (here v) = ++⁺ʳ common (++⁺ˡ {xs = us} (applyUpTo⁺ u v (n<1+n n)))
```

An older universe disjunct has exactly the same syntax in the previous
table. Insert it there, fold that table and supply the result to `lower`.

```agda
  types :
    ∀ n η s t
    → let args = s ∷ t ∷ []
          prev = SameType (+ n)
      in (⟦ unfold prev args ⟧ η → ⟦ Atomic prev args ⟧ η)
       → ⟦ unfold (SameType (+ suc n)) args ⟧ η ↔ ⟦ table (shortTypes n) args ⟧ η
  types n η s t fold =
    shorten n (typeFormers (+ suc n)) universeType (lowerTypes (+ suc n)) (s ∷ t ∷ []) η
      λ old → here (_ , _ , refl , refl , fold (proj₂ (unfold-sem (SameType (+ n)) (s ∷ t ∷ []) η)
        (++⁺ʳ (typeFormers (+ n)) (++⁺ˡ {xs = applyUpTo universeType n} old))))

  members :
    ∀ n η d s t
    → let args = d ∷ s ∷ t ∷ []
          prev = SameMember (+ n)
      in (⟦ unfold prev args ⟧ η → ⟦ Atomic prev args ⟧ η)
       → ⟦ unfold (SameMember (+ suc n)) args ⟧ η ↔ ⟦ table (shortMembers n) args ⟧ η
  members n η d s t fold =
    shorten n (memberFormers (+ suc n)) universeMember (lowerMembers (+ suc n)) (d ∷ s ∷ t ∷ []) η
      λ old → here (_ , _ , _ , refl , refl , refl ,
        fold (proj₂ (unfold-sem (SameMember (+ n)) (d ∷ s ∷ t ∷ []) η)
          (++⁺ʳ (memberFormers (+ n)) (++⁺ˡ {xs = applyUpTo universeMember n} old))))
```

The hypothesis is available from [the fixed point proof](Typing.agda)
in the actual model. Starting with the same base, one can also use
the equivalence inductively to transfer the equations at each successor.
No relation on encoded proof trees is asserted here.

Here are the fixed points for the shorter formulas in the model.

```agda
open import Shared.Evaluation.Evaluation as Evaluation using (Evalᵣ)
open import Shared.Semantics.Model as Model
open import Shared.Semantics.Typing as Typing using (unfolds-type; unfolds-member)

private
  module C = Compare Evalᵣ Typeᴹ Memberᴹ

  change : ∀ {A B P} → A ↔ B → A ↔ P → B ↔ P
  change (ab , ba) (ap , pa) = (λ b → ap (ba b)) , (λ p → ab (pa p))

short-type :
  ∀ n η s t
  → ⟦ table (shortTypes n) (s ∷ t ∷ []) ⟧ η ↔ ⟦ EqType (+ suc n) s t ⟧ η
short-type n η s t =
  change (C.types n η s t (proj₁ (unfolds-type (+ n) η (s ∷ t ∷ []) refl)))
         (unfolds-type (+ suc n) η (s ∷ t ∷ []) refl)

short-member :
  ∀ n η d s t
  → ⟦ table (shortMembers n) (d ∷ s ∷ t ∷ []) ⟧ η ↔ ⟦ EqMember (+ suc n) d s t ⟧ η
short-member n η d s t =
  change (C.members n η d s t (proj₁ (unfolds-member (+ n) η (d ∷ s ∷ t ∷ []) refl)))
         (unfolds-member (+ suc n) η (d ∷ s ∷ t ∷ []) refl)
```
