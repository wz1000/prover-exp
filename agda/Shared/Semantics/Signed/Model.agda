{-# OPTIONS --safe #-}

open import Axiom.ExcludedMiddle using (ExcludedMiddle)
open import Level using (0ℓ)

module Shared.Semantics.Signed.Model (em : ExcludedMiddle 0ℓ) where

open import Data.Nat using (suc)
open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong₂)
open import Data.Product using (_,_; proj₁; proj₂) renaming (map to pair-map)
open import Data.Sum using () renaming (map to sum-map)
open import Function using (id; _∘_)

open import Shared.Kernel.Definition using (below)
open import Shared.Kernel.Syntax
open import Shared.Evaluation.Evaluation using (Evalᵣ)
open import Shared.Semantics.Signed.Agreement
open import Shared.Semantics.Signed.Formation
import Shared.Semantics.Model as Old
open import Shared.Semantics.Semantics Evalᵣ Typeˢ Memberˢ public

private
  module C = Towers em

  same : ∀ {X : Set} → X ↔ X
  same = id , id

  atoms : ∀ p xs → holds p xs ↔ Old.holds p xs
  atoms Evaluates [] = same
  atoms Evaluates (_ ∷ []) = same
  atoms Evaluates (_ ∷ _ ∷ []) = same
  atoms Evaluates (_ ∷ _ ∷ _ ∷ []) = same
  atoms Evaluates (_ ∷ _ ∷ _ ∷ _ ∷ []) = same
  atoms Evaluates (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _) = same
  atoms (SameType l) (a ∷ b ∷ []) = to-old , from-old
    where open C.AtLevel (below l)
  atoms (SameMember l) (t ∷ a ∷ b ∷ []) =
    (λ (p , m) → to-old p , decode (to-old p) m) ,
    (λ (p , m) → from-old p , encode p m)
    where open C.AtLevel (below l)
  atoms (SameType _) [] = same
  atoms (SameType _) (_ ∷ []) = same
  atoms (SameType _) (_ ∷ _ ∷ _ ∷ _) = same
  atoms (SameMember _) [] = same
  atoms (SameMember _) (_ ∷ []) = same
  atoms (SameMember _) (_ ∷ _ ∷ []) = same
  atoms (SameMember _) (_ ∷ _ ∷ _ ∷ _ ∷ _) = same

  term : ∀ {n} (t : Tm n) η → Old.⟦ t ⟧ᵗ η ≡ ⟦ t ⟧ᵗ η
  term (atom s) η = refl
  term (var x) η = refl
  term (a ∙ b) η = cong₂ _∙_ (term a η) (term b η)

  terms : ∀ {n} (ts : List (Tm n)) η → Old.⟦ ts ⟧ˢ η ≡ ⟦ ts ⟧ˢ η
  terms [] η = refl
  terms (t ∷ ts) η = cong₂ _∷_ (term t η) (terms ts η)

  under-binder : ∀ {n} (p : Fm (suc n)) η x →
    Old.⟦ p ⟧ (η ▹ x) ↔ Old.⟦ p ⟧ (Old._▹_ η x)
  under-binder p η x = Old.ext p λ where
    (free _) → refl
    (bound zero) → refl
    (bound (suc _)) → refl

agree : ∀ {n} (p : Fm n) η → ⟦ p ⟧ η ↔ Old.⟦ p ⟧ η
agree (Equal a b) η rewrite term a η | term b η = same
agree (Atomic p ts) η rewrite terms ts η = atoms p (⟦ ts ⟧ˢ η)
agree Bot η = same
agree (And p q) η =
  let f , f′ = agree p η
      g , g′ = agree q η
   in pair-map f g , pair-map f′ g′
agree (Or p q) η =
  let f , f′ = agree p η
      g , g′ = agree q η
   in sum-map f g , sum-map f′ g′
agree (Imp p q) η =
  let f , f′ = agree p η
      g , g′ = agree q η
   in (λ h → g ∘ h ∘ f′) , (λ h → g′ ∘ h ∘ f)
agree (All p) η =
  (λ h x → proj₁ (under-binder p η x) (proj₁ (agree p (η ▹ x)) (h x))) ,
  (λ h x → proj₂ (agree p (η ▹ x)) (proj₂ (under-binder p η x) (h x)))
agree (Ex p) η =
  (λ (x , h) → x , proj₁ (under-binder p η x) (proj₁ (agree p (η ▹ x)) h)) ,
  (λ (x , h) → x , proj₂ (agree p (η ▹ x)) (proj₂ (under-binder p η x) h))
