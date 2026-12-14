{-# OPTIONS --safe #-}

module Shared.Accessibility.Presentation where

open import Data.Integer using (+_)
open import Data.Nat using (ℕ)
open import Data.Product using (∃; _×_; _,_; proj₁)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary.PropositionalEquality using (_≡_; subst)

open import Shared.Accessibility.Encoding
open import Shared.Kernel.Syntax using (Tree; Zero)
open import Shared.Semantics.Model using (Memberᴹ)
open import Shared.Semantics.Types using (Natural)

record Presents {X : Set} (_≺_ : X → X → Set) (code : X → Tree) (step : Tree) : Set where
  open Graph step

  field
    answers : ∀ x → TotalAt (code x)
    sound : ∀ x {v} → Edge v (code x) → ∃ λ y → y ≺ x × (code y ≡ v)
    covers : ∀ {x y} → y ≺ x → Edge (code y) (code x)

  encode : ∀ {x} → Acc _≺_ x → Ready (code x)
  encode {x} (acc down) = ready (answers x) λ e →
    let y , link , eq = sound x e
    in subst Ready eq (encode (down link))

  decode : ∀ {x} → Ready (code x) → Acc _≺_ x
  decode (ready _ children) = acc λ e → decode (children (covers e))

  formation : ∀ (n : ℕ) x →
    (Acc _≺_ x → AtLevel.Formed n (code x)) ×
    (AtLevel.Formed n (code x) → Acc _≺_ x)
  formation n x = (λ a → AtLevel.form n (encode a)) , (λ p → decode (AtLevel.invert n p))

  zero-member : ∀ (n : ℕ) x →
    (Acc _≺_ x → Memberᴹ (+ n) (node (code x)) Zero Zero) ×
    (Memberᴹ (+ n) (node (code x)) Zero Zero → Acc _≺_ x)
  zero-member n x =
    let to , from = formation n x
    in (λ a → to a , proj₁ (AtLevel.members n (to a)) Natural.zero) , (λ m → from (proj₁ m))
