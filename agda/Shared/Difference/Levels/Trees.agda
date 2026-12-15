{-# OPTIONS --safe #-}

-- Tree programs, which receive their own code, have the fixed point asked at
-- ω·2: two trackers, the lower one first, and a branch on each.
module Shared.Difference.Levels.Trees where

open import Shared.Difference.Omega.Programs
open import Shared.Difference.Omega.Machine
open import Shared.Difference.Omega.Trees using (numbering)
open import Shared.Difference.Levels.OmegaTwo using (Rank; slot)
open import Shared.Difference.Levels.Tracking numbering Shared.Difference.Levels.OmegaTwo.omega·2
  using (slotOf)
import Shared.Difference.Levels.TwoTests numbering as Two
open import Data.Fin using (Fin; zero; suc)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc)
open import Data.Nat.DivMod using (_mod_)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; subst; sym)

-- No rank, lower even and odd, upper even and odd.
s₀ s₁ s₂ s₃ s₄ : Fin 5
s₀ = zero
s₁ = suc zero
s₂ = suc (suc zero)
s₃ = suc (suc (suc zero))
s₄ = suc (suc (suc (suc zero)))

copy₂ : Tree × Tree → (Fin 5 → Tree) → Tree
copy₂ (p , q) τ = branch (tracker p)
  (pair (branch (tracker q) (pair (collect (τ s₀)) (pair (collect (τ s₃)) (collect (τ s₄)))))
    (pair (collect (τ s₁)) (collect (τ s₂))))

nest : ∀ {A : Set} (f : Fin 5 → A) bp bq →
  select bp (select bq (f s₀) (f s₃) (f s₄)) (f s₁) (f s₂) ≡ f (slotOf slot (Two.combine bp bq))
nest f (just m) bq with m mod 2
... | zero = refl
... | suc zero = refl
nest f nothing (just n) with n mod 2
... | zero = refl
... | suc zero = refl
nest f nothing nothing = refl

switch₂ : ∀ pq τ s → let e = copy₂ pq τ in
  batch e s ≡ history (τ (slotOf slot (Two.track pq e s))) s
switch₂ (p , q) τ s rewrite tracked p (copy₂ (p , q) τ) s | tracked q (copy₂ (p , q) τ) s =
  trans (cong items (nest (λ k → run (collect (τ k)) (e · num s)) (best p e s) (best q e s)))
    (collected (τ (slotOf slot (Two.combine (best p e s) (best q e s)))) e s)
  where e = copy₂ (p , q) τ

fixed₂ : ∀ pq τ x → let e = copy₂ pq τ in
  (W e x → Two.Switch₂ pq e τ x) × (Two.Switch₂ pq e τ x → W e x)
fixed₂ pq τ x = to , from
  where
    e = copy₂ pq τ

    to : W e x → Two.Switch₂ pq e τ x
    to w with appears e x w
    ... | s , seen = s , subst (x ∈_) (switch₂ pq τ s) seen

    from : Two.Switch₂ pq e τ x → W e x
    from (s , seen) = suc s , ∈-++⁺ˡ (subst (x ∈_) (sym (switch₂ pq τ s)) seen)

twice : Two.Twice
twice = record { fix₂ = copy₂ ; fixed₂ = fixed₂ }

module Theorem = Two.Theorem twice
