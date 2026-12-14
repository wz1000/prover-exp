{-# OPTIONS --safe #-}

module Shared.Difference.Selection where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (∃; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Induction.WellFounded using (Acc; acc; WellFounded)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec; yes; no; ¬_)

LPO : Set₁
LPO = ∀ (P : ℕ → Set) → (∀ i → Dec (P i)) → Dec (∃ P)

module Order {R : Set} (_<_ : R → R → Set) where
  Hit : (ℕ → Maybe R) → R → Set
  Hit f r = ∃ λ i → f i ≡ just r

  Least : (ℕ → Maybe R) → Set
  Least f = ∃ λ r → Hit f r × (∀ q → Hit f q → q < r → ⊥)

  Decide : Set
  Decide = ∀ f → Least f ⊎ (∀ r → ¬ Hit f r)

  select : LPO → WellFounded _<_ → (∀ q r → Dec (q < r)) → Decide
  select lpo wf lt f with lpo (λ i → ∃ λ r → f i ≡ just r) (λ i → populated (f i))
    where
      populated : ∀ x → Dec (∃ λ r → x ≡ just r)
      populated nothing = no λ { (_ , ()) }
      populated (just r) = yes (r , refl)
  ... | no none = inj₂ λ { r (i , eq) → none (i , r , eq) }
  ... | yes (i , r , eq) = inj₁ (descend r (wf r) (i , eq))
    where
      less : ∀ x y → Dec (∃ λ q → x ≡ just q × q < y)
      less nothing y = no λ { (_ , () , _) }
      less (just q) y with lt q y
      ... | yes p = yes (q , refl , p)
      ... | no ne = no λ { (_ , refl , p) → ne p }

      descend : ∀ x → Acc _<_ x → Hit f x → Least f
      descend x (acc down) hit with lpo (λ j → ∃ λ q → f j ≡ just q × q < x) (λ j → less (f j) x)
      ... | yes (j , q , found , lt) = descend q (down lt) (j , found)
      ... | no none = x , hit , λ { q (j , found) p → none (j , q , found , p) }

  necessary : R → Decide → LPO
  necessary r decide P test = answer (decide f)
    where
      f : ℕ → Maybe R
      f i with test i
      ... | yes _ = just r
      ... | no _ = nothing

      found : ∀ i q → f i ≡ just q → P i
      found i q eq with test i | eq
      ... | yes p | _ = p
      ... | no _ | ()

      emitted : ∀ i → P i → f i ≡ just r
      emitted i p with test i
      ... | yes _ = refl
      ... | no ne = ⊥-elim (ne p)

      answer : Least f ⊎ (∀ q → ¬ Hit f q) → Dec (∃ P)
      answer (inj₁ (q , (i , eq) , _)) = yes (i , found i q eq)
      answer (inj₂ none) = no λ { (i , p) → none r (i , emitted i p) }

module Singleton = Order {⊤} (λ _ _ → ⊥)

even-one-rank : Singleton.Decide → LPO
even-one-rank = Singleton.necessary tt
