{-# OPTIONS --safe #-}

-- Finite injury. Requirements are ordered by priority; a requirement acts
-- at most once between two actions of higher priority, and is cancelled
-- only at a stage where one of higher priority acts. Then from some stage on
-- no requirement of higher priority than a given one acts, and the given one
-- is never cancelled again: its attempt then is its last. Under double
-- negation, and with excluded middle outright.
module Shared.Difference.Separation.Injury where

open import Shared.Difference.Omega.Levels using (Classical)
open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; s≤s)
open import Data.Nat.Properties using (≤-trans; n≤1+n; m≤n⇒m<n∨m≡n)
open import Data.Product using (∃; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary using (yes; no; ¬_)

module Priority (Acts : ℕ → ℕ → Set)
  (once : ∀ i {s s′} → Acts i s → Acts i s′ → s < s′ → ∃ λ t → s < t × t < s′ × ∃ λ j → j < i × Acts j t)
  where

  -- From S on no requirement of higher priority than i acts.
  Quiet : ℕ → ℕ → Set
  Quiet i S = ∀ s → S ≤ s → ∀ j → j < i → ¬ Acts j s

  quiet : ∀ i → ¬ ¬ ∃ (Quiet i)
  quiet zero k = k (0 , λ _ _ _ ())
  quiet (suc i) k = quiet i λ { (S₀ , q) → split S₀ q λ
    { (inj₁ (s₁ , le , act)) → k (suc s₁ , after S₀ q s₁ le act)
    ; (inj₂ never) → k (S₀ , λ s le j lt → below S₀ q never s le j lt) } }
    where
      split : ∀ S₀ → Quiet i S₀ →
        ¬ ¬ ((∃ λ s → S₀ ≤ s × Acts i s) ⊎ (∀ s → S₀ ≤ s → ¬ Acts i s))
      split S₀ _ k′ = k′ (inj₂ λ s le act → k′ (inj₁ (s , le , act)))

      after : ∀ S₀ → Quiet i S₀ → ∀ s₁ → S₀ ≤ s₁ → Acts i s₁ → Quiet (suc i) (suc s₁)
      after S₀ q s₁ le act s lt j (s≤s ji) again with m≤n⇒m<n∨m≡n ji
      ... | inj₁ higher = q s (≤-trans le (≤-trans (n≤1+n s₁) lt)) j higher again
      ... | inj₂ refl with once i act again lt
      ...   | t , st , _ , j′ , j′i , act′ = q t (≤-trans le (≤-trans (n≤1+n s₁) st)) j′ j′i act′

      below : ∀ S₀ → Quiet i S₀ → (∀ s → S₀ ≤ s → ¬ Acts i s) → Quiet (suc i) S₀
      below S₀ q never s le j (s≤s ji) act with m≤n⇒m<n∨m≡n ji
      ... | inj₁ higher = q s le j higher act
      ... | inj₂ refl = never s le act

  quiet-lem : Classical → ∀ i → ∃ (Quiet i)
  quiet-lem lem i with lem (∃ (Quiet i))
  ... | yes q = q
  ... | no none = ⊥-elim (quiet i none)

  module Cancelling (Cancels : ℕ → ℕ → Set)
    (cancelled : ∀ i s → Cancels i s → ∃ λ j → j < i × Acts j s) where

    -- From some stage on a requirement is never cancelled.
    Last : ℕ → ℕ → Set
    Last i S = ∀ s → S ≤ s → ¬ Cancels i s

    last : ∀ i → ¬ ¬ ∃ (Last i)
    last i k = quiet i λ { (S , q) → k (S , λ s le c → let j , lt , act = cancelled i s c in q s le j lt act) }

    last-lem : Classical → ∀ i → ∃ (Last i)
    last-lem lem i with lem (∃ (Last i))
    ... | yes l = l
    ... | no none = ⊥-elim (last i none)
