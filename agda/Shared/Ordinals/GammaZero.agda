{-# OPTIONS --safe #-}

-- Γ₀ as the limit of the ladder γ₀ = ε₀, γₙ₊₁ = φ(γₙ, 0).
--
-- Each γₙ is a notation and is below the next, and every notation is
-- below some γₙ: the supremum of the ladder, Γ₀, the least ordinal α with
-- φ(α, 0) = α, bounds the notations and is not one of them.
module Shared.Ordinals.GammaZero where

open import Data.Nat using (ℕ; zero; suc; _⊔_; z≤n; s≤s) renaming (_≤_ to _≤ⁿ_; _<_ to _<ⁿ_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m)
open import Data.Product using (Σ; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl; cong)
open import Relation.Nullary using (¬_)

open import Shared.Ordinals.Veblen as Veblen
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic

γ : ℕ → O
γ zero = ε₀
γ (suc n) = φ (γ n) 𝟘

private
  γᵛ : ℕ → T
  γᵛ n = term (γ n)

  γᵛ-step : ∀ n → γᵛ n <ᵛ γᵛ (suc n)
  γᵛ-step n = <φ-fst (γᵛ n)

  γᵛ-from-0 : ∀ n → γᵛ 0 ≤ᵛ γᵛ n
  γᵛ-from-0 zero = inj₂ refl
  γᵛ-from-0 (suc n) = inj₁ (≤ᵛ-<ᵛ (γᵛ-from-0 n) (γᵛ-step n))

  γᵛ-mono : ∀ {m n} → m ≤ⁿ n → γᵛ m ≤ᵛ γᵛ n
  γᵛ-mono {n = n} z≤n = γᵛ-from-0 n
  γᵛ-mono (s≤s p) with γᵛ-mono p
  ... | inj₁ q = inj₁ (head< (fst< q zero<))
  ... | inj₂ e = inj₂ (cong (λ t → φ⟨ t , 𝟎 ⟩) e)

  -- Every term is below some γₙ.
  under : ∀ x → Σ ℕ λ n → x <ᵛ γᵛ n
  under 𝟎 = 0 , zero<
  under (φ⟨ a , b ⟩+ _) with under a | under b
  ... | i , p | j , q =
    suc (i ⊔ j) , head< (fst< (<ᵛ-≤ᵛ p (γᵛ-mono (m≤m⊔n i j)))
                             (<ᵛ-trans (<ᵛ-≤ᵛ q (γᵛ-mono (m≤n⊔m i j))) (<φ-fst _)))

γ-step : ∀ n → γ n < γ (suc n)
γ-step n = lt (γᵛ-step n)

γ-mono : ∀ {m n} → m <ⁿ n → γ m < γ n
γ-mono {n = suc n} (s≤s p) = ≤-< (le (γᵛ-mono p)) (γ-step n)

γ-monoˡ : ∀ {m n} → m ≤ⁿ n → γ m ≤ γ n
γ-monoˡ p = le (γᵛ-mono p)

-- Every notation is below some γₙ.
below-γ : ∀ α → Σ ℕ λ n → α < γ n
below-γ α with under (term α)
... | n , p = n , lt p

-- No notation is at least every γₙ.
unbounded : ∀ α → ¬ (∀ n → γ n ≤ α)
unbounded α above with below-γ α
... | n , p = <-irrefl (<-≤ p (above n))
