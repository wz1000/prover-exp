{-# OPTIONS --safe #-}

module Shared.Difference.Examples where

open import Shared.Difference.Blocks using (module Codes)
open import Shared.Difference.Finite using (⟦_⟧)
open import Shared.Difference.Opens using (module Basis)
open import Shared.Difference.Patterns using (module Build)
open import Shared.Difference.PowerBlock using (module Extend)
open import Shared.Difference.Translation using (module Slice)
open import Data.Empty using (⊥)
open import Data.Fin using (zero; suc)
open import Data.List using ([]; _∷_)
open import Data.Nat using (ℕ; _<_; _≟_)
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

module Binary (n : ℕ) where
  open Codes 1 n
  open Build {1} {n} using (Plans; none; singleton)
  even odd : Colour
  even = zero
  odd = suc zero

  module PlusOmega (L : Code) = Extend L ⊥ (λ ()) (λ ())

  ω : Code
  ω = PlusOmega.power empty

  ω-plans : Plans ω
  ω-plans = Build.power empty none ⊥ (λ ()) (λ ())

  module Omega = Slice ω even
  module OpenOmega = Basis ω ω-plans even

  triple : Index → Index → Index → Omega.Strategy
  triple a i j = a , (zero , i , j) , zero

  initial : ∀ a i j → Omega.T.source (triple a i j) (inj₂ tt) ≡ a
  initial a i j = refl

  even-stage : ∀ a i j → Omega.T.source (triple a i j) (inj₁ (inj₂ ([] , 28))) ≡ i
  even-stage a i j = refl

  odd-stage : ∀ a i j → Omega.T.source (triple a i j) (inj₁ (inj₂ ([] , 3))) ≡ j
  odd-stage a i j = refl

  ω·2+1 : Code
  ω·2+1 = single (PlusOmega.power ω) even

  two-blocks : Plans ω·2+1
  two-blocks = singleton _ (Build.power ω ω-plans ⊥ (λ ()) (λ ())) even

  module Two = Slice ω·2+1 odd

  -- Exponent label e stands for e + 1.
  module Limit = Extend empty ℕ _<_ _≟_
  ω^ω : Code
  ω^ω = Limit.power

  limit-plans : Plans ω^ω
  limit-plans = Build.power empty none ℕ _<_ _≟_

module Small where
  open Binary 2
  open Codes 1 2
  module Bottom = PlusOmega empty
  module Second = PlusOmega ω

  -- One all-odd row. The other row consists of two zeroes.
  table : ⟦ Code.shape ω ⟧ → Code.Rank ω
  table ((_ , zero , j) , _) = inj₂ ([] , 1)
  table ((_ , suc i , j) , _) = inj₂ ([] , 0)

  omega-score : Bottom.score table ≡ ([] , 13)
  omega-score = refl

  -- Half of the completions have already dropped below ω.
  mixed : ⟦ Code.shape Second.power ⟧ → Code.Rank Second.power
  mixed (p , (_ , zero , j) , _) = inj₂ ([] , 0)
  mixed (p , (_ , suc i , j) , _) = inj₁ (inj₂ ([] , 625))

  mixed-score : Second.score mixed ≡ ([] , 16)
  mixed-score = refl

  -- Four copies of ω³ + ω + 1. The output is ω³·4 + ω·4 + 17.
  limit-score : Limit.score (λ _ → inj₂ (2 ∷ 0 ∷ [] , 1)) ≡
    (2 ∷ 0 ∷ 2 ∷ 0 ∷ 2 ∷ 0 ∷ 2 ∷ 0 ∷ [] , 17)
  limit-score = refl
