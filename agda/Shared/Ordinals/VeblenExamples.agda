{-# OPTIONS --safe #-}

-- Comparisons of notations below Γ₀, decided by computation.
module Shared.Ordinals.VeblenExamples where

open import Data.Bool using (true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (does)

open import Shared.Ordinals.Veblen as Veblen
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic
open import Shared.Ordinals.GammaZero as GammaZero

private
  ω² ε₁ φ₂ φω ε-ε₀ : O
  ω² = ω^⟨ 𝟙 ⊕ 𝟙 ⟩
  ε₁ = φ 𝟙 𝟙
  φ₂ = φ (𝟙 ⊕ 𝟙) 𝟘
  φω = φ ω 𝟘
  ε-ε₀ = φ 𝟙 ε₀

_ : does (ω² <? ε₀) ≡ true
_ = refl

_ : does (ε₀ <? ω^⟨ ε₀ ⊕ 𝟙 ⟩) ≡ true
_ = refl

_ : does (ω^⟨ ε₀ ⊕ 𝟙 ⟩ <? ε₁) ≡ true
_ = refl

_ : does (ε₁ <? ε-ε₀) ≡ true
_ = refl

_ : does (ε-ε₀ <? φ₂) ≡ true
_ = refl

_ : does (φ₂ <? ε-ε₀) ≡ false
_ = refl

_ : does (φ₂ <? φ 𝟙 (φ₂ ⊕ 𝟙)) ≡ true
_ = refl

_ : does (φ 𝟙 (φ₂ ⊕ 𝟙) <? φ (𝟙 ⊕ 𝟙) 𝟙) ≡ true
_ = refl

_ : does (φω <? γ 0) ≡ false
_ = refl

_ : does (φω <? γ 1) ≡ true
_ = refl

_ : does (γ 2 <? φ (γ 1) (γ 2)) ≡ true
_ = refl

-- The term φ(0, ε₀) is not in normal form: ε₀ is a fixed point of ω^.
_ : does (normal? φ⟨ 𝟎 , term ε₀ ⟩) ≡ false
_ = refl

_ : does (normal? φ⟨ term ε₀ , term ε₀ ⟩) ≡ true
_ = refl

-- ω^ε₀ = ε₀, φ(1, φ(2, 0)) = φ(2, 0), φ(ω, γ₁) = γ₁.
_ : ω^⟨ ε₀ ⟩ ≈ ε₀
_ = refl

_ : φ 𝟙 φ₂ ≈ φ₂
_ = refl

_ : φ ω (γ 1) ≈ γ 1
_ = refl

-- Sums absorb what is below: 𝟙 + ω = ω, and ω + 𝟙 is not ω.
_ : 𝟙 ⊕ ω ≈ ω
_ = refl

_ : does (ω <? ω ⊕ 𝟙) ≡ true
_ = refl
