{-# OPTIONS --safe #-}

open import Shared.Semantics.Types using (Seed)

module Markov.Interpretation.Evaluates (S : Seed) (Answer : Set) where

open import Shared.Kernel.Syntax as Syntax
open import Markov.Interpretation.Cover Answer
open import Markov.Interpretation.Semantics S Answer

open import Data.List using ([]; _∷_; length)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Shared.Kernel.Definition as Definition
open import Shared.Evaluation.Evaluation as Evaluation
open import Shared.Kernel.Equality as Equality using (_≟ᵗʳᵉᵉ_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)

private
  variable
    x₀ x₁ x₂ x₃ : Tree

  -- Each clause, worked out, is a way of evaluating.

  from : (η : Env 0) → Some evaluation (fill (x₀ ∷ x₁ ∷ x₂ ∷ x₃ ∷ []) η) → J (Evalᵣ x₀ x₁ x₂ x₃)
  from η (c₀ (k , u , r , refl , refl , refl , refl)) = pure (var-here)
  from η (c₁ (k , u , r , n , v , refl , refl , refl , refl , p)) = pure (var-there p)
  from η (c₂ (k , r , v , refl , refl , refl , refl)) = pure (quote′)
  from η (c₃ (k , r , a , b , x , y , refl , refl , refl , refl , p , q)) = pure (pair p q)
  from η (c₄ (k , r , e , b , s , refl , refl , refl , refl , p)) = pure (lam p)
  from η (c₅ (k , r , f , a , s , b , u , v , refl , refl , refl , refl , p , q , w)) = pure (app p q w)
  from η (c₆ (k , r , a , b , u , v , refl , refl , refl , refl , p , q)) = pure (let′ p q)
  from η (c₇ (k , r , s , a , b , x , y , v , refl , refl , refl , refl , p , q)) = pure (split-pair p q)
  from η (c₈ (k , r , s , a , b , u , v , refl , refl , refl , refl , p , atomic , q)) with u
  ... | atom _ = pure (split-atom p (λ x y ()) q)
  ... | x ∙ y = atomic x >>= λ h → h y >>= λ ne → mapJ ⊥-elim (ne refl)
  from η (c₉ (k , r , a , b , t , e , x , v , refl , refl , refl , refl , p , q , w)) = pure (eq-same p q w)
  from η (c₁₀ (k , r , a , b , t , e , x , y , v , refl , refl , refl , refl , p , q , differ , w)) with x ≟ᵗʳᵉᵉ y
  ... | yes eq = mapJ ⊥-elim (differ eq)
  ... | no ne = pure (eq-different p q ne w)

  to : (η : Env 0) → Evalᵣ x₀ x₁ x₂ x₃ → Some evaluation (fill (x₀ ∷ x₁ ∷ x₂ ∷ x₃ ∷ []) η)
  to η var-here = c₀ (_ , _ , _ , refl , refl , refl , refl)
  to η (var-there p) = c₁ (_ , _ , _ , _ , _ , refl , refl , refl , refl , p)
  to η quote′ = c₂ (_ , _ , _ , refl , refl , refl , refl)
  to η (pair p q) = c₃ (_ , _ , _ , _ , _ , _ , refl , refl , refl , refl , p , q)
  to η (lam p) = c₄ (_ , _ , _ , _ , _ , refl , refl , refl , refl , p)
  to η (app p q w) = c₅ (_ , _ , _ , _ , _ , _ , _ , _ , refl , refl , refl , refl , p , q , w)
  to η (let′ p q) = c₆ (_ , _ , _ , _ , _ , _ , refl , refl , refl , refl , p , q)
  to η (split-pair p q) = c₇ (_ , _ , _ , _ , _ , _ , _ , _ , refl , refl , refl , refl , p , q)
  to η (split-atom p atomic q) =
    c₈ (_ , _ , _ , _ , _ , _ , _ , refl , refl , refl , refl , p , (λ x → pure λ y → pure λ eq → pure (atomic x y eq)) , q)
  to η (eq-same p q w) = c₉ (_ , _ , _ , _ , _ , _ , _ , _ , refl , refl , refl , refl , p , q , w)
  to η (eq-different p q differ w) =
    c₁₀ (_ , _ , _ , _ , _ , _ , _ , _ , _ , refl , refl , refl , refl , p , q , (λ eq → pure (differ eq)) , w)

unfolds :
  ∀ args
  → length args ≡ arity Evaluates
  → ∀ (η : Env 0)
  → (⟦ unfold Evaluates args ⟧ η → J (⟦ Atomic Evaluates args ⟧ η))
    × (⟦ Atomic Evaluates args ⟧ η → J (⟦ unfold Evaluates args ⟧ η))
unfolds (k ∷ env ∷ code ∷ value ∷ []) refl η =
  (λ h → from η (proj₁ (unfold-sem Evaluates actual η) h))
    , (λ h → pure (proj₂ (unfold-sem Evaluates actual η) (to η h)))
  where
    actual = k ∷ env ∷ code ∷ value ∷ []
