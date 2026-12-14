{-# OPTIONS --safe #-}

open import Data.Integer using (ℤ)

open import Shared.Kernel.Syntax as Syntax

-- The predicate of evaluation, meaning the relation, is a fixed point of
-- its clauses.
module Shared.Evaluation.Evaluates
  (Typeᴹ : ℤ → Tree → Tree → Set)
  (Memberᴹ : ℤ → Tree → Tree → Tree → Set)
  where

open import Data.List using (List; []; _∷_; length)
open import Data.Product using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Shared.Kernel.Definition as Definition
open import Shared.Evaluation.Evaluation as Evaluation
open import Shared.Semantics.Semantics Evalᵣ Typeᴹ Memberᴹ
open import Shared.Semantics.Unfolding Evalᵣ Typeᴹ Memberᴹ

private
  variable
    x₀ x₁ x₂ x₃ : Tree

  -- Each clause, worked out, is a way of evaluating.

  from : (η : Env 0) → Some evaluation (fill (x₀ ∷ x₁ ∷ x₂ ∷ x₃ ∷ []) η) → Evalᵣ x₀ x₁ x₂ x₃
  from η (c₀ (k , u , r , refl , refl , refl , refl)) = var-here
  from η (c₁ (k , u , r , n , v , refl , refl , refl , refl , p)) = var-there p
  from η (c₂ (k , r , v , refl , refl , refl , refl)) = quote′
  from η (c₃ (k , r , a , b , x , y , refl , refl , refl , refl , p , q)) = pair p q
  from η (c₄ (k , r , e , b , s , refl , refl , refl , refl , p)) = lam p
  from η (c₅ (k , r , f , a , s , b , u , v , refl , refl , refl , refl , p , q , w)) = app p q w
  from η (c₆ (k , r , a , b , u , v , refl , refl , refl , refl , p , q)) = let′ p q
  from η (c₇ (k , r , s , a , b , x , y , v , refl , refl , refl , refl , p , q)) = split-pair p q
  from η (c₈ (k , r , s , a , b , u , v , refl , refl , refl , refl , p , atomic , q)) =
    split-atom p atomic q
  from η (c₉ (k , r , a , b , t , e , x , v , refl , refl , refl , refl , p , q , w)) = eq-same p q w
  from η (c₁₀ (k , r , a , b , t , e , x , y , v , refl , refl , refl , refl , p , q , differ , w)) =
    eq-different p q differ w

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
    c₈ (_ , _ , _ , _ , _ , _ , _ , refl , refl , refl , refl , p , atomic , q)
  to η (eq-same p q w) = c₉ (_ , _ , _ , _ , _ , _ , _ , _ , refl , refl , refl , refl , p , q , w)
  to η (eq-different p q differ w) =
    c₁₀ (_ , _ , _ , _ , _ , _ , _ , _ , _ , refl , refl , refl , refl , p , q , differ , w)

unfolds :
  ∀ args
  → length args ≡ arity Evaluates
  → ∀ (η : Env 0)
  → ⟦ unfold Evaluates args ⟧ η ↔ ⟦ Atomic Evaluates args ⟧ η
unfolds (k ∷ env ∷ code ∷ value ∷ []) refl η =
  (λ h → from η (proj₁ (unfold-sem Evaluates actual η) h))
    , (λ h → proj₂ (unfold-sem Evaluates actual η) (to η h))
  where
    actual = k ∷ env ∷ code ∷ value ∷ []
