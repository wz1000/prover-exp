{-# OPTIONS --safe #-}

open import Data.Nat using (ℕ)

open import Syntax

-- The predicate of evaluation, meaning the relation, is a fixed point of
-- its clauses.
module Evaluates
  (Typeᴹ : ℕ → Tree → Tree → Set)
  (Memberᴹ : ℕ → Tree → Tree → Tree → Set)
  where

open import Data.List using (List; []; _∷_; length)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Definition
open import Evaluation
open import Semantics Evalᵣ Typeᴹ Memberᴹ
open import Unfolding Evalᵣ Typeᴹ Memberᴹ

private
  variable
    x₀ x₁ x₂ x₃ : Tree

  from : (η : Env 0) → ⟦ body Evaluates ⟧ (fill (x₀ ∷ x₁ ∷ x₂ ∷ x₃ ∷ []) η) → Evalᵣ x₀ x₁ x₂ x₃
  from η (inj₁ (k , u , r , refl , refl , refl , refl)) = var-here
  from η (inj₂ (inj₁ (k , u , r , n , v , refl , refl , refl , refl , p))) = var-there p
  from η (inj₂ (inj₂ (inj₁ (k , r , v , refl , refl , refl , refl)))) = quote′
  from η (inj₂ (inj₂ (inj₂ (inj₁ (k , r , a , b , x , y , refl , refl , refl , refl , p , q))))) =
    pair p q
  from η (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ (k , r , e , b , s , refl , refl , refl , refl , p)))))) =
    lam p
  from
    η
    ( inj₂
        ( inj₂
            ( inj₂
                (inj₂ (inj₂ (inj₁ (k , r , f , a , s , b , u , v , refl , refl , refl , refl , p , q , w))))
              )
          )
      ) = app p q w
  from
    η
    ( inj₂
        ( inj₂
            (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ (k , r , a , b , u , v , refl , refl , refl , refl , p , q))))))
          )
      ) = let′ p q
  from
    η
    ( inj₂
        ( inj₂
            ( inj₂
                ( inj₂
                    ( inj₂
                        ( inj₂
                            (inj₂ (inj₁ (k , r , s , a , b , x , y , v , refl , refl , refl , refl , p , q)))
                          )
                      )
                  )
              )
          )
      ) = split-pair p q
  from
    η
    ( inj₂
        ( inj₂
            ( inj₂
                ( inj₂
                    ( inj₂
                        ( inj₂
                            ( inj₂
                                ( inj₂
                                    ( inj₁
                                        (k , r , s , a , b , u , v , refl , refl , refl , refl , p , atomic , q)
                                      )
                                  )
                              )
                          )
                      )
                  )
              )
          )
      ) = split-atom p atomic q
  from
    η
    ( inj₂
        ( inj₂
            ( inj₂
                ( inj₂
                    ( inj₂
                        ( inj₂
                            ( inj₂
                                ( inj₂
                                    ( inj₂
                                        ( inj₁
                                            (k , r , a , b , t , e , x , v , refl , refl , refl , refl , p , q , w)
                                          )
                                      )
                                  )
                              )
                          )
                      )
                  )
              )
          )
      ) = eq-same p q w
  from
    η
    ( inj₂
        ( inj₂
            ( inj₂
                ( inj₂
                    ( inj₂
                        ( inj₂
                            ( inj₂
                                ( inj₂
                                    ( inj₂
                                        ( inj₂
                                            ( k , r , a , b , t , e , x , y , v , refl , refl , refl , refl , p , q , differ , w
                                              )
                                          )
                                      )
                                  )
                              )
                          )
                      )
                  )
              )
          )
      ) = eq-different p q differ w

  to : (η : Env 0) → Evalᵣ x₀ x₁ x₂ x₃ → ⟦ body Evaluates ⟧ (fill (x₀ ∷ x₁ ∷ x₂ ∷ x₃ ∷ []) η)
  to η var-here = inj₁ (_ , _ , _ , refl , refl , refl , refl)
  to η (var-there p) = inj₂ (inj₁ (_ , _ , _ , _ , _ , refl , refl , refl , refl , p))
  to η quote′ = inj₂ (inj₂ (inj₁ (_ , _ , _ , refl , refl , refl , refl)))
  to η (pair p q) =
    inj₂ (inj₂ (inj₂ (inj₁ (_ , _ , _ , _ , _ , _ , refl , refl , refl , refl , p , q))))
  to η (lam p) = inj₂ (inj₂ (inj₂ (inj₂ (inj₁ (_ , _ , _ , _ , _ , refl , refl , refl , refl , p)))))
  to η (app p q w) =
    inj₂
      ( inj₂
          ( inj₂
              (inj₂ (inj₂ (inj₁ (_ , _ , _ , _ , _ , _ , _ , _ , refl , refl , refl , refl , p , q , w))))
            )
        )
  to η (let′ p q) =
    inj₂
      (inj₂ (inj₂ (inj₂ (inj₂ (inj₂ (inj₁ (_ , _ , _ , _ , _ , _ , refl , refl , refl , refl , p , q)))))))
  to η (split-pair p q) =
    inj₂
      ( inj₂
          ( inj₂
              ( inj₂
                  ( inj₂
                      (inj₂ (inj₂ (inj₁ (_ , _ , _ , _ , _ , _ , _ , _ , refl , refl , refl , refl , p , q))))
                    )
                )
            )
        )
  to η (split-atom p atomic q) =
    inj₂
      ( inj₂
          ( inj₂
              ( inj₂
                  ( inj₂
                      ( inj₂
                          ( inj₂
                              (inj₂ (inj₁ (_ , _ , _ , _ , _ , _ , _ , refl , refl , refl , refl , p , atomic , q)))
                            )
                        )
                    )
                )
            )
        )
  to η (eq-same p q w) =
    inj₂
      ( inj₂
          ( inj₂
              ( inj₂
                  ( inj₂
                      ( inj₂
                          ( inj₂
                              ( inj₂
                                  ( inj₂
                                      (inj₁ (_ , _ , _ , _ , _ , _ , _ , _ , refl , refl , refl , refl , p , q , w))
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
  to η (eq-different p q differ w) =
    inj₂
      ( inj₂
          ( inj₂
              ( inj₂
                  ( inj₂
                      ( inj₂
                          ( inj₂
                              ( inj₂
                                  ( inj₂
                                      ( inj₂
                                          (_ , _ , _ , _ , _ , _ , _ , _ , _ , refl , refl , refl , refl , p , q , differ , w)
                                        )
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )

unfolds :
  ∀ args → length args ≡ arity Evaluates → ∀ (η : Env 0) → ⟦ unfold Evaluates args ⟧ η ↔ ⟦ Atomic Evaluates args ⟧ η
unfolds (k ∷ env ∷ code ∷ value ∷ []) refl η =
  (λ h → from η (proj₁ (unfold-sem Evaluates actual η) h))
    , (λ h → proj₂ (unfold-sem Evaluates actual η) (to η h))
  where
    actual = k ∷ env ∷ code ∷ value ∷ []
