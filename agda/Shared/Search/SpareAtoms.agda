{-# OPTIONS --safe #-}

module Shared.Search.SpareAtoms where

open import Data.List.Membership.Propositional using (_∉_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Nat using (ℕ; suc; _⊔_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m)
open import Data.Product using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≢_; refl)
open import Relation.Nullary using (¬_)

open import Shared.Search.AtomSearch as AtomSearch using (names; spare)
open import Shared.Evaluation.Evaluation as Evaluation
open import Shared.Kernel.Syntax as Syntax

-- The closure compiled from occurs in self/search.px.
private
  v : ℕ → Tree
  v i = CVar (numeral i)

  again : Tree → Tree
  again t = CApp (CApp (v 8) (v 7)) t

  yes no body start step : Tree
  yes = CQuote (atom "True")
  no = CQuote (atom "False")
  body = CLet (v 0)
    (CLet (CLam (CPair (v 2) (CPair (v 1) (CQuote Nil))) (CEq (v 1) (v 2) yes no))
      (CSplit (v 1)
        (CLet (v 0) (CLet (v 2) (CEq (again (v 1)) yes yes (again (v 0)))))
        (CApp (v 0) (CQuote Nil))))
  start = CLet (CApp (v 1) (v 1)) (CLam (CPair (v 1) (CPair (v 0) (CQuote Nil))) body)
  step = Clo Nil (CLam (CPair (v 0) (CQuote Nil)) start)

occurs : Tree
occurs = Clo (step ∙ Nil) start

private
  variable
    k r f x t a u : Tree

  misses : Evalᵣ (Succ k) r f occurs → Evalᵣ (Succ k) r x a →
    Evalᵣ (Succ (Succ k)) r t u → Evalᵣ k (u ∙ a ∙ occurs ∙ Nil) body (atom "False") →
    Evalᵣ (Succ (Succ (Succ k))) r (CApp (CApp f x) t) (atom "False")
  misses fun arg input run =
    app (app fun arg
      (let′ (app (var-there var-here) (var-there var-here) (lam (pair var-here quote′)))
        (lam (pair (var-there var-here) (pair var-here quote′))))) input (deeper (deeper run))

  skip3 : ∀ {l m n i} → Evalᵣ k r (CVar i) t →
    Evalᵣ k (l ∙ m ∙ n ∙ r) (CVar (Succ (Succ (Succ i)))) t
  skip3 p = var-there (var-there (var-there p))

  absent : ∀ u {s} → s ∉ names u → ∃ λ n →
    Evalᵣ (numeral n) (u ∙ atom s ∙ occurs ∙ Nil) body (atom "False")
  absent (atom b) away = 1 ,
    let′ var-here (let′ (lam (pair (var-there (var-there var-here)) (pair (var-there var-here) quote′)))
      (split-atom (var-there var-here) (λ _ _ ())
        (app var-here quote′ (eq-different (var-there var-here) (var-there (var-there var-here))
          (λ { refl → away (here refl) }) quote′))))
  absent (l ∙ h) away with absent l (λ p → away (∈-++⁺ˡ p)) | absent h (λ p → away (∈-++⁺ʳ (names l) p))
  ... | i , left | j , right = suc (suc (suc (i ⊔ j))) ,
    let′ var-here (let′ (lam (pair (var-there (var-there var-here)) (pair (var-there var-here) quote′)))
      (split-pair (var-there var-here) (let′ var-here (let′ (var-there (var-there var-here))
        (eq-different (misses fn arg (var-there var-here) (raise (m≤m⊔n i j) left)) quote′ (λ ())
          (misses fn arg var-here (raise (m≤n⊔m i j) right)))))))
    where
      fn = skip3 (skip3 (var-there (var-there var-here)))
      arg = skip3 (skip3 (var-there var-here))

spareAtoms : ∀ u → ∃ λ x → (∀ l r → x ≢ l ∙ r) ×
  ¬ (∃ λ k → Evalᵣ k Nil (CApp (CApp (CQuote occurs) (CQuote x)) (CQuote u)) (atom "True"))
spareAtoms u with spare (names u)
... | s , away with absent u away
... | n , run = atom s , (λ _ _ ()) ,
  λ { (_ , found) → different (deterministic found (misses quote′ quote′ quote′ run)) }
  where
    different : atom "True" ≢ atom "False"
    different ()
