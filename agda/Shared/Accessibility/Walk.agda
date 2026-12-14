{-# OPTIONS --safe #-}

module Shared.Accessibility.Walk where

open import Data.Empty using (⊥)
open import Data.Nat using (_⊔_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m)
open import Data.Product using (∃; _,_)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary using (¬_)

open import Shared.Accessibility.Encoding using (module Graph)
open import Shared.Accessibility.Loop using (module Self)
open import Shared.Evaluation.Depth using (depth; numeric-run)
open import Shared.Evaluation.Evaluation
open import Shared.Kernel.Syntax
open import Shared.Semantics.Types using (_·_⇓_)

private
  variable
    s x y t k v : Tree

  ask call body : Tree
  ask = CApp (CVar (numeral 1)) (CPair (CVar Zero) (CQuote Nil))
  call = CApp (CPair (CQuote (atom "Clo")) (CPair
    (CPair (CVar (numeral 3)) (CPair (CVar (numeral 4)) (CQuote Nil)))
    (CPair (CVar (numeral 4)) (CQuote Nil)))) (CVar Zero)
  body = CSplit ask call (CQuote Nil)

  entered : Evalᵣ k Nil (CApp (CQuote s) (CQuote (x ∙ Nil))) v →
    Evalᵣ k (x ∙ s ∙ body ∙ Nil) ask v
  entered (app quote′ quote′ p) = app (var-there var-here) (pair var-here quote′) p

walk : Tree → Tree
walk s = Clo (s ∙ body ∙ Nil) body

Stops : Tree → Tree → Set
Stops p x = ∃ λ v → p · x ⇓ v

stop : ∀ {a} → s · (x ∙ Nil) ⇓ atom a → Stops (walk s) x
stop (k , p) = Nil , Succ k , app quote′ quote′ (split-atom (entered p) (λ _ _ ()) quote′)

private
  pattern third = var-there (var-there (var-there var-here))
  pattern fourth = var-there third
  pattern rebuilt = pair quote′ (pair (pair third (pair fourth quote′)) (pair fourth quote′))

  again : Evalᵣ k Nil (CApp (CQuote (walk s)) (CQuote y)) v →
    Evalᵣ k (y ∙ t ∙ x ∙ s ∙ body ∙ Nil) call v
  again (app quote′ quote′ p) = app rebuilt var-here p

continue : s · (x ∙ Nil) ⇓ (y ∙ t) → Stops (walk s) y → Stops (walk s) x
continue (k , p) (v , j , q) =
  v , Succ (numeral (depth k ⊔ depth j)) , app quote′ quote′ (split-pair
    (entered (raise (m≤m⊔n (depth k) (depth j)) (numeric-run p)))
    (again (raise (m≤n⊔m (depth k) (depth j)) (numeric-run q))))

terminates : Graph.Ready s x → Stops (walk s) x
terminates (Graph.ready total down) with total Nil
... | atom _ , p = stop p
... | y ∙ t , p = continue p (terminates (down (Nil , t , p)))

private
  never : Evalᵣ k (x ∙ Self.step ∙ body ∙ Nil) body v → ⊥
  never (split-pair (app (var-there var-here) (pair var-here quote′) var-here)
    (app rebuilt var-here p)) = never p
  never (split-atom (app (var-there var-here) (pair var-here quote′) var-here) atom′ _) =
    atom′ _ _ refl

diverges : ¬ Stops (walk Self.step) x
diverges (_ , _ , app quote′ quote′ p) = never p
