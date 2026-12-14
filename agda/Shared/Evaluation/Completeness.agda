{-# OPTIONS --safe #-}

module Shared.Evaluation.Completeness where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥-elim)
open import Data.Maybe using (just; map)
open import Data.Nat using (ℕ; suc; _⊔_; _≤_; s≤s)
open import Data.Nat.Properties using (≤-refl; ≤-trans; n≤1+n)
open import Data.Product using (_×_; _,_; ∃; proj₁)
open import Data.String.Properties using () renaming (_≟_ to _≟ˢ_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong)
open import Relation.Nullary using (yes; no; does; Dec)

import Shared.Evaluation.Decision as Decision
open import Shared.Evaluation.Evaluation
open import Shared.Evaluation.Evaluator
open import Shared.Kernel.Syntax

private
  variable
    A B : Set
    k env code v : Tree

  -- Leave exactly the budget needed by the continuation.
  record Runs (m : ℕ → Run A) (x : A) : Set where
    constructor runs
    field
      pay : ∀ left → ∃ λ steps → left ≤ steps ×
        (∀ n → steps ≤ n → m n steps ≡ just (x , left))

  open Runs

  done : ∀ {x : A} → Runs (λ _ → return x) x
  done = runs λ left → left , ≤-refl , λ _ _ → refl

  next : ∀ {m : ℕ → Run A} {f : ℕ → A → Run B} {x y} →
    Runs m x → Runs (λ n → f n x) y → Runs (λ n → m n >>= f n) y
  next {m = m} {f} {y = y} a b .pay left with pay b left
  ... | mid , le , later with pay a mid
  ... | steps , le′ , earlier = steps , ≤-trans le le′ , go′
    where
      go′ : ∀ n → steps ≤ n → (m n >>= f n) steps ≡ just (y , left)
      go′ n enough rewrite earlier n enough = later n (≤-trans le′ enough)

  enter : ∀ {d} → Runs (λ n → on n env (form code)) (v , d) →
    Runs (λ n → go n env code) (v , d)
  enter a .pay left with pay a left
  ... | steps , le , ran = suc steps , ≤-trans le (n≤1+n steps) , λ where
    (suc n) (s≤s enough) → ran n enough

  Same : Bool → Tree → Tree → Set
  Same true x y = x ≡ y
  Same false x y = x ≢ y

  spent : Runs (λ _ → tick) tt
  spent = runs λ left → suc left , n≤1+n left , λ _ _ → refl

  atoms : ∀ {s t} (p : Dec (s ≡ t)) → Same (does p) (atom s) (atom t)
  atoms (yes refl) = refl
  atoms (no ne) = λ { refl → ne refl }

  compare : ∀ x y → ∃ λ b → Same b x y × Runs (λ _ → equal x y) b
  compare (atom s) (atom t) = _ , atoms (s ≟ˢ t) , next spent done
  compare (atom _) (_ ∙ _) = false , (λ ()) , next spent done
  compare (_ ∙ _) (atom _) = false , (λ ()) , next spent done
  compare (l ∙ r) (l′ ∙ r′) with compare l l′
  ... | false , ne , p = false , (λ { refl → ne refl }) , next spent (next p done)
  ... | true , refl , p with compare r r′
  ...   | true , refl , q = true , refl , next spent (next p q)
  ...   | false , ne , q = false , (λ { refl → ne refl }) , next spent (next p q)

  matches : ∀ {x} → Runs (λ _ → equal x x) true
  matches {x} with compare x x
  ... | true , _ , p = p
  ... | false , ne , _ = ⊥-elim (ne refl)

  differs : ∀ {x y} → x ≢ y → Runs (λ _ → equal x y) false
  differs {x} {y} ne with compare x y
  ... | true , eq , _ = ⊥-elim (ne eq)
  ... | false , _ , p = p

  variable-run : ∀ {i} → Evalᵣ k env (CVar i) v → Runs (λ n → go n env (CVar i)) (v , 0)
  variable-run {env = env} {v = v} {i} p = enter helper
    where
      helper : Runs (λ _ → found (lookupVar env i)) (v , 0)
      helper rewrite Decision.complete p = done

  complete : Evalᵣ k env code v → ∃ λ d → Runs (λ n → go n env code) (v , d)
  complete p@var-here = 0 , variable-run p
  complete p@(var-there _) = 0 , variable-run p
  complete quote′ = 0 , enter done
  complete (pair p q) with complete p | complete q
  ... | i , a | j , b = i ⊔ j , enter (next a (next b done))
  complete (lam p) with complete p
  ... | i , a = i , enter (next a done)
  complete (app p q r) with complete p | complete q | complete r
  ... | i , a | j , b | d , c = suc (i ⊔ j ⊔ d) , enter (next a (next b (next c done)))
  complete (let′ p q) with complete p | complete q
  ... | i , a | j , b = i ⊔ j , enter (next a (next b done))
  complete (split-pair p q) with complete p | complete q
  ... | i , a | j , b = i ⊔ j , enter (next a (next b done))
  complete (split-atom {u = atom _} p _ q) with complete p | complete q
  ... | i , a | j , b = i ⊔ j , enter (next a (next b done))
  complete (split-atom {u = _ ∙ _} _ atomic _) = ⊥-elim (atomic _ _ refl)
  complete (eq-same {x = x} p q r) with complete p | complete q | complete r
  ... | i , a | j , b | d , c = i ⊔ j ⊔ d , enter (next a (next b (next (matches {x}) (next c done))))
  complete (eq-different p q ne r) with complete p | complete q | complete r
  ... | i , a | j , b | d , c = i ⊔ j ⊔ d , enter (next a (next b (next (differs ne) (next c done))))

eval-complete : Evalᵣ k env code v → ∃ λ budget → ∃ λ d → eval budget env code ≡ just (v , d)
eval-complete p with complete p
... | d , r with pay r 0
...   | budget , _ , ok = budget , d , cong (map proj₁) (ok budget ≤-refl)
