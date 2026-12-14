{-# OPTIONS --safe #-}

module Shared.Accessibility.Loop where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer using (+_)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (∃; _×_; _,_; proj₁)
open import Data.Unit using (⊤; tt)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Relation.Nullary using (¬_)

open import Shared.Accessibility.Encoding
open import Shared.Evaluation.Evaluation
open import Shared.Kernel.Syntax hiding (subst)
open import Shared.Semantics.Model using (Memberᴹ)
open import Shared.Semantics.Types

module Self where
  step : Tree
  step = Clo Nil (CVar Zero)

  open Graph step

  run : ∀ x i → step · (x ∙ i) ⇓ (x ∙ i)
  run x i = Succ Zero , app quote′ quote′ var-here

  total : ∀ x → TotalAt x
  total x i = _ , run x i

  repeats : ∀ x i → family x · i ⇓ node x
  repeats x i = branch (run x i)

  unformed : ∀ n x → ¬ AtLevel.Formed n x
  unformed n x = AtLevel.no-loop n (Nil , Nil , run x Nil)

-- Missing replies cannot be treated as leaves.
module Divergent where
  private
    call self : Tree
    call = CApp (CVar Zero) (CVar Zero)
    self = Clo Nil call

    never : ∀ {k r} → Evalᵣ k (self ∙ Nil) call r → ⊥
    never (app var-here var-here p) = never p

  step : Tree
  step = Clo Nil (CApp (CQuote self) (CQuote self))

  open Graph step

  diverges : ∀ {x i r} → ¬ (step · (x ∙ i) ⇓ r)
  diverges (_ , app quote′ quote′ (app quote′ quote′ p)) = never p

  no-children : ∀ x → Acc Edge x
  no-children x = acc λ { (_ , _ , p) → ⊥-elim (diverges p) }

  unformed : ∀ n x → ¬ AtLevel.Formed n x
  unformed n x p with AtLevel.invert n p
  ... | ready total _ with total Nil
  ... | _ , q = diverges q

-- An atom branches to every Nil ∙ key. Pairs descend their right spine.
module Fan where
  step : Tree
  step = Clo Nil (CSplit (CVar Zero)
    (CSplit (CVar Zero)
      (CSplit (CVar (numeral 1)) (CPair (CVar (numeral 3)) (CQuote Nil)) (CQuote Nil))
      (CPair (CPair (CQuote Nil) (CVar (numeral 1))) (CQuote Nil)))
    (CQuote Nil))

  open Graph step

  start : ∀ a i → step · (atom a ∙ i) ⇓ ((Nil ∙ i) ∙ Nil)
  start a i = Succ Zero , app quote′ quote′ (split-pair var-here
    (split-atom var-here (λ _ _ ()) (pair (pair quote′ (var-there var-here)) quote′)))

  stop : ∀ x a i → step · ((x ∙ atom a) ∙ i) ⇓ Nil
  stop x a i = Succ Zero , app quote′ quote′ (split-pair var-here (split-pair var-here
    (split-atom (var-there var-here) (λ _ _ ()) quote′)))

  next : ∀ x y z i → step · ((x ∙ y ∙ z) ∙ i) ⇓ ((y ∙ z) ∙ Nil)
  next x y z i = Succ Zero , app quote′ quote′ (split-pair var-here (split-pair var-here
    (split-pair (var-there var-here) (pair (var-there (var-there (var-there var-here))) quote′))))

  total : ∀ x → TotalAt x
  total (atom a) i = _ , start a i
  total (x ∙ atom a) i = _ , stop x a i
  total (x ∙ y ∙ z) i = _ , next x y z i

  private
    child : ∀ {x y t : Tree} → x ∙ Nil ≡ y ∙ t → Acc Edge x → Acc Edge y
    child refl p = p

    clash : ∀ {a b : Tree} → Nil ≡ a ∙ b → ⊥
    clash ()

    pairs : ∀ x y → Acc Edge (x ∙ y)
    pairs x (atom a) = acc λ where
      (i , _ , p) → ⊥-elim (clash (⇓-deterministic (stop x a i) p))
    pairs x (y ∙ z) = acc λ where
      (i , _ , p) → child (⇓-deterministic (next x y z i) p) (pairs y z)

  root : Acc Edge Nil
  root = acc λ where
    (i , _ , p) → child (⇓-deterministic (start "Nil" i) p) (pairs Nil i)

  inhabited : ∀ n → Memberᴹ (+ n) (node Nil) Zero Zero
  inhabited n = proj₁ (AtLevel.membership n total Nil Zero Zero) (root , Natural.zero)

  Walk : ℕ → Tree → Set
  Walk zero x = ⊤
  Walk (suc n) x = ∃ λ y → Edge y x × Walk n y

  private
    delay : ℕ → Tree
    delay zero = Nil
    delay (suc n) = Nil ∙ delay n

    countdown : ∀ n → Walk n (Nil ∙ delay n)
    countdown zero = tt
    countdown (suc n) = _ , (Nil , Nil , next Nil Nil (delay n) Nil) , countdown n

  unbounded : ∀ n → Walk n Nil
  unbounded zero = tt
  unbounded (suc n) = _ , (delay n , Nil , start "Nil" (delay n)) , countdown n
