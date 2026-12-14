{-# OPTIONS --safe #-}

module Shared.Accessibility.Signed where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat using (ℕ)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl) renaming (subst to transport)
open import Relation.Nullary using (¬_; yes; no)

open import Shared.Accessibility.Encoding
open import Shared.Accessibility.Loop using (module Self)
open import Shared.Evaluation.Evaluation using (app; quote′; split-atom; split-pair; var-here; var-there)
open import Shared.Kernel.Equality using (_≟ᵗʳᵉᵉ_)
open import Shared.Kernel.Syntax
open import Shared.Semantics.Signed.Formation
open import Shared.Semantics.Signed.Raw
open import Shared.Semantics.Types using (Rel; _·_⇓_; ⇓-deterministic; Natural; At; both; isect)
open At

private
  variable
    x y a b c i C D : Tree

module Analyse (step : Tree) where
  open Graph step

  data Exit (x : Tree) : Set where
    here : ∀ {s} → step · (x ∙ i) ⇓ atom s → Exit x
    via : Edge y x → Exit y → Exit x

  module Level (n : ℕ) (L : ℕ → Rel) where
    open Build n L
    open Stage n L

    build-form : Ready x → Form (node x) (node x)
    build-form {x} (ready total down) = form (binder isect (form tree) fibres)
      where
        fibres : ∀ i j → Raw ⁺ TTree i j → At Form (family x) (family x) i j
        fibres i .i (fold (tree⁺ refl)) with total i
        ... | atom _ , p = both (leaf p) (leaf p) (form nat)
        ... | y ∙ t , p = both (branch p) (branch p) (build-form (down (i , t , p)))

    read-form : C ≡ node x → Form C D → Ready x
    read-form refl (form (binder isect _ h)) =
      ready (λ i → ran (onˡ (h i i (fold (tree⁺ refl))))) λ where
        (i , t , p) →
          let r = h i i (fold (tree⁺ refl))
           in read-form (⇓-deterministic (onˡ r) (branch p)) (ty r)

    positive : Ready x → Natural a b → Raw ⁺ (node x) a b
    positive {x} {a} {b} (ready total down) m = fold (isect⁺ tests)
      where
        tests : ∀ i j → Raw ⁻ TTree i j ⊎
          (∃ λ c → (family x · i ⇓ c) × Raw ⁺ c a b)
        tests i j with i ≟ᵗʳᵉᵉ j
        ... | no ne = inj₁ (fold (tree⁻ ne))
        ... | yes refl with total i
        ... | atom _ , p = inj₂ (_ , leaf p , fold (nat⁺ m))
        ... | y ∙ t , p = inj₂ (_ , branch p , positive (down (i , t , p)) m)

    read-positive : C ≡ node x → Raw ⁺ C a b → Ready x
    read-positive {x = x} refl (fold (isect⁺ h)) = ready total down
      where
        total : ∀ i → ∃ λ r → step · (x ∙ i) ⇓ r
        total i with h i i
        ... | inj₁ bad = ⊥-elim (clash (fold (tree⁺ refl)) bad)
        ... | inj₂ (_ , p , _) = ran p

        down : ∀ {y} → Edge y x → Ready y
        down (i , _ , p) with h i i
        ... | inj₁ bad = ⊥-elim (clash (fold (tree⁺ refl)) bad)
        ... | inj₂ (_ , q , r) = read-positive (⇓-deterministic q (branch p)) r

    private
      read-nat : C ≡ TNat → Raw ⁺ C a b → Natural a b
      read-nat refl (fold (nat⁺ m)) = m

    read-numerals : C ≡ node x → Raw ⁺ C a b → Natural a b
    read-numerals refl (fold (isect⁺ h)) with h Nil Nil
    ... | inj₁ bad = ⊥-elim (clash (fold (tree⁺ refl)) bad)
    ... | inj₂ (_ , p , r) with ran p
    ... | atom _ , q = read-nat (⇓-deterministic p (leaf q)) r
    ... | y ∙ t , q = read-numerals (⇓-deterministic p (branch q)) r

    negative : Exit x → ¬ Natural a b → Raw ⁻ (node x) a b
    negative (here p) bad = fold (isect⁻ (fold (tree⁺ refl)) λ c q →
      transport (λ t → Raw ⁻ t _ _) (⇓-deterministic (leaf p) q) (fold (nat⁻ bad)))
    negative (via (i , t , p) e) bad = fold (isect⁻ (fold (tree⁺ refl)) λ c q →
      transport (λ t → Raw ⁻ t _ _) (⇓-deterministic (branch p) q) (negative e bad))

    read-negative : (∀ y → TotalAt y) → C ≡ node x → Raw ⁻ C a b → Exit x × ¬ Natural a b
    read-negative {x = x} total refl (fold (isect⁻ {x = i} _ h)) with total x i
    ... | atom _ , p with h _ (leaf p)
    ... | fold (nat⁻ bad) = here p , bad
    read-negative total refl (fold (isect⁻ {x = i} _ h)) | y ∙ t , p =
      let e , bad = read-negative total refl (h _ (branch p)) in via (i , t , p) e , bad

    formation : ∀ x → (Form (node x) (node x) → Ready x) × (Ready x → Form (node x) (node x))
    formation x = read-form refl , build-form

    positive-answer : ∀ x a b → (Raw ⁺ (node x) a b → Ready x × Natural a b) ×
      (Ready x × Natural a b → Raw ⁺ (node x) a b)
    positive-answer x a b =
      (λ p → read-positive refl p , read-numerals refl p) , (λ (r , m) → positive r m)

    negative-answer : (∀ y → TotalAt y) → ∀ x a b → (Raw ⁻ (node x) a b → Exit x × ¬ Natural a b) ×
      (Exit x × ¬ Natural a b → Raw ⁻ (node x) a b)
    negative-answer total x a b = read-negative total refl , (λ (e , bad) → negative e bad)

module Loop (n : ℕ) (L : ℕ → Rel) where
  open Graph Self.step
  open Analyse Self.step
  open Level n L
  open Stage n L

  private
    stuck : ¬ Exit x
    stuck (here {i = i} p) with ⇓-deterministic (Self.run _ i) p
    ... | ()
    stuck (via _ e) = stuck e

  gap : ∀ {s} → ¬ Raw s (node x) a b
  gap {x} {s = ⁺} p = cycle (Nil , Nil , Self.run x Nil) (read-positive refl p)
  gap {s = ⁻} p = stuck (proj₁ (read-negative Self.total refl p))

module Mixed where
  step : Tree
  step = Clo Nil (CSplit (CVar Zero)
    (CSplit (CVar (numeral 1)) (CQuote Nil) (CVar (numeral 2))) (CQuote Nil))

  open Graph step
  open Analyse step

  repeat : ∀ x s → step · (x ∙ atom s) ⇓ (x ∙ atom s)
  repeat x s = Succ Zero , app quote′ quote′ (split-pair var-here
    (split-atom (var-there var-here) (λ _ _ ()) (var-there (var-there var-here))))

  stop : ∀ x i j → step · (x ∙ i ∙ j) ⇓ Nil
  stop x i j = Succ Zero , app quote′ quote′ (split-pair var-here
    (split-pair (var-there var-here) quote′))

  total : ∀ x → TotalAt x
  total x (atom s) = _ , repeat x s
  total x (i ∙ j) = _ , stop x i j

  loop : Edge x x
  loop {x} = Nil , Nil , repeat x "Nil"

  module _ (n : ℕ) (L : ℕ → Rel) where
    open Level n L
    open Stage n L
    open Build n L

    unformed : ¬ Form (node x) (node x)
    unformed p = cycle loop (read-form refl p)

    never-positive : ¬ Raw ⁺ (node x) a b
    never-positive p = cycle loop (read-positive refl p)

    rejected : Raw ⁻ (node x) TTree TTree
    rejected {x} = negative (here (stop x Nil Nil)) (λ ())

    unanswered : ¬ Raw ⁻ (node x) Zero Zero
    unanswered p = proj₂ (read-negative total refl p) Natural.zero
