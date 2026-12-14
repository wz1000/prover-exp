{-# OPTIONS --safe #-}

module Shared.Semantics.Signed.Raw where

open import Data.Empty using (⊥)
open import Data.Nat using (ℕ; _<_)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (case_of_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary using (¬_)

open import Shared.Kernel.Syntax
open import Shared.Semantics.Types using (Rel; Natural; _·_⇓_; numeral-injective)

private
  variable
    d f a b t x y p q : Tree

data Sign : Set where
  ⁺ ⁻ : Sign

Table : Set₁
Table = Sign → Tree → Rel

module Stage (n : ℕ) (L : ℕ → Rel) where
  data Step (P : Table) : Table where
    nat⁺ : Natural a b → Step P ⁺ TNat a b
    nat⁻ : ¬ Natural a b → Step P ⁻ TNat a b
    tree⁺ : a ≡ b → Step P ⁺ TTree a b
    tree⁻ : ¬ (a ≡ b) → Step P ⁻ TTree a b
    univ⁺ : ∀ {l} i → i < n → l ≡ numeral i → L i a b → Step P ⁺ (TUniverse l) a b
    univ⁻ : ∀ {l} i → i < n → l ≡ numeral i → ¬ L i a b → Step P ⁻ (TUniverse l) a b
    id⁺ : P ⁺ t x y → Step P ⁺ (TId t x y) TRefl TRefl
    id⁻ : (a ≡ TRefl → b ≡ TRefl → P ⁻ t x y) → Step P ⁻ (TId t x y) a b
    pi⁺ :
      (∀ x y → P ⁻ d x y ⊎
        (Σ[ c ∈ Tree ] Σ[ u ∈ Tree ] Σ[ v ∈ Tree ]
          (f · x ⇓ c) × (a · x ⇓ u) × (b · y ⇓ v) × P ⁺ c u v))
      → Step P ⁺ (TPi d f) a b
    pi⁻ :
      P ⁺ d x y
      → (∀ c u v → f · x ⇓ c → a · x ⇓ u → b · y ⇓ v → P ⁻ c u v)
      → Step P ⁻ (TPi d f) a b
    isect⁺ :
      (∀ x y → P ⁻ d x y ⊎ (Σ[ c ∈ Tree ] (f · x ⇓ c) × P ⁺ c a b))
      → Step P ⁺ (TIsect d f) a b
    isect⁻ :
      P ⁺ d x y → (∀ c → f · x ⇓ c → P ⁻ c a b) → Step P ⁻ (TIsect d f) a b
    sigma⁺ :
      ∀ {c} → P ⁺ d x y → f · x ⇓ c → P ⁺ c a b → Step P ⁺ (TSigma d f) (x ∙ a) (y ∙ b)
    sigma⁻ :
      (∀ x a y b → p ≡ x ∙ a → q ≡ y ∙ b →
        P ⁻ d x y ⊎ (∀ c → f · x ⇓ c → P ⁻ c a b))
      → Step P ⁻ (TSigma d f) p q
    set⁺ :
      ∀ {c w} → P ⁺ d a b → f · a ⇓ c → P ⁺ c w w → Step P ⁺ (TSet d f) a b
    set⁻ :
      P ⁻ d a b ⊎ (∀ c w → f · a ⇓ c → P ⁻ c w w) → Step P ⁻ (TSet d f) a b

  data Raw : Table where
    fold : ∀ {s A a b} → Step Raw s A a b → Raw s A a b

  private
    variable
      A : Tree

  Closed : Table → Set
  Closed P = ∀ {s A a b} → Step P s A a b → P s A a b

  module _ {P : Table} (close : Closed P) where
    least : ∀ {s A a b} → Raw s A a b → P s A a b
    least (fold (nat⁺ p)) = close (nat⁺ p)
    least (fold (nat⁻ p)) = close (nat⁻ p)
    least (fold (tree⁺ p)) = close (tree⁺ p)
    least (fold (tree⁻ p)) = close (tree⁻ p)
    least (fold (univ⁺ i lt eq p)) = close (univ⁺ i lt eq p)
    least (fold (univ⁻ i lt eq p)) = close (univ⁻ i lt eq p)
    least (fold (id⁺ p)) = close (id⁺ (least p))
    least (fold (id⁻ p)) = close (id⁻ λ l r → least (p l r))
    least (fold (pi⁺ p)) = close (pi⁺ λ x y → case p x y of λ where
      (inj₁ e) → inj₁ (least e)
      (inj₂ (c , u , v , fc , au , bv , r)) → inj₂ (c , u , v , fc , au , bv , least r))
    least (fold (pi⁻ e p)) = close (pi⁻ (least e) λ c u v fc au bv → least (p c u v fc au bv))
    least (fold (isect⁺ p)) = close (isect⁺ λ x y → case p x y of λ where
      (inj₁ e) → inj₁ (least e)
      (inj₂ (c , fc , r)) → inj₂ (c , fc , least r))
    least (fold (isect⁻ e p)) = close (isect⁻ (least e) λ c fc → least (p c fc))
    least (fold (sigma⁺ e fc p)) = close (sigma⁺ (least e) fc (least p))
    least (fold (sigma⁻ p)) = close (sigma⁻ λ x a y b l r → case p x a y b l r of λ where
      (inj₁ e) → inj₁ (least e)
      (inj₂ bad) → inj₂ λ c fc → least (bad c fc))
    least (fold (set⁺ e fc p)) = close (set⁺ (least e) fc (least p))
    least (fold (set⁻ (inj₁ bad))) = close (set⁻ (inj₁ (least bad)))
    least (fold (set⁻ (inj₂ bad))) = close (set⁻ (inj₂ λ c w fc → least (bad c w fc)))

  clash : Raw ⁺ A a b → Raw ⁻ A a b → ⊥
  clash (fold (nat⁺ p)) (fold (nat⁻ q)) = q p
  clash (fold (tree⁺ p)) (fold (tree⁻ q)) = q p
  clash (fold (univ⁺ i _ m p)) (fold (univ⁻ j _ r q)) with numeral-injective (trans (sym m) r)
  ... | refl = q p
  clash (fold (id⁺ p)) (fold (id⁻ q)) = clash p (q refl refl)
  clash (fold (pi⁺ p)) (fold (pi⁻ {x = x} {y = y} e q)) with p x y
  ... | inj₁ bad = clash e bad
  ... | inj₂ (c , u , v , fc , au , bv , r) = clash r (q c u v fc au bv)
  clash (fold (isect⁺ p)) (fold (isect⁻ {x = x} {y = y} e q)) with p x y
  ... | inj₁ bad = clash e bad
  ... | inj₂ (c , fc , r) = clash r (q c fc)
  clash (fold (sigma⁺ e fc r)) (fold (sigma⁻ q)) with q _ _ _ _ refl refl
  ... | inj₁ bad = clash e bad
  ... | inj₂ fails = clash r (fails _ fc)
  clash (fold (set⁺ e fc r)) (fold (set⁻ (inj₁ bad))) = clash e bad
  clash (fold (set⁺ e fc r)) (fold (set⁻ (inj₂ fails))) = clash r (fails _ _ fc)
