{-# OPTIONS --safe #-}

module Shared.Semantics.Signed.Formation where

open import Data.Empty using (⊥)
open import Data.Integer using (ℤ)
open import Data.Nat using (ℕ; zero; suc; _<_)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ᴺ_)
open import Data.Product using (_×_)
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (yes; no)

open import Shared.Kernel.Definition using (below)
open import Shared.Kernel.Syntax
open import Shared.Semantics.Signed.Raw
open import Shared.Semantics.Types using (Rel; At; both; Binder)
open At

private
  variable
    A B d d′ f f′ t t′ a a′ b b′ : Tree

module Build (n : ℕ) (L : ℕ → Rel) where
  open Stage n L

  data Rule (T : Rel) : Rel where
    nat : Rule T TNat TNat
    tree : Rule T TTree TTree
    binder : ∀ {s} (k : Binder s) → T d d′ → (∀ x y → Raw ⁺ d x y → At T f f′ x y)
      → Rule T (atom s ∙ d ∙ f ∙ Nil) (atom s ∙ d′ ∙ f′ ∙ Nil)
    ident : T t t′ → Raw ⁺ t a a′ ⊎ a ≡ a′ → Raw ⁺ t b b′ ⊎ b ≡ b′
      → Rule T (TId t a b) (TId t′ a′ b′)
    univ : ∀ {l} i → i < n → l ≡ numeral i → Rule T (TUniverse l) (TUniverse l)

  data Form : Rel where
    form : Rule Form A B → Form A B

  Member : Tree → Rel
  Member A a b = Form A A × Raw ⁺ A a b

  module _ {T : Rel} (close : ∀ {A B} → Rule T A B → T A B) where
    least-form : Form A B → T A B
    least-form (form nat) = close nat
    least-form (form tree) = close tree
    least-form (form (univ i lt eq)) = close (univ i lt eq)
    least-form (form (ident p l r)) = close (ident (least-form p) l r)
    least-form (form (binder k p h)) = close (binder k (least-form p) λ x y e →
      let z = h x y e in both (onˡ z) (onʳ z) (least-form (ty z)))

Lower : ℕ → ℕ → Rel
Lower zero i a b = ⊥
Lower (suc n) i with i ≟ᴺ n
... | yes _ = Build.Form n (Lower n)
... | no _ = Lower n i

Typeˢ : ℤ → Rel
Typeˢ l = Build.Form (below l) (Lower (below l))

Memberˢ : ℤ → Tree → Rel
Memberˢ l = Build.Member (below l) (Lower (below l))
