{-# OPTIONS --safe #-}

module Markov.Accessibility.Independence where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer using (ℤ)
open import Data.List using ([])
open import Data.List.Relation.Unary.All using ([])
open import Data.Maybe using (just)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Shared.Accessibility.Countermodels
open import Shared.Accessibility.Loop using (module Self)
open import Shared.Kernel.Definition using (below)
open import Shared.Kernel.Rules using (_⊢[_]_; withMP; impE; assume; markovNil)
open import Shared.Kernel.Step using (checkMarkov; replay-derives; _⊦_)
open import Shared.Kernel.Syntax
open import Shared.Semantics.Types using (noSeed; At; ⇓-deterministic; isect)
open import Markov.Interpretation.Consistency using (with-markov)
open import Markov.Interpretation.Cover ⊥
import Markov.Interpretation.Semantics as M
import Markov.Interpretation.Types as T
open import Markov.Kernel.Discharge using (discharge)
open import Markov.Kernel.Principle using (nil-result)

private
  Proves : Fm 0 → Set
  Proves p = [] ⊢[ withMP ] p

  interpret : ∀ S {p} → Proves p → J (M.⟦_⟧ S ⊥ p (λ _ → Nil))
  interpret S d = with-markov S ⊥ nil-result (impE (discharge d) (assume markovNil)) (λ _ → Nil) []

  module Least (l : ℤ) where
    open T.OfLevel noSeed ⊥ (below l)
    open At

    reject : ∀ {C D} → C ≡ A → Ty C D → ⊥
    reject refl (binder isect tree h) =
      let r = h Nil Nil refl in dense (plan r) λ i →
        let t = out r i in reject (⇓-deterministic (onˡ t) (Self.repeats Nil Nil)) (ty t)

  module Full = T.OfLevel (Constant.choice ⊤) ⊥
  module Empty = T.OfLevel (Constant.choice ⊥) ⊥

formation : ∀ l → Independent Proves (Forms l)
formation l =
  (λ d → run (interpret noSeed d) (Least.reject l refl)) ,
  (λ d → run (interpret (Constant.choice ⊤) d) λ f → run (f (Full.seed tt)) ⊥-elim)

cannot-force : ∀ l a b → ¬ Proves (Imp (Forms l) (Same l a b))
cannot-force l a b d = run (interpret (Constant.choice ⊥) d) λ f →
  run (f (Empty.seed tt)) λ { (p , e) → run (Empty.uv (below l) p (Empty.seed tt) e) ⊥-elim }

cannot-forbid : ∀ l a b → ¬ Proves (Imp (Forms l) (Imp (Same l a b) Bot))
cannot-forbid l a b d = run (interpret (Constant.choice ⊤) d) λ f →
  run (f (Full.seed tt)) λ g → run (g (Full.seed tt , pure tt)) ⊥-elim

no-certificate : ∀ l π → Independent (λ p → checkMarkov π ≡ just ([] ⊦ p)) (Forms l)
no-certificate l π =
  (λ ok → proj₁ (formation l) (replay-derives π ok)) ,
  (λ ok → proj₂ (formation l) (replay-derives π ok))
