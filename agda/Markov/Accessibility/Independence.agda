{-# OPTIONS --safe #-}

module Markov.Accessibility.Independence where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer using (ℤ; +_)
open import Data.List using ([])
open import Data.List.Relation.Unary.All using ([])
open import Data.Maybe using (just)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_; _×_; ∃; proj₁; proj₂)
open import Data.Sum using (inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Shared.Accessibility.Countermodels
open import Shared.Accessibility.Loop using (module Self)
open import Shared.Evaluation.Evaluation using (app; quote′)
open import Shared.Kernel.Definition using (below)
open import Shared.Kernel.Rules using (_⊢[_]_; withMP; impE; assume; markovNil)
open import Shared.Kernel.Step using (checkMarkov; replay-derives; _⊦_)
open import Shared.Kernel.Syntax
open import Shared.Semantics.Types using (noSeed; At; _·_⇓_; ⇓-deterministic; isect)
open import Markov.Interpretation.Consistency using (with-markov)
open import Markov.Interpretation.Cover ⊥
import Markov.Interpretation.Semantics as M
import Markov.Interpretation.Types as T
open import Markov.Kernel.Discharge using (discharge)
open import Markov.Kernel.Principle using (nil-result)

Proves : Fm 0 → Set
Proves p = [] ⊢[ withMP ] p

interpret : ∀ S {p} → Proves p → J (M.⟦_⟧ S ⊥ p (λ _ → Nil))
interpret S d = with-markov S ⊥ nil-result (impE (discharge d) (assume markovNil)) (λ _ → Nil) []

module EmptyFamily (n : ℕ) where
  open M (Constant.choice ⊥) ⊥
  open T.OfLevel (Constant.choice ⊥) ⊥ n

  impossible : Tree
  impossible = TId TTree Nil Zero

  emptyFamily : Tree
  emptyFamily = Clo Nil (CQuote impossible)

  constant : ∀ x → emptyFamily · x ⇓ impossible
  constant x = numeral 1 , app quote′ quote′ quote′

  empty : ∀ {u v} → Memberᴹ (+ n) impossible u v → ⊥
  empty (ident tree _ _ , _ , _ , ())

  propositions : ∀ x → J (∃ λ t → (emptyFamily · x ⇓ t) × Typeᴹ (+ n) t t ×
    (∀ u → J (∀ v → J (Memberᴹ (+ n) t u v → J (Memberᴹ (+ n) t TRefl TRefl)))))
  propositions x = pure (impossible , constant x , ident tree (inj₂ refl) (inj₂ refl) ,
    λ u → pure λ v → pure λ e → ⊥-elim (empty e))

  reject-at : ∀ {x} → (∃ λ t → (emptyFamily · x ⇓ t) × Memberᴹ (+ n) t TRefl TRefl) → ⊥
  reject-at {x} (_ , call , e) with ⇓-deterministic (constant x) call
  ... | refl = empty e

private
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
