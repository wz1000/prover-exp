{-# OPTIONS --safe #-}

open import Axiom.ExcludedMiddle using (ExcludedMiddle)
open import Level using (0ℓ)

module Markov.Kernel.Signed (em : ExcludedMiddle 0ℓ) where

open import Data.Empty using (⊥-elim)
open import Data.List.Relation.Unary.All as All using ()
open import Data.Maybe using (just)
open import Data.Product using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_; yes; no)

open import Shared.Kernel.Rules using (markovNil; _⊢[_]_; withMP)
open import Shared.Kernel.Step using (checkMarkov; replay-derives; _⊦_)
open import Shared.Semantics.Signed.Model em using (agree)
open import Base.Consistency.Signed em using (Valid; wherever)
open import Markov.Kernel.Discharge using (valid-given-axiom)
import Base.Consistency.Consistency as Old
import Shared.Semantics.Model as Model

private
  dne : ∀ {P : Set} → ¬ ¬ P → P
  dne {P} h with em {P}
  ... | yes p = p
  ... | no q = ⊥-elim (h q)

  axiom : ∀ η → Model.⟦ markovNil ⟧ η
  axiom η c = dne

sound : ∀ {g p} → g ⊢[ withMP ] p → Valid g p
sound {p = p} d .wherever η hs = proj₂ (agree p η)
  (Old.wherever (valid-given-axiom axiom d) η (All.map (λ {q} → proj₁ (agree q η)) hs))

checked : ∀ π {g p} → checkMarkov π ≡ just (g ⊦ p) → Valid g p
checked π ok = sound (replay-derives π ok)
