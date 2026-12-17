{-# OPTIONS --safe #-}

open import Shared.Comprehension.Names using (EM)

module Markov.Comprehension.Soundness (em : EM) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([])
open import Data.List.Relation.Unary.All using ([])
open import Data.Maybe using (just)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_; yes; no)

open import Shared.Agreement.Comprehension using (premise)
open import Shared.Comprehension.Model em using (module Table)
open import Shared.Evaluation.Certificate using (Certified; terminatesAt)
open import Shared.Evaluation.Totality using (total; at-input)
open import Shared.Kernel.Bundle using (checkBundle; derives)
open import Shared.Kernel.Rules using (withMP)
open import Shared.Kernel.Step using (_⊦_)
open import Shared.Kernel.Syntax
open import Base.Comprehension.Soundness em using (with-table)
import Base.Consistency.Consistency as Base
open import Markov.Kernel.Discharge using (discharge)

open Base.WithSeed Table.choice

private
  dne : ∀ {P : Set} → ¬ ¬ P → P
  dne {P} h with em P
  ... | yes p = p
  ... | no q = ⊥-elim (h q)

bundle : ∀ d {p} → checkBundle withMP d ≡ just ([] ⊦ Imp premise p) → Valid [] p
bundle d ok = with-table λ where
  .wherever η [] → sound (discharge (derives withMP d ok)) .wherever η [] (λ c → dne)

no-contradiction : ∀ d → checkBundle withMP d ≡ just ([] ⊦ Imp premise Bot) → ⊥
no-contradiction d ok = bundle d ok .wherever (λ _ → Nil) []

pointwise : ∀ d f → checkBundle withMP d ≡ just ([] ⊦ Imp premise (total f)) →
  ∀ x → Certified (terminatesAt f x)
pointwise d f ok = at-input Table.choice f {λ _ → Nil} (bundle d ok .wherever (λ _ → Nil) [])
