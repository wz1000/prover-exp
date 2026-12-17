{-# OPTIONS --safe #-}

open import Shared.Comprehension.Names using (EM)

module Markov.Comprehension.Soundness (em : EM) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([])
open import Data.List.Relation.Unary.All using ([])
open import Data.Maybe using (just)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_; yes; no)

import Shared.Agreement.Comprehension as Plain
import Shared.Agreement.Relative as Upper
import Shared.Comprehension.Relative as Relative
import Shared.Semantics.Model as Model
open import Shared.Semantics.Types using (Seed)
open import Shared.Comprehension.Model em using (module Table; valid)
open import Shared.Evaluation.Certificate using (Certified; terminatesAt)
open import Shared.Evaluation.Totality using (total; at-input)
open import Shared.Kernel.Bundle using (checkBundle; derives)
open import Shared.Kernel.Rules using (withMP)
open import Shared.Kernel.Step using (_⊦_)
open import Shared.Kernel.Syntax
import Base.Comprehension.Soundness as Soundness
import Base.Consistency.Consistency as Base
open import Markov.Kernel.Discharge using (discharge)

module Given (S : Seed) (premise : Fm 0)
  (validity : ∀ η → Model.WithSeed.⟦_⟧ S premise η) where
  open Base.WithSeed S
  open Soundness.Given em S premise validity using (with-table)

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
  pointwise d f ok = at-input S f {λ _ → Nil} (bundle d ok .wherever (λ _ → Nil) [])

open Given Table.choice Plain.premise valid public
module Higher = Given (Relative.choice em) Upper.premise (Relative.valid em)
