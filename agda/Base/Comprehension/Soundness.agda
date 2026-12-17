{-# OPTIONS --safe #-}

open import Shared.Comprehension.Names using (EM)

module Base.Comprehension.Soundness (em : EM) where

open import Data.Empty using (⊥)
open import Data.List using ([])
open import Data.List.Relation.Unary.All using ([])
open import Data.Maybe using (just)
open import Relation.Binary.PropositionalEquality using (_≡_)

import Shared.Agreement.Comprehension as Plain
import Shared.Agreement.Relative as Upper
import Shared.Comprehension.Relative as Relative
import Shared.Semantics.Model as Model
open import Shared.Semantics.Types using (Seed)
open import Shared.Comprehension.Model em using (module Table; valid)
open import Shared.Evaluation.Certificate using (Certified; terminatesAt)
open import Shared.Evaluation.Totality using (total; at-input)
open import Shared.Kernel.Bundle using (checkBundle; derives)
open import Shared.Kernel.Rules using (withoutMP)
open import Shared.Kernel.Step using (check; _⊦_)
open import Shared.Kernel.Syntax
import Base.Consistency.Consistency as Base

module Given (S : Seed) (premise : Fm 0)
  (validity : ∀ η → Model.WithSeed.⟦_⟧ S premise η) where
  open Base.WithSeed S

  with-table : ∀ {g p} → Valid g (Imp premise p) → Valid g p
  with-table h .wherever η hs = h .wherever η hs (validity η)

  accepted : ∀ π {g p} → check π ≡ just (g ⊦ Imp premise p) → Valid g p
  accepted π ok = with-table (checked π ok)

  bundle : ∀ d {g p} → checkBundle withoutMP d ≡ just (g ⊦ Imp premise p) → Valid g p
  bundle d ok = with-table (sound (derives withoutMP d ok))

  no-contradiction : ∀ d → checkBundle withoutMP d ≡ just ([] ⊦ Imp premise Bot) → ⊥
  no-contradiction d ok = bundle d ok .wherever (λ _ → Nil) []

  pointwise : ∀ d f → checkBundle withoutMP d ≡ just ([] ⊦ Imp premise (total f)) →
    ∀ x → Certified (terminatesAt f x)
  pointwise d f ok = at-input S f {λ _ → Nil} (bundle d ok .wherever (λ _ → Nil) [])

open Given Table.choice Plain.premise valid public
module Higher = Given (Relative.choice em) Upper.premise (Relative.valid em)
