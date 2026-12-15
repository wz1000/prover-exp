{-# OPTIONS --safe #-}

module Markov.Kernel.Certificates where

open import Data.List using ([])
open import Data.Maybe using (just)
open import Data.Product using (∃; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Markov.Kernel.Discharge using (apply-markov; discharge)
import Shared.Kernel.Bundle as Bundle
open import Shared.Kernel.Certificates using (certificate; accepted)
import Shared.Kernel.Discharge as Table
open import Shared.Kernel.Rules
open import Shared.Kernel.Step
open import Shared.Kernel.Syntax

private
  variable
    m : Logic
    p : Fm 0

Proves : Logic → Fm 0 → Set
Proves m p = ∃ λ (π : ProofFor m) → replay π ≡ just ([] ⊦ p)

private
  certify : [] ⊢[ m ] p → Proves m p
  certify d = certificate d , accepted d

to-base : Proves withMP p → Proves withoutMP (Imp markovNil p)
to-base (π , ok) = certify (discharge (replay-derives π ok))

from-base : Proves withoutMP (Imp markovNil p) → Proves withMP p
from-base (π , ok) = certify (apply-markov (check-derives π ok))

bundle-to-base : ∀ b → Bundle.checkBundle withMP b ≡ just ([] ⊦ p) →
                 Proves withoutMP (Imp markovNil p)
bundle-to-base b ok = to-base (Bundle.accepted withMP b ok)

bundle-from-base : ∀ b → Bundle.checkBundle withoutMP b ≡ just ([] ⊦ Imp markovNil p) →
                   Proves withMP p
bundle-from-base b ok = from-base (Bundle.accepted withoutMP b ok)

discharge-citation : ∀ key b → Table.grant markovNil key b ≡ just ([] ⊦ p) →
  Bundle.checkBundle withoutMP (Table.discharge markovNil key b) ≡ just ([] ⊦ Imp markovNil p)
discharge-citation = Table.conditional markovNil (λ _ → refl)
