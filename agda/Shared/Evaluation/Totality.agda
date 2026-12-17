{-# OPTIONS --safe #-}

module Shared.Evaluation.Totality where

open import Data.Fin.Patterns using (0F; 1F; 2F)
open import Data.Product using (_,_)

open import Shared.Evaluation.Certificate using (Certified; terminatesAt; certify-call)
open import Shared.Kernel.Syntax
open import Shared.Semantics.Types using (Seed)
import Shared.Semantics.Model as Model

total : Tree → Fm 0
total f = All (Ex (Ex (Eval (var (bound 0F)) Nil
  (CApp (CQuote (embed f)) (CQuote (var (bound 2F)))) (var (bound 1F)))))

module _ (S : Seed) where
  open Model.WithSeed S

  at-input : ∀ f {η} → ⟦ total f ⟧ η → ∀ x → Certified (terminatesAt f x)
  at-input f {η} all x with all x
  ... | v , k , p rewrite embed-sem f (η ▹ x ▹ v ▹ k) = certify-call f x p
