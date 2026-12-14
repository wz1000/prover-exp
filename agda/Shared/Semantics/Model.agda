{-# OPTIONS --safe #-}

-- What the three predicates mean.
module Shared.Semantics.Model where

open import Data.Integer using (ℤ)
open import Data.Product using (Σ-syntax)

open import Shared.Kernel.Definition as Definition using (below)
open import Shared.Evaluation.Evaluation as Evaluation using (Evalᵣ)
open import Shared.Kernel.Syntax as Syntax
import Shared.Semantics.Types as Types

module WithSeed (S : Types.Seed) where
  open Types.WithSeed S

  -- A level under the lowest has the types of the lowest.
  Typeᴹ : ℤ → Tree → Tree → Set
  Typeᴹ l = OfLevel.Ty (below l)

  -- The same member of a type: of it as the same type as itself.
  Memberᴹ : ℤ → Tree → Tree → Tree → Set
  Memberᴹ l A a b = Σ[ p ∈ OfLevel.Ty (below l) A A ] OfLevel.El (below l) p a b

  open import Shared.Semantics.Semantics Evalᵣ Typeᴹ Memberᴹ public
  open import Shared.Semantics.Unfolding Evalᵣ Typeᴹ Memberᴹ public

open WithSeed Types.noSeed public
