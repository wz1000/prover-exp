{-# OPTIONS --safe #-}

-- What the three predicates mean.
module Model where

open import Data.Integer using (ℤ)
open import Data.Product using (Σ-syntax)

open import Definition using (below)
open import Evaluation using (Evalᵣ)
open import Syntax
open import Types

-- A level under the lowest has the types of the lowest.
Typeᴹ : ℤ → Tree → Tree → Set
Typeᴹ l = OfLevel.Ty (below l)

-- The same member of a type: of it as the same type as itself.
Memberᴹ : ℤ → Tree → Tree → Tree → Set
Memberᴹ l A a b = Σ[ p ∈ OfLevel.Ty (below l) A A ] OfLevel.El (below l) p a b

open import Semantics Evalᵣ Typeᴹ Memberᴹ public
open import Unfolding Evalᵣ Typeᴹ Memberᴹ public
