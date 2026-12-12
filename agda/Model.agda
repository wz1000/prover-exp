{-# OPTIONS --safe #-}

-- What the three predicates mean.
module Model where

open import Data.Nat using (ℕ)
open import Data.Product using (Σ-syntax)

open import Evaluation using (Evalᵣ)
open import Syntax
open import Types

Typeᴹ : ℕ → Tree → Tree → Set
Typeᴹ l = OfLevel.Ty l

-- The same member of a type: of it as the same type as itself.
Memberᴹ : ℕ → Tree → Tree → Tree → Set
Memberᴹ l A a b = Σ[ p ∈ OfLevel.Ty l A A ] OfLevel.El l p a b

open import Semantics Evalᵣ Typeᴹ Memberᴹ public
open import Unfolding Evalᵣ Typeᴹ Memberᴹ public
