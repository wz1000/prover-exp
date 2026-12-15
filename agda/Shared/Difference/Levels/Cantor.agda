{-# OPTIONS --safe #-}

-- Every ordinal below ω^ω in Cantor normal form, α = ω^(e₁) + ⋯ + ω^(eₘ) with
-- e₁ ≥ ⋯ ≥ eₘ, as a presentation with a normal form: the stack of its
-- exponents from the last summand down, the exponent 0 a singleton and k + 1
-- the power block of the vectors of k + 1 coefficients.
module Shared.Difference.Levels.Cantor where

open import Shared.Difference.Levels.Presentation using (Presentation)
open import Shared.Difference.Levels.Powers using (Kind; one; power)
open import Shared.Difference.Levels.VectorBlock using (vectors)
import Shared.Difference.Levels.Form as Form
open import Data.List using (List; []; _∷_; replicate)
open import Data.Nat as ℕ using (ℕ; _≤_)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product using (_×_; _,_)
open import Data.Unit using (⊤; tt)

open import Shared.Difference.Levels.VectorBlock public using (vecOf; lex?)

kindOf : ℕ → Kind
kindOf ℕ.zero = one
kindOf (ℕ.suc k) = power (vectors k)

open import Shared.Difference.Levels.Stacks kindOf public

-- The exponents from the top: each at most the next.
Sorted : List ℕ → Set
Sorted [] = ⊤
Sorted (e ∷ []) = ⊤
Sorted (e ∷ e′ ∷ T) = e ≤ e′ × Sorted (e′ ∷ T)

fine : ∀ {T} → Sorted T → Fine T
fine {[]} _ = tt
fine {e ∷ []} _ = tt
fine {e ∷ e′ ∷ T} (le , sorted) = up e e′ le , fine sorted
  where
    up : ∀ e e′ → e ≤ e′ → Powered (kindOf e) → Powered (kindOf e′)
    up (ℕ.suc _) (ℕ.suc _) _ _ = tt

cantor : ∀ {T} → Stack T → Sorted T → Presentation
cantor st sorted = stacked st (fine sorted)

normal : ∀ {T} (st : Stack T) (sorted : Sorted T) → Form.Normal (cantor st sorted)
normal st sorted = normalForm st (fine sorted)

-- ω^k, one block.
omegaPower : ℕ → Presentation
omegaPower k = cantor (bottom k) tt

-- ω·(k + 1), k + 1 blocks ω.
times : ∀ k → Stack (replicate (ℕ.suc k) 1)
times ℕ.zero = bottom 1
times (ℕ.suc k) = over 1 (times k)

timesSorted : ∀ k → Sorted (replicate (ℕ.suc k) 1)
timesSorted ℕ.zero = tt
timesSorted (ℕ.suc k) = ≤-refl , timesSorted k

multiple : ℕ → Presentation
multiple k = cantor (times k) (timesSorted k)
