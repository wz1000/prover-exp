{-# OPTIONS --safe #-}

module Shared.Difference.Omega.Examples where

open import Shared.Difference.Omega.Programs
open import Shared.Difference.Omega.Machine using (report; copy; batch)
open import Shared.Difference.Omega.Tables using (module Table)
open import Shared.Difference.Omega.Enumerate using (enumerate; module Output)
open import Shared.Difference.Omega.CompileBack using (specialize)
open import Shared.Difference.Omega.Traces using (module Simulation)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- At bound zero the only candidate is the identity program.
certificate : Tree
certificate = ø · Table.encodeTable 1 (λ _ → Simulation.finite ø 1 (λ _ → ø) 1) (λ _ → 1)

yesTest noTest : Tree
yesTest = const (write (just 1))
noTest = const ø

opaque
  unfolding Output.accepts

  first-hit : enumerate yesTest 0 certificate ≡ just (5 , [])
  first-hit = refl

  absent : enumerate noTest 0 certificate ≡ nothing
  absent = refl

  malformed : enumerate yesTest 0 ø ≡ nothing
  malformed = refl

emit : Tree → Tree
emit x = const (x · ø)

switched : batch (copy yesTest (emit (num 2)) (emit ø) (emit (num 3))) 2 ≡
  num 3 ∷ num 3 ∷ []
switched = refl

asks : Tree
asks = const (num 3 · num 1 · ø)

early : report (specialize asks (emit (num 1))) (emit (num 1)) 0 ≡ nothing
early = refl

later : report (specialize asks (emit (num 1))) (emit (num 1)) 2 ≡ just 3
later = refl
