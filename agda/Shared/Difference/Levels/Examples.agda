{-# OPTIONS --safe #-}

-- The family computed at ω·2 for tree programs, by computation. At bound zero
-- the only candidate is the identity program, so a strategy is one choice
-- and a certificate has one cell. A lower test that reports 1 at once gives
-- the lower rank 2·(1 + 1) + 1 = 5 with no demands; with the lower test
-- silent, an upper test that reports 1 gives the upper rank ω + 5.
module Shared.Difference.Levels.Examples where

open import Shared.Difference.Omega.Programs using (Tree; ø; _·_; const; write)
open import Shared.Difference.Omega.Trees using (numbering)
open import Shared.Difference.Levels.Trees using (twice)
import Shared.Difference.Levels.TwoTests numbering as Two
open import Shared.Difference.Levels.OmegaTwo using (omega·2; normal)
open import Shared.Difference.Levels.Forward numbering omega·2 normal (Two.tracking twice)
  using (module Machine)
open import Data.Fin using (zero)
open import Data.List using ([]; length; lookup)
open import Data.Maybe using (just; nothing)
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

yesTest noTest : Tree
yesTest = const (write (just 1))
noTest = const ø

module AtZero (p q : Tree) = Machine (p , q) 1 (λ _ → ø)

lowerCertificate upperCertificate : Tree
lowerCertificate = AtZero.encodeTicket yesTest noTest
  (AtZero.ticket zero (inj₁ ((zero , zero , zero) , inj₂ tt)) (λ _ → 1))
upperCertificate = AtZero.encodeTicket noTest yesTest
  (AtZero.ticket zero (inj₂ tt) (λ _ → 1))

lower-hit : AtZero.emit yesTest noTest lowerCertificate ≡ just (inj₁ 5 , [])
lower-hit = refl

upper-hit : AtZero.emit noTest yesTest upperCertificate ≡ just (inj₂ 5 , [])
upper-hit = refl

-- When both tests report, the record of the upper certificate lies in the
-- lower block: it costs nothing there and casts no vote, so the open is at
-- ω + 0, above the lower open at 5.
overtaken : AtZero.emit yesTest yesTest upperCertificate ≡ just (inj₂ 0 , [])
overtaken = refl

silent : AtZero.emit noTest noTest lowerCertificate ≡ nothing
silent = refl
