{-# OPTIONS --safe #-}

module Shared.Difference.Opens where

open import Shared.Difference.Blocks using (module Codes)
open import Shared.Difference.Finite
open import Shared.Difference.Patterns using (Patterns; module Build)
open import Shared.Difference.Translation using (module Slice)
open import Data.Fin using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ<n; toℕ-fromℕ<)
open import Data.Nat using (ℕ; suc; _≤_; _<_)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)

module Basis {c n : ℕ} (L : Codes.Code c n) (plans : Build.Plans L) (default : Fin (suc c))
  {X : Set} (out : Fin n → ℕ → X → Set)
  (size : Fin n → ℕ → ℕ) (list : ∀ i k → Fin (size i k) → X)
  (sound : ∀ i k a → out i k (list i k a))
  (complete : ∀ i k x → out i k x → ∃ λ a → list i k a ≡ x)
  where

  open Slice L default
  module P = Patterns plans

  module Stages (rank : Strategy → ℕ → T.Rank) where
    record Ticket : Set where
      constructor ticket
      field
        initial : Fin n
        patternAt : P.Pattern
        time : ⟦ P.slots patternAt ⟧ → ℕ

      Cell = ⟦ P.slots patternAt ⟧

      key : Cell → Strategy
      key j = initial , P.key patternAt j

      source : Cell → ℕ → Fin n
      source j k = T.source (key j) (rank (key j) k)

      drop : Cell → ℕ → Set
      drop _ 0 = ⊤
      drop j (suc k) = T._≺_ (rank (key j) (suc k)) (rank (key j) k)

      valid : Set
      valid = ∀ j → drop j (time j) × rank (key j) (time j) ≡ inj₁ (P.request patternAt j)

      result = P.result patternAt

      Needs : (X → Set) → Set
      Needs E = ∀ j (s : Fin (time j)) → let k = toℕ s in
        ∀ a → E (list (source j k) k a)

    module Point (E : X → Set)
      (grows : ∀ i {s t x} → s ≤ t → out i s x → out i t x)
      (start : ∀ s → rank s 0 ≡ inj₂ tt)
      (step : ∀ s k → rank s (suc k) ≡ rank s k ⊎ T._≺_ (rank s (suc k)) (rank s k))
      (d : Fin n) (answer : Fin (suc c)) where

      open Run out E grows rank start step d answer

      record-drop : ∀ w j k → At.Record (Ticket.key w j) k →
        Ticket.drop w j k × At.Compatible (Ticket.key w j) k
      record-drop w j 0 r = tt , r
      record-drop w j (suc k) (p , q) = q , p

      to-open : ∀ r → Hit r → ∃ λ w → Ticket.result w ≡ r × Ticket.valid w × Ticket.Needs w E
      to-open r (i , hit) with P.read (λ s q → Seen (i , s) (inj₁ q)) r hit
      ... | p , refl , seen = w , refl , valid , needs
        where
          w = ticket i p (λ j → proj₁ (seen j))
          info = λ j → record-drop w j _ (proj₁ (proj₂ (seen j)))

          valid : Ticket.valid w
          valid j = proj₁ (info j) , proj₂ (proj₂ (seen j))

          needs : Ticket.Needs w E
          needs j s a = proj₂ (info j) (toℕ<n s) (sound _ _ a)

      from-open : ∀ w → Ticket.valid w → Ticket.Needs w E → Hit (Ticket.result w)
      from-open w valid needs = initial , P.write _ patternAt seen
        where
          open Ticket w hiding (valid)
          before : ∀ j → At.Compatible (key j) (time j)
          before j {k} {x} lt emitted with complete (source j k) k x emitted
          ... | a , refl = at k lt a
            where
              at : ∀ t → t < time j → ∀ b → E (list (source j t) t b)
              at t bound = subst (λ u → ∀ b → E (list (source j u) u b))
                (toℕ-fromℕ< bound) (needs j (fromℕ< bound))

          make : ∀ j k → At.Compatible (key j) k → drop j k → At.Record (key j) k
          make j 0 prefix _ = prefix
          make j (suc _) prefix lt = prefix , lt

          seen : ∀ j → Seen (key j) (inj₁ (P.request patternAt j))
          seen j = time j , make j (time j) (before j) (proj₁ (valid j)) , proj₂ (valid j)
