{-# OPTIONS --safe #-}

-- The pigeonhole in place of positions. For a decidable strict order on
-- codes, the number of codes below n that lie below a code rises strictly
-- along the order among the codes below n, and is less than n for a code
-- below n. So a chain falling in the order from a code below n has fewer
-- than n members below its top.
open import Data.Empty using (⊥)
open import Data.Nat using (ℕ)
open import Relation.Nullary using (Dec)

module Shared.Difference.Separation.Count {_≺_ : ℕ → ℕ → Set} (_≺?_ : ∀ q r → Dec (q ≺ r))
  (≺-irrefl : ∀ {q} → q ≺ q → ⊥) (≺-trans : ∀ {q r p} → q ≺ r → r ≺ p → q ≺ p) where

open import Data.Empty using (⊥-elim)
open import Data.Nat using (zero; suc; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (m≤n⇒m≤1+n; m≤n⇒m<n∨m≡n; n≤1+n; ≤-trans)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl; subst)
open import Relation.Nullary using (yes; no)

-- The codes below n that lie below r.
under : ℕ → ℕ → ℕ
under r zero = 0
under r (suc n) with n ≺? r
... | yes _ = suc (under r n)
... | no _ = under r n

under-mono : ∀ {q r} → q ≺ r → ∀ n → under q n ≤ under r n
under-mono qr zero = z≤n
under-mono {q} {r} qr (suc n) with n ≺? q | n ≺? r
... | yes _ | yes _ = s≤s (under-mono qr n)
... | yes nq | no nr = ⊥-elim (nr (≺-trans nq qr))
... | no _ | yes _ = m≤n⇒m≤1+n (under-mono qr n)
... | no _ | no _ = under-mono qr n

under-strict : ∀ {q r} → q ≺ r → ∀ n → q < n → under q n < under r n
under-strict {q} {r} qr (suc n) (s≤s le) with n ≺? q | n ≺? r | m≤n⇒m<n∨m≡n le
... | yes _ | yes _ | inj₁ lt = s≤s (under-strict qr n lt)
... | yes nq | yes _ | inj₂ refl = ⊥-elim (≺-irrefl nq)
... | yes nq | no nr | _ = ⊥-elim (nr (≺-trans nq qr))
... | no _ | yes _ | _ = s≤s (under-mono qr n)
... | no _ | no _ | inj₁ lt = under-strict qr n lt
... | no _ | no nr | inj₂ refl = ⊥-elim (nr qr)

under-bound : ∀ r n → under r n ≤ n
under-bound r zero = z≤n
under-bound r (suc n) with n ≺? r
... | yes _ = s≤s (under-bound r n)
... | no _ = m≤n⇒m≤1+n (under-bound r n)

under-less : ∀ r n → r < n → under r n < n
under-less r (suc n) (s≤s le) with n ≺? r | m≤n⇒m<n∨m≡n le
... | yes _ | inj₁ lt = s≤s (under-less r n lt)
... | yes nr | inj₂ refl = ⊥-elim (≺-irrefl nr)
... | no _ | _ = s≤s (under-bound r n)
