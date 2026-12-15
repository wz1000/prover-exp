{-# OPTIONS --safe #-}

-- The decisions of CnfBlock as Boolean functions written the way programs
-- compute them: the order of terms, normality, exponents in [1, a), the limit
-- part a code decodes to, and the order of the ranks of the power block of
-- ω^a. Each is proved to be the decision it stands for.
module Shared.Difference.Levels.EpsilonTerms where

open import Shared.Ordinals.Cantor using
  (Cnf; 𝟎; ω^_+_; _<ᶜ_; zero<; head<; tail<; _≤ᶜ_; 𝟎≤; Normal; ω^_+_[_]; exp)
  renaming (_<?_ to _<ᶜ?_)
open import Shared.Difference.Levels.CnfBlock using
  (_≟ᶜ_; normal?; below?; Below; []; _∷_; dec; module Block)
open import Shared.Difference.Omega.Programs using (diagonal)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat as ℕ using (ℕ; suc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong₂)
open import Relation.Nullary using (Dec; yes; no; does)

false≢true : false ≡ true → ⊥
false≢true ()

-- A Boolean true exactly when P holds is the decision of P.
reflects : ∀ {P : Set} (b : Bool) (d : Dec P) → (b ≡ true → P) → (P → b ≡ true) → b ≡ does d
reflects true (yes _) _ _ = refl
reflects true (no ¬p) to _ = ⊥-elim (¬p (to refl))
reflects false (yes p) _ from = from p
reflects false (no _) _ _ = refl

-- The order of terms: 𝟎 first, then by exponent, then by what is added.
lessᵇ : Cnf → Cnf → Bool
lessᵇ _ 𝟎 = false
lessᵇ 𝟎 (ω^ _ + _) = true
lessᵇ (ω^ a + b) (ω^ c + d) = if lessᵇ a c then true else (if does (a ≟ᶜ c) then lessᵇ b d else false)

less-to : ∀ x y → lessᵇ x y ≡ true → x <ᶜ y
less-to 𝟎 (ω^ _ + _) _ = zero<
less-to (ω^ a + b) (ω^ c + d) h with lessᵇ a c in eq
... | true = head< (less-to a c eq)
... | false with a ≟ᶜ c
...   | yes refl = tail< (less-to b d h)
...   | no _ = ⊥-elim (false≢true h)

less-from : ∀ x y → x <ᶜ y → lessᵇ x y ≡ true
less-from 𝟎 (ω^ _ + _) zero< = refl
less-from (ω^ a + b) (ω^ c + d) (head< p) rewrite less-from a c p = refl
less-from (ω^ a + b) _ (tail< {d = d} p) with lessᵇ a a
... | true = refl
... | false with a ≟ᶜ a
...   | yes _ = less-from b d p
...   | no ne = ⊥-elim (ne refl)

lessᵇ-does : ∀ x y → lessᵇ x y ≡ does (x <ᶜ? y)
lessᵇ-does x y = reflects (lessᵇ x y) (x <ᶜ? y) (less-to x y) (less-from x y)

-- The leading exponent of b at most a.
leadsᵇ : Cnf → Cnf → Bool
leadsᵇ 𝟎 a = true
leadsᵇ (ω^ e + _) a = if lessᵇ e a then true else does (e ≟ᶜ a)

leads-to : ∀ b a → leadsᵇ b a ≡ true → exp b ≤ᶜ a
leads-to 𝟎 a _ = 𝟎≤
leads-to (ω^ e + _) a h with lessᵇ e a in eq
... | true = inj₁ (less-to e a eq)
... | false with e ≟ᶜ a
...   | yes same = inj₂ same
...   | no _ = ⊥-elim (false≢true h)

leads-from : ∀ b a → exp b ≤ᶜ a → leadsᵇ b a ≡ true
leads-from 𝟎 a _ = refl
leads-from (ω^ e + _) a (inj₁ p) rewrite less-from e a p = refl
leads-from (ω^ e + _) a (inj₂ refl) with lessᵇ e e
... | true = refl
... | false with e ≟ᶜ e
...   | yes _ = refl
...   | no ne = ⊥-elim (ne refl)

normalᵇ : Cnf → Bool
normalᵇ 𝟎 = true
normalᵇ (ω^ a + b) = if normalᵇ a then (if normalᵇ b then leadsᵇ b a else false) else false

normal-to : ∀ c → normalᵇ c ≡ true → Normal c
normal-to 𝟎 _ = 𝟎
normal-to (ω^ a + b) h with normalᵇ a in ea | normalᵇ b in eb
... | true | true = ω^ normal-to a ea + normal-to b eb [ leads-to b a h ]
... | true | false = ⊥-elim (false≢true h)
... | false | _ = ⊥-elim (false≢true h)

normal-from : ∀ c → Normal c → normalᵇ c ≡ true
normal-from 𝟎 _ = refl
normal-from (ω^ a + b) (ω^ na + nb [ p ]) rewrite normal-from a na | normal-from b nb = leads-from b a p

-- Every exponent at least 1 and below A.
belowᵇ : Cnf → Cnf → Bool
belowᵇ A 𝟎 = true
belowᵇ A (ω^ 𝟎 + c) = false
belowᵇ A (ω^ (ω^ e + f) + c) = if lessᵇ (ω^ e + f) A then belowᵇ A c else false

below-to : ∀ A c → belowᵇ A c ≡ true → Below A c
below-to A 𝟎 _ = []
below-to A (ω^ (ω^ e + f) + c) h with lessᵇ (ω^ e + f) A in eq
... | true = (zero< , less-to _ A eq) ∷ below-to A c h
... | false = ⊥-elim (false≢true h)

below-from : ∀ A c → Below A c → belowᵇ A c ≡ true
below-from A 𝟎 _ = refl
below-from A (ω^ 𝟎 + c) ((() , _) ∷ _)
below-from A (ω^ (ω^ e + f) + c) ((_ , p) ∷ r) rewrite less-from _ A p = below-from A c r

-- The term a check keeps: itself if normal with exponents in [1, A), else 𝟎.
checkᶜ : Cnf → Cnf → Cnf
checkᶜ A c = if normalᵇ c then (if belowᵇ A c then c else 𝟎) else 𝟎

checks : ∀ A c → proj₁ (Block.check A c) ≡ checkᶜ A c
checks A c
  rewrite reflects (normalᵇ c) (normal? c) (normal-to c) (normal-from c)
        | reflects (belowᵇ A c) (below? A c) (below-to A c) (below-from A c)
  with normal? c | below? A c
... | yes _ | yes _ = refl
... | yes _ | no _ = refl
... | no _ | yes _ = refl
... | no _ | no _ = refl

-- (x, n) before (y, m): x before y, or x is y and n below m.
blockᵇ : Cnf → ℕ → Cnf → ℕ → Bool
blockᵇ x n y m = if lessᵇ x y then true else (if does (x ≟ᶜ y) then does (n ℕ.<? m) else false)

module Ranks (A : Cnf) where
  open Block A using (Lim; _⊏_; _⊏?_; decode)

  private
    holds : ∀ {P : Set} (d : Dec P) → does d ≡ true → P
    holds (yes p) _ = p
    holds (no _) h = ⊥-elim (false≢true h)

    decided : ∀ {P : Set} (d : Dec P) → P → does d ≡ true
    decided (yes _) _ = refl
    decided (no ¬p) p = ⊥-elim (¬p p)

  ordered : ∀ (x y : Lim) n m → blockᵇ (proj₁ x) n (proj₁ y) m ≡ does ((x , n) ⊏? (y , m))
  ordered x y n m = reflects _ ((x , n) ⊏? (y , m)) to from
    where
      to : blockᵇ (proj₁ x) n (proj₁ y) m ≡ true → (x , n) ⊏ (y , m)
      to h with lessᵇ (proj₁ x) (proj₁ y) in eq
      ... | true = inj₁ (less-to _ _ eq)
      ... | false with proj₁ x ≟ᶜ proj₁ y
      ...   | yes same = inj₂ (same , holds (n ℕ.<? m) h)
      ...   | no _ = ⊥-elim (false≢true h)

      from : (x , n) ⊏ (y , m) → blockᵇ (proj₁ x) n (proj₁ y) m ≡ true
      from (inj₁ p) rewrite less-from _ _ p = refl
      from (inj₂ (same , q)) with lessᵇ (proj₁ x) (proj₁ y)
      ... | true = refl
      ... | false with proj₁ x ≟ᶜ proj₁ y
      ...   | yes _ = decided (n ℕ.<? m) q
      ...   | no differ = ⊥-elim (differ same)

  -- The term a code decodes to, and the limit part of its rank.
  termOf : ℕ → Cnf
  termOf c = dec (suc (proj₁ (diagonal c))) (proj₁ (diagonal c))

  limitOf : ℕ → Cnf
  limitOf c = checkᶜ A (termOf c)

  orders : ∀ c d →
    blockᵇ (limitOf c) (proj₂ (diagonal c)) (limitOf d) (proj₂ (diagonal d)) ≡ does (decode c ⊏? decode d)
  orders c d = trans (cong₂ (λ x y → blockᵇ x (proj₂ (diagonal c)) y (proj₂ (diagonal d)))
    (sym (checks A (termOf c))) (sym (checks A (termOf d)))) (ordered (proj₁ (decode c)) (proj₁ (decode d)) _ _)
