{-# OPTIONS --safe #-}

module Shared.Difference.Budget where

open import Data.Empty using (⊥)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using
  (+-suc; +-monoʳ-≤; +-monoˡ-≤; +-cancelˡ-≤; +-monoˡ-<; *-distribʳ-+; n≤1+n; ≤⇒≯; ≤-trans)
open import Relation.Binary.PropositionalEquality using (subst; sym)

data Snapshot : Set where neither left right both : Snapshot
data Side : Set where first second : Side

negative : Snapshot → Side
negative left = second
negative _ = first

-- Upper bounds on changes before and after the decision.
before : Snapshot → ℕ
before neither = 0
before _ = 1

after : Snapshot → Side → ℕ
after neither _ = 1
after both _ = 0
after left first = 1
after right second = 1
after _ _ = 0

saving : ∀ x → before x + after x (negative x) ≤ 1
saving neither = s≤s z≤n
saving left = s≤s z≤n
saving right = s≤s z≤n
saving both = s≤s z≤n

-- Rounds, designated turns, changes for a single index.
data Log : ℕ → ℕ → ℕ → Set where
  start : Log 0 0 0
  ordinary : ∀ {r h c a} → Log r h c → a ≤ 2 → Log (suc r) h (a + c)
  designated : ∀ {r h c a} → Log r h c → a ≤ 1 → Log (suc r) (suc h) (a + c)

cost : ∀ {r h c} → Log r h c → h + c ≤ r * 2
cost start = z≤n
cost (ordinary {r} {h} {c} log le) =
  ≤-trans (+-monoʳ-≤ h (+-monoˡ-≤ c le))
    (subst (_≤ (2 + r * 2)) (sym (+-suc h (suc c)))
      (s≤s (subst (_≤ suc (r * 2)) (sym (+-suc h c)) (s≤s (cost log)))))
cost (designated {r} {h} {c} log le) =
  s≤s (≤-trans (+-monoʳ-≤ h (+-monoˡ-≤ c le))
    (subst (_≤ suc (r * 2)) (sym (+-suc h c))
      (s≤s (cost log))))

module Reserve (J m : ℕ) where
  turns = suc J * 2
  pairs = m * turns
  rounds = suc J + pairs

  enough : ∀ {c} → Log rounds turns c → c ≤ pairs * 2
  enough {c} log = +-cancelˡ-≤ turns c _ (subst (turns + c ≤_) (*-distribʳ-+ 2 (suc J) pairs) (cost log))

  twice : ∀ j → j ≤ j * 2
  twice zero = z≤n
  twice (suc j) = s≤s (≤-trans (twice j) (n≤1+n _))

  shortage : rounds * 2 ≤ J + pairs * 2 → ⊥
  shortage le = ≤⇒≯ (subst (_≤ (J + pairs * 2)) (*-distribʳ-+ 2 (suc J) pairs) le)
    (+-monoˡ-< (pairs * 2) (s≤s (≤-trans (twice J) (n≤1+n _))))
