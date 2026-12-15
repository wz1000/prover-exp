{-# OPTIONS --safe #-}

-- How many more times an index can change its bit within a round. In a round
-- an index shows neither, one or both private tokens, and this only grows;
-- while it shows exactly one it predicts that side's designation: positive
-- in the positive phase, and in the negative phase positive unless it is the
-- negative side. So in the positive phase it can change once towards yes,
-- and once more after the decision; a designated round, whose negative side
-- is the one the index does not show alone at the decision, allows one change
-- in all. The allowance never grows, falls by one at each change, and is at
-- most two in a round, one in a designated round.
open import Shared.Difference.Omega.Numbering using (Numbering)
open import Shared.Difference.Omega.Programs using (Tree)
open import Data.List using (List)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_)

module Shared.Difference.Separation.Allowance (N : Numbering)
  (tokens : Numbering.Obs N → List (ℕ × ℕ))
  (family : ℕ → ℕ → ℕ → Tree → Maybe (Numbering.Obs N))
  (bound : ℕ → ℕ) where

open import Shared.Difference.Budget using (Side; first; second)
open import Shared.Difference.Separation.Construction N tokens family bound using (Phase; positive; negative; rule)
open import Data.Bool using (Bool; true; false; not; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕₚ
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

data Status : Set where
  none : Status
  one : Side → Status
  both : Status

status : Bool → Bool → Status
status false false = none
status true false = one first
status false true = one second
status true true = both

sameSide : Side → Side → Bool
sameSide first first = true
sameSide second second = true
sameSide _ _ = false

-- The bit predicted for a side: yes unless it is the negative side.
predicted : Phase → Side → Bool
predicted positive _ = true
predicted (negative σ) σ′ = not (sameSide σ′ σ)

guess : Phase → Status → Maybe Bool
guess φ (one σ) = just (predicted φ σ)
guess φ _ = nothing

-- The side a designated index protects: the other one when it shows one alone.
protect : Status → Side
protect (one first) = second
protect _ = first

rule-protect : ∀ f s → rule f s ≡ protect (status f s)
rule-protect false false = refl
rule-protect true false = refl
rule-protect false true = refl
rule-protect true true = refl

differs : Bool → Bool → ℕ
differs true true = 0
differs false false = 0
differs _ _ = 1

cost : Bool → ℕ
cost b = differs b true

extra : Phase → Bool → ℕ
extra positive false = 1
extra _ _ = 0

unseen : Phase → Bool → Bool → ℕ
unseen positive false b = suc (cost b)
unseen _ _ _ = 1

-- The changes still possible in the round.
allow : Phase → Bool → Status → Bool → ℕ
allow φ d none b = unseen φ d b
allow φ d (one σ) b = extra φ d + differs b (predicted φ σ)
allow φ d both b = 0

-- One stage changes the bit or not.
data Change (g : Maybe Bool) (b : Bool) : Bool → ℕ → Set where
  keep : Change g b b 0
  turn : g ≡ just (not b) → Change g b (not b) 1

-- What an index shows only grows.
data Grows : Status → Status → Set where
  stay : ∀ {x} → Grows x x
  start : ∀ {y} → Grows none y
  finish : ∀ {x} → Grows x both

grows : ∀ {f s f′ s′} → (f ≡ true → f′ ≡ true) → (s ≡ true → s′ ≡ true) → Grows (status f s) (status f′ s′)
grows {false} {false} _ _ = start
grows {true} {false} {true} {false} _ _ = stay
grows {true} {false} {true} {true} _ _ = finish
grows {true} {false} {false} mf _ with mf refl
... | ()
grows {false} {true} {false} {true} _ _ = stay
grows {false} {true} {true} {true} _ _ = finish
grows {false} {true} {_} {false} _ ms with ms refl
... | ()
grows {true} {true} {true} {true} _ _ = stay
grows {true} {true} {false} mf _ with mf refl
... | ()
grows {true} {true} {true} {false} _ ms with ms refl
... | ()


private
  differs≤1 : ∀ a b → differs a b ≤ 1
  differs≤1 true true = z≤n
  differs≤1 true false = s≤s z≤n
  differs≤1 false true = s≤s z≤n
  differs≤1 false false = z≤n

  just-injective : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  just-injective refl = refl

  spend : ∀ x g b → g ≡ not b → 1 + (x + differs (not b) g) ≤ x + differs b g
  spend x _ true refl = ℕₚ.≤-reflexive (trans (cong suc (ℕₚ.+-identityʳ x)) (ℕₚ.+-comm 1 x))
  spend x _ false refl = ℕₚ.≤-reflexive (trans (cong suc (ℕₚ.+-identityʳ x)) (ℕₚ.+-comm 1 x))

  oneMore : ∀ x g b → g ≡ not b → 1 ≤ x + differs b g
  oneMore x _ true refl = ℕₚ.m≤n+m 1 x
  oneMore x _ false refl = ℕₚ.m≤n+m 1 x

  unseen≥1 : ∀ φ d b → 1 ≤ unseen φ d b
  unseen≥1 positive false b = s≤s z≤n
  unseen≥1 positive true b = s≤s z≤n
  unseen≥1 (negative _) _ b = s≤s z≤n

  shownBelow : ∀ φ d σ b → allow φ d (one σ) b ≤ unseen φ d b
  shownBelow positive false σ b = ℕₚ.≤-refl
  shownBelow positive true σ b = differs≤1 b true
  shownBelow (negative σ′) d σ b = differs≤1 b _

-- Within a phase the allowance pays for each change.
within : ∀ φ d {x y} → Grows x y → ∀ {b b′ δ} → Change (guess φ x) b b′ δ → δ + allow φ d y b′ ≤ allow φ d x b
within φ d stay keep = ℕₚ.≤-refl
within φ d (stay {none}) (turn ())
within φ d (stay {one σ}) {b} (turn e) = spend (extra φ d) (predicted φ σ) b (just-injective e)
within φ d (stay {both}) (turn ())
within φ d (start {y}) {b} keep = startBelow y
  where
    startBelow : ∀ y → allow φ d y b ≤ unseen φ d b
    startBelow none = ℕₚ.≤-refl
    startBelow (one σ) = shownBelow φ d σ b
    startBelow both = z≤n
within φ d start (turn ())
within φ d finish keep = z≤n
within φ d (finish {none}) (turn ())
within φ d (finish {one σ}) {b} (turn e) = oneMore (extra φ d) (predicted φ σ) b (just-injective e)
within φ d (finish {both}) (turn ())

-- Each change is paid by the allowance.
spent : ∀ φ d {x b b′ δ} → Change (guess φ x) b b′ δ → δ ≤ allow φ d x b
spent φ d keep = z≤n
spent φ d {none} (turn ())
spent φ d {one σ} {b} (turn e) = oneMore (extra φ d) (predicted φ σ) b (just-injective e)
spent φ d {both} (turn ())

negativeAllow : ∀ σ d x b → allow (negative σ) d x b ≤ 1
negativeAllow σ d none b = ℕₚ.≤-refl
negativeAllow σ d (one σ′) b = differs≤1 b _
negativeAllow σ d both b = z≤n

capOf : Bool → ℕ
capOf true = 1
capOf false = 2

positiveAllow : ∀ d x b → allow positive d x b ≤ capOf d
positiveAllow true none b = ℕₚ.≤-refl
positiveAllow true (one σ) b = differs≤1 b true
positiveAllow true both b = z≤n
positiveAllow false none b = s≤s (differs≤1 b true)
positiveAllow false (one σ) b = s≤s (differs≤1 b true)
positiveAllow false both b = z≤n

-- At the decision of a round the allowance pays as well; in a designated round
-- the negative side is the one protected.
decision : ∀ d σd d′ {x y} → Grows x y → ∀ {b b′ δ} → Change (guess positive x) b b′ δ →
  (d ≡ true → σd ≡ protect x) → δ + allow (negative σd) d′ y b′ ≤ allow positive d x b
decision d σd d′ (stay {none}) {b} keep _ = ℕₚ.≤-trans (negativeAllow σd d′ none b) (unseen≥1 positive d b)
decision d σd d′ (stay {none}) (turn ())
decision false σd d′ (stay {one σ}) {b} keep _ = ℕₚ.≤-trans (negativeAllow σd d′ (one σ) b) (s≤s z≤n)
decision false σd d′ (stay {one σ}) {false} (turn e) _ = s≤s (negativeAllow σd d′ (one σ) true)
decision true σd d′ (stay {one first}) {b} keep p =
  subst (λ z → allow (negative z) d′ (one first) b ≤ differs b true) (sym (p refl)) ℕₚ.≤-refl
decision true σd d′ (stay {one second}) {b} keep p =
  subst (λ z → allow (negative z) d′ (one second) b ≤ differs b true) (sym (p refl)) ℕₚ.≤-refl
decision true σd d′ (stay {one first}) {false} (turn e) p =
  subst (λ z → 1 + allow (negative z) d′ (one first) true ≤ 1) (sym (p refl)) ℕₚ.≤-refl
decision true σd d′ (stay {one second}) {false} (turn e) p =
  subst (λ z → 1 + allow (negative z) d′ (one second) true ≤ 1) (sym (p refl)) ℕₚ.≤-refl
decision d σd d′ (stay {one σ}) {true} (turn ())
decision d σd d′ (stay {both}) keep _ = z≤n
decision d σd d′ (stay {both}) (turn ())
decision d σd d′ (start {y}) {b} keep _ = ℕₚ.≤-trans (negativeAllow σd d′ y b) (unseen≥1 positive d b)
decision d σd d′ start (turn ())
decision d σd d′ finish keep _ = z≤n
decision d σd d′ (finish {none}) (turn ())
decision d σd d′ (finish {one σ}) {false} (turn e) _ = ℕₚ.m≤n+m 1 (extra positive d)
decision d σd d′ (finish {one σ}) {true} (turn ())
decision d σd d′ (finish {both}) (turn ())
