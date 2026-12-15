{-# OPTIONS --safe #-}

-- The separation at one presentation of ω: for a numbering, a reading of
-- observations as token lists, a reading of every code as a family on rank
-- codes and a bound for each attempt, requirement i addresses the code at
-- position i of the enumeration of codes by length. With excluded middle,
-- given that each point has a name within its attempt's bound and that the
-- index test has a code, the presentation of the construction, its space and
-- its property witness Separation: the property is in the Markov class at
-- that presentation and no family given by a code puts it at its level.
open import Shared.Difference.Omega.Numbering using (Numbering)
open import Shared.Difference.Omega.Programs using (Tree)
open import Data.List using (List)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_)

module Shared.Difference.Separation.Theorem (N : Numbering)
  (tokens : Numbering.Obs N → List (ℕ × ℕ))
  (obs : List (ℕ × ℕ) → Numbering.Obs N)
  (tokens-obs : ∀ F → tokens (obs F) ≡ F)
  (raw : Numbering.Code N → ℕ → ℕ → Tree → Maybe (Numbering.Obs N))
  (bound : ℕ → ℕ) where

open Numbering N hiding (fix; fixed; Point; grows)
open import Shared.Difference.Omega.Programs using (diagonal; nat)
open import Shared.Difference.Levels.Powers using (pairCode; paired)
open import Shared.Difference.Levels.Presentation using (Presentation)
open import Shared.Difference.Levels.Separation N using (Separation; module At′)
open import Shared.Difference.Levels.Classes N using (module At)
open import Shared.Difference.Omega.Classes N using (Space)
open import Shared.Difference.Omega.Levels using (Classical)
open import Data.Empty using (⊥)
open import Data.List using ([]; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing; maybe′)
open import Data.Nat using (zero; suc)
import Data.Nat.Properties as ℕₚ
open import Data.Product using (∃; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Relation.Nullary using (¬_)

private
  nthOf : ∀ {A : Set} → List A → ℕ → Maybe A
  nthOf [] _ = nothing
  nthOf (x ∷ _) zero = just x
  nthOf (_ ∷ xs) (suc n) = nthOf xs n

  positionOf : ∀ {A : Set} (xs : List A) {x} → x ∈ xs → ∃ λ p → nthOf xs p ≡ just x
  positionOf (y ∷ ys) (here refl) = 0 , refl
  positionOf (y ∷ ys) (there m) = let p , np = positionOf ys m in suc p , np

-- The code requirement i addresses: the one at position j among those of length at most n, for i the pair (n, j).
codeAt : ℕ → Maybe Code
codeAt i = nthOf (upto (proj₁ (diagonal i))) (proj₂ (diagonal i))

family : ℕ → ℕ → ℕ → Tree → Maybe Obs
family i k r z = maybe′ (λ u → raw u k r z) nothing (codeAt i)

-- Every code is addressed by some requirement.
addressed : ∀ u → ∃ λ i → codeAt i ≡ just u
addressed u = let p , np = positionOf (upto (len u)) (listed (len u) u ℕₚ.≤-refl) in
  pairCode (len u) p , trans (cong (λ d → nthOf (upto (proj₁ d)) (proj₂ d)) (paired (len u) p)) np

open import Shared.Difference.Separation.Construction N tokens family bound using (presentation; ofTypeω)
open import Shared.Difference.Separation.Objects N tokens obs tokens-obs family bound
open import Shared.Difference.Separation.KHalf N tokens obs tokens-obs family bound using (kHalf)
open import Shared.Difference.Separation.MarkovHalf N tokens obs tokens-obs family bound using (markovHalf)

-- A code read as a family at a presentation: on the codes of its ranks.
opens : (P : Presentation) → Code → At.Opens P
opens P u k β z = raw u k (Presentation.encode P β) z

-- The hypotheses: excluded middle, a name of each point within its attempt's
-- bound, and a code for the index test.
record Hypotheses : Set₁ where
  field
    classical : Classical
    named : ∀ (x : Point) → Bounded (bound (proj₁ (proj₁ x))) (Space.E space x)
    coded : ∃ λ p → ∀ e q → (Test p e q → ∃ λ z → index e (nat z) ≡ just q) ×
      ((∃ λ z → index e (nat z) ≡ just q) → Test p e q)

open Level using (transport; literal; cases; reading)
open Level.Over space using (Markov; KBy; InOpen; module Cases)

private
  readJust : ∀ m {q} → reading m ≡ just q → m ≡ just q
  readJust (just q′) eq = eq

  readOf : ∀ {m q} → m ≡ just q → reading m ≡ just q
  readOf refl = refl

-- The separation, under the hypotheses.
separation : Hypotheses → Separation opens
separation H = presentation , ofTypeω , space , property , markov , separated
  where
    open Hypotheses H
    p = proj₁ coded

    markov : Markov property
    markov = p , λ x e names → literal classical
      (transport (λ q → λ { (z , iq) → let s , rp = proj₂ (proj₂ coded e q) (z , iq) in s , readOf rp })
        (λ q → λ { (s , rp) → proj₁ (proj₂ coded e q) (s , readJust (report p e s) rp) })
        (markovHalf classical x e names))

    separated : ∀ u → ¬ KBy (opens presentation u) property
    separated u ok = let i , ci = addressed u in kHalf classical named i (λ k x bnd →
      transport (λ β → λ { (z , v , eq , ev) → z , v , trans (fam≡ i ci k β z) eq , ev })
        (λ β → λ { (z , v , eq , ev) → z , v , trans (sym (fam≡ i ci k β z)) eq , ev })
        (cases (ok k x bnd)))
      where
        fam≡ : ∀ i → codeAt i ≡ just u → ∀ k β z → family i k β z ≡ raw u k β z
        fam≡ i ci k β z = cong (maybe′ (λ u′ → raw u′ k β z) nothing) ci
