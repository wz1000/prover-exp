{-# OPTIONS --safe #-}

-- The space, the property and the index test of the construction. A point
-- is a side of an attempt with its final designation; its basic opens are
-- the observations all of whose tokens it holds at some stage, and finite
-- intersections join token lists. The property is the designation. The index
-- test follows, for each index, the attempt of the first token it shows: once
-- the attempt is launched, in its current round, while exactly one private
-- token is shown, it predicts the designation of that side, and each change of prediction issues
-- the next rank of the index's list, the marker pair then the pairs inserted
-- below it for an index of length at most the snapshot's stage, the pairs
-- appended at the snapshot for the others. Stated here, proved with excluded
-- middle in MarkovHalf and KHalf: that this test is correct on every name of
-- every point, and that no family puts the property at the level of the
-- presentation.
open import Shared.Difference.Omega.Numbering using (Numbering)
open import Shared.Difference.Omega.Programs using (Tree)
open import Data.List using (List)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_)

module Shared.Difference.Separation.Objects (N : Numbering)
  (tokens : Numbering.Obs N → List (ℕ × ℕ))
  (obs : List (ℕ × ℕ) → Numbering.Obs N)
  (tokens-obs : ∀ F → tokens (obs F) ≡ F)
  (family : ℕ → ℕ → ℕ → Tree → Maybe (Numbering.Obs N))
  (bound : ℕ → ℕ) where

open Numbering N hiding (fix; fixed; Point)
open import Shared.Difference.Separation.Construction N tokens family bound
open import Shared.Difference.Budget using (Side; first; second)
open import Shared.Difference.Omega.Classes N using (Space)
open import Shared.Difference.Omega.Arrays using (Contains)
open import Shared.Difference.Omega.Programs using (nat)
open import Shared.Difference.Levels.Classes N using (module At)
open import Data.Bool using (Bool; true; false; not; if_then_else_)
open import Data.Fin using (Fin; zero; suc)
open import Data.List using ([]; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.All.Properties using (++⁺; ++⁻ˡ; ++⁻ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (zero; suc; _<_; _≤_; _≤ᵇ_; _≡ᵇ_; _<ᵇ_; _+_; _*_; _∸_)
open import Data.Product using (Σ; ∃; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; subst; sym)
open import Relation.Nullary using (¬_)

open Attempt
open State

-- Side σ of attempt τ holds the token at some stage.
Holds : ℕ → Side → Token → Set
Holds τ σ x = ∃ λ t → τ < made (states t) × holds τ (round (attempts (states t) τ)) σ x ≡ true

sameSide : Side → Side → Bool
sameSide first first = true
sameSide second second = true
sameSide _ _ = false

-- Positive is membership.
designation : Attempt → Side → Fin 2
designation A σ with phase A
... | positive = suc zero
... | negative σ′ = if sameSide σ σ′ then zero else suc zero

Final : ℕ → Side → Fin 2 → Set
Final τ σ b = ∃ λ t₀ → ∀ t → t₀ ≤ t → designation (attempts (states t) τ) σ ≡ b

Point = Σ (ℕ × Side × Fin 2) λ { (τ , σ , b) → Final τ σ b }

gather : List Obs → List Token
gather [] = []
gather (v ∷ vs) = tokens v ++ gather vs

space : Space
space = record { X = Point ; E = E ; meet = λ F _ → just (obs (gather F)) ; meets = meets }
  where
    E : Point → Obs → Set
    E ((τ , σ , _) , _) v = All (Holds τ σ) (tokens v)

    to : ∀ x F → Contains (E x) F → All _ (gather F)
    to x [] _ = All.[]
    to x (v ∷ F) c = ++⁺ (c v (here refl)) (to x F λ u m → c u (there m))

    from : ∀ x F → All _ (gather F) → Contains (E x) F
    from x (v ∷ F) a u (here refl) = ++⁻ˡ (tokens v) a
    from x (v ∷ F) a u (there m) = from x F (++⁻ʳ (tokens v) a) u m

    meets : ∀ x F → (Contains (E x) F → ∃ λ z → ∃ λ v → just (obs (gather F)) ≡ just v × E x v) ×
      ((∃ λ z → ∃ λ v → just (obs (gather F)) ≡ just v × E x v) → Contains (E x) F)
    meets x F =
      (λ c → Tree.ø , _ , refl , subst (All _) (sym (tokens-obs (gather F))) (to x F c)) ,
      (λ { (_ , _ , refl , e) → from x F (subst (All _) (tokens-obs (gather F)) e) })

-- The property: the final designation.
property : Point → Fin 2
property ((_ , _ , b) , _) = b

firstTag : List Obs → Maybe ℕ
firstTag [] = nothing
firstTag (v ∷ vs) with tokens v
... | (τ , _) ∷ _ = just τ
... | [] = firstTag vs

-- The attempt an index follows: that of the first token it shows.
follows : Code → ℕ → Maybe ℕ
follows e zero = nothing
follows e (suc t) with follows e t
... | just τ = just τ
... | nothing = firstTag (stage e t)

-- The membership bit of a designation.
dbit : Fin 2 → Bool
dbit zero = false
dbit (suc _) = true

-- While exactly one private token of the round is shown, the designation of its side.
alone : Attempt → Bool → Bool → Maybe Bool
alone A true false = just (dbit (designation A first))
alone A false true = just (dbit (designation A second))
alone A _ _ = nothing

-- The bit predicted for attempt τ at stage t, once it is launched.
predictsOn : Code → ℕ → ℕ → Maybe Bool
predictsOn e t τ = if τ <ᵇ made (states t)
  then alone A (shows e t (own τ (round A) first)) (shows e t (own τ (round A) second))
  else nothing
  where A = attempts (states t) τ

-- The bit index e predicts at stage t, if it predicts one: once long enough
-- for the stage, for the attempt it follows.
predictsFor : Bool → Maybe ℕ → Code → ℕ → Maybe Bool
predictsFor true (just τ) e t = predictsOn e t τ
predictsFor _ _ e t = nothing

predicts : Code → ℕ → Maybe Bool
predicts e t = predictsFor (len e ≤ᵇ t) (follows e t) e t

same : Bool → Bool → Bool
same true b = b
same false b = not b

-- The bit and the number of changes of index e before stage t.
record Track : Set where
  constructor track
  field
    bit : Bool
    changes : ℕ

-- A prediction other than the bit changes it.
update : Maybe Bool → Track → Track
update nothing k = k
update (just b) k = if same b (Track.bit k) then k else track b (suc (Track.changes k))

tracked : Code → ℕ → Track
tracked e zero = track false 0
tracked e (suc t) = update (predicts e t) (tracked e t)

-- The c-th rank of the list of index e in attempt A.
issued : Attempt → Code → ℕ → Maybe ℕ
issued A e c with snap A
... | nothing = if c ≡ᵇ 0 then just (suc (marker A)) else nothing
... | just S with len e ≤ᵇ Snap.at S | c
...   | true | zero = just (suc (marker A))
...   | true | suc zero = just (marker A)
...   | true | suc (suc k) = if k <ᵇ pairsOf S * 2 then just (Snap.low S + (pairsOf S * 2 ∸ suc k)) else nothing
...   | false | _ = if c <ᵇ roundsOf S * 2 then just (Snap.late S + (roundsOf S * 2 ∸ suc c)) else nothing

-- The rank the index test reports for e at stage t: at a change, the next of its list.
reportFor : Maybe Bool → Maybe ℕ → Track → Code → ℕ → Maybe ℕ
reportFor (just b) (just τ) k e t =
  if same b (Track.bit k) then nothing else issued (attempts (states t) τ) e (Track.changes k)
reportFor _ _ k e t = nothing

index : Code → ℕ → Maybe ℕ
index e t = reportFor (predicts e t) (follows e t) (tracked e t) e t

module Level = At presentation
open Level.Over space

-- The two halves of claim C at this presentation: the index test classifies the
-- property on every name of every point, and given a name of length at most
-- the bound of its attempt for each point, no family of the requirements
-- puts the property at the level.
MarkovHalf : Set
MarkovHalf = Cases.ProcedureBy (λ e z → index e (nat z)) property

KHalf : Set
KHalf = (∀ (x : Point) → Bounded (bound (proj₁ (proj₁ x))) (Space.E space x)) →
  ∀ i → ¬ Cases.KBy (family i) property
