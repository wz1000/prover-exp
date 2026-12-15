{-# OPTIONS --safe #-}

-- The two classes at level α, for every numbering with the interface, every
-- presentation with a normal form and every tracked reading of index tests,
-- on any effective space. With excluded middle, only to read the two-case
-- form as membership: the Markov class is contained in the K class, the
-- family computed from the test code alone; and the K class in the class of
-- index tests given by procedures, which is the Markov class wherever that
-- procedure has a code.
open import Shared.Difference.Omega.Numbering using (Numbering)
open import Shared.Difference.Levels.Presentation using (Presentation; module Level)
import Shared.Difference.Levels.Form as Form
import Shared.Difference.Levels.Tracking as Tracking

module Shared.Difference.Levels.Theorem (N : Numbering) (P : Presentation)
  (F : Form.Normal P) (Tr : Tracking.Tracking N P (Form.Normal.slot F)) where

open Numbering N hiding (fix; fixed)
open Presentation P using (Rank; trichotomous; irreflexive; decode; encode; decoded)
open Tracking.Tracking Tr using (Tester; Hits)
open import Shared.Difference.Omega.Programs using (Tree; _·_; num; nat; left; right)
  renaming (decode to natnum)
open import Shared.Difference.Omega.Arrays using (Contains)
open import Shared.Difference.Omega.Classes N using (Space)
open import Shared.Difference.Omega.Levels using (Classical)
open import Shared.Difference.Levels.Presentation using (Iff)
open import Shared.Difference.Levels.Classes N using (module At)
open import Shared.Difference.Levels.Forward N P F Tr using (enumerate; forward)
open import Shared.Difference.Levels.Reverse N P using (Stream; Covers; probe; reverse)
open At P
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin)
open import Data.List using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans; cong)
open import Relation.Nullary using (Dec; yes; no)

_≟ʳ_ : (r q : Rank) → Dec (r ≡ q)
r ≟ʳ q with trichotomous r q
... | inj₁ lt = no λ { refl → irreflexive lt }
... | inj₂ (inj₁ eq) = yes eq
... | inj₂ (inj₂ gt) = no λ { refl → irreflexive gt }

module Over′ (S : Space) where
  open Space S
  open Over S

  -- From ranked demands to basic opens, through the effective intersections.
  basic : (ℕ → Stream) → Opens
  basic V k β z with V k (left z)
  ... | nothing = nothing
  ... | just (r , G) with r ≟ʳ β
  ...   | yes _ = meet G (right z)
  ...   | no _ = nothing

  basic-sound : ∀ V k x β → InOpen (basic V) k x β → Covers (V k) (E x) β
  basic-sound V k x β (z , v , hit , ev) with V k (left z) in found
  basic-sound V k x β (z , v , () , ev) | nothing
  ... | just (r , G) with r ≟ʳ β
  basic-sound V k x β (z , v , hit , ev) | just (r , G) | yes refl =
    left z , G , found , proj₂ (meets x G) (right z , v , hit , ev)
  basic-sound V k x β (z , v , () , ev) | just (r , G) | no _

  reach : ∀ V k β t G z v → V k t ≡ just (β , G) → meet G z ≡ just v → basic V k β (t · z) ≡ just v
  reach V k β t G z v found hit with V k t | found
  ... | just _ | refl with β ≟ʳ β
  ...   | yes _ = hit
  ...   | no ne = ⊥-elim (ne refl)

  basic-complete : ∀ V k x β → Covers (V k) (E x) β → InOpen (basic V) k x β
  basic-complete V k x β (t , G , found , needs) =
    let z , v , hit , ev = proj₁ (meets x G) needs
    in t · z , v , reach V k β t G z v found hit , ev

  -- From basic opens to demands, one index at a time.
  demands : Opens → ℕ → Stream
  demands U k z with decode (nat (left z))
  ... | nothing = nothing
  ... | just β with U k β (right z)
  ...   | nothing = nothing
  ...   | just v = just (β , v ∷ [])

  demands-sound : ∀ U k x β → Covers (demands U k) (E x) β → InOpen U k x β
  demands-sound U k x β (z , G , found , needs) with decode (nat (left z))
  demands-sound U k x β (z , G , () , needs) | nothing
  ... | just β′ with U k β′ (right z) in hit
  demands-sound U k x β (z , G , () , needs) | just β′ | nothing
  demands-sound U k x β (z , G , refl , needs) | just β′ | just v = right z , v , hit , needs v (here refl)

  demands-complete : ∀ U k x β → InOpen U k x β → Covers (demands U k) (E x) β
  demands-complete U k x β (z , v , hit , ev) =
    num (encode β) · z , v ∷ [] , emitted , λ { _ (here refl) → ev }
    where
      emitted : demands U k (num (encode β) · z) ≡ just (β , v ∷ [])
      emitted rewrite natnum (encode β) | decoded β | hit = refl

  -- Index tests read through the tracking.
  TrackedBy : Tester → Classification → Set
  TrackedBy p A = ∀ x e → Names e (E x) → Literal (Hits p e) (A x)

  Tracked : Classification → Set
  Tracked A = ∃ λ p → TrackedBy p A

  -- The translations depend only on the test and on the family.
  forwards : Classical → ∀ p A → TrackedBy p A → KBy (basic (enumerate p)) A
  forwards lem p A ok k x bound = literal lem
    (transport (basic-complete (enumerate p) k x) (basic-sound (enumerate p) k x)
      (forward p k (E x) (answer (A x)) bound (λ e name → cases (ok x e name))))

  backwards : Classical → ∀ U A → KBy U A → ProcedureBy (probe (demands U)) A
  backwards lem U A ok x e name = literal lem
    (reverse (demands U) (E x) (answer (A x))
      (λ k bound → transport (demands-complete U k x) (demands-sound U k x) (cases (ok k x bound)))
      e name)

  represented : ∀ p r A → (∀ e β → Iff (Hits p e β) (Reports r e β)) → ProcedureBy r A → TrackedBy p A
  represented p r A codes ok x e name =
    relabel (λ β → proj₂ (codes e β)) (λ β → proj₁ (codes e β)) (ok x e name)

  coincide : Classical → ∀ A →
    (Tracked A → K A) ×
    (K A → Procedure A) ×
    (∀ U p → KBy U A → (∀ e β → Iff (Hits p e β) (Reports (probe (demands U)) e β)) → TrackedBy p A)
  coincide lem A =
    (λ { (p , ok) → basic (enumerate p) , forwards lem p A ok }) ,
    (λ { (U , ok) → probe (demands U) , backwards lem U A ok }) ,
    (λ U p ok codes → represented p (probe (demands U)) A codes (backwards lem U A ok))
