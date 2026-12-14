{-# OPTIONS --safe #-}

-- The Markov and K classes of M. Hoyrup and C. Rojas, arXiv:1409.6977, Theorem 4,
-- at level ω, for the points of an effective space with effective finite
-- intersections (their §2.2), with D_ω as in Levels.
open import Shared.Difference.Omega.Numbering using (Numbering)

module Shared.Difference.Omega.Classes (N : Numbering) where

open Numbering N
open import Shared.Difference.Omega.Numbering using (Correct)
open import Shared.Difference.Omega.Programs using (Tree; _·_; num; nat; decode; left; right)
open import Shared.Difference.Omega.Arrays using (Contains)
open import Shared.Difference.Omega.Levels
open import Shared.Difference.Omega.Enumerate N using (Event; Stream; Covers; enumerate)
open import Shared.Difference.Omega.Forward N using (forward)
open import Shared.Difference.Omega.Reverse N using (probe; reverse)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Nat.Properties renaming (_≟_ to _≟ℕ_) using ()
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)
open import Relation.Nullary using (yes; no)

Iff : Set → Set → Set
Iff P Q = (P → Q) × (Q → P)

-- Correctness depends only on which ranks are hit.
transport : ∀ {H H′ : ℕ → Set} {t} → (∀ q → H q → H′ q) → (∀ q → H′ q → H q) →
  Correct H t → Correct H′ t
transport to from (least , none) =
  (λ r hit below → least r (from r hit) (λ q found → below q (to q found))) ,
  (λ none′ → none (λ q found → none′ q (to q found)))

-- The basic open B_u contains the point x when E x u. Finite intersections are
-- effective: meet F enumerates indices v with ⋂_{u∈F} B_u = ⋃_v B_v.
record Space : Set₁ where
  field
    X : Set
    E : X → Point
    meet : List Obs → Tree → Maybe Obs
    meets : ∀ x F → Iff (Contains (E x) F) (∃ λ z → ∃ λ v → meet F z ≡ just v × E x v)

-- A family of opens as ranked finite demands, each demand list read as ⋂_{u∈F} B_u.
Family = ℕ → Stream

-- A uniformly effective family of opens U_{k,q} = ⋃ {B_v : U k q z ≡ just v}.
Opens = ℕ → ℕ → Tree → Maybe Obs

-- An index test given by any procedure of an index and a stage.
Reports : (Code → Tree → Maybe ℕ) → Code → ℕ → Set
Reports r e q = ∃ λ z → r e z ≡ just q

-- A code for the procedure r.
Represents : Code → (Code → Tree → Maybe ℕ) → Set
Represents p r = ∀ e q → Iff (Test p e q) (Reports r e q)

coded : Code → Code → Tree → Maybe ℕ
coded p e z = report p e (nat z)

represents : ∀ p → Represents p (coded p)
represents p e q =
  (λ { (s , hit) → num s , subst (λ n → report p e n ≡ just q) (sym (decode s)) hit }) ,
  (λ { (z , hit) → nat z , hit })

module Over (S : Space) where
  open Space S

  InOpen : Opens → ℕ → X → ℕ → Set
  InOpen U k x q = ∃ λ z → ∃ λ v → U k q z ≡ just v × E x v

  -- From demands to basic opens, through the effective intersections.
  basic : Family → Opens
  basic V k q z with V k (left z)
  ... | nothing = nothing
  ... | just (r , F) with r ≟ℕ q
  ...   | yes _ = meet F (right z)
  ...   | no _ = nothing

  -- From basic opens to demands, one index at a time.
  demands : Opens → Family
  demands U k z with U k (nat (left z)) (right z)
  ... | nothing = nothing
  ... | just v = just (nat (left z) , v ∷ [])

  basic-sound : ∀ V k x q → InOpen (basic V) k x q → Covers (V k) (E x) q
  basic-sound V k x q (z , v , hit , ev) with V k (left z) in found
  basic-sound V k x q (z , v , () , ev) | nothing
  ... | just (r , F) with r ≟ℕ q
  basic-sound V k x q (z , v , hit , ev) | just (r , F) | yes refl =
    left z , F , found , proj₂ (meets x F) (right z , v , hit , ev)
  basic-sound V k x q (z , v , () , ev) | just (r , F) | no _

  reach : ∀ V k q t F z v → V k t ≡ just (q , F) → meet F z ≡ just v →
    basic V k q (t · z) ≡ just v
  reach V k q t F z v found hit with V k t | found
  ... | just _ | refl with q ≟ℕ q
  ...   | yes _ = hit
  ...   | no ne = ⊥-elim (ne refl)

  basic-complete : ∀ V k x q → Covers (V k) (E x) q → InOpen (basic V) k x q
  basic-complete V k x q (t , F , found , needs) =
    let z , v , hit , ev = proj₁ (meets x F) needs
    in t · z , v , reach V k q t F z v found hit , ev

  demands-sound : ∀ U k x q → Covers (demands U k) (E x) q → InOpen U k x q
  demands-sound U k x q (z , F , found , needs) with U k (nat (left z)) (right z) in hit | found
  ... | just v | refl = right z , v , hit , needs v (here refl)

  demands-complete : ∀ U k x q → InOpen U k x q → Covers (demands U k) (E x) q
  demands-complete U k x q (z , v , hit , ev) =
    num q · z , v ∷ [] , emitted , λ { _ (here refl) → ev }
    where
      emits : ∀ t → U k (nat (left t)) (right t) ≡ just v →
        demands U k t ≡ just (nat (left t) , v ∷ [])
      emits t found with U k (nat (left t)) (right t) | found
      ... | just _ | refl = refl

      emitted : demands U k (num q · z) ≡ just (q , v ∷ [])
      emitted = subst (λ n → demands U k (num q · z) ≡ just (n , v ∷ [])) (decode q)
        (emits (num q · z) (subst (λ n → U k n z ≡ just v) (sym (decode q)) hit))

  -- The characteristic function of A ⊆ X_c.
  Classification = X → Fin 2

  -- In the two-case form of Correct.
  module Cases where
    MarkovBy : Code → Classification → Set
    MarkovBy p A = ∀ x e → Names e (E x) → Correct (Test p e) (A x)

    ProcedureBy : (Code → Tree → Maybe ℕ) → Classification → Set
    ProcedureBy r A = ∀ x e → Names e (E x) → Correct (Reports r e) (A x)

    KBy : (ℕ → Point → Set) → Opens → Classification → Set
    KBy B U A = ∀ k x → B k (E x) → Correct (InOpen U k x) (A x)

    -- The translations depend only on the test code and on the family.
    forwards : ∀ p A → MarkovBy p A → KBy Bounded (basic (enumerate p)) A
    forwards p A ok k x bound =
      transport (basic-complete (enumerate p) k x) (basic-sound (enumerate p) k x)
        (forward p k (E x) (A x) bound (ok x))

    backwards : ∀ U A → KBy Bounded U A → ProcedureBy (probe (demands U)) A
    backwards U A ok x = reverse (demands U) (E x) (A x) λ k bound →
      transport (demands-complete U k x) (demands-sound U k x) (ok k x bound)

    procedure : ∀ p A → MarkovBy p A → ProcedureBy (coded p) A
    procedure p A ok x e name =
      transport (λ q → proj₁ (represents p e q)) (λ q → proj₂ (represents p e q)) (ok x e name)

    represented : ∀ p r A → Represents p r → ProcedureBy r A → MarkovBy p A
    represented p r A codes ok x e name =
      transport (λ q → proj₂ (codes e q)) (λ q → proj₁ (codes e q)) (ok x e name)

    -- A bound computably related to Bounded gives the same class.
    rebound : ∀ {B′ : ℕ → Point → Set} (h : ℕ → ℕ) → (∀ k P → B′ k P → Bounded (h k) P) →
      ∀ U A → KBy Bounded U A → KBy B′ (λ k → U (h k)) A
    rebound h translate U A ok k x bound = ok (h k) x (translate k (E x) bound)

  open Cases using (forwards; backwards)

  -- x ∈ A iff x ∈ D_ω of the growing family of unions of the hit opens.
  Literal : (ℕ → Set) → Fin 2 → Set
  Literal H t = Iff (t ≡ odd) (Dω (Upto H))

  cases : ∀ {H t} → Literal H t → Correct H t
  cases (to , from) = fromDω _ _ to from

  literal : Classical → ∀ {H t} → Correct H t → Literal H t
  literal lem correct = toDω lem _ _ correct , toOdd _ _ correct

  relabel : ∀ {H H′ t} → (∀ q → H q → H′ q) → (∀ q → H′ q → H q) → Literal H t → Literal H′ t
  relabel to from (toD , fromD) =
    (λ isOdd → respects to from (toD isOdd)) , (λ member → fromD (respects from to member))

  -- ν⁻¹(A) = D_ω(I) ∩ dom ν, with I_q read from the code p.
  MarkovBy : Code → Classification → Set
  MarkovBy p A = ∀ x e → Names e (E x) → Literal (Test p e) (A x)

  -- The same for an index test given by any procedure.
  ProcedureBy : (Code → Tree → Maybe ℕ) → Classification → Set
  ProcedureBy r A = ∀ x e → Names e (E x) → Literal (Reports r e) (A x)

  -- A ∩ X_c(k) = D_ω(U_k) ∩ X_c(k) for every k.
  KBy : Opens → Classification → Set
  KBy U A = ∀ k x → Bounded k (E x) → Literal (InOpen U k x) (A x)

  Markov Procedure K : Classification → Set
  Markov A = ∃ λ p → MarkovBy p A
  Procedure A = ∃ λ r → ProcedureBy r A
  K A = ∃ λ U → KBy U A

  forwardsDω : Classical → ∀ p A → MarkovBy p A → KBy (basic (enumerate p)) A
  forwardsDω lem p A ok k x bound =
    literal lem (forwards p A (λ x e name → cases (ok x e name)) k x bound)

  backwardsDω : Classical → ∀ U A → KBy U A → ProcedureBy (probe (demands U)) A
  backwardsDω lem U A ok x e name =
    literal lem (backwards U A (λ k x bound → cases (ok k x bound)) x e name)

  -- With excluded middle, as in the paper: the Markov class is contained in the
  -- K class, and the K class in the Markov class wherever the index test read
  -- off the family has a code.
  coincide : Classical → ∀ A →
    (Markov A → K A) ×
    (K A → Procedure A) ×
    (∀ U p → KBy U A → Represents p (probe (demands U)) → MarkovBy p A)
  coincide lem A =
    (λ { (p , ok) → basic (enumerate p) , forwardsDω lem p A ok }) ,
    (λ { (U , ok) → probe (demands U) , backwardsDω lem U A ok }) ,
    (λ U p ok codes x e name → relabel (λ q → proj₂ (codes e q)) (λ q → proj₁ (codes e q))
      (backwardsDω lem U A ok x e name))

  procedure : ∀ p A → MarkovBy p A → ProcedureBy (coded p) A
  procedure p A ok x e name =
    relabel (λ q → proj₁ (represents p e q)) (λ q → proj₂ (represents p e q)) (ok x e name)
