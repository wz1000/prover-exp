{-# OPTIONS --safe #-}

-- The certificates of the forward translation for PX programs, cell by
-- cell, are what the programs of Cells check and list: a cell's stage is a
-- record of its rank exactly when `recorder` says so, and its demands are
-- met exactly when the point contains what `prefixer` lists.
module Shared.Difference.Omega.PX.Certificates where

open import Data.Bool using (true)
open import Data.Empty using (⊥-elim)
import Data.Fin as Fin
open import Data.Fin using (Fin; toℕ; fromℕ<)
import Shared.Difference.Omega.PX.Stages
open import Data.Fin.Properties using (toℕ<n; toℕ-fromℕ<)
open import Data.List using (List; lookup)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-lookup)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _<_)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Shared.Kernel.Syntax using (Tree)
open import Shared.Difference.Score using (module Power)
open import Shared.Difference.Omega.Programs using (select; locate)
open import Shared.Difference.Omega.PX.Codes using (Code)
open import Shared.Difference.Omega.PX.Stages using (module Read)
open import Shared.Difference.Omega.PX.Numbering using (numbering; bests; selects; histories; module C)
open import Shared.Difference.Omega.PX.Cells using
  (Below; record?; record-sound; record-complete; prefix; prefix-member; member-prefix)
open import Shared.Difference.Omega.Traces numbering using (module Simulation)

open Power ⊥ (λ ()) (λ ()) using (low; high)

private
  infix 1 _↔_
  _↔_ : Set → Set → Set
  A ↔ B = (A → B) × (B → A)

  -- What holds of every entry of the list at m holds of the members of the list at u = m.
  member-at : ∀ {A : Set} (E : A → Set) (f : ℕ → List A) {m u} → m ≡ u →
    (∀ c → E (lookup (f m) c)) → ∀ x → x ∈ f u → E x
  member-at E f refl all x seen = let b , eq = locate seen in subst E eq (all b)

module Cell (p : Code) (n : ℕ) (candidate : Fin n → Code) where
  open Simulation p n candidate
  open Stages using (Ticket)

  -- The tree of the switching program of a strategy.
  tree : Strategy → Tree
  tree s = proj₁ (index s)

  private
    least : ∀ s t → C.best p (index s) t ≡ Read.best (proj₁ p) (tree s) t
    least s t = bests p (index s) t

  private
    lifted : ∀ m r → lift m ≡ inj₁ (finite r) ↔ m ≡ just r
    lifted nothing r = (λ ()) , (λ ())
    lifted (just q) r = (λ { refl → refl }) , (λ { refl → refl })

    below : ∀ m r → T._≺_ (inj₁ (finite r)) (lift m) ↔ Below m r
    below nothing r = (λ _ → tt) , (λ _ → tt)
    below (just q) r = (λ { (low _ lt) → lt ; (high e _ _) → ⊥-elim e }) , (λ lt → low (λ ()) lt)

  ranked : ∀ s t r → rank s t ≡ inj₁ (finite r) ↔ Read.best (proj₁ p) (tree s) t ≡ just r
  ranked s t r = subst (λ m → rank s t ≡ inj₁ (finite r) ↔ m ≡ just r) (least s t)
    (lifted (C.best p (index s) t) r)

  lower : ∀ s t r → T._≺_ (inj₁ (finite r)) (rank s t) ↔ Below (Read.best (proj₁ p) (tree s) t) r
  lower s t r = subst (λ m → T._≺_ (inj₁ (finite r)) (rank s t) ↔ Below m r) (least s t)
    (below (C.best p (index s) t) r)

  -- A cell's stage is a record of its requested rank exactly when the program says so.
  recorded : ∀ (w : Ticket) j r →
    (Ticket.drop w j (Ticket.time w j) × rank (Ticket.key w j) (Ticket.time w j) ≡ inj₁ (finite r)) ↔
    (record? (proj₁ p) (tree (Ticket.key w j)) r (Ticket.time w j) ≡ true)
  recorded w j r = to (Ticket.time w j) , from (Ticket.time w j)
    where
      s = Ticket.key w j
      to : ∀ t → Ticket.drop w j t × rank s t ≡ inj₁ (finite r) → record? (proj₁ p) (tree s) r t ≡ true
      to zero (_ , eq) = ⊥-elim (absurd (proj₁ (ranked s zero r) eq))
        where
          absurd : Read.best (proj₁ p) (tree s) zero ≡ just r → ⊥
          absurd ()
      to (suc t) (drop , eq) = record-complete (proj₁ p) (tree s) r t (proj₁ (ranked s (suc t) r) eq)
        (proj₁ (lower s t r) (subst (λ v → T._≺_ v (rank s t)) eq drop))

      at : ∀ u → Read.best (proj₁ p) (tree s) (suc u) ≡ just r → Below (Read.best (proj₁ p) (tree s) u) r →
        Ticket.drop w j (suc u) × rank s (suc u) ≡ inj₁ (finite r)
      at u now before =
        let eq′ = proj₂ (ranked s (suc u) r) now
        in subst (λ v → T._≺_ v (rank s u)) (sym eq′) (proj₂ (lower s u r) before) , eq′

      from : ∀ t → record? (proj₁ p) (tree s) r t ≡ true → Ticket.drop w j t × rank s t ≡ inj₁ (finite r)
      from t eq = let u , is , now , before = record-sound (proj₁ p) (tree s) r t eq in
        subst (λ t → Ticket.drop w j t × rank s t ≡ inj₁ (finite r)) (sym is) (at u now before)

  -- What the cell of the strategy (a, i, j) demands of a point before stage t
  -- is what the program lists.
  module Demands (a i j : Fin n) (z : Fin 1) where
    s : Strategy
    s = a , (Fin.zero , i , j) , z

    listed : ℕ → Tree
    listed t = prefix (proj₁ p) (tree s) (proj₁ (candidate a)) (proj₁ (candidate i)) (proj₁ (candidate j)) t

    private
      chosen : ∀ u → C.history (candidate (T.source s (rank s u))) u ≡
        Read.history (select (Read.best (proj₁ p) (tree s) u)
          (proj₁ (candidate a)) (proj₁ (candidate i)) (proj₁ (candidate j))) u
      chosen u = trans (histories (candidate (T.source s (rank s u))) u)
        (cong (λ c → Read.history c u)
          (trans (cong proj₁ (sym (assigned a i j z (C.best p (index s) u))))
            (trans (selects (C.best p (index s) u) (candidate a) (candidate i) (candidate j))
              (cong (λ m → select m (proj₁ (candidate a)) (proj₁ (candidate i)) (proj₁ (candidate j)))
                (bests p (index s) u)))))

    demands : ∀ t (E : Tree → Set) →
      (∀ u → u < t → ∀ x → x ∈ C.history (candidate (T.source s (rank s u))) u → E x) ↔
      (∀ x → x ∈ Shared.Difference.Omega.PX.Stages.elements (listed t) → E x)
    demands t E = to , from
      where
        to : (∀ u → u < t → ∀ x → x ∈ C.history (candidate (T.source s (rank s u))) u → E x) →
          ∀ x → x ∈ Shared.Difference.Omega.PX.Stages.elements (listed t) → E x
        to all x mem = let u , lt , seen = prefix-member _ _ _ _ _ t x mem in
          all u lt x (subst (x ∈_) (sym (chosen u)) seen)

        from : (∀ x → x ∈ Shared.Difference.Omega.PX.Stages.elements (listed t) → E x) →
          ∀ u → u < t → ∀ x → x ∈ C.history (candidate (T.source s (rank s u))) u → E x
        from all u lt x seen = all x (member-prefix _ _ _ _ _ t x u lt (subst (x ∈_) (chosen u) seen))

    private
      copied : ℕ → List Tree
      copied u = C.history (candidate (T.source s (rank s u))) u

    -- The same in the form of the certificates' demands.
    needs : ∀ t (E : Tree → Set) →
      (∀ (u : Fin t) b → E (lookup (C.history (candidate (T.source s (rank s (toℕ u)))) (toℕ u)) b)) ↔
      (∀ x → x ∈ Shared.Difference.Omega.PX.Stages.elements (listed t) → E x)
    needs t E =
      (λ all → proj₁ (demands t E) λ u lt → member-at E copied (toℕ-fromℕ< lt) (all (fromℕ< lt))) ,
      (λ all u b → proj₂ (demands t E) all (toℕ u) (toℕ<n u) _ (∈-lookup b))
