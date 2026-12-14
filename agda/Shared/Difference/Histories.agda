{-# OPTIONS --safe #-}

module Shared.Difference.Histories where

open import Shared.Difference.Copy using (module Trace)
open import Shared.Difference.Finite
open import Shared.Difference.Matrix using (module Vote)
open import Shared.Difference.Score using (module Power)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.List using ([])
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; suc; _≤_; _<_; z≤n; s≤s; _<?_)
open import Data.Nat.Properties using (m≤n⇒m≤1+n; ≤-refl; ≮⇒≥; <-irrefl)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans; subst; subst₂)
open import Relation.Nullary using (yes; no)

-- Time runs backwards in the rank order. Only changes receive a new stamp.
module Clock (bit : ℕ → Fin 2) where
  stamp : ℕ → ℕ
  stamp ℕ.zero = 0
  stamp (suc s) with bit s ≟ bit (suc s)
  ... | yes _ = stamp s
  ... | no _ = suc s

  before : ∀ s → stamp s ≤ s
  before ℕ.zero = ≤-refl
  before (suc s) with bit s ≟ bit (suc s)
  ... | yes _ = m≤n⇒m≤1+n (before s)
  ... | no _ = ≤-refl

  step : ∀ s → stamp (suc s) ≡ stamp s ⊎ stamp s < stamp (suc s)
  step s with bit s ≟ bit (suc s)
  ... | yes _ = inj₁ refl
  ... | no _ = inj₂ (s≤s (before s))

  current : ∀ s → bit (stamp s) ≡ bit s
  current ℕ.zero = refl
  current (suc s) with bit s ≟ bit (suc s)
  ... | yes eq = trans (current s) eq
  ... | no _ = refl

module Group (n : ℕ) where
  open Vote 1 n (axis 1)
  open Power ⊥ (λ ()) (λ ()) using (low; sum; improve)
  Cell = ⟦ cells ⟧
  Times = Cell → ℕ

  later : ℕ → ℕ → Set
  later new old = old < new

  weight : Times → ℕ
  weight f = proj₂ (sum cells λ j → [] , f j)

  heavier : ∀ (f g : Times) j → f j < g j → (∀ i → j ≢ i → f i ≡ g i) → weight f < weight g
  heavier f g j lt eq with improve cells {λ i → [] , f i} {λ i → [] , g i}
    j (low (λ ()) lt) (λ i ne → cong (λ n → [] , n) (eq i ne))
  ... | low _ smaller = smaller

  module Run {X : Set} (out : Index → ℕ → X → Set) (E : X → Set)
    (grows : ∀ i {s t x} → s ≤ t → out i s x → out i t x)
    (bit : Cell → ℕ → Colour) (t : Colour) where

    module C (j : Cell) = Clock (bit j)
    module A (j : Cell) = Trace later (bit j) t (C.stamp j)
      (λ s → source (proj₁ j) (bit j s)) out E grows (C.step j)

    Covers : Times → Set
    Covers f = ∀ j → A.Record j (f j)

    module TableAt (f : Times) = Table (λ j → just (bit j (f j)))

    initial : Covers (λ _ → 0)
    initial j ()

    fresh : ∀ j s → A.Record j s → C.stamp j s ≡ s
    fresh j ℕ.zero r = refl
    fresh j (suc s) r with bit j s ≟ bit j (suc s) | r
    ... | yes _ | _ , lt = ⊥-elim (<-irrefl refl lt)
    ... | no _ | _ = refl

    record-bound : ∀ j m → (∀ s → m ≤ s → bit j s ≡ bit j m) →
      ∀ s → A.Record j s → s ≤ m
    record-bound j m stable ℕ.zero _ = z≤n
    record-bound j m stable (suc s) seen with s <? m
    ... | yes lt = lt
    ... | no ge with bit j s ≟ bit j (suc s) | seen
    ...   | yes _ | _ , lt = ⊥-elim (<-irrefl refl lt)
    ...   | no ne | _ = ⊥-elim (ne (trans (stable s (≮⇒≥ ge))
      (sym (stable (suc s) (m≤n⇒m≤1+n (≮⇒≥ ge))))))

    module Proof (d : Index) (actual : ∀ j → A.Names j (out d))
      (correct : ∀ j → A.Correct j)
      (f : Times) (covered : Covers f)
      (maximal : ∀ g → Covers g → weight f < weight g → ⊥) where

      last : ∀ j s → A.Record j s → later (C.stamp j s) (C.stamp j (f j)) → ⊥
      last j s seen lt = maximal g records (heavier f g j bigger equalElse)
        where
          g : Times
          g i with equal cells j i
          ... | yes _ = s
          ... | no _ = f i

          records : Covers g
          records i with equal cells j i
          ... | yes refl = seen
          ... | no _ = covered i

          bigger : f j < g j
          bigger with equal cells j j
          ... | yes _ = subst₂ _<_
            (fresh j _ (covered j)) (fresh j s seen) lt
          ... | no ne = ⊥-elim (ne refl)

          equalElse : ∀ i → j ≢ i → f i ≡ g i
          equalElse i ne with equal cells j i
          ... | yes eq = ⊥-elim (ne eq)
          ... | no _ = refl

      force : ∀ p k r → just (bit (p , k) (f (p , k))) ≡ just r →
        source p r ≡ d → r ≡ t
      force p k ._ refl picks = trans (sym now) (A.forced j (correct j) (f j)
        (prefix _ (covered j)) (subst (λ i → A.Names j (out i)) (sym pick) (actual j)) (last j))
        where
          j = p , k
          now = C.current j (f j)
          pick = trans (cong (source p) now) picks
          prefix : ∀ s → A.Record j s → A.Compatible j s
          prefix ℕ.zero c = c
          prefix (suc s) (c , _) = c

      impossible : ∀ {r : Colour} → just r ≡ nothing → ⊥
      impossible ()

      module Votes = TableAt.Proof f d t (λ p absent → impossible (absent Fin.zero)) force

      answer : TableAt.result f ≡ t
      answer = Votes.correct
