{-# OPTIONS --safe #-}

module Shared.Difference.PowerBlock where

open import Shared.Difference.Blocks using (module Codes)
open import Shared.Difference.Finite
open import Shared.Difference.Matrix using (module Vote)
open import Shared.Difference.Score using (module Power)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([])
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; z≤n; s≤s)
open import Data.Product using (_,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using
  (_≡_; _≢_; refl; subst; trans; sym)
open import Relation.Nullary using (Dec; yes; no; ¬_)

module Extend {c n : ℕ} (L : Codes.Code c n)
  (E : Set) (_≺_ : E → E → Set) (_≟_ : (e f : E) → Dec (e ≡ f)) where
  open Codes c n
  module L = Code L
  open Power E _≺_ _≟_
  open Vote c n L.shape hiding (Colour; Index)

  charge : L.Rank ⊎ Rank → Rank
  charge (inj₁ _) = [] , 0
  charge (inj₂ (h , t)) = h , suc t

  entry : L.Rank ⊎ Rank → Maybe Colour
  entry (inj₁ _) = nothing
  entry (inj₂ r) = just (colour r)

  score : (⟦ cells ⟧ → L.Rank ⊎ Rank) → Rank
  score f = tag (sum cells (λ j → charge (f j))) (Table.result (λ j → entry (f j)))

  open Layer L Rank _◁_ colour probes (λ p r → source p (colour r)) score hiding (module L)

  cheaper : ∀ r b → r ≪ inj₂ b → charge r ◁ charge (inj₂ b)
  cheaper (inj₁ _) b lt = low (λ _ → z≤n) (s≤s z≤n)
  cheaper (inj₂ _) _ (low p q) = low p (s≤s q)
  cheaper (inj₂ _) _ (high e p q) = high e p q

  prove : Top
  prove P d t force noChild f hit least =
    trans (read-tag (sum cells (λ j → charge (f j))) _) Proof.correct
    where
      present : ∀ p → ¬ (∀ k → entry (f (p , k)) ≡ nothing)
      present p absent = noChild p lower
        where
          lower : L.Full (below P p)
          lower k with f (p , k) | hit (p , k) | absent k
          ... | inj₁ r | seen | _ = r , seen
          ... | inj₂ _ | _ | ()

      minimal : ∀ j b → f j ≡ inj₂ b → ∀ r → P j r → r ≪ inj₂ b → ⊥
      minimal j b eq r seen lt = least g covers
        (separate _ _ (improve cells {λ i → charge (g i)} {λ i → charge (f i)} j strict sameElse))
        where
          g : Key → R
          g i with equal cells j i
          ... | yes _ = r
          ... | no _ = f i

          covers : Covers P g
          covers i with equal cells j i
          ... | yes refl = seen
          ... | no _ = hit i

          strict : charge (g j) ◁ charge (f j)
          strict with equal cells j j
          ... | yes _ = subst (λ x → charge r ◁ charge x) (sym eq) (cheaper r b lt)
          ... | no ne = ⊥-elim (ne refl)

          sameElse : ∀ i → j ≢ i → charge (g i) ≡ charge (f i)
          sameElse i ne with equal cells j i
          ... | yes e = ⊥-elim (ne e)
          ... | no _ = refl

      forced : ∀ p k r → entry (f (p , k)) ≡ just r → source p r ≡ d → r ≡ t
      forced p k r with f (p , k) in eq
      ... | inj₁ _ = λ ()
      ... | inj₂ b = λ { refl picks → force (p , k) b (subst (P (p , k)) eq (hit (p , k)))
                            picks (minimal (p , k) b eq) }

      module Proof = Table.Proof (λ j → entry (f j)) d t present forced

  power : Code
  power = build prove
