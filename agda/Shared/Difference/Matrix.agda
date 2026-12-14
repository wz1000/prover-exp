{-# OPTIONS --safe #-}

module Shared.Difference.Matrix where

open import Shared.Difference.Finite
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_; any?; all?)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe.Properties as Maybe
open import Data.Nat using (ℕ)
open import Data.Product using (∃; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary using (Dec; yes; no; ¬_)

module Vote (c n : ℕ) (rest : Shape) where
  Colour = Fin (ℕ.suc c)
  Index = Fin n
  probes = axis c ⊗ axis n ⊗ axis n
  cells = probes ⊗ rest

  source : ⟦ probes ⟧ → Colour → Index
  source (b , i , j) r with r ≟ suc b
  ... | yes _ = j
  ... | no _ = i

  module Table (value : ⟦ cells ⟧ → Maybe Colour) where
    Wins : Fin c → Set
    Wins b = ∃ λ i → ∀ j → ∃ λ k → value ((b , i , j) , k) ≡ just (suc b)

    win? : ∀ b → Dec (Wins b)
    win? b = any? λ i → all? λ j → some? rest λ k →
      Maybe.≡-dec _≟_ (value ((b , i , j) , k)) (just (suc b))

    result : Colour
    result with any? win?
    ... | yes (b , _) = suc b
    ... | no _ = zero

    module Proof (d : Index) (t : Colour)
      (present : ∀ p → ¬ (∀ k → value (p , k) ≡ nothing))
      (forced : ∀ p k r → value (p , k) ≡ just r → source p r ≡ d → r ≡ t)
      where

      column : ∀ b → Wins b → suc b ≡ t
      column b (i , row) with row d
      ... | k , eq = forced (b , i , d) k (suc b) eq picks
        where
          picks : source (b , i , d) (suc b) ≡ d
          picks with suc b ≟ suc b
          ... | yes _ = refl
          ... | no ne = ⊥-elim (ne refl)

      row : ∀ b → suc b ≡ t → Wins b
      row b truth = d , fill
        where
          fill : ∀ j → ∃ λ k → value ((b , d , j) , k) ≡ just (suc b)
          fill j with some? rest (λ k → Maybe.≡-dec _≟_ (value ((b , d , j) , k)) (just (suc b)))
          ... | yes hit = hit
          ... | no miss = ⊥-elim (present (b , d , j) empty)
            where
              empty : ∀ k → value ((b , d , j) , k) ≡ nothing
              empty k with value ((b , d , j) , k) in eq
              ... | nothing = refl
              ... | just r with r ≟ suc b
              ...   | yes refl = ⊥-elim (miss (k , eq))
              ...   | no ne = ⊥-elim (ne (trans
                (forced (b , d , j) k r eq picks) (sym truth)))
                where
                  picks : source (b , d , j) r ≡ d
                  picks with r ≟ suc b
                  ... | no _ = refl
                  ... | yes same = ⊥-elim (ne same)

      correct : result ≡ t
      correct with any? win?
      ... | yes (b , win) = column b win
      ... | no none = fallback t refl
        where
          fallback : ∀ r → r ≡ t → zero ≡ t
          fallback zero eq = eq
          fallback (suc b) eq = ⊥-elim (none (b , row b eq))
