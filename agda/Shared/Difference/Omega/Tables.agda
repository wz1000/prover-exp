{-# OPTIONS --safe #-}

module Shared.Difference.Omega.Tables where

open import Shared.Difference.Blocks using (module Codes)
open import Shared.Difference.Examples using (module Binary)
open import Shared.Difference.Finite
open import Shared.Difference.Matrix using (module Vote)
open import Shared.Difference.Omega.Programs
open import Shared.Difference.Omega.Arrays
open import Shared.Difference.Score using (module Power)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin)
open import Data.Fin.Properties using (any?)
open import Data.List using ([])
open import Data.Maybe using (just)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_)
open import Data.Sum using (inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
open import Relation.Nullary using (yes; no)

module Table (n : ℕ) where
  open Codes 1 n using (empty)
  open Binary n using (module PlusOmega; module Omega)
  open Power ⊥ (λ ()) (λ ()) using (same; tag)
  module B = PlusOmega empty
  module V = Vote 1 n (axis 1)
  open Omega using (module L)

  finite : ℕ → L.Rank
  finite q = inj₂ ([] , q)

  number : L.Rank → ℕ
  number (inj₂ (_ , q)) = q

  canonical : ∀ r → finite (number r) ≡ r
  canonical (inj₂ ([] , q)) = refl

  Cell = ⟦ V.cells ⟧
  Values = Cell → L.Rank

  module Compare (f g : Values) (eq : ∀ j → f j ≡ g j) where
    module F = V.Table (λ j → B.entry (f j))
    module G = V.Table (λ j → B.entry (g j))

    identical : F.result ≡ G.result
    identical with any? F.win? | any? G.win?
    ... | yes (Fin.zero , _) | yes (Fin.zero , _) = refl
    ... | no _ | no _ = refl
    ... | yes (b , i , row) | no none = ⊥-elim (none (b , i , row′))
      where
        row′ : ∀ j → Data.Product.∃ λ k → B.entry (g ((b , i , j) , k)) ≡ just (Fin.suc b)
        row′ j with row j
        ... | k , r = k , trans (sym (cong B.entry (eq ((b , i , j) , k)))) r
    ... | no none | yes (b , i , row) = ⊥-elim (none (b , i , row′))
      where
        row′ : ∀ j → Data.Product.∃ λ k → B.entry (f ((b , i , j) , k)) ≡ just (Fin.suc b)
        row′ j with row j
        ... | k , r = k , trans (cong B.entry (eq ((b , i , j) , k))) r

    score : B.score f ≡ B.score g
    score = cong₂ tag
      (same V.cells {λ j → B.charge (f j)} {λ j → B.charge (g j)} (λ j → cong B.charge (eq j)))
      identical

  encodeTable : Values → (Cell → ℕ) → Tree
  encodeTable f times = encode V.cells λ j → num (number (f j)) · num (times j)

  ranks : Tree → Values
  ranks code j = finite (nat (left (get V.cells code j)))

  times : Tree → Cell → ℕ
  times code j = nat (right (get V.cells code j))

  ranks-id : ∀ f ts j → ranks (encodeTable f ts) j ≡ f j
  ranks-id f ts j rewrite get-encode V.cells (λ i → num (number (f i)) · num (ts i)) j
                           | decode (number (f j)) = canonical (f j)

  times-id : ∀ f ts j → times (encodeTable f ts) j ≡ ts j
  times-id f ts j rewrite get-encode V.cells (λ i → num (number (f i)) · num (ts i)) j
                           | decode (ts j) = refl
