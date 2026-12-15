{-# OPTIONS --safe #-}

-- Tables of the forward translation for PX programs. A table of pairs
-- (rank, stage) is a PX list of rows, each a list of pairs of numerals. PX
-- programs read a table off a numeral, every table being read off some
-- numeral, and pick an entry of a list by its position.
module Shared.Difference.Omega.PX.Grid where

open import Data.Fin using (Fin; zero; suc; toℕ)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)

open import Shared.Kernel.Syntax hiding (subst)
open import Shared.Difference.Omega.Programs using (diagonal; reached)
open import Shared.Difference.Omega.PX.Run
open import Shared.Difference.Omega.PX.Stages using (unpairer; unpairs)

vector : ∀ {n} → (Fin n → Tree) → Tree
vector {zero} f = Nil
vector {suc n} f = f zero ∙ vector (λ i → f (suc i))

entry : ℕ × ℕ → Tree
entry (r , t) = numeral r ∙ numeral t

row : ∀ {n} → (Fin n → ℕ × ℕ) → Tree
row f = vector (λ j → entry (f j))

table : ∀ {m n} → (Fin m → Fin n → ℕ × ℕ) → Tree
table g = vector (λ i → row (g i))

-- The numeral g read as n pairs: the first from the first half of g, the
-- others from the second.
unrow : ∀ n → ℕ → Fin n → ℕ × ℕ
unrow (suc n) g zero = diagonal (proj₁ (diagonal g))
unrow (suc n) g (suc j) = unrow n (proj₂ (diagonal g)) j

untable : ∀ m n → ℕ → Fin m → Fin n → ℕ × ℕ
untable (suc m) n g zero = unrow n (proj₁ (diagonal g))
untable (suc m) n g (suc i) = untable m n (proj₂ (diagonal g)) i

unrow-onto : ∀ n (f : Fin n → ℕ × ℕ) → ∃ λ g → ∀ j → unrow n g j ≡ f j
unrow-onto zero f = 0 , λ ()
unrow-onto (suc n) f with unrow-onto n (λ j → f (suc j)) | reached (proj₁ (f zero)) (proj₂ (f zero))
... | g′ , rest | h , first with reached h g′
...   | g , at = g , λ
  { zero → trans (cong (λ x → diagonal (proj₁ x)) at) first
  ; (suc j) → trans (cong (λ x → unrow n (proj₂ x) j) at) (rest j) }

untable-onto : ∀ m n (G : Fin m → Fin n → ℕ × ℕ) → ∃ λ g → ∀ i j → untable m n g i j ≡ G i j
untable-onto zero n G = 0 , λ ()
untable-onto (suc m) n G with untable-onto m n (λ i → G (suc i)) | unrow-onto n (G zero)
... | g′ , rest | h , first with reached h g′
...   | g , at = g , λ
  { zero j → trans (cong (λ x → unrow n (proj₁ x) j) at) (first j)
  ; (suc i) j → trans (cong (λ x → untable m n (proj₂ x) i j) at) (rest i j) }

opaque
  rower : Tree
  rower = program
    (split (V "arg") "self" "cg"
      (split (V "cg") "cs" "g"
        (split (V "cs") "_" "cs′"
          (bind "hg" (K unpairer ⋆ (K unpairer ⊗ V "g"))
            (split (V "hg") "h" "g′"
              ((K unpairer ⋆ (K unpairer ⊗ V "h")) ⊗ (V "self" ⋆ (V "self" ⊗ (V "cs′" ⊗ V "g′"))))
              (K Nil)))
          (K Nil))
        (K Nil))
      (K Nil))

  -- The list c serves for its length.
  rows : ∀ {n} (c : Fin n → Tree) g → Gives rower (rower ∙ vector c ∙ numeral g) (row (unrow n g))
  rows {zero} c g = gives (computed refl)
  rows {suc n} c g = gives $ step refl $ step refl $ step refl $
    letᵉ (invoke refl refl (unpairs g)) $ step refl $
    pairᵉ (invoke refl refl (unpairs (proj₁ (diagonal g))))
      (invoke refl refl (rows (λ i → c (suc i)) (proj₂ (diagonal g))))

opaque
  tabler : Tree
  tabler = program
    (split (V "arg") "self" "rcg"
      (split (V "rcg") "rs" "cg"
        (split (V "cg") "cs" "g"
          (split (V "rs") "_" "rs′"
            (bind "hg" (K unpairer ⋆ (K unpairer ⊗ V "g"))
              (split (V "hg") "h" "g′"
                ((K rower ⋆ (K rower ⊗ (V "cs" ⊗ V "h"))) ⊗
                  (V "self" ⋆ (V "self" ⊗ (V "rs′" ⊗ (V "cs" ⊗ V "g′")))))
                (K Nil)))
            (K Nil))
          (K Nil))
        (K Nil))
      (K Nil))

  tables : ∀ {m n} (r : Fin m → Tree) (c : Fin n → Tree) g →
    Gives tabler (tabler ∙ vector r ∙ vector c ∙ numeral g) (table (untable m n g))
  tables {zero} r c g = gives (computed refl)
  tables {suc m} r c g = gives $ step refl $ step refl $ step refl $ step refl $
    letᵉ (invoke refl refl (unpairs g)) $ step refl $
    pairᵉ (invoke refl refl (rows c (proj₁ (diagonal g))))
      (invoke refl refl (tables (λ i → r (suc i)) c (proj₂ (diagonal g))))

-- The entry at position m, as a list of one, or Nil past the end.
pick : ∀ {n} → (Fin n → Tree) → ℕ → Tree
pick {zero} c m = Nil
pick {suc n} c zero = c zero ∙ Nil
pick {suc n} c (suc m) = pick (λ i → c (suc i)) m

picked : ∀ {n} (c : Fin n → Tree) a → pick c (toℕ a) ≡ c a ∙ Nil
picked c zero = refl
picked c (suc a) = picked (λ i → c (suc i)) a

picked-from : ∀ {n} (c : Fin n → Tree) m {x y} → pick c m ≡ x ∙ y → ∃ λ a → c a ≡ x
picked-from {suc n} c zero refl = zero , refl
picked-from {suc n} c (suc m) eq with picked-from (λ i → c (suc i)) m eq
... | a , found = suc a , found

opaque
  picker : Tree
  picker = program
    (split (V "arg") "self" "ca"
      (split (V "ca") "cs" "a"
        (split (V "cs") "c" "cs′"
          (split (V "a") "_" "a′" (V "self" ⋆ (V "self" ⊗ (V "cs′" ⊗ V "a′"))) (V "c" ⊗ K Nil))
          (K Nil))
        (K Nil))
      (K Nil))

  picks : ∀ {n} (c : Fin n → Tree) m → Gives picker (picker ∙ vector c ∙ numeral m) (pick c m)
  picks {zero} c m = gives (computed refl)
  picks {suc n} c zero = gives (computed refl)
  picks {suc n} c (suc m) = gives $ step refl $ step refl $ step refl $ step refl $
    invoke refl refl (picks (λ i → c (suc i)) m)
