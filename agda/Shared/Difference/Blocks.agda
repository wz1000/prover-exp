{-# OPTIONS --safe #-}

module Shared.Difference.Blocks where

open import Shared.Difference.Finite
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Relation.Nullary using (¬_; yes; no)

module Codes (c n : ℕ) where
  Colour = Fin (suc c)
  Index = Fin n

  record Code : Set₁ where
    field
      Rank : Set
      _≺_ : Rank → Rank → Set
      label : Rank → Colour
      shape : Shape
      source : ⟦ shape ⟧ → Rank → Index

    Records = ⟦ shape ⟧ → Rank → Set

    Full : Records → Set
    Full P = ∀ s → ∃ λ r → P s r

    Forced : Records → Index → Colour → Set
    Forced P d t = ∀ s r → P s r → source s r ≡ d →
      (∀ q → P s q → q ≺ r → ⊥) → label r ≡ t

    field
      Test : Records → Rank → Set
      cover : ∀ P → Full P → ∃ (Test P)
      correct : ∀ P d t → Forced P d t → ∀ r → Test P r →
        (∀ q → Test P q → q ≺ r → ⊥) → label r ≡ t

  empty : Code
  empty = record
    { Rank = ⊥
    ; _≺_ = λ ()
    ; label = λ ()
    ; shape = axis 1
    ; source = λ _ ()
    ; Test = λ _ ()
    ; cover = λ P all → ⊥-elim (proj₁ (all Fin.zero))
    ; correct = λ _ _ _ _ ()
    }

  module Layer (L : Code) (B : Set) (_<_ : B → B → Set) (colour : B → Colour)
    (a : Shape) (pick : ⟦ a ⟧ → B → Index)
    (score : (⟦ a ⊗ Code.shape L ⟧ → Code.Rank L ⊎ B) → B) where
    module L = Code L
    Key = ⟦ a ⊗ L.shape ⟧
    R = L.Rank ⊎ B
    Input = Key → R → Set

    infix 4 _≪_
    _≪_ : R → R → Set
    inj₁ r ≪ inj₁ s = L._≺_ r s
    inj₁ _ ≪ inj₂ _ = ⊤
    inj₂ _ ≪ inj₁ _ = ⊥
    inj₂ r ≪ inj₂ s = r < s

    read : R → Colour
    read (inj₁ r) = L.label r
    read (inj₂ b) = colour b

    copy : Key → R → Index
    copy (i , s) (inj₁ r) = L.source s r
    copy (i , s) (inj₂ b) = pick i b

    below : Input → ⟦ a ⟧ → L.Records
    below P i s r = P (i , s) (inj₁ r)

    Covers : Input → (Key → R) → Set
    Covers P f = ∀ j → P j (f j)

    test : Input → R → Set
    test P (inj₁ r) = ∃ λ i → L.Test (below P i) r
    test P (inj₂ b) = ∃ λ f → Covers P f × score f ≡ b

    Top : Set₁
    Top = ∀ (P : Input) d t →
      (∀ j b → P j (inj₂ b) → pick (proj₁ j) b ≡ d →
        (∀ r → P j r → r ≪ inj₂ b → ⊥) → colour b ≡ t) →
      (∀ i → ¬ L.Full (below P i)) →
      ∀ f → Covers P f → (∀ g → Covers P g → score g < score f → ⊥) → colour (score f) ≡ t

    build : Top → Code
    build top = record
      { Rank = R
      ; _≺_ = _≪_
      ; label = read
      ; shape = a ⊗ L.shape
      ; source = copy
      ; Test = test
      ; cover = λ P all →
          let f = λ j → proj₁ (all j)
          in inj₂ (score f) , f , (λ j → proj₂ (all j)) , refl
      ; correct = sound
      }
      where
        sound : ∀ (P : Input) d t →
          (∀ j r → P j r → copy j r ≡ d →
            (∀ q → P j q → q ≪ r → ⊥) → read r ≡ t) →
          ∀ r → test P r → (∀ q → test P q → q ≪ r → ⊥) → read r ≡ t
        sound P d t forced (inj₁ r) (i , hit) least =
          L.correct (below P i) d t force r hit (λ q tr → least (inj₁ q) (i , tr))
          where
            force : L.Forced (below P i) d t
            force s x seen picks minimal = forced (i , s) (inj₁ x) seen picks lower
              where
                lower : ∀ q → P (i , s) q → q ≪ inj₁ x → ⊥
                lower (inj₁ q) = minimal q
                lower (inj₂ _) _ ()
        sound P d t forced (inj₂ _) (f , hit , refl) least =
          top P d t (λ j b → forced j (inj₂ b)) noChild f hit
            (λ g ok → least (inj₂ (score g)) (g , ok , refl))
          where
            noChild : ∀ i → ¬ L.Full (below P i)
            noChild i all with L.cover (below P i) all
            ... | r , seen = least (inj₁ r) (i , seen) tt

  single : Code → Colour → Code
  single L b = build prove
    where
      open Layer L ⊤ (λ _ _ → ⊥) (λ _ → b) (axis n) (λ i _ → i) (λ _ → tt)
      prove : Top
      prove P d t force noChild f hit _ with b ≟ t
      ... | yes eq = eq
      ... | no different = ⊥-elim (shift (Code.shape L) lower (noChild d))
        where
          lower : ∀ k → ¬ ¬ (∃ λ r → below P d k r)
          lower k deny with f (d , k) in eq
          ... | inj₁ r = deny (r , subst (P (d , k)) eq (hit (d , k)))
          ... | inj₂ tt = different (force (d , k) tt
            (subst (P (d , k)) eq (hit (d , k))) refl
            λ { (inj₁ r) seen _ → deny (r , seen) ; (inj₂ _) _ () })
