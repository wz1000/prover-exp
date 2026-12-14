{-# OPTIONS --safe #-}

module Shared.Difference.Omega.Arrays where

open import Shared.Difference.Finite
open import Shared.Difference.Omega.Programs
open import Data.Fin using (Fin)
open import Data.Fin.Properties using (all?)
open import Data.List using (List; []; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻; ∈-++⁺ˡ; ∈-++⁺ʳ)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Sum using (inj₁; inj₂)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans)

vector : ∀ {n} → (Fin n → Tree) → Tree
vector {zero} f = ø
vector {suc n} f = f Fin.zero · vector (λ i → f (Fin.suc i))

atIndex : ∀ {n} → Tree → Fin n → Tree
atIndex t Fin.zero = left t
atIndex t (Fin.suc i) = atIndex (right t) i

at-vector : ∀ {n} (f : Fin n → Tree) i → atIndex (vector f) i ≡ f i
at-vector f Fin.zero = refl
at-vector f (Fin.suc i) = at-vector (λ j → f (Fin.suc j)) i

encode : ∀ s → (⟦ s ⟧ → Tree) → Tree
encode (axis n) f = vector f
encode (a ⊗ b) f = encode a (λ i → encode b (λ j → f (i , j)))

get : ∀ s → Tree → ⟦ s ⟧ → Tree
get (axis n) = atIndex
get (a ⊗ b) t (i , j) = get b (get a t i) j

get-encode : ∀ s f i → get s (encode s f) i ≡ f i
get-encode (axis n) f i = at-vector f i
get-encode (a ⊗ b) f (i , j) =
  trans (cong (λ t → get b t j) (get-encode a (λ x → encode b (λ y → f (x , y))) i))
    (get-encode b (λ y → f (i , y)) j)

all : ∀ s {P : ⟦ s ⟧ → Set} → (∀ i → Dec (P i)) → Dec (∀ i → P i)
all (axis n) = all?
all (a ⊗ b) {P} test with all a {λ i → ∀ j → P (i , j)}
  (λ i → all b {λ j → P (i , j)} (λ j → test (i , j)))
... | yes ok = yes λ { (i , j) → ok i j }
... | no ne = no λ f → ne (λ i j → f (i , j))

flatten : ∀ {A : Set} s → (⟦ s ⟧ → List A) → List A
flatten (axis zero) f = []
flatten (axis (suc n)) f = f Fin.zero ++ flatten (axis n) (λ i → f (Fin.suc i))
flatten (a ⊗ b) f = flatten a (λ i → flatten b (λ j → f (i , j)))

Contains : {A : Set} → (A → Set) → List A → Set
Contains E xs = ∀ x → x ∈ xs → E x

combine : ∀ {A : Set} {E : A → Set} {xs ys} → Contains E xs → Contains E ys → Contains E (xs ++ ys)
combine {xs = xs} l r x mem with ∈-++⁻ xs mem
... | inj₁ i = l x i
... | inj₂ i = r x i

pack : ∀ {A : Set} s {E : A → Set} {f} → (∀ i → Contains E (f i)) → Contains E (flatten s f)
pack (axis zero) each x ()
pack (axis (suc n)) each =
  combine (each Fin.zero) (pack (axis n) (λ i → each (Fin.suc i)))
pack (a ⊗ b) each = pack a (λ i → pack b (λ j → each (i , j)))

unpack : ∀ {A : Set} s {E : A → Set} {f} → Contains E (flatten s f) → ∀ i → Contains E (f i)
unpack (axis (suc n)) seen Fin.zero x mem = seen x (∈-++⁺ˡ mem)
unpack (axis (suc n)) {f = f} seen (Fin.suc i) = unpack (axis n) {f = λ j → f (Fin.suc j)}
  (λ x mem → seen x (∈-++⁺ʳ (f Fin.zero) mem)) i
unpack (a ⊗ b) {f = f} seen (i , j) = unpack b {f = λ y → f (i , y)}
  (unpack a {f = λ x → flatten b (λ y → f (x , y))} seen i) j
