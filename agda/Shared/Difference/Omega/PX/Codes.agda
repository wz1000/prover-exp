{-# OPTIONS --safe #-}

-- PX values over a fixed finite stock of atoms, measured by their number of
-- pairs: those of each size can be listed.
module Shared.Difference.Omega.PX.Codes where

open import Data.Bool using (Bool; true; false; T)
open import Data.Bool.Properties using (T-irrelevant)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; _++_; map; filter; cartesianProductWith)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using
  (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-filter⁺; ∈-cartesianProductWith⁺; ∈-map⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _≤?_; s≤s; z≤n)
open import Data.Nat.Properties using (m≤m+n; m≤n+m; ≤-trans)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String using (String)
open import Data.String.Properties using () renaming (_≟_ to _≟ˢ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; subst)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Nullary.Decidable using (_×?_)

open import Shared.Kernel.Syntax

-- The atoms of PX code and closures, and the two truth values.
alphabet : List String
alphabet = "Nil" ∷ "Z" ∷ "S" ∷ "Var" ∷ "Quote" ∷ "Pair" ∷ "Lam" ∷ "App" ∷ "Let" ∷ "Split" ∷
  "Eq" ∷ "Clo" ∷ "True" ∷ "False" ∷ []

member : String → List String → Bool
member s [] = false
member s (t ∷ ts) with s ≟ˢ t
... | yes _ = true
... | no _ = member s ts

Small : Tree → Set
Small (atom s) = T (member s alphabet)
Small (x ∙ y) = Small x × Small y

small? : ∀ t → Dec (Small t)
small? (atom s) with member s alphabet
... | true = yes _
... | false = no λ ()
small? (x ∙ y) = small? x ×? small? y

small-irrelevant : ∀ t (p q : Small t) → p ≡ q
small-irrelevant (atom s) p q = T-irrelevant p q
small-irrelevant (x ∙ y) (p , p′) (q , q′) = cong₂ _,_ (small-irrelevant x p q) (small-irrelevant y p′ q′)

Code : Set
Code = Σ Tree Small

size : Tree → ℕ
size (atom _) = 0
size (x ∙ y) = suc (size x + size y)

len : Code → ℕ
len (t , _) = size t

leaves : List Tree
leaves = map atom alphabet

trees : ℕ → List Tree
trees zero = leaves
trees (suc k) = leaves ++ filter (λ e → size e ≤? suc k) (cartesianProductWith _∙_ (trees k) (trees k))

private
  member-in : ∀ s ts → T (member s ts) → s ∈ ts
  member-in s (t ∷ ts) found with s ≟ˢ t
  ... | yes refl = here refl
  ... | no _ = there (member-in s ts found)

  leaf : ∀ s → T (member s alphabet) → atom s ∈ leaves
  leaf s found = ∈-map⁺ atom (member-in s alphabet found)

in-trees : ∀ k t → Small t → size t ≤ k → t ∈ trees k
in-trees zero (atom s) found _ = leaf s found
in-trees (suc k) (atom s) found _ = ∈-++⁺ˡ (leaf s found)
in-trees (suc k) (x ∙ y) (sx , sy) (s≤s le) = ∈-++⁺ʳ leaves
  (∈-filter⁺ (λ e → size e ≤? suc k)
    (∈-cartesianProductWith⁺ _∙_
      (in-trees k x sx (≤-trans (m≤m+n _ _) le))
      (in-trees k y sy (≤-trans (m≤n+m (size y) (size x)) le))) (s≤s le))

keep : List Tree → List Code
keep [] = []
keep (t ∷ ts) with small? t
... | yes s = (t , s) ∷ keep ts
... | no _ = keep ts

kept : ∀ {t ts} (s : Small t) → t ∈ ts → (t , s) ∈ keep ts
kept {t} {.t ∷ ts} s (here refl) with small? t
... | yes s′ = here (cong (t ,_) (small-irrelevant t s s′))
... | no ne = ⊥-elim (ne s)
kept {t} {u ∷ ts} s (there mem) with small? u
... | yes _ = there (kept s mem)
... | no _ = kept s mem

upto : ℕ → List Code
upto k = keep (trees k)

listed : ∀ k e → len e ≤ k → e ∈ upto k
listed k (t , s) le = kept s (in-trees k t s le)
