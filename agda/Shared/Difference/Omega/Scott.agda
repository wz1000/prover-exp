{-# OPTIONS --safe #-}

-- The tree numbering with the space of sets of trees, whose basic open for the
-- finite list coded by u is the set of its supersets: an instance of Classes in
-- which every hypothesis of the forward translation holds.
module Shared.Difference.Omega.Scott where

open import Shared.Difference.Omega.Programs
open import Shared.Difference.Omega.Machine using (batch; history; Test; Names)
open import Shared.Difference.Omega.Numbering using (Correct)
open import Shared.Difference.Omega.Trees using (numbering)
open import Shared.Difference.Omega.Arrays using (Contains; combine)
open import Shared.Difference.Omega.Classes numbering using (Iff; Space; module Over)
open import Shared.Difference.Omega.Enumerate numbering using (enumerate)
open import Shared.Difference.Omega.Examples using (yesTest)
open import Shared.Difference.Omega.Levels using (odd; Dω; Upto)
open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just)
open import Data.Fin using (Fin)
open import Data.Nat using (ℕ; zero; suc; z≤n; _<_)
open import Data.Nat.DivMod using (_mod_)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

merge : List Tree → Tree
merge [] = ø
merge (u ∷ F) = append u (merge F)

merged : ∀ (x : Tree → Set) F →
  Iff (∀ u → u ∈ F → Contains x (items u)) (Contains x (items (merge F)))
merged x [] = (λ _ _ ()) , (λ _ _ ())
merged x (u ∷ F) = to , from
  where
    to : (∀ v → v ∈ u ∷ F → Contains x (items v)) → Contains x (items (merge (u ∷ F)))
    to all rewrite items-append u (merge F) =
      combine (all u (here refl)) (proj₁ (merged x F) (λ v m → all v (there m)))

    from : Contains x (items (merge (u ∷ F))) → ∀ v → v ∈ u ∷ F → Contains x (items v)
    from c rewrite items-append u (merge F) = λ
      { v (here refl) y m → c y (∈-++⁺ˡ m)
      ; v (there m) → proj₂ (merged x F) (λ y n → c y (∈-++⁺ʳ (items u) n)) v m
      }

-- Points are decidable sets of trees.
scott : Space
scott = record
  { X = Tree → Bool
  ; E = λ x u → Contains (member x) (items u)
  ; meet = λ F _ → just (merge F)
  ; meets = λ x F →
      (λ c → ø , merge F , refl , proj₁ (merged (member x) F) c) ,
      (λ { (_ , _ , refl , c) → proj₂ (merged (member x) F) c })
  }
  where
    member : (Tree → Bool) → Tree → Set
    member x y = x y ≡ true

open Over scott

-- The test that reports rank 1 at every stage classifies every point as odd.
always : Cases.MarkovBy yesTest (λ _ → odd)
always x e name = least , none
  where
    least : ∀ r → Test yesTest e r → (∀ q → Test yesTest e q → q < r → ⊥) → r mod 2 ≡ odd
    least .1 (_ , refl) _ = refl

    none : (∀ q → Test yesTest e q → ⊥) → Fin.zero ≡ odd
    none silent = ⊥-elim (silent 1 (0 , refl))

alwaysDω : MarkovBy yesTest (λ _ → odd)
alwaysDω x e name = (λ _ → member) , (λ _ → refl)
  where
    member : Dω (Upto (Test yesTest e))
    member = 0 , (1 , ≤-refl , 0 , refl) , λ { (.0 , z≤n , _ , ()) }

-- The empty point has a short name.
empty : Tree → Bool
empty _ = false

silent : Tree
silent = const (ø · ø)

only : ∀ s x → x ∈ history silent s → x ≡ ø
only (suc s) x m with ∈-++⁻ (batch silent s) m
... | inj₁ (here refl) = refl
... | inj₂ earlier = only s x earlier

named : Names silent (Space.E scott empty)
named = (λ x (s , m) → subst (λ u → Space.E scott empty u) (sym (only s x m)) (λ _ ())) ,
  λ { ø _ → 1 , here refl ; (a · b) c → never (c a (here refl)) }
  where
    never : ∀ {A : Set} → false ≡ true → A
    never ()

-- The forward translation applies to it.
applied : Correct (InOpen (basic (enumerate yesTest)) 3 empty) odd
applied = Cases.forwards yesTest (λ _ → odd) always 3 empty (silent , ≤-refl , named)
