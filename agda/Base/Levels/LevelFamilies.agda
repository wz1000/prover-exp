{-# OPTIONS --safe #-}

-- The families of types among trees, and the domains whose members are
-- known at every stage.
--
-- A tree is soft when it is no Pi, Isect, Sigma or Set over a domain
-- other than Nat and Tree. A term with names is rigid when every tree it
-- stands for is soft, which its shape shows.
module Base.Levels.LevelFamilies where

open import Data.Bool using (Bool; true; false; _∨_; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.String using (String)
open import Data.String.Properties using () renaming (_≟_ to _≟ˢ_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_; does)

open import Shared.ProofTheory.Closing as Closing using (Trees; val)
import Shared.Kernel.Syntax as S
open S using (Tree; Tm)

former′ : String → Tree → Tree → Tree
former′ s d f = S.atom s S.∙ (d S.∙ (f S.∙ S.atom "Nil"))

data Binder : String → Set where
  pi : Binder "Pi"
  isect : Binder "Isect"
  sigma : Binder "Sigma"
  set : Binder "Set"

data Pointwise : String → Set where
  pi : Pointwise "Pi"
  isect : Pointwise "Isect"

data Base : Tree → Set where
  base-nat : Base (S.atom "Nat")
  base-tree : Base (S.atom "Tree")

Soft : Tree → Set
Soft x = ∀ {s d f} → Binder s → x ≡ former′ s d f → Base d

former-injective : ∀ {s d f s′ d′ f′} → former′ s d f ≡ former′ s′ d′ f′ → (s ≡ s′) × (d ≡ d′)
former-injective refl = refl , refl

pointwise-binder : ∀ {s} → Pointwise s → Binder s
pointwise-binder pi = pi
pointwise-binder isect = isect

_≟ᵗ_ : (x y : Tree) → Dec (x ≡ y)
S.atom s ≟ᵗ S.atom s′ with s ≟ˢ s′
... | yes refl = yes refl
... | no nq = no λ { refl → nq refl }
S.atom _ ≟ᵗ (_ S.∙ _) = no λ ()
(_ S.∙ _) ≟ᵗ S.atom _ = no λ ()
(l S.∙ r) ≟ᵗ (l′ S.∙ r′) with l ≟ᵗ l′ | r ≟ᵗ r′
... | yes refl | yes refl = yes refl
... | no nq | _ = no λ { refl → nq refl }
... | _ | no nq = no λ { refl → nq refl }

data Formed : Tree → Set where
  formed : ∀ s d f → Formed (former′ s d f)
  unformed : ∀ {x} → (∀ {s d f} → x ≢ former′ s d f) → Formed x

formed? : ∀ x → Formed x
formed? (S.atom _) = unformed λ ()
formed? ((_ S.∙ _) S.∙ _) = unformed λ ()
formed? (S.atom _ S.∙ S.atom _) = unformed λ ()
formed? (S.atom _ S.∙ (_ S.∙ S.atom _)) = unformed λ ()
formed? (S.atom _ S.∙ (_ S.∙ (_ S.∙ (_ S.∙ _)))) = unformed λ ()
formed? (S.atom s S.∙ (d S.∙ (f S.∙ S.atom n))) with n ≟ˢ "Nil"
... | yes refl = formed s d f
... | no nq = unformed λ { refl → nq refl }

binder? : ∀ s → Dec (Binder s)
binder? s with s ≟ˢ "Pi" | s ≟ˢ "Isect" | s ≟ˢ "Sigma" | s ≟ˢ "Set"
... | yes refl | _ | _ | _ = yes pi
... | no _ | yes refl | _ | _ = yes isect
... | no _ | no _ | yes refl | _ = yes sigma
... | no _ | no _ | no _ | yes refl = yes set
... | no a | no b | no c | no d = no λ { pi → a refl ; isect → b refl ; sigma → c refl ; set → d refl }

pointwise? : ∀ s → Dec (Pointwise s)
pointwise? s with s ≟ˢ "Pi" | s ≟ˢ "Isect"
... | yes refl | _ = yes pi
... | no _ | yes refl = yes isect
... | no a | no b = no λ { pi → a refl ; isect → b refl }

base? : ∀ d → Dec (Base d)
base? d with d ≟ᵗ S.atom "Nat" | d ≟ᵗ S.atom "Tree"
... | yes refl | _ = yes base-nat
... | no _ | yes refl = yes base-tree
... | no a | no b = no λ { base-nat → a refl ; base-tree → b refl }

soft? : ∀ x → Dec (Soft x)
soft? x with formed? x
... | unformed u = yes λ _ e → ⊥-elim (u e)
... | formed s d f with binder? s
...   | no nb = yes λ b e → ⊥-elim (nb (subst Binder (sym (proj₁ (former-injective e))) b))
...   | yes b with base? d
...     | yes bd = yes λ _ e → subst Base (proj₂ (former-injective e)) bd
...     | no nbd = no λ sft → nbd (sft b refl)

-- A tree that is not soft is a family over another domain.

data Hardened : Tree → Set where
  hardened : ∀ {s d} f → Binder s → ¬ Base d → Hardened (former′ s d f)

soft-or-hard : ∀ x → Soft x ⊎ Hardened x
soft-or-hard x with formed? x
... | unformed u = inj₁ λ _ e → ⊥-elim (u e)
... | formed s d f with binder? s
...   | no nb = inj₁ λ b e → ⊥-elim (nb (subst Binder (sym (proj₁ (former-injective e))) b))
...   | yes b with base? d
...     | yes bd = inj₁ λ _ e → subst Base (proj₂ (former-injective e)) bd
...     | no nbd = inj₂ (hardened f b nbd)

-- Terms every instance of which is soft, by their shape.

private
  binder-name : String → Bool
  binder-name s = does (s ≟ˢ "Pi") ∨ does (s ≟ˢ "Isect") ∨ does (s ≟ˢ "Sigma") ∨ does (s ≟ˢ "Set")

  named : ∀ {s} → Binder s → binder-name s ≡ true
  named pi = refl
  named isect = refl
  named sigma = refl
  named set = refl

  choose : ∀ {A B : Set} → Dec A → Dec B → Bool
  choose (yes _) _ = true
  choose (no _) (yes _) = true
  choose (no _) (no _) = false

  base-term : Tm 0 → Bool
  base-term (S.atom s) = choose (s ≟ˢ "Nat") (s ≟ˢ "Tree")
  base-term _ = false

  nil-free : Tm 0 → Bool
  nil-free (S.atom s) = not (does (s ≟ˢ "Nil"))
  nil-free (_ S.∙ _) = true
  nil-free (S.var _) = false

  rest-free : Tm 0 → Bool
  rest-free (S.atom _) = true
  rest-free (_ S.∙ n) = nil-free n
  rest-free (S.var _) = false

  tail-ok : Tm 0 → Bool
  tail-ok (S.atom _) = true
  tail-ok (d S.∙ rest) = base-term d ∨ rest-free rest
  tail-ok (S.var _) = false

  head-ok : Tm 0 → Bool
  head-ok (S.atom s) = not (binder-name s)
  head-ok (_ S.∙ _) = true
  head-ok (S.var _) = false

rigid : Tm 0 → Bool
rigid (S.atom _) = true
rigid (l S.∙ r) = head-ok l ∨ tail-ok r
rigid (S.var _) = false

private
  either : ∀ a {b} → a ∨ b ≡ true → (a ≡ true) ⊎ (b ≡ true)
  either true _ = inj₁ refl
  either false e = inj₂ e

  not-both : ∀ {a} → not a ≡ true → a ≡ true → ⊥
  not-both {true} () refl

  ∙-left : ∀ {l r l′ r′ : Tree} → l S.∙ r ≡ l′ S.∙ r′ → l ≡ l′
  ∙-left refl = refl

  ∙-right : ∀ {l r l′ r′ : Tree} → l S.∙ r ≡ l′ S.∙ r′ → r ≡ r′
  ∙-right refl = refl

  base-of : ∀ η d {d′} → base-term d ≡ true → val η d ≡ d′ → Base d′
  base-of η (S.atom s) e refl with s ≟ˢ "Nat" | s ≟ˢ "Tree"
  ... | yes refl | _ = base-nat
  ... | no _ | yes refl = base-tree
  base-of η (S.atom s) () refl | no _ | no _

  nil-of : ∀ η n → nil-free n ≡ true → val η n ≢ S.atom "Nil"
  nil-of η (S.atom s) e refl = not-both e refl

  rest-of : ∀ η r {f} → rest-free r ≡ true → val η r ≢ f S.∙ S.atom "Nil"
  rest-of η (_ S.∙ n) e eq = nil-of η n e (∙-right eq)

  tail-of : ∀ η r {d f} → tail-ok r ≡ true → val η r ≡ d S.∙ (f S.∙ S.atom "Nil") → Base d
  tail-of η (d′ S.∙ rest) e eq with either (base-term d′) e
  ... | inj₁ b = base-of η d′ b (∙-left eq)
  ... | inj₂ r = ⊥-elim (rest-of η rest r (∙-right eq))

  head-of : ∀ η l {s} → head-ok l ≡ true → Binder s → val η l ≢ S.atom s
  head-of η (S.atom s′) e b refl = not-both e (named b)

rigid-soft : ∀ t → rigid t ≡ true → ∀ η → Soft (val η t)
rigid-soft (l S.∙ r) e η b eq with either (head-ok l) e
... | inj₁ h = ⊥-elim (head-of η l h b (∙-left eq))
... | inj₂ t = tail-of η r t (∙-right eq)
