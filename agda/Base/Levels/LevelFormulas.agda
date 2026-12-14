{-# OPTIONS --safe #-}

-- Formulas in which the type predicates of level 0 carry a stage.
--
-- An atom of a type predicate of level 0 with as many arguments as its
-- predicate is read at a stage, an ordinal below Γ₀: that two trees are
-- the same type, or the same member of a type, by a derivation below the
-- stage. A formula of `Tait` is read with its positive atoms of those
-- predicates at one stage and its negative ones at another (`staged`).
-- The rank of an atom at a stage δ is ω^δ, so that what an atom at a stage
-- unfolds to, read at lower stages, is of lower rank.
module Base.Levels.LevelFormulas where

open import Data.Empty using (⊥)
open import Data.Integer using (+_)
open import Data.List using (List; []; _∷_; length)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (yes; no; ¬_)

open import Shared.Kernel.Syntax as Syntax using (Tree; Pred; SameType; SameMember)
import Shared.ProofTheory.Tait as T
open T using (Term; Sub; sub; subs; ⇑; _▸)
open import Shared.Ordinals.Veblen as Veblen using (O; _<_; _≤_; _<?_; <-≤; ≤-<; <-trans; ≤-refl; <⇒≤; not<-≤; ≤-trans)
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic using (𝟘; 𝟙; _⊕_; ω^⟨_⟩; ω^-mono; ω^-closed; 𝟘<φ; <⊕𝟙)

private
  variable
    a b n : ℕ

data Kind : Set where
  type member : Kind

data Atom : Set where
  base : Pred → Atom
  stage : Kind → O → Atom

data SForm (n : ℕ) : Set where
  eq ne : Term n → Term n → SForm n
  pos neg : Atom → List (Term n) → SForm n
  and or : SForm n → SForm n → SForm n
  all ex : SForm (suc n) → SForm n

infix 7 ~_

~_ : SForm n → SForm n
~ eq s t = ne s t
~ ne s t = eq s t
~ pos x ts = neg x ts
~ neg x ts = pos x ts
~ and A B = or (~ A) (~ B)
~ or A B = and (~ A) (~ B)
~ all A = ex (~ A)
~ ex A = all (~ A)

~~ : (A : SForm n) → ~ ~ A ≡ A
~~ (eq s t) = refl
~~ (ne s t) = refl
~~ (pos x ts) = refl
~~ (neg x ts) = refl
~~ (and A B) = cong₂ and (~~ A) (~~ B)
~~ (or A B) = cong₂ or (~~ A) (~~ B)
~~ (all A) = cong all (~~ A)
~~ (ex A) = cong ex (~~ A)

substˢ : Sub a b → SForm a → SForm b
substˢ σ (eq s t) = eq (sub σ s) (sub σ t)
substˢ σ (ne s t) = ne (sub σ s) (sub σ t)
substˢ σ (pos x ts) = pos x (subs σ ts)
substˢ σ (neg x ts) = neg x (subs σ ts)
substˢ σ (and A B) = and (substˢ σ A) (substˢ σ B)
substˢ σ (or A B) = or (substˢ σ A) (substˢ σ B)
substˢ σ (all A) = all (substˢ (⇑ σ) A)
substˢ σ (ex A) = ex (substˢ (⇑ σ) A)

infixl 8 _[_]ˢ

_[_]ˢ : SForm (suc n) → Tree → SForm n
A [ t ]ˢ = substˢ (t ▸) A

~-subˢ : (σ : Sub a b) (A : SForm a) → substˢ σ (~ A) ≡ ~ substˢ σ A
~-subˢ σ (eq s t) = refl
~-subˢ σ (ne s t) = refl
~-subˢ σ (pos x ts) = refl
~-subˢ σ (neg x ts) = refl
~-subˢ σ (and A B) = cong₂ or (~-subˢ σ A) (~-subˢ σ B)
~-subˢ σ (or A B) = cong₂ and (~-subˢ σ A) (~-subˢ σ B)
~-subˢ σ (all A) = cong ex (~-subˢ (⇑ σ) A)
~-subˢ σ (ex A) = cong all (~-subˢ (⇑ σ) A)

-- The greater of two ordinals.

infixl 7 _⊔_

_⊔_ : O → O → O
α ⊔ β with α <? β
... | yes _ = β
... | no _ = α

⊔-left : ∀ α β → α ≤ α ⊔ β
⊔-left α β with α <? β
... | yes p = <⇒≤ p
... | no _ = ≤-refl

⊔-right : ∀ α β → β ≤ α ⊔ β
⊔-right α β with α <? β
... | yes _ = ≤-refl
... | no n = not<-≤ n

⊔-below : ∀ {α β γ} → α < γ → β < γ → α ⊔ β < γ
⊔-below {α} {β} p q with α <? β
... | yes _ = q
... | no _ = p

-- The rank.

srank : SForm n → O
srank (pos (stage _ δ) _) = ω^⟨ δ ⟩
srank (neg (stage _ δ) _) = ω^⟨ δ ⟩
srank (and A B) = srank A ⊔ srank B ⊕ 𝟙
srank (or A B) = srank A ⊔ srank B ⊕ 𝟙
srank (all A) = srank A ⊕ 𝟙
srank (ex A) = srank A ⊕ 𝟙
srank _ = 𝟘

srank-~ : (A : SForm n) → srank (~ A) ≡ srank A
srank-~ (eq s t) = refl
srank-~ (ne s t) = refl
srank-~ (pos (base _) ts) = refl
srank-~ (pos (stage _ _) ts) = refl
srank-~ (neg (base _) ts) = refl
srank-~ (neg (stage _ _) ts) = refl
srank-~ (and A B) = cong₂ (λ x y → x ⊔ y ⊕ 𝟙) (srank-~ A) (srank-~ B)
srank-~ (or A B) = cong₂ (λ x y → x ⊔ y ⊕ 𝟙) (srank-~ A) (srank-~ B)
srank-~ (all A) = cong (_⊕ 𝟙) (srank-~ A)
srank-~ (ex A) = cong (_⊕ 𝟙) (srank-~ A)

srank-sub : (σ : Sub a b) (A : SForm a) → srank (substˢ σ A) ≡ srank A
srank-sub σ (eq s t) = refl
srank-sub σ (ne s t) = refl
srank-sub σ (pos (base _) ts) = refl
srank-sub σ (pos (stage _ _) ts) = refl
srank-sub σ (neg (base _) ts) = refl
srank-sub σ (neg (stage _ _) ts) = refl
srank-sub σ (and A B) = cong₂ (λ x y → x ⊔ y ⊕ 𝟙) (srank-sub σ A) (srank-sub σ B)
srank-sub σ (or A B) = cong₂ (λ x y → x ⊔ y ⊕ 𝟙) (srank-sub σ A) (srank-sub σ B)
srank-sub σ (all A) = cong (_⊕ 𝟙) (srank-sub (⇑ σ) A)
srank-sub σ (ex A) = cong (_⊕ 𝟙) (srank-sub (⇑ σ) A)

-- The parts of a formula are of lower rank.

part-left : ∀ (A B : SForm n) → srank A < srank A ⊔ srank B ⊕ 𝟙
part-left A B = ≤-< (⊔-left (srank A) (srank B)) (<⊕𝟙 _)

part-right : ∀ (A B : SForm n) → srank B < srank A ⊔ srank B ⊕ 𝟙
part-right A B = ≤-< (⊔-right (srank A) (srank B)) (<⊕𝟙 _)

part-instance : ∀ (A : SForm 1) t → srank (A [ t ]ˢ) < srank A ⊕ 𝟙
part-instance A t rewrite srank-sub (t ▸) A = <⊕𝟙 _

-- A formula of the calculus with the atoms of the type predicates of
-- level 0 at stages: the positive ones at γ, the negative ones at β.

typed : Pred → ℕ → Maybe Kind
typed (SameType (+ zero)) 2 = just type
typed (SameMember (+ zero)) 3 = just member
typed _ _ = nothing

private
  at : Maybe Kind → O → Pred → Atom
  at (just k) δ p = stage k δ
  at nothing δ p = base p

staged : O → O → T.Form n → SForm n
staged β γ (T.eq s t) = eq s t
staged β γ (T.ne s t) = ne s t
staged β γ (T.pos p ts) = pos (at (typed p (length ts)) γ p) ts
staged β γ (T.neg p ts) = neg (at (typed p (length ts)) β p) ts
staged β γ (T.and A B) = and (staged β γ A) (staged β γ B)
staged β γ (T.or A B) = or (staged β γ A) (staged β γ B)
staged β γ (T.all A) = all (staged β γ A)
staged β γ (T.ex A) = ex (staged β γ A)

-- How an atom is read.

staged-pos-base :
  ∀ {β γ p} {ts : List (Term n)} → typed p (length ts) ≡ nothing → staged β γ (T.pos p ts) ≡ pos (base p) ts
staged-pos-base e rewrite e = refl

staged-neg-base :
  ∀ {β γ p} {ts : List (Term n)} → typed p (length ts) ≡ nothing → staged β γ (T.neg p ts) ≡ neg (base p) ts
staged-neg-base e rewrite e = refl

staged-pos-stage :
  ∀ {β γ p k} {ts : List (Term n)} → typed p (length ts) ≡ just k → staged β γ (T.pos p ts) ≡ pos (stage k γ) ts
staged-pos-stage e rewrite e = refl

staged-neg-stage :
  ∀ {β γ p k} {ts : List (Term n)} → typed p (length ts) ≡ just k → staged β γ (T.neg p ts) ≡ neg (stage k β) ts
staged-neg-stage e rewrite e = refl

private
  length-subs : (σ : Sub a b) (ts : List (Term a)) → length (subs σ ts) ≡ length ts
  length-subs σ [] = refl
  length-subs σ (t ∷ ts) = cong suc (length-subs σ ts)

staged-sub : ∀ β γ (σ : Sub a b) (A : T.Form a) → substˢ σ (staged β γ A) ≡ staged β γ (T.substᶠ σ A)
staged-sub β γ σ (T.eq s t) = refl
staged-sub β γ σ (T.ne s t) = refl
staged-sub β γ σ (T.pos p ts) = cong (λ k → pos (at (typed p k) γ p) (subs σ ts)) (sym (length-subs σ ts))
staged-sub β γ σ (T.neg p ts) = cong (λ k → neg (at (typed p k) β p) (subs σ ts)) (sym (length-subs σ ts))
staged-sub β γ σ (T.and A B) = cong₂ and (staged-sub β γ σ A) (staged-sub β γ σ B)
staged-sub β γ σ (T.or A B) = cong₂ or (staged-sub β γ σ A) (staged-sub β γ σ B)
staged-sub β γ σ (T.all A) = cong all (staged-sub β γ (⇑ σ) A)
staged-sub β γ σ (T.ex A) = cong ex (staged-sub β γ (⇑ σ) A)

-- Read at the stages β and γ, the negation is the negation read at γ
-- and β.
staged-~ : ∀ β γ (A : T.Form n) → ~ staged β γ A ≡ staged γ β (T.~ A)
staged-~ β γ (T.eq s t) = refl
staged-~ β γ (T.ne s t) = refl
staged-~ β γ (T.pos p ts) = refl
staged-~ β γ (T.neg p ts) = refl
staged-~ β γ (T.and A B) = cong₂ or (staged-~ β γ A) (staged-~ β γ B)
staged-~ β γ (T.or A B) = cong₂ and (staged-~ β γ A) (staged-~ β γ B)
staged-~ β γ (T.all A) = cong ex (staged-~ β γ A)
staged-~ β γ (T.ex A) = cong all (staged-~ β γ A)

-- Read at stages below δ, a formula is of rank below ω^δ.
staged-below : ∀ {β γ δ} (A : T.Form n) → β < δ → γ < δ → srank (staged β γ A) < ω^⟨ δ ⟩
staged-below {β = β} {γ} {δ} A p q = go A
  where
    𝟙-below : 𝟙 < ω^⟨ δ ⟩
    𝟙-below = ω^-mono (≤-< VeblenArithmetic.𝟘≤ p)

    go : ∀ {n} (A : T.Form n) → srank (staged β γ A) < ω^⟨ δ ⟩
    go (T.eq s t) = 𝟘<φ {𝟘} {δ}
    go (T.ne s t) = 𝟘<φ {𝟘} {δ}
    go (T.pos r ts) with typed r (length ts)
    ... | just k = ω^-mono q
    ... | nothing = 𝟘<φ {𝟘} {δ}
    go (T.neg r ts) with typed r (length ts)
    ... | just k = ω^-mono p
    ... | nothing = 𝟘<φ {𝟘} {δ}
    go (T.and A B) = ω^-closed {γ = δ} (⊔-below (go A) (go B)) 𝟙-below
    go (T.or A B) = ω^-closed {γ = δ} (⊔-below (go A) (go B)) 𝟙-below
    go (T.all A) = ω^-closed {γ = δ} (go A) 𝟙-below
    go (T.ex A) = ω^-closed {γ = δ} (go A) 𝟙-below
