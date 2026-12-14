{-# OPTIONS --safe #-}

open import Axiom.ExcludedMiddle using (ExcludedMiddle)
open import Level using (0ℓ)

-- The ordinal of the whole logic, read classically: ε₀.
--
-- Gentzen's proof is one of the whole logic, the order on notations being
-- the program's (`ProgramEquations`); the ordinals below ε₀ are laid in
-- order along the whole of that order, which has no atom of a type
-- predicate and so is true in the model of the types as it is with the
-- types empty (`ProgramTrue`). With excluded middle the whole logic
-- proves transfinite induction along no such order (`LevelDecided`).
-- Measured by transfinite induction for an atom of one argument, the type
-- predicates of every level leave the ordinal where evaluation left it.
module Base.Levels.LevelExact (em : ExcludedMiddle 0ℓ) where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Empty using (⊥)
open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)

open import Shared.Ordinals.Cantor as Cantor using (_<_)
open import Shared.Evaluation.Evaluation as Evaluation using (Evalᵣ)
open import Base.Ordinals.Exact as Exact using (ν; ω-tower)
open import Base.Levels.LevelDecided em using (not-along-ε₀-classical; module Std)
open import Shared.Semantics.Model as Model using (⟦_⟧; ⟦_⟧ᵗ; ⟦_⟧ˢ; holds; _▹_)
open import Base.Programs.Passed as Passed using (both-true)
open import Base.Programs.ProgramEquations as ProgramEquations using (lower-bound-with-evaluation)
open import Base.Programs.ProgramOrder as ProgramOrder using (Program-below; Program-order)
open import Base.Programs.ProgramTrue as ProgramTrue using (laid-program; laid-whole)
import Shared.Semantics.Semantics as Semantics
open import Shared.Kernel.Step as Step using (Proof; check; _⊦_)
import Shared.Kernel.Syntax as S
open S using (Tree; Tm; Fm; Var; Pred; Evaluates; SameType; SameMember; bound; free)
open S.Tree
open S.Tm
open S.Fm
open import Base.Ordinals.UpperBound as UpperBound using (TI; _⟨_,_⟩; pair-at)

private
  variable
    n : ℕ

-- No atom of a type predicate.
typeless : Fm n → Bool
typeless (Equal _ _) = true
typeless (Atomic Evaluates _) = true
typeless (Atomic (SameType _) _) = false
typeless (Atomic (SameMember _) _) = false
typeless Bot = true
typeless (And p q) = typeless p ∧ typeless q
typeless (Or p q) = typeless p ∧ typeless q
typeless (Imp p q) = typeless p ∧ typeless q
typeless (All p) = typeless p
typeless (Ex p) = typeless p

-- Such a formula means in the model what it means with the types empty.

module Bare = Semantics Evalᵣ (λ _ _ _ → ⊥) (λ _ _ _ _ → ⊥)

private
  Agree : ∀ {n} → (Var n → Tree) → (Var n → Tree) → Set
  Agree η η′ = ∀ x → η x ≡ η′ x

  term-same : ∀ {η η′ : Var n → Tree} → Agree η η′ → (t : Tm n) → Bare.⟦ t ⟧ᵗ η ≡ ⟦ t ⟧ᵗ η′
  term-same e (atom s) = refl
  term-same e (l ∙ r) = cong₂ _∙_ (term-same e l) (term-same e r)
  term-same e (var x) = e x

  terms-same : ∀ {η η′ : Var n → Tree} → Agree η η′ → (ts : List (Tm n)) → Bare.⟦ ts ⟧ˢ η ≡ ⟦ ts ⟧ˢ η′
  terms-same e [] = refl
  terms-same e (t ∷ ts) = cong₂ _∷_ (term-same e t) (terms-same e ts)

  under-same : ∀ {η η′ : Var n → Tree} → Agree η η′ → ∀ v → Agree (η Bare.▹ v) (η′ ▹ v)
  under-same e v (bound zero) = refl
  under-same e v (bound (suc i)) = e (bound i)
  under-same e v (free x) = e (free x)

  eval-to : ∀ vs → Bare.holds Evaluates vs → holds Evaluates vs
  eval-to (_ ∷ _ ∷ _ ∷ _ ∷ []) h = h

  eval-from : ∀ vs → holds Evaluates vs → Bare.holds Evaluates vs
  eval-from (_ ∷ _ ∷ _ ∷ _ ∷ []) h = h

mutual
  to-model :
    ∀ (p : Fm n) → typeless p ≡ true → ∀ {η η′} → Agree η η′ → Bare.⟦ p ⟧ η → ⟦ p ⟧ η′
  to-model (Equal s t) _ e h = trans (sym (term-same e s)) (trans h (term-same e t))
  to-model (Atomic Evaluates ts) _ e h =
    eval-to (⟦ ts ⟧ˢ _) (subst (Bare.holds Evaluates) (terms-same e ts) h)
  to-model Bot _ e ()
  to-model (And p q) d e (a , b) =
    to-model p (proj₁ (both-true (typeless p) d)) e a , to-model q (proj₂ (both-true (typeless p) d)) e b
  to-model (Or p q) d e (inj₁ a) = inj₁ (to-model p (proj₁ (both-true (typeless p) d)) e a)
  to-model (Or p q) d e (inj₂ b) = inj₂ (to-model q (proj₂ (both-true (typeless p) d)) e b)
  to-model (Imp p q) d e f a =
    to-model q (proj₂ (both-true (typeless p) d)) e (f (from-model p (proj₁ (both-true (typeless p) d)) e a))
  to-model (All p) d e f v = to-model p d (under-same e v) (f v)
  to-model (Ex p) d e (v , h) = v , to-model p d (under-same e v) h

  from-model :
    ∀ (p : Fm n) → typeless p ≡ true → ∀ {η η′} → Agree η η′ → ⟦ p ⟧ η′ → Bare.⟦ p ⟧ η
  from-model (Equal s t) _ e h = trans (term-same e s) (trans h (sym (term-same e t)))
  from-model (Atomic Evaluates ts) _ e h =
    subst (Bare.holds Evaluates) (sym (terms-same e ts)) (eval-from (⟦ ts ⟧ˢ _) h)
  from-model Bot _ e ()
  from-model (And p q) d e (a , b) =
    from-model p (proj₁ (both-true (typeless p) d)) e a , from-model q (proj₂ (both-true (typeless p) d)) e b
  from-model (Or p q) d e (inj₁ a) = inj₁ (from-model p (proj₁ (both-true (typeless p) d)) e a)
  from-model (Or p q) d e (inj₂ b) = inj₂ (from-model q (proj₂ (both-true (typeless p) d)) e b)
  from-model (Imp p q) d e f a =
    from-model q (proj₂ (both-true (typeless p) d)) e (f (to-model p (proj₁ (both-true (typeless p) d)) e a))
  from-model (All p) d e f v = from-model p d (under-same e v) (f v)
  from-model (Ex p) d e (v , h) = v , from-model p d (under-same e v) h

typeless-subst : ∀ {a b} (σ : Var a → Tm b) (p : Fm a) → typeless (S.subst σ p) ≡ typeless p
typeless-subst σ (Equal _ _) = refl
typeless-subst σ (Atomic Evaluates _) = refl
typeless-subst σ (Atomic (SameType _) _) = refl
typeless-subst σ (Atomic (SameMember _) _) = refl
typeless-subst σ Bot = refl
typeless-subst σ (And p q) = cong₂ _∧_ (typeless-subst σ p) (typeless-subst σ q)
typeless-subst σ (Or p q) = cong₂ _∧_ (typeless-subst σ p) (typeless-subst σ q)
typeless-subst σ (Imp p q) = cong₂ _∧_ (typeless-subst σ p) (typeless-subst σ q)
typeless-subst σ (All p) = typeless-subst (S.under σ) p
typeless-subst σ (Ex p) = typeless-subst (S.under σ) p

-- The ordinals laid in order along the program's order, in the model.
laid-in-model : ∀ η {β γ} → β < γ → ⟦ Program-order ⟨ ν β , ν γ ⟩ ⟧ η
laid-in-model η {β} {γ} p =
  to-model (Program-order ⟨ ν β , ν γ ⟩) (typeless-subst (pair-at (ν β) (ν γ)) Program-order) (λ _ → refl)
    (laid-whole η p)

-- So the whole logic does not prove transfinite induction along the whole
-- of the program's order, read classically.
not-the-whole-classical : ∀ p₀ π → ¬ (check π ≡ just ([] ⊦ TI Program-order p₀))
not-the-whole-classical p₀ π accepted =
  not-along-ε₀-classical Program-order p₀ refl π accepted (λ _ → S.Nil) (λ ()) ν
    (laid-in-model (Std.env (λ _ → S.Nil)))

-- All together: the whole logic proves transfinite induction along the
-- program's order below each ω_k, the ordinals below ε₀ are laid in order
-- along the whole of it, and, with excluded middle, the whole logic
-- proves transfinite induction along no order as long as ε₀ that is true
-- in the model, and not along the whole of the program's.
exact-classical :
  (∀ k p₀ → Σ[ π ∈ Proof ] check π ≡ just ([] ⊦ TI (Program-below k) p₀))
  × (∀ η {β γ} → β < γ → ⟦ Program-order ⟨ ν β , ν γ ⟩ ⟧ η)
  × (∀ p₀ π → ¬ (check π ≡ just ([] ⊦ TI Program-order p₀)))
exact-classical =
  (λ k p₀ → proj₁ (lower-bound-with-evaluation k p₀) , proj₂ (proj₂ (lower-bound-with-evaluation k p₀)))
    , laid-in-model , not-the-whole-classical
