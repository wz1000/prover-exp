{-# OPTIONS --safe #-}

-- Substitution of the logic's terms: substitutions compose, agree where
-- they agree on the variables, and a name put in for the bound variable
-- and taken out again leaves the formula as it was.
module Shared.Kernel.Substitution where

open import Data.Bool using (false)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (yes; no)

open import Shared.Kernel.Names as Names
open import Shared.Kernel.Step as Step using (mentions; fresh)
open import Shared.Kernel.Syntax as Syntax

private
  variable
    a b c n : ℕ

-- A substitution that leaves the names be.
Fixes : (Var a → Tm b) → Set
Fixes σ = ∀ x → σ (free x) ≡ var (free x)

sub-cong : {σ τ : Var a → Tm b} → (∀ v → σ v ≡ τ v) → (t : Tm a) → sub σ t ≡ sub τ t
sub-cong e (atom s) = refl
sub-cong e (l ∙ r) = cong₂ _∙_ (sub-cong e l) (sub-cong e r)
sub-cong e (var v) = e v

sub-sub :
  (σ : Var a → Tm b) (τ : Var b → Tm c) (t : Tm a) → sub τ (sub σ t) ≡ sub (λ v → sub τ (σ v)) t
sub-sub σ τ (atom s) = refl
sub-sub σ τ (l ∙ r) = cong₂ _∙_ (sub-sub σ τ l) (sub-sub σ τ r)
sub-sub σ τ (var v) = refl

sub-var : {σ : Var a → Tm a} → (∀ v → σ v ≡ var v) → (t : Tm a) → sub σ t ≡ t
sub-var e (atom s) = refl
sub-var e (l ∙ r) = cong₂ _∙_ (sub-var e l) (sub-var e r)
sub-var e (var v) = e v

subs-cong : {σ τ : Var a → Tm b} → (∀ v → σ v ≡ τ v) → (ts : List (Tm a)) → subs σ ts ≡ subs τ ts
subs-cong e [] = refl
subs-cong e (t ∷ ts) = cong₂ _∷_ (sub-cong e t) (subs-cong e ts)

subs-subs :
  (σ : Var a → Tm b) (τ : Var b → Tm c) (ts : List (Tm a))
  → subs τ (subs σ ts) ≡ subs (λ v → sub τ (σ v)) ts
subs-subs σ τ [] = refl
subs-subs σ τ (t ∷ ts) = cong₂ _∷_ (sub-sub σ τ t) (subs-subs σ τ ts)

subs-var : {σ : Var a → Tm a} → (∀ v → σ v ≡ var v) → (ts : List (Tm a)) → subs σ ts ≡ ts
subs-var e [] = refl
subs-var e (t ∷ ts) = cong₂ _∷_ (sub-var e t) (subs-var e ts)

under-cong : {σ τ : Var a → Tm b} → (∀ v → σ v ≡ τ v) → ∀ v → under σ v ≡ under τ v
under-cong e (bound zero) = refl
under-cong e (bound (suc i)) = cong weaken (e (bound i))
under-cong e (free x) = cong weaken (e (free x))

subst-cong : {σ τ : Var a → Tm b} → (∀ v → σ v ≡ τ v) → (p : Fm a) → subst σ p ≡ subst τ p
subst-cong e (Equal s t) = cong₂ Equal (sub-cong e s) (sub-cong e t)
subst-cong e (Atomic p ts) = cong (Atomic p) (subs-cong e ts)
subst-cong e Bot = refl
subst-cong e (And p q) = cong₂ And (subst-cong e p) (subst-cong e q)
subst-cong e (Or p q) = cong₂ Or (subst-cong e p) (subst-cong e q)
subst-cong e (Imp p q) = cong₂ Imp (subst-cong e p) (subst-cong e q)
subst-cong e (All p) = cong All (subst-cong (under-cong e) p)
subst-cong e (Ex p) = cong Ex (subst-cong (under-cong e) p)

-- Weakening, then substituting under a binder.
weaken-sub : (τ : Var a → Tm b) (t : Tm a) → sub (under τ) (weaken t) ≡ weaken (sub τ t)
weaken-sub τ t = trans (sub-sub _ (under τ) t) (trans (sub-cong alike t) (sym (sub-sub τ _ t)))
  where
    alike : ∀ v → sub (under τ) (var (up v)) ≡ sub (λ x → var (up x)) (τ v)
    alike (bound i) = refl
    alike (free x) = refl

under-sub :
  (σ : Var a → Tm b) (τ : Var b → Tm c) (v : Var (suc a))
  → sub (under τ) (under σ v) ≡ under (λ u → sub τ (σ u)) v
under-sub σ τ (bound zero) = refl
under-sub σ τ (bound (suc i)) = weaken-sub τ (σ (bound i))
under-sub σ τ (free x) = weaken-sub τ (σ (free x))

subst-subst :
  (σ : Var a → Tm b) (τ : Var b → Tm c) (p : Fm a) → subst τ (subst σ p) ≡ subst (λ v → sub τ (σ v)) p
subst-subst σ τ (Equal s t) = cong₂ Equal (sub-sub σ τ s) (sub-sub σ τ t)
subst-subst σ τ (Atomic p ts) = cong (Atomic p) (subs-subs σ τ ts)
subst-subst σ τ Bot = refl
subst-subst σ τ (And p q) = cong₂ And (subst-subst σ τ p) (subst-subst σ τ q)
subst-subst σ τ (Or p q) = cong₂ Or (subst-subst σ τ p) (subst-subst σ τ q)
subst-subst σ τ (Imp p q) = cong₂ Imp (subst-subst σ τ p) (subst-subst σ τ q)
subst-subst σ τ (All p) =
  cong All (trans (subst-subst (under σ) (under τ) p) (subst-cong (under-sub σ τ) p))
subst-subst σ τ (Ex p) =
  cong Ex (trans (subst-subst (under σ) (under τ) p) (subst-cong (under-sub σ τ) p))

under-var : {σ : Var a → Tm a} → (∀ v → σ v ≡ var v) → ∀ v → under σ v ≡ var v
under-var e (bound zero) = refl
under-var e (bound (suc i)) = cong weaken (e (bound i))
under-var e (free x) = cong weaken (e (free x))

subst-var : {σ : Var a → Tm a} → (∀ v → σ v ≡ var v) → (p : Fm a) → subst σ p ≡ p
subst-var e (Equal s t) = cong₂ Equal (sub-var e s) (sub-var e t)
subst-var e (Atomic p ts) = cong (Atomic p) (subs-var e ts)
subst-var e Bot = refl
subst-var e (And p q) = cong₂ And (subst-var e p) (subst-var e q)
subst-var e (Or p q) = cong₂ Or (subst-var e p) (subst-var e q)
subst-var e (Imp p q) = cong₂ Imp (subst-var e p) (subst-var e q)
subst-var e (All p) = cong All (subst-var (under-var e) p)
subst-var e (Ex p) = cong Ex (subst-var (under-var e) p)

-- Substitutions that agree but at a name not in the formula.

sub-fresh :
  ∀ {x} {σ τ : Var a → Tm b} → (∀ v → v ≢ free x → σ v ≡ τ v) → (t : Tm a) → Freshᵗ x t
  → sub σ t ≡ sub τ t
sub-fresh e (atom s) _ = refl
sub-fresh e (l ∙ r) (fl , fr) = cong₂ _∙_ (sub-fresh e l fl) (sub-fresh e r fr)
sub-fresh e (var (bound i)) _ = e (bound i) λ ()
sub-fresh e (var (free y)) f = e (free y) λ { refl → f refl }

subs-fresh :
  ∀ {x} {σ τ : Var a → Tm b} → (∀ v → v ≢ free x → σ v ≡ τ v) → (ts : List (Tm a)) → Freshˢ x ts
  → subs σ ts ≡ subs τ ts
subs-fresh e [] _ = refl
subs-fresh e (t ∷ ts) (ft , fts) = cong₂ _∷_ (sub-fresh e t ft) (subs-fresh e ts fts)

private
  under-fresh :
    ∀ {x} {σ τ : Var a → Tm b} → (∀ v → v ≢ free x → σ v ≡ τ v)
    → ∀ v → v ≢ free x → under σ v ≡ under τ v
  under-fresh e (bound zero) _ = refl
  under-fresh e (bound (suc i)) _ = cong weaken (e (bound i) λ ())
  under-fresh e (free y) d = cong weaken (e (free y) λ { refl → d refl })

subst-fresh :
  ∀ {x} {σ τ : Var a → Tm b} → (∀ v → v ≢ free x → σ v ≡ τ v) → (p : Fm a) → Fresh x p
  → subst σ p ≡ subst τ p
subst-fresh e (Equal s t) (fs , ft) = cong₂ Equal (sub-fresh e s fs) (sub-fresh e t ft)
subst-fresh e (Atomic p ts) f = cong (Atomic p) (subs-fresh e ts f)
subst-fresh e Bot _ = refl
subst-fresh e (And p q) (fp , fq) = cong₂ And (subst-fresh e p fp) (subst-fresh e q fq)
subst-fresh e (Or p q) (fp , fq) = cong₂ Or (subst-fresh e p fp) (subst-fresh e q fq)
subst-fresh e (Imp p q) (fp , fq) = cong₂ Imp (subst-fresh e p fp) (subst-fresh e q fq)
subst-fresh e (All p) f = cong All (subst-fresh (under-fresh e) p f)
subst-fresh e (Ex p) f = cong Ex (subst-fresh (under-fresh e) p f)

-- A name put in for the bound variable and taken out again.

binding-same : ∀ x → binding x (free x) ≡ var (bound zero)
binding-same x with x ≟ⁿ x
... | yes _ = refl
... | no d = ⊥-elim (d refl)

binding-other : ∀ {x y} → y ≢ x → binding x (free y) ≡ var (free y)
binding-other {x} {y} d with y ≟ⁿ x
... | yes e = ⊥-elim (d e)
... | no _ = refl

abstract-instantiate :
  ∀ x (q : Fm 1) → mentions x q ≡ false → abstract′ x (instantiate (var (free x)) q) ≡ q
abstract-instantiate x q none =
  trans (subst-subst (at (var (free x))) (binding x) q)
    (trans (subst-fresh alike q (fresh x q none)) (subst-var (λ v → refl) q))
  where
    alike : ∀ v → v ≢ free x → sub (binding x) (at (var (free x)) v) ≡ var v
    alike (bound zero) _ = binding-same x
    alike (free y) d = binding-other λ { refl → d refl }

-- A substitution that leaves the names be, through an instance.
instantiate-sub :
  (σ : Var a → Tm b) → Fixes σ → (t : Tm a) (q : Fm 1)
  → subst σ (instantiateWith t q) ≡ instantiateWith (sub σ t) q
instantiate-sub σ fixes t q = trans (subst-subst (at t) σ q) (subst-cong alike q)
  where
    alike : ∀ v → sub σ (at t v) ≡ at (sub σ t) v
    alike (bound zero) = refl
    alike (free x) = fixes x

under-fixes : (σ : Var a → Tm b) → Fixes σ → Fixes (under σ)
under-fixes σ fixes x = cong weaken (fixes x)

at-fixes : (t : Tm a) → Fixes (at t)
at-fixes t x = refl

-- What is weakened and then given a value for the new variable.
instantiate-weaken : (t u : Tm 0) → sub (at t) (weaken u) ≡ u
instantiate-weaken t u = trans (sub-sub _ _ u) (sub-var (λ { (bound ()) ; (free x) → refl }) u)
