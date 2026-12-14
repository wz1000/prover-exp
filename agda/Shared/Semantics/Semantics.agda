{-# OPTIONS --safe #-}

open import Data.Integer using (ℤ)
open import Data.Nat using (ℕ; zero; suc)

open import Shared.Kernel.Syntax as Syntax

-- What terms and formulas mean, given what the three predicates mean:
-- a formula is a set, of the proofs that it holds.
module Shared.Semantics.Semantics
  (Evalᴹ : Tree → Tree → Tree → Tree → Set)
  (Typeᴹ : ℤ → Tree → Tree → Set)
  (Memberᴹ : ℤ → Tree → Tree → Tree → Set)
  where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong₂)
  renaming (subst to transport)
open import Relation.Nullary using (yes; no)

open import Shared.Kernel.Names as Names

private
  variable
    a b n : ℕ

infix 1 _↔_

_↔_ : Set → Set → Set
A ↔ B = (A → B) × (B → A)

-- A tree for each variable.
Env : ℕ → Set
Env n = Var n → Tree

infixl 5 _▹_

-- One more bound variable.
_▹_ : Env n → Tree → Env (suc n)
(η ▹ v) (bound zero) = v
(η ▹ v) (bound (suc i)) = η (bound i)
(η ▹ v) (free x) = η (free x)

⟦_⟧ᵗ : Tm n → Env n → Tree
⟦ atom s ⟧ᵗ η = atom s
⟦ l ∙ r ⟧ᵗ η = ⟦ l ⟧ᵗ η ∙ ⟦ r ⟧ᵗ η
⟦ var x ⟧ᵗ η = η x

⟦_⟧ˢ : List (Tm n) → Env n → List Tree
⟦ [] ⟧ˢ η = []
⟦ t ∷ ts ⟧ˢ η = ⟦ t ⟧ᵗ η ∷ ⟦ ts ⟧ˢ η

-- A predicate of other than its number of arguments holds of nothing.
holds : Pred → List Tree → Set
holds Evaluates (k ∷ env ∷ code ∷ value ∷ []) = Evalᴹ k env code value
holds (SameType l) (x ∷ y ∷ []) = Typeᴹ l x y
holds (SameMember l) (ty ∷ x ∷ y ∷ []) = Memberᴹ l ty x y
holds _ _ = ⊥

⟦_⟧ : Fm n → Env n → Set
⟦ Equal s t ⟧ η = ⟦ s ⟧ᵗ η ≡ ⟦ t ⟧ᵗ η
⟦ Atomic p ts ⟧ η = holds p (⟦ ts ⟧ˢ η)
⟦ Bot ⟧ η = ⊥
⟦ And p q ⟧ η = ⟦ p ⟧ η × ⟦ q ⟧ η
⟦ Or p q ⟧ η = ⟦ p ⟧ η ⊎ ⟦ q ⟧ η
⟦ Imp p q ⟧ η = ⟦ p ⟧ η → ⟦ q ⟧ η
⟦ All p ⟧ η = ∀ v → ⟦ p ⟧ (η ▹ v)
⟦ Ex p ⟧ η = Σ[ v ∈ Tree ] ⟦ p ⟧ (η ▹ v)

private
  variable
    η η′ : Env n

-- Environments that agree give the same meaning.

extᵗ : (t : Tm n) → (∀ x → η x ≡ η′ x) → ⟦ t ⟧ᵗ η ≡ ⟦ t ⟧ᵗ η′
extᵗ (atom s) eq = refl
extᵗ (l ∙ r) eq = cong₂ _∙_ (extᵗ l eq) (extᵗ r eq)
extᵗ (var x) eq = eq x

extˢ : (ts : List (Tm n)) → (∀ x → η x ≡ η′ x) → ⟦ ts ⟧ˢ η ≡ ⟦ ts ⟧ˢ η′
extˢ [] eq = refl
extˢ (t ∷ ts) eq = cong₂ _∷_ (extᵗ t eq) (extˢ ts eq)

▹-ext : (∀ x → η x ≡ η′ x) → ∀ v x → (η ▹ v) x ≡ (η′ ▹ v) x
▹-ext eq v (bound zero) = refl
▹-ext eq v (bound (suc i)) = eq (bound i)
▹-ext eq v (free x) = eq (free x)

ext→ : (p : Fm n) → (∀ x → η x ≡ η′ x) → ⟦ p ⟧ η → ⟦ p ⟧ η′
ext→ (Equal s t) eq e = trans (sym (extᵗ s eq)) (trans e (extᵗ t eq))
ext→ (Atomic p ts) eq h = transport (holds p) (extˢ ts eq) h
ext→ Bot eq ()
ext→ (And p q) eq (x , y) = ext→ p eq x , ext→ q eq y
ext→ (Or p q) eq (inj₁ x) = inj₁ (ext→ p eq x)
ext→ (Or p q) eq (inj₂ y) = inj₂ (ext→ q eq y)
ext→ (Imp p q) eq f x = ext→ q eq (f (ext→ p (λ y → sym (eq y)) x))
ext→ (All p) eq f v = ext→ p (▹-ext eq v) (f v)
ext→ (Ex p) eq (v , x) = v , ext→ p (▹-ext eq v) x

ext : (p : Fm n) → (∀ x → η x ≡ η′ x) → ⟦ p ⟧ η ↔ ⟦ p ⟧ η′
ext p eq = ext→ p eq , ext→ p (λ x → sym (eq x))

-- A substitution means: each variable has the meaning of its term.

sub-sem : (σ : Var a → Tm b) (t : Tm a) (η : Env b) → ⟦ sub σ t ⟧ᵗ η ≡ ⟦ t ⟧ᵗ (λ x → ⟦ σ x ⟧ᵗ η)
sub-sem σ (atom s) η = refl
sub-sem σ (l ∙ r) η = cong₂ _∙_ (sub-sem σ l η) (sub-sem σ r η)
sub-sem σ (var x) η = refl

subs-sem :
  (σ : Var a → Tm b) (ts : List (Tm a)) (η : Env b) → ⟦ subs σ ts ⟧ˢ η ≡ ⟦ ts ⟧ˢ (λ x → ⟦ σ x ⟧ᵗ η)
subs-sem σ [] η = refl
subs-sem σ (t ∷ ts) η = cong₂ _∷_ (sub-sem σ t η) (subs-sem σ ts η)

weaken-sem : (t : Tm n) (η : Env n) (v : Tree) → ⟦ weaken t ⟧ᵗ (η ▹ v) ≡ ⟦ t ⟧ᵗ η
weaken-sem t η v = trans (sub-sem (λ x → var (up x)) t (η ▹ v)) (extᵗ t same)
  where
    same : ∀ x → (η ▹ v) (up x) ≡ η x
    same (bound i) = refl
    same (free x) = refl

under-sem :
  (σ : Var a → Tm b) (η : Env b) (v : Tree) (x : Var (suc a))
  → ⟦ under σ x ⟧ᵗ (η ▹ v) ≡ ((λ y → ⟦ σ y ⟧ᵗ η) ▹ v) x
under-sem σ η v (bound zero) = refl
under-sem σ η v (bound (suc i)) = weaken-sem (σ (bound i)) η v
under-sem σ η v (free x) = weaken-sem (σ (free x)) η v

subst-sem : (σ : Var a → Tm b) (p : Fm a) (η : Env b) → ⟦ subst σ p ⟧ η ↔ ⟦ p ⟧ (λ x → ⟦ σ x ⟧ᵗ η)
subst-sem σ (Equal s t) η =
  (λ e → trans (sym (sub-sem σ s η)) (trans e (sub-sem σ t η)))
    , (λ e → trans (sub-sem σ s η) (trans e (sym (sub-sem σ t η))))
subst-sem σ (Atomic p ts) η =
  transport (holds p) (subs-sem σ ts η) , transport (holds p) (sym (subs-sem σ ts η))
subst-sem σ Bot η = (λ ()) , (λ ())
subst-sem σ (And p q) η =
  (λ (x , y) → proj₁ (subst-sem σ p η) x , proj₁ (subst-sem σ q η) y)
    , (λ (x , y) → proj₂ (subst-sem σ p η) x , proj₂ (subst-sem σ q η) y)
subst-sem σ (Or p q) η =
  (λ { (inj₁ x) → inj₁ (proj₁ (subst-sem σ p η) x) ; (inj₂ y) → inj₂ (proj₁ (subst-sem σ q η) y) })
    , (λ { (inj₁ x) → inj₁ (proj₂ (subst-sem σ p η) x) ; (inj₂ y) → inj₂ (proj₂ (subst-sem σ q η) y) })
subst-sem σ (Imp p q) η =
  (λ f x → proj₁ (subst-sem σ q η) (f (proj₂ (subst-sem σ p η) x)))
    , (λ f x → proj₂ (subst-sem σ q η) (f (proj₁ (subst-sem σ p η) x)))
subst-sem σ (All p) η =
  (λ f v → proj₁ (ext p (under-sem σ η v)) (proj₁ (subst-sem (under σ) p (η ▹ v)) (f v)))
    , (λ f v → proj₂ (subst-sem (under σ) p (η ▹ v)) (proj₂ (ext p (under-sem σ η v)) (f v)))
subst-sem σ (Ex p) η =
  (λ (v , x) → v , proj₁ (ext p (under-sem σ η v)) (proj₁ (subst-sem (under σ) p (η ▹ v)) x))
    , (λ (v , x) → v , proj₂ (subst-sem (under σ) p (η ▹ v)) (proj₂ (ext p (under-sem σ η v)) x))

-- A tree means itself, whatever is substituted.

embed-sem : (t : Tree) (η : Env n) → ⟦ embed t ⟧ᵗ η ≡ t
embed-sem (atom s) η = refl
embed-sem (l ∙ r) η = cong₂ _∙_ (embed-sem l η) (embed-sem r η)

sub-embed : (σ : Var a → Tm b) (t : Tree) → sub σ (embed t) ≡ embed t
sub-embed σ (atom s) = refl
sub-embed σ (l ∙ r) = cong₂ _∙_ (sub-embed σ l) (sub-embed σ r)

-- The names alone.
frees : Env n → Env 0
frees η (free x) = η (free x)

instantiate-sem :
  (t : Tm b) (p : Fm 1) (η : Env b) → ⟦ instantiateWith t p ⟧ η ↔ ⟦ p ⟧ (frees η ▹ ⟦ t ⟧ᵗ η)
instantiate-sem t p η =
  (λ x → proj₁ (ext p same) (proj₁ (subst-sem (at t) p η) x))
    , (λ x → proj₂ (subst-sem (at t) p η) (proj₂ (ext p same) x))
  where
    same : ∀ x → ⟦ at t x ⟧ᵗ η ≡ (frees η ▹ ⟦ t ⟧ᵗ η) x
    same (bound zero) = refl
    same (free x) = refl

instantiate₀-sem : (t : Tm 0) (p : Fm 1) (η : Env 0) → ⟦ instantiate t p ⟧ η ↔ ⟦ p ⟧ (η ▹ ⟦ t ⟧ᵗ η)
instantiate₀-sem t p η =
  (λ x → proj₁ (ext p same) (proj₁ (instantiate-sem t p η) x))
    , (λ x → proj₂ (instantiate-sem t p η) (proj₂ (ext p same) x))
  where
    same : ∀ x → (frees η ▹ ⟦ t ⟧ᵗ η) x ≡ (η ▹ ⟦ t ⟧ᵗ η) x
    same (bound zero) = refl
    same (free x) = refl

infixl 6 _[_↦_]

-- One name given another tree.
_[_↦_] : Env n → Name → Tree → Env n
(η [ x ↦ v ]) (bound i) = η (bound i)
(η [ x ↦ v ]) (free y) with y ≟ⁿ x
... | yes _ = v
... | no _ = η (free y)

update-same : (η : Env n) (x : Name) (v : Tree) → (η [ x ↦ v ]) (free x) ≡ v
update-same η x v with x ≟ⁿ x
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

abstract-sem :
  (x : Name) (p : Fm 0) (η : Env 0) (v : Tree) → ⟦ abstract′ x p ⟧ (η ▹ v) ↔ ⟦ p ⟧ (η [ x ↦ v ])
abstract-sem x p η v =
  (λ h → proj₁ (ext p same) (proj₁ (subst-sem (binding x) p (η ▹ v)) h))
    , (λ h → proj₂ (subst-sem (binding x) p (η ▹ v)) (proj₂ (ext p same) h))
  where
    same : ∀ y → ⟦ binding x y ⟧ᵗ (η ▹ v) ≡ (η [ x ↦ v ]) y
    same (free y) with y ≟ⁿ x
    ... | yes _ = refl
    ... | no _ = refl

-- A name that is not free in a formula does not matter to it.

fresh→ᵗ :
  ∀ {x} (t : Tm n)
  → Freshᵗ x t
  → (∀ i → η (bound i) ≡ η′ (bound i))
  → (∀ y → y ≢ x → η (free y) ≡ η′ (free y))
  → ⟦ t ⟧ᵗ η ≡ ⟦ t ⟧ᵗ η′
fresh→ᵗ (atom s) fr bs fs = refl
fresh→ᵗ (l ∙ r) (fl , fr) bs fs = cong₂ _∙_ (fresh→ᵗ l fl bs fs) (fresh→ᵗ r fr bs fs)
fresh→ᵗ (var (bound i)) fr bs fs = bs i
fresh→ᵗ (var (free y)) fr bs fs = fs y fr

fresh→ˢ :
  ∀ {x} (ts : List (Tm n))
  → Freshˢ x ts
  → (∀ i → η (bound i) ≡ η′ (bound i))
  → (∀ y → y ≢ x → η (free y) ≡ η′ (free y))
  → ⟦ ts ⟧ˢ η ≡ ⟦ ts ⟧ˢ η′
fresh→ˢ [] fr bs fs = refl
fresh→ˢ (t ∷ ts) (ft , fts) bs fs = cong₂ _∷_ (fresh→ᵗ t ft bs fs) (fresh→ˢ ts fts bs fs)

fresh→ :
  ∀ {x} (p : Fm n)
  → Fresh x p
  → (∀ i → η (bound i) ≡ η′ (bound i))
  → (∀ y → y ≢ x → η (free y) ≡ η′ (free y))
  → ⟦ p ⟧ η → ⟦ p ⟧ η′
fresh→ (Equal s t) (fs′ , ft) bs fs e =
  trans (sym (fresh→ᵗ s fs′ bs fs)) (trans e (fresh→ᵗ t ft bs fs))
fresh→ (Atomic p ts) fr bs fs h = transport (holds p) (fresh→ˢ ts fr bs fs) h
fresh→ Bot fr bs fs ()
fresh→ (And p q) (fp , fq) bs fs (x , y) = fresh→ p fp bs fs x , fresh→ q fq bs fs y
fresh→ (Or p q) (fp , fq) bs fs (inj₁ x) = inj₁ (fresh→ p fp bs fs x)
fresh→ (Or p q) (fp , fq) bs fs (inj₂ y) = inj₂ (fresh→ q fq bs fs y)
fresh→ (Imp p q) (fp , fq) bs fs f x =
  fresh→ q fq bs fs (f (fresh→ p fp (λ i → sym (bs i)) (λ y ne → sym (fs y ne)) x))
fresh→ {η = η} {η′ = η′} (All p) fr bs fs f v = fresh→ p fr bs′ fs (f v)
  where
    bs′ : ∀ i → (η ▹ v) (bound i) ≡ (η′ ▹ v) (bound i)
    bs′ zero = refl
    bs′ (suc i) = bs i
fresh→ {η = η} {η′ = η′} (Ex p) fr bs fs (v , x) = v , fresh→ p fr bs′ fs x
  where
    bs′ : ∀ i → (η ▹ v) (bound i) ≡ (η′ ▹ v) (bound i)
    bs′ zero = refl
    bs′ (suc i) = bs i

update-other : ∀ (η : Env n) x v y → y ≢ x → (η [ x ↦ v ]) (free y) ≡ η (free y)
update-other η x v y ne with y ≟ⁿ x
... | yes eq = ⊥-elim (ne eq)
... | no _ = refl

-- Giving the name another tree, the formula means the same.
fresh-update : ∀ {x} (p : Fm n) → Fresh x p → ∀ (η : Env n) v → ⟦ p ⟧ (η [ x ↦ v ]) ↔ ⟦ p ⟧ η
fresh-update {x = x} p fr η v =
  fresh→ p fr (λ i → refl) (update-other η x v)
    , fresh→ p fr (λ i → refl) (λ y ne → sym (update-other η x v y ne))
