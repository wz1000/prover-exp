{-# OPTIONS --safe #-}

open import Data.Integer using (ℤ)
open import Data.Nat using (ℕ; zero; suc)

open import Shared.Kernel.Syntax as Syntax

open import Shared.Semantics.Types using (Seed)

module Markov.Interpretation.Semantics (S : Seed) (Answer : Set) where

open import Shared.Kernel.Definition as Definition
open import Shared.Evaluation.Evaluation as Evaluation using (Evalᵣ)
open import Markov.Interpretation.Cover Answer
open import Markov.Interpretation.Types S Answer

open import Data.Empty using (⊥)
open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_; map)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.Any.Properties using (map⁺; map⁻)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans)
  renaming (subst to transport)

open import Shared.Kernel.Names as Names
open import Relation.Nullary using (yes; no)

private
  variable
    a b n : ℕ

Typeᴹ : ℤ → Tree → Tree → Set
Typeᴹ l = OfLevel.Ty (below l)

Memberᴹ : ℤ → Tree → Tree → Tree → Set
Memberᴹ l A a b = Σ[ p ∈ OfLevel.Ty (below l) A A ] OfLevel.El (below l) p a b

open import Shared.Semantics.Semantics Evalᵣ Typeᴹ Memberᴹ public using
  (_↔_; Env; _▹_; ⟦_⟧ᵗ; ⟦_⟧ˢ; holds; extᵗ; extˢ; ▹-ext; sub-sem; subs-sem; under-sem; embed-sem
  ; sub-embed; frees; _[_↦_]; update-same; update-other; fresh→ᵗ; fresh→ˢ)

⟦_⟧ : Fm n → Env n → Set
⟦ Equal s t ⟧ η = ⟦ s ⟧ᵗ η ≡ ⟦ t ⟧ᵗ η
⟦ Atomic p ts ⟧ η = holds p (⟦ ts ⟧ˢ η)
⟦ Bot ⟧ η = ⊥
⟦ And p q ⟧ η = ⟦ p ⟧ η × ⟦ q ⟧ η
⟦ Or p q ⟧ η = ⟦ p ⟧ η ⊎ ⟦ q ⟧ η
⟦ Imp p q ⟧ η = ⟦ p ⟧ η → J (⟦ q ⟧ η)
⟦ All p ⟧ η = ∀ v → J (⟦ p ⟧ (η ▹ v))
⟦ Ex p ⟧ η = Σ[ v ∈ Tree ] ⟦ p ⟧ (η ▹ v)

private
  variable
    η η′ : Env n

ext→ : (p : Fm n) → (∀ x → η x ≡ η′ x) → ⟦ p ⟧ η → ⟦ p ⟧ η′
ext→ (Equal s t) eq e = trans (sym (extᵗ s eq)) (trans e (extᵗ t eq))
ext→ (Atomic p ts) eq h = transport (holds p) (extˢ ts eq) h
ext→ Bot eq ()
ext→ (And p q) eq (x , y) = ext→ p eq x , ext→ q eq y
ext→ (Or p q) eq (inj₁ x) = inj₁ (ext→ p eq x)
ext→ (Or p q) eq (inj₂ y) = inj₂ (ext→ q eq y)
ext→ (Imp p q) eq f x = mapJ (ext→ q eq) (f (ext→ p (λ y → sym (eq y)) x))
ext→ (All p) eq f v = mapJ (ext→ p (▹-ext eq v)) (f v)
ext→ (Ex p) eq (v , x) = v , ext→ p (▹-ext eq v) x

ext : (p : Fm n) → (∀ x → η x ≡ η′ x) → ⟦ p ⟧ η ↔ ⟦ p ⟧ η′
ext p eq = ext→ p eq , ext→ p (λ x → sym (eq x))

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
  (λ f x → mapJ (proj₁ (subst-sem σ q η)) (f (proj₂ (subst-sem σ p η) x)))
    , (λ f x → mapJ (proj₂ (subst-sem σ q η)) (f (proj₁ (subst-sem σ p η) x)))
subst-sem σ (All p) η =
  (λ f v → mapJ (λ x → proj₁ (ext p (under-sem σ η v)) (proj₁ (subst-sem (under σ) p (η ▹ v)) x)) (f v))
    , (λ f v → mapJ (λ x → proj₂ (subst-sem (under σ) p (η ▹ v)) (proj₂ (ext p (under-sem σ η v)) x)) (f v))
subst-sem σ (Ex p) η =
  (λ (v , x) → v , proj₁ (ext p (under-sem σ η v)) (proj₁ (subst-sem (under σ) p (η ▹ v)) x))
    , (λ (v , x) → v , proj₂ (subst-sem (under σ) p (η ▹ v)) (proj₂ (ext p (under-sem σ η v)) x))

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
  mapJ (fresh→ q fq bs fs) (f (fresh→ p fp (λ i → sym (bs i)) (λ y ne → sym (fs y ne)) x))
fresh→ {η = η} {η′ = η′} (All p) fr bs fs f v = mapJ (fresh→ p fr bs′ fs) (f v)
  where
    bs′ : ∀ i → (η ▹ v) (bound i) ≡ (η′ ▹ v) (bound i)
    bs′ zero = refl
    bs′ (suc i) = bs i
fresh→ {η = η} {η′ = η′} (Ex p) fr bs fs (v , x) = v , fresh→ p fr bs′ fs x
  where
    bs′ : ∀ i → (η ▹ v) (bound i) ≡ (η′ ▹ v) (bound i)
    bs′ zero = refl
    bs′ (suc i) = bs i

fresh-update : ∀ {x} (p : Fm n) → Fresh x p → ∀ (η : Env n) v → ⟦ p ⟧ (η [ x ↦ v ]) ↔ ⟦ p ⟧ η
fresh-update {x = x} p fr η v =
  fresh→ p fr (λ i → refl) (update-other η x v)
    , fresh→ p fr (λ i → refl) (λ y ne → sym (update-other η x v y ne))

open import Shared.Semantics.Unfolding Evalᵣ Typeᴹ Memberᴹ public using
  (fill; place-sem; c₀; c₁; c₂; c₃; c₄; c₅; c₆; c₇; c₈; c₉; c₁₀)

private
  either→ : ∀ ps (ρ : Env 0) → ⟦ fold1 Or ps ⟧ ρ → Any (λ p → ⟦ p ⟧ ρ) ps
  either→ (p ∷ []) ρ h = here h
  either→ (p ∷ q ∷ ps) ρ (inj₁ h) = here h
  either→ (p ∷ q ∷ ps) ρ (inj₂ h) = there (either→ (q ∷ ps) ρ h)

  either← : ∀ ps (ρ : Env 0) → Any (λ p → ⟦ p ⟧ ρ) ps → ⟦ fold1 Or ps ⟧ ρ
  either← (p ∷ []) ρ (here h) = h
  either← (p ∷ q ∷ ps) ρ (here h) = inj₁ h
  either← (p ∷ q ∷ ps) ρ (there h) = inj₂ (either← (q ∷ ps) ρ h)

-- One of the clauses holds.
Some : List Clause → Env 0 → Set
Some cs ρ = Any (λ c → ⟦ disjunct c ⟧ ρ) cs

table : List Clause → List (Tm 0) → Fm 0
table cs actual = subst (place actual) (fold1 Or (map disjunct cs))

table-sem : ∀ cs actual (η : Env 0) → ⟦ table cs actual ⟧ η ↔ Some cs (fill (⟦ actual ⟧ˢ η) η)
table-sem cs actual η =
  (λ h → map⁻ (either→ _ ρ (proj₁ (ext body (place-sem actual η)) (proj₁ (subst-sem (place actual) body η) h))))
    , (λ h → proj₂ (subst-sem (place actual) body η) (proj₂ (ext body (place-sem actual η)) (either← _ ρ (map⁺ h))))
  where
    ρ = fill (⟦ actual ⟧ˢ η) η
    body = fold1 Or (map disjunct cs)

unfold-sem : ∀ p actual (η : Env 0) → ⟦ unfold p actual ⟧ η ↔ Some (clauses p) (fill (⟦ actual ⟧ˢ η) η)
unfold-sem p = table-sem (clauses p)
