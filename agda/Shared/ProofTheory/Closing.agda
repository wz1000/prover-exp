{-# OPTIONS --safe #-}

-- A formula of the logic of trees, with a tree put for each of its
-- names, as a closed formula of the infinitary calculus.
--
-- An implication becomes the disjunction of the negation of what it
-- assumes and what it concludes, and falsity a false equation. Putting
-- the trees in commutes with substitution, both the logic's and the
-- calculus's.
module Shared.ProofTheory.Closing where

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ; zero; suc; _⊔_)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (yes; no)

open import Shared.Kernel.Names as Names
import Shared.Kernel.Syntax as S
open S using (Tree; Tm; Fm; Var; bound; free; Pred; Fresh; Freshᵗ; Freshˢ)
open S.Tree
open S.Tm
open S.Fm
open import Shared.ProofTheory.Tait as Tait

private
  variable
    a b n : ℕ

-- How the variables of the logic are read in the calculus.
Val : ℕ → ℕ → Set
Val a b = Var a → Term b

private
  variable
    κ κ′ : Val a b

termᵗ : Val a b → Tm a → Term b
termᵗ κ (atom s) = atom s
termᵗ κ (l ∙ r) = termᵗ κ l ∙ termᵗ κ r
termᵗ κ (var x) = κ x

terms : Val a b → List (Tm a) → List (Term b)
terms κ [] = []
terms κ (t ∷ ts) = termᵗ κ t ∷ terms κ ts

↑ : Val a b → Val (suc a) (suc b)
↑ κ (bound zero) = var zero
↑ κ (bound (suc i)) = wk (κ (bound i))
↑ κ (free x) = wk (κ (free x))

nil : Term n
nil = atom "Nil"

form : Val a b → Fm a → Form b
form κ (Equal s t) = eq (termᵗ κ s) (termᵗ κ t)
form κ (Atomic p ts) = pos p (terms κ ts)
form κ Bot = ne nil nil
form κ (And p q) = and (form κ p) (form κ q)
form κ (Or p q) = or (form κ p) (form κ q)
form κ (Imp p q) = or (~ form κ p) (form κ q)
form κ (All p) = all (form (↑ κ) p)
form κ (Ex p) = ex (form (↑ κ) p)

-- The rank, which does not depend on the reading.
depth : Fm a → ℕ
depth (And p q) = suc (depth p ⊔ depth q)
depth (Or p q) = suc (depth p ⊔ depth q)
depth (Imp p q) = suc (depth p ⊔ depth q)
depth (All p) = suc (depth p)
depth (Ex p) = suc (depth p)
depth _ = zero

rank-form : (κ : Val a b) (p : Fm a) → rank (form κ p) ≡ depth p
rank-form κ (Equal s t) = refl
rank-form κ (Atomic p ts) = refl
rank-form κ Bot = refl
rank-form κ (And p q) = cong₂ (λ x y → suc (x ⊔ y)) (rank-form κ p) (rank-form κ q)
rank-form κ (Or p q) = cong₂ (λ x y → suc (x ⊔ y)) (rank-form κ p) (rank-form κ q)
rank-form κ (Imp p q) =
  cong₂ (λ x y → suc (x ⊔ y)) (trans (rank-~ (form κ p)) (rank-form κ p)) (rank-form κ q)
rank-form κ (All p) = cong suc (rank-form (↑ κ) p)
rank-form κ (Ex p) = cong suc (rank-form (↑ κ) p)

-- Readings that agree read alike.

termᵗ-cong : (∀ x → κ x ≡ κ′ x) → (t : Tm a) → termᵗ κ t ≡ termᵗ κ′ t
termᵗ-cong e (atom s) = refl
termᵗ-cong e (l ∙ r) = cong₂ _∙_ (termᵗ-cong e l) (termᵗ-cong e r)
termᵗ-cong e (var x) = e x

terms-cong : (∀ x → κ x ≡ κ′ x) → (ts : List (Tm a)) → terms κ ts ≡ terms κ′ ts
terms-cong e [] = refl
terms-cong e (t ∷ ts) = cong₂ _∷_ (termᵗ-cong e t) (terms-cong e ts)

↑-cong : (∀ x → κ x ≡ κ′ x) → ∀ x → ↑ κ x ≡ ↑ κ′ x
↑-cong e (bound zero) = refl
↑-cong e (bound (suc i)) = cong wk (e (bound i))
↑-cong e (free x) = cong wk (e (free x))

form-cong : (∀ x → κ x ≡ κ′ x) → (p : Fm a) → form κ p ≡ form κ′ p
form-cong e (Equal s t) = cong₂ eq (termᵗ-cong e s) (termᵗ-cong e t)
form-cong e (Atomic p ts) = cong (pos p) (terms-cong e ts)
form-cong e Bot = refl
form-cong e (And p q) = cong₂ and (form-cong e p) (form-cong e q)
form-cong e (Or p q) = cong₂ or (form-cong e p) (form-cong e q)
form-cong e (Imp p q) = cong₂ or (cong ~_ (form-cong e p)) (form-cong e q)
form-cong e (All p) = cong all (form-cong (↑-cong e) p)
form-cong e (Ex p) = cong ex (form-cong (↑-cong e) p)

-- Substitution in the calculus.

sub-cong : ∀ {σ τ : Sub a b} → (∀ i → σ i ≡ τ i) → (t : Term a) → sub σ t ≡ sub τ t
sub-cong e (atom s) = refl
sub-cong e (l ∙ r) = cong₂ _∙_ (sub-cong e l) (sub-cong e r)
sub-cong e (var i) = e i

sub-sub : ∀ {c} (σ : Sub a b) (τ : Sub b c) (t : Term a) → sub τ (sub σ t) ≡ sub (λ i → sub τ (σ i)) t
sub-sub σ τ (atom s) = refl
sub-sub σ τ (l ∙ r) = cong₂ _∙_ (sub-sub σ τ l) (sub-sub σ τ r)
sub-sub σ τ (var i) = refl

sub-lift : (σ : Sub a b) (u : Tree) → sub σ (lift u) ≡ lift u
sub-lift σ (atom s) = refl
sub-lift σ (l ∙ r) = cong₂ _∙_ (sub-lift σ l) (sub-lift σ r)

wk-lift : (u : Tree) → wk {n} (lift u) ≡ lift u
wk-lift = sub-lift _

wk-sub : (τ : Sub a b) (t : Term a) → sub (⇑ τ) (wk t) ≡ wk (sub τ t)
wk-sub τ t = trans (sub-sub _ (⇑ τ) t) (sym (sub-sub τ _ t))

-- The logic's substitution, read.

termᵗ-sub : (σ : Var a → Tm b) (t : Tm a) → termᵗ κ (S.sub σ t) ≡ termᵗ (λ x → termᵗ κ (σ x)) t
termᵗ-sub σ (atom s) = refl
termᵗ-sub σ (l ∙ r) = cong₂ _∙_ (termᵗ-sub σ l) (termᵗ-sub σ r)
termᵗ-sub σ (var x) = refl

terms-sub :
  (σ : Var a → Tm b) (ts : List (Tm a)) → terms κ (S.subs σ ts) ≡ terms (λ x → termᵗ κ (σ x)) ts
terms-sub σ [] = refl
terms-sub σ (t ∷ ts) = cong₂ _∷_ (termᵗ-sub σ t) (terms-sub σ ts)

sub-termᵗ : (τ : Sub b n) (t : Tm a) → sub τ (termᵗ κ t) ≡ termᵗ (λ x → sub τ (κ x)) t
sub-termᵗ τ (atom s) = refl
sub-termᵗ τ (l ∙ r) = cong₂ _∙_ (sub-termᵗ τ l) (sub-termᵗ τ r)
sub-termᵗ τ (var x) = refl

subs-terms : (τ : Sub b n) (ts : List (Tm a)) → subs τ (terms κ ts) ≡ terms (λ x → sub τ (κ x)) ts
subs-terms τ [] = refl
subs-terms τ (t ∷ ts) = cong₂ _∷_ (sub-termᵗ τ t) (subs-terms τ ts)

↑-weaken : (κ : Val a b) (t : Tm a) → termᵗ (↑ κ) (S.weaken t) ≡ wk (termᵗ κ t)
↑-weaken κ t =
  trans (termᵗ-sub _ t) (trans (termᵗ-cong alike t) (sym (sub-termᵗ _ t)))
  where
    alike : ∀ x → termᵗ (↑ κ) (var (S.up x)) ≡ wk (κ x)
    alike (bound i) = refl
    alike (free x) = refl

form-subst :
  (κ : Val b n) (σ : Var a → Tm b) (p : Fm a) → form κ (S.subst σ p) ≡ form (λ x → termᵗ κ (σ x)) p
form-subst κ σ (Equal s t) = cong₂ eq (termᵗ-sub σ s) (termᵗ-sub σ t)
form-subst κ σ (Atomic p ts) = cong (pos p) (terms-sub σ ts)
form-subst κ σ Bot = refl
form-subst κ σ (And p q) = cong₂ and (form-subst κ σ p) (form-subst κ σ q)
form-subst κ σ (Or p q) = cong₂ or (form-subst κ σ p) (form-subst κ σ q)
form-subst κ σ (Imp p q) = cong₂ or (cong ~_ (form-subst κ σ p)) (form-subst κ σ q)
form-subst κ σ (All p) = cong all (trans (form-subst (↑ κ) (S.under σ) p) (form-cong alike p))
  where
    alike : ∀ x → termᵗ (↑ κ) (S.under σ x) ≡ ↑ (λ y → termᵗ κ (σ y)) x
    alike (bound zero) = refl
    alike (bound (suc i)) = ↑-weaken κ (σ (bound i))
    alike (free x) = ↑-weaken κ (σ (free x))
form-subst κ σ (Ex p) = cong ex (trans (form-subst (↑ κ) (S.under σ) p) (form-cong alike p))
  where
    alike : ∀ x → termᵗ (↑ κ) (S.under σ x) ≡ ↑ (λ y → termᵗ κ (σ y)) x
    alike (bound zero) = refl
    alike (bound (suc i)) = ↑-weaken κ (σ (bound i))
    alike (free x) = ↑-weaken κ (σ (free x))

substᶠ-form : (τ : Sub b n) (κ : Val a b) (p : Fm a) → substᶠ τ (form κ p) ≡ form (λ x → sub τ (κ x)) p
substᶠ-form τ κ (Equal s t) = cong₂ eq (sub-termᵗ τ s) (sub-termᵗ τ t)
substᶠ-form τ κ (Atomic p ts) = cong (pos p) (subs-terms τ ts)
substᶠ-form τ κ Bot = refl
substᶠ-form τ κ (And p q) = cong₂ and (substᶠ-form τ κ p) (substᶠ-form τ κ q)
substᶠ-form τ κ (Or p q) = cong₂ or (substᶠ-form τ κ p) (substᶠ-form τ κ q)
substᶠ-form τ κ (Imp p q) =
  cong₂ or (trans (~-sub τ (form κ p)) (cong ~_ (substᶠ-form τ κ p))) (substᶠ-form τ κ q)
substᶠ-form τ κ (All p) = cong all (trans (substᶠ-form (⇑ τ) (↑ κ) p) (form-cong alike p))
  where
    alike : ∀ x → sub (⇑ τ) (↑ κ x) ≡ ↑ (λ y → sub τ (κ y)) x
    alike (bound zero) = refl
    alike (bound (suc i)) = wk-sub τ (κ (bound i))
    alike (free x) = wk-sub τ (κ (free x))
substᶠ-form τ κ (Ex p) = cong ex (trans (substᶠ-form (⇑ τ) (↑ κ) p) (form-cong alike p))
  where
    alike : ∀ x → sub (⇑ τ) (↑ κ x) ≡ ↑ (λ y → sub τ (κ y)) x
    alike (bound zero) = refl
    alike (bound (suc i)) = wk-sub τ (κ (bound i))
    alike (free x) = wk-sub τ (κ (free x))

-- A name not free in a formula does not matter to its reading.

termᵗ-fresh :
  ∀ {x} (t : Tm a) → Freshᵗ x t → (∀ i → κ (bound i) ≡ κ′ (bound i))
  → (∀ y → y ≢ x → κ (free y) ≡ κ′ (free y)) → termᵗ κ t ≡ termᵗ κ′ t
termᵗ-fresh (atom s) _ bs fs = refl
termᵗ-fresh (l ∙ r) (fl , fr) bs fs = cong₂ _∙_ (termᵗ-fresh l fl bs fs) (termᵗ-fresh r fr bs fs)
termᵗ-fresh (var (bound i)) _ bs fs = bs i
termᵗ-fresh (var (free y)) f bs fs = fs y f

terms-fresh :
  ∀ {x} (ts : List (Tm a)) → Freshˢ x ts → (∀ i → κ (bound i) ≡ κ′ (bound i))
  → (∀ y → y ≢ x → κ (free y) ≡ κ′ (free y)) → terms κ ts ≡ terms κ′ ts
terms-fresh [] _ bs fs = refl
terms-fresh (t ∷ ts) (ft , fts) bs fs = cong₂ _∷_ (termᵗ-fresh t ft bs fs) (terms-fresh ts fts bs fs)

form-fresh :
  ∀ {x} (p : Fm a) → Fresh x p → (∀ i → κ (bound i) ≡ κ′ (bound i))
  → (∀ y → y ≢ x → κ (free y) ≡ κ′ (free y)) → form κ p ≡ form κ′ p
form-fresh (Equal s t) (fs′ , ft) bs fs = cong₂ eq (termᵗ-fresh s fs′ bs fs) (termᵗ-fresh t ft bs fs)
form-fresh (Atomic p ts) f bs fs = cong (pos p) (terms-fresh ts f bs fs)
form-fresh Bot _ bs fs = refl
form-fresh (And p q) (fp , fq) bs fs = cong₂ and (form-fresh p fp bs fs) (form-fresh q fq bs fs)
form-fresh (Or p q) (fp , fq) bs fs = cong₂ or (form-fresh p fp bs fs) (form-fresh q fq bs fs)
form-fresh (Imp p q) (fp , fq) bs fs = cong₂ or (cong ~_ (form-fresh p fp bs fs)) (form-fresh q fq bs fs)
form-fresh {κ = κ} {κ′ = κ′} (All p) f bs fs = cong all (form-fresh p f (↑-bound bs) (↑-free fs))
  where
    ↑-bound : (∀ i → κ (bound i) ≡ κ′ (bound i)) → ∀ i → ↑ κ (bound i) ≡ ↑ κ′ (bound i)
    ↑-bound bs zero = refl
    ↑-bound bs (suc i) = cong wk (bs i)

    ↑-free : ∀ {x} → (∀ y → y ≢ x → κ (free y) ≡ κ′ (free y)) → ∀ y → y ≢ x → ↑ κ (free y) ≡ ↑ κ′ (free y)
    ↑-free fs y d = cong wk (fs y d)
form-fresh {κ = κ} {κ′ = κ′} (Ex p) f bs fs = cong ex (form-fresh p f (↑-bound bs) (↑-free fs))
  where
    ↑-bound : (∀ i → κ (bound i) ≡ κ′ (bound i)) → ∀ i → ↑ κ (bound i) ≡ ↑ κ′ (bound i)
    ↑-bound bs zero = refl
    ↑-bound bs (suc i) = cong wk (bs i)

    ↑-free : ∀ {x} → (∀ y → y ≢ x → κ (free y) ≡ κ′ (free y)) → ∀ y → y ≢ x → ↑ κ (free y) ≡ ↑ κ′ (free y)
    ↑-free fs y d = cong wk (fs y d)

-- With a tree for each name.

Trees : Set
Trees = Name → Tree

private
  variable
    η : Trees

⟪_⟫ : Trees → Val 0 0
⟪ η ⟫ (free x) = lift (η x)

close : Trees → Fm 0 → Form 0
close η = form ⟪ η ⟫

-- The tree a term is.
val : Trees → Tm 0 → Tree
val η (atom s) = atom s
val η (l ∙ r) = val η l ∙ val η r
val η (var (free x)) = η x

term-val : (t : Tm 0) → termᵗ ⟪ η ⟫ t ≡ lift (val η t)
term-val (atom s) = refl
term-val (l ∙ r) = cong₂ _∙_ (term-val l) (term-val r)
term-val (var (free x)) = refl

infixl 6 _[_≔_]

-- One name given another tree.
_[_≔_] : Trees → Name → Tree → Trees
(η [ x ≔ v ]) y with y ≟ⁿ x
... | yes _ = v
... | no _ = η y

update-same : ∀ η x v → (η [ x ≔ v ]) x ≡ v
update-same η x v with x ≟ⁿ x
... | yes _ = refl
... | no d = ⊥-elim (d refl)

update-other : ∀ η {x} v {y} → y ≢ x → (η [ x ≔ v ]) y ≡ η y
update-other η {x} v {y} d with y ≟ⁿ x
... | yes e = ⊥-elim (d e)
... | no _ = refl

-- A substitution of a closed tree leaves it be.
ground : ∀ {t : Term a} {w} → t ≡ lift w → (σ : Sub a b) → sub σ t ≡ lift w
ground {w = w} refl σ = sub-lift σ w

close-inst : ∀ η (t : Tm 0) q → close η (S.instantiate t q) ≡ form (↑ ⟪ η ⟫) q [ val η t ]
close-inst η t q =
  trans (form-subst ⟪ η ⟫ (S.at t) q)
    (trans (form-cong alike q) (sym (substᶠ-form (val η t ▸) (↑ ⟪ η ⟫) q)))
  where
    alike : ∀ x → termᵗ ⟪ η ⟫ (S.at t x) ≡ sub (val η t ▸) (↑ ⟪ η ⟫ x)
    alike (bound zero) = term-val t
    alike (free y) = sym (ground (wk-lift (η y)) (val η t ▸))

close-abstract : ∀ η x p v → form (↑ ⟪ η ⟫) (S.abstract′ x p) [ v ] ≡ close (η [ x ≔ v ]) p
close-abstract η x p v =
  trans (cong (substᶠ (v ▸)) (form-subst (↑ ⟪ η ⟫) (S.binding x) p))
    (trans (substᶠ-form (v ▸) _ p) (form-cong alike p))
  where
    alike : ∀ y → sub (v ▸) (termᵗ (↑ ⟪ η ⟫) (S.binding x y)) ≡ ⟪ η [ x ≔ v ] ⟫ y
    alike (free y) with y ≟ⁿ x
    ... | yes _ = refl
    ... | no _ = ground (wk-lift (η y)) (v ▸)

fresh-close : ∀ η {x} v p → Fresh x p → close (η [ x ≔ v ]) p ≡ close η p
fresh-close η v p f = form-fresh p f (λ ()) (λ y d → cong lift (update-other η v d))

fresh-body : ∀ η {x} v (q : Fm 1) → Fresh x q → form (↑ ⟪ η [ x ≔ v ] ⟫) q ≡ form (↑ ⟪ η ⟫) q
fresh-body η v q f = form-fresh q f bs (λ y d → cong wk (cong lift (update-other η v d)))
  where
    bs : ∀ i → ↑ ⟪ _ ⟫ (bound i) ≡ ↑ ⟪ η ⟫ (bound i)
    bs zero = refl

-- The instances that induction on pairs asks for.
pair-inst :
  ∀ η (motive : Fm 1) l r (t : Tm 2) u
  → sub (r ▸) (sub (⇑ (l ▸)) (termᵗ (↑ (↑ ⟪ η ⟫)) t)) ≡ lift u
  → substᶠ (r ▸) (substᶠ (⇑ (l ▸)) (form (↑ (↑ ⟪ η ⟫)) (S.instantiateWith t motive)))
    ≡ form (↑ ⟪ η ⟫) motive [ u ]
pair-inst η motive l r t u e =
  trans (cong (λ A → substᶠ (r ▸) (substᶠ (⇑ (l ▸)) A)) (form-subst _ (S.at t) motive))
    (trans (cong (substᶠ (r ▸)) (substᶠ-form (⇑ (l ▸)) _ motive))
      (trans (substᶠ-form (r ▸) _ motive)
        (trans (form-cong alike motive) (sym (substᶠ-form (u ▸) (↑ ⟪ η ⟫) motive)))))
  where
    alike :
      ∀ x → sub (r ▸) (sub (⇑ (l ▸)) (termᵗ (↑ (↑ ⟪ η ⟫)) (S.at t x))) ≡ sub (u ▸) (↑ ⟪ η ⟫ x)
    alike (bound zero) = e
    alike (free y) =
      trans (ground (ground (trans (cong wk (wk-lift (η y))) (wk-lift (η y))) (⇑ (l ▸))) (r ▸))
        (sym (ground (wk-lift (η y)) (u ▸)))
