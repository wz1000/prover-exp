{-# OPTIONS --safe #-}

-- The notations for the ordinals below ε₀, as the first-order fragment
-- can speak of them.
--
-- A notation is the list of the exponents of an ordinal in Cantor normal
-- form, from the greatest to the least, each again a notation; of two,
-- the lesser has the lesser exponent where they first differ, or is
-- continued by the other. These are the notations of
-- `theories/Shared/Ordinals/ordinals.px`, with one difference: the list is built from
-- its end, b ∙ a being b with the exponent a put after it, so that
-- b ∙ a stands for b + ω^a.
--
-- The fragment has no recursion on trees but induction, and no function
-- symbols; so the order comes in as predicate atoms, and the equations
-- that define them by recursion come in as hypotheses:
--
--   N x       x is a notation,
--   L x y     x is below y,
--   E p x     x is p, with exponents put after it.
--
-- Each equation is split into implications whose premises have no
-- quantifier. Together they fix the three relations on all trees, by
-- recursion on the last argument.
module Shared.ProofTheory.Notations where

open import Data.Fin using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Data.Integer using (+_)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open import Shared.Kernel.Names as Names
open import Shared.Kernel.Substitution as Substitution
open import Shared.Kernel.Syntax as Syntax

private
  variable
    a b n : ℕ

# : Fin n → Tm n
# i = var (bound i)

‵_ : Name → Tm n
‵ x = var (free x)

N : Tm n → Fm n
N x = Atomic (SameType (+ 1)) (x ∷ x ∷ [])

L : Tm n → Tm n → Fm n
L x y = Atomic (SameType (+ 0)) (x ∷ y ∷ [])

E : Tm n → Tm n → Fm n
E p x = Atomic (SameType (+ 2)) (p ∷ x ∷ [])

-- The equations.

-- A notation is Nil or a pair.
n-atom : Fm 0
n-atom = All (Imp (N (# 0F)) (Or (Equal (# 0F) Nil) (Ex (Ex (Equal (# 2F) (# 1F ∙ # 0F))))))

n-nil : Fm 0
n-nil = N Nil

-- Of a notation b ∙ a: b is one, a is one, and a is no greater than the
-- exponent before it, if there is one.
n-left : Fm 0
n-left = All (All (Imp (N (# 1F ∙ # 0F)) (N (# 1F))))

n-right : Fm 0
n-right = All (All (Imp (N (# 1F ∙ # 0F)) (N (# 0F))))

n-bound : Fm 0
n-bound =
  All (All (Imp (N (# 1F ∙ # 0F))
    (Or (Equal (# 1F) Nil)
      (Ex (Ex (And (Equal (# 3F) (# 1F ∙ # 0F)) (Or (Equal (# 2F) (# 0F)) (L (# 2F) (# 0F)))))))))

-- And back.
n-one : Fm 0
n-one = All (Imp (N (# 0F)) (N (Nil ∙ # 0F)))

n-more : Fm 0
n-more =
  All (All (All (Imp (N (# 2F ∙ # 1F))
    (Imp (N (# 0F)) (Imp (Or (Equal (# 0F) (# 1F)) (L (# 0F) (# 1F))) (N ((# 2F ∙ # 1F) ∙ # 0F)))))))

-- Nothing is below an atom.
l-atom : Fm 0
l-atom = All (All (Imp (L (# 1F) (# 0F)) (Ex (Ex (Equal (# 2F) (# 1F ∙ # 0F))))))

-- Below b ∙ a: what is below b, b, and what continues b with an exponent
-- below a.
l-pair : Fm 0
l-pair =
  All (All (All (Imp (L (# 2F) (# 1F ∙ # 0F))
    (Or (L (# 2F) (# 1F))
      (Or (Equal (# 2F) (# 1F)) (Ex (And (L (# 0F) (# 1F)) (E (# 2F ∙ # 0F) (# 3F)))))))))

l-left : Fm 0
l-left = All (All (All (Imp (L (# 2F) (# 1F)) (L (# 2F) (# 1F ∙ # 0F)))))

l-here : Fm 0
l-here = All (All (L (# 1F) (# 1F ∙ # 0F)))

l-right : Fm 0
l-right =
  All (All (All (All (Imp (L (# 0F) (# 1F)) (Imp (E (# 2F ∙ # 0F) (# 3F)) (L (# 3F) (# 2F ∙ # 1F)))))))

-- What continues p: p, and what continues it with one more exponent.
e-atom : Fm 0
e-atom = All (All (Imp (E (# 1F) (# 0F)) (Or (Equal (# 0F) (# 1F)) (Ex (Ex (Equal (# 2F) (# 1F ∙ # 0F)))))))

e-pair : Fm 0
e-pair = All (All (All (Imp (E (# 2F) (# 1F ∙ # 0F)) (Or (Equal (# 1F ∙ # 0F) (# 2F)) (E (# 2F) (# 1F))))))

e-refl : Fm 0
e-refl = All (E (# 0F) (# 0F))

e-step : Fm 0
e-step = All (All (All (Imp (E (# 2F) (# 1F)) (E (# 2F) (# 1F ∙ # 0F)))))

clauses : List (Fm 0)
clauses =
  n-atom ∷ n-nil ∷ n-left ∷ n-right ∷ n-bound ∷ n-one ∷ n-more
  ∷ l-atom ∷ l-pair ∷ l-left ∷ l-here ∷ l-right
  ∷ e-atom ∷ e-pair ∷ e-refl ∷ e-step ∷ []

conj : List (Fm 0) → Fm 0
conj [] = Equal Nil Nil
conj (p ∷ []) = p
conj (p ∷ q ∷ ps) = And p (conj (q ∷ ps))

-- The hypotheses: all the equations.
Hyp : Fm 0
Hyp = conj clauses

-- Those Gentzen's proof uses: all but that a notation is Nil or a pair,
-- that b ∙ a is one when its parts are and a is no greater than the
-- exponent before it, and that p continues p.
used : List (Fm 0)
used =
  n-nil ∷ n-left ∷ n-right ∷ n-bound ∷ n-one
  ∷ l-atom ∷ l-pair ∷ l-left ∷ l-here ∷ l-right
  ∷ e-atom ∷ e-pair ∷ e-step ∷ []

Used : Fm 0
Used = conj used

-- ω_0 = 0 and ω_{k+1} = ω^{ω_k}: the notations below these are all
-- there are.
ωᵗ : ℕ → Tm n
ωᵗ zero = Nil
ωᵗ (suc k) = Nil ∙ ωᵗ k

ω-sub : (σ : Var a → Tm b) (k : ℕ) → sub σ (ωᵗ k) ≡ ωᵗ k
ω-sub σ zero = refl
ω-sub σ (suc k) = cong (Nil ∙_) (ω-sub σ k)

-- The orders, the nearer bound variable below the other: that of the
-- notations, and its part below ω_k.

Notation-order : Fm 2
Notation-order = And (N (# 0F)) (And (N (# 1F)) (L (# 0F) (# 1F)))

Below : ℕ → Fm 2
Below k = And (N (# 0F)) (And (N (# 1F)) (And (L (# 0F) (# 1F)) (L (# 1F) (ωᵗ k))))

-- What Gentzen's proof says of a formula X of one variable.

private
  keep : Var 1 → Tm (suc n)
  keep (bound _) = var (bound 0F)
  keep (free x) = var (free x)

-- X, its variable the nearest bound one, under more binders.
lift : Fm 1 → Fm (suc n)
lift {zero} X = X
lift {suc n} X = subst keep X

-- X holds of every notation below t.
H : Fm 1 → Tm n → Fm n
H X t = All (Imp (N (# 0F)) (Imp (L (# 0F) (weaken t)) (lift X)))

-- X is progressive: it holds of every notation it holds below.
Prog : Fm 1 → Fm 0
Prog X = All (Imp (N (# 0F)) (Imp (H X (# 0F)) X))

-- The jump at t: of every b, holding below b passes on to below b ∙ t.
J : Fm 1 → Tm n → Fm n
J X t = All (Imp (N (# 0F ∙ weaken t)) (Imp (H X (# 0F)) (H X (# 0F ∙ weaken t))))

jump : Fm 1 → Fm 1
jump X = J X (# 0F)

-- These commute with substitutions that leave the names be.

private
  lift-unique :
    (τ : Var 1 → Tm (suc b)) → τ (bound 0F) ≡ var (bound 0F) → (∀ x → τ (free x) ≡ var (free x))
    → (X : Fm 1) → subst τ X ≡ lift {b} X
  lift-unique {zero} τ e₀ e₁ X = subst-var (λ { (bound 0F) → e₀ ; (free x) → e₁ x }) X
  lift-unique {suc b} τ e₀ e₁ X = subst-cong (λ { (bound 0F) → e₀ ; (free x) → e₁ x }) X

lift-sub : (σ : Var a → Tm b) → Fixes σ → (X : Fm 1) → subst (under σ) (lift {a} X) ≡ lift {b} X
lift-sub {zero} σ fx X = lift-unique (under σ) refl (λ x → cong weaken (fx x)) X
lift-sub {suc a} σ fx X =
  trans (subst-subst keep (under σ) X) (lift-unique _ refl (λ x → cong weaken (fx x)) X)

H-sub : (σ : Var a → Tm b) → Fixes σ → (X : Fm 1) (t : Tm a) → subst σ (H X t) ≡ H X (sub σ t)
H-sub σ fx X t =
  cong₂ (λ u Y → All (Imp (N (# 0F)) (Imp (L (# 0F) u) Y))) (weaken-sub σ t) (lift-sub σ fx X)

J-sub : (σ : Var a → Tm b) → Fixes σ → (X : Fm 1) (t : Tm a) → subst σ (J X t) ≡ J X (sub σ t)
J-sub σ fx X t =
  trans
    (cong₂ (λ A B → All (Imp (N (# 0F ∙ sub (under σ) (weaken t))) (Imp A B)))
      (H-sub (under σ) (under-fixes σ fx) X (# 0F))
      (H-sub (under σ) (under-fixes σ fx) X (# 0F ∙ weaken t)))
    (cong (λ u → All (Imp (N (# 0F ∙ u)) (Imp (H X (# 0F)) (H X (# 0F ∙ u))))) (weaken-sub σ t))

-- Their instances.

H-at :
  ∀ (X : Fm 1) w u
  → instantiate u (Imp (N (# 0F)) (Imp (L (# 0F) (weaken w)) X))
    ≡ Imp (N u) (Imp (L u w) (instantiate u X))
H-at X w u = cong (λ v → Imp (N u) (Imp (L u v) (instantiate u X))) (instantiate-weaken u w)

Prog-at :
  ∀ (X : Fm 1) u
  → instantiate u (Imp (N (# 0F)) (Imp (H X (# 0F)) X)) ≡ Imp (N u) (Imp (H X u) (instantiate u X))
Prog-at X u = cong (λ A → Imp (N u) (Imp A (instantiate u X))) (H-sub (at u) (at-fixes u) X (# 0F))

jump-at : ∀ (X : Fm 1) u → instantiate u (jump X) ≡ J X u
jump-at X u = J-sub (at u) (at-fixes u) X (# 0F)

J-at :
  ∀ (X : Fm 1) a u
  → instantiate u (Imp (N (# 0F ∙ weaken a)) (Imp (H X (# 0F)) (H X (# 0F ∙ weaken a))))
    ≡ Imp (N (u ∙ a)) (Imp (H X u) (H X (u ∙ a)))
J-at X a u =
  trans
    (cong₂ (λ A B → Imp (N (u ∙ sub (at u) (weaken a))) (Imp A B))
      (H-sub (at u) (at-fixes u) X (# 0F))
      (H-sub (at u) (at-fixes u) X (# 0F ∙ weaken a)))
    (cong (λ v → Imp (N (u ∙ v)) (Imp (H X u) (H X (u ∙ v)))) (instantiate-weaken u a))
