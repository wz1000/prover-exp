{-# OPTIONS --safe #-}

-- Gentzen's proof, in the first-order fragment: from the equations of
-- the order on notations, transfinite induction below each ω_k, for a
-- predicate atom.
--
-- It is the proof of `theories/Shared/Ordinals/induction.px`, made of formulas instead
-- of types. The jump of a formula X of one variable says of a: for every
-- b, if X holds below b then it holds below b ∙ a, which is b + ω^a. If X
-- is progressive, so is its jump; and if every progressive formula holds
-- below ω_k, the jump of X holds below ω_k and so at ω_k, and X holds
-- below ω^{ω_k}. The formulas grow with k, so it is a proof for each k,
-- made by recursion on k.
module Shared.ProofTheory.Gentzen where

open import Data.Fin.Patterns using (0F; 1F; 2F; 3F)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Bool using (true)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open import Shared.Reflection.FirstOrder as FirstOrder using (first-order)
open import Shared.Reflection.Derivations FirstOrder.allowed (λ _ e → e)
open import Shared.Kernel.Names as Names
open import Shared.ProofTheory.Notations as Notations
open import Shared.Kernel.Step as Step using (Proof; check; _⊦_)
open import Shared.Kernel.Substitution as Substitution
open import Shared.Kernel.Syntax as Syntax
open import Base.Ordinals.UpperBound as UpperBound using (TI)

private
  variable
    Γ : List (Fm 0)
    p q r : Fm 0
    s t u w : Tm 0
    X S : Fm 1

infix 2 _⊢ₕ_

-- Proved from the equations of the order that the proof uses and Γ.
_⊢ₕ_ : List (Fm 0) → Fm 0 → Set
Γ ⊢ₕ p = Used ∷ Γ ⊩ p

private
  swap : Used ∷ p ∷ Γ ⊆ p ∷ Used ∷ Γ
  swap (here e) = there (here e)
  swap (there (here e)) = here e
  swap (there (there m)) = there (there m)

  swap₂ : Used ∷ p ∷ q ∷ Γ ⊆ p ∷ q ∷ Used ∷ Γ
  swap₂ (here e) = there (there (here e))
  swap₂ (there (here e)) = here e
  swap₂ (there (there (here e))) = there (here e)
  swap₂ (there (there (there m))) = there (there (there m))

  from-conj : ∀ ps {Δ} → p ∈ ps → Δ ⊩ conj ps → Δ ⊩ p
  from-conj (p ∷ []) (here refl) d = d
  from-conj (p ∷ q ∷ ps) (here refl) d = andE1 d
  from-conj (p ∷ q ∷ ps) (there m) d = from-conj (q ∷ ps) m (andE2 d)

-- The rules that change the hypotheses, with the equations kept first.

assume : p ∈ Γ → Γ ⊢ₕ p
assume m = hyp (there m)

⇒I : p ∷ Γ ⊢ₕ q → Γ ⊢ₕ Imp p q
⇒I d = impI (weak swap d)

∨E : Γ ⊢ₕ Or p q → p ∷ Γ ⊢ₕ r → q ∷ Γ ⊢ₕ r → Γ ⊢ₕ r
∨E d e f = orE d (weak swap e) (weak swap f)

∃E : Γ ⊢ₕ Ex S → ((x : Name) → instantiate (‵ x) S ∷ Γ ⊢ₕ r) → Γ ⊢ₕ r
∃E d k = exE d λ x → weak swap (k x)

induction :
  ∀ M
  → ((y : Name) → instantiate (‵ y) notPair ∷ Γ ⊢ₕ instantiate (‵ y) M)
  → ((l r : Name) → instantiate (‵ r) M ∷ instantiate (‵ l) M ∷ Γ ⊢ₕ instantiate (‵ l ∙ ‵ r) M)
  → Γ ⊢ₕ All M
induction M atoms pairs = induct M (λ y → weak swap (atoms y)) (λ l r → weak swap₂ (pairs l r))

-- What is proved from the equations alone.
cite : [] ⊢ₕ p → Γ ⊢ₕ p
cite = weak λ { (here e) → here e }

h0 : p ∷ Γ ⊢ₕ p
h0 = assume (here refl)

h1 : q ∷ p ∷ Γ ⊢ₕ p
h1 = assume (there (here refl))

h2 : ∀ {a} → q ∷ a ∷ p ∷ Γ ⊢ₕ p
h2 = assume (there (there (here refl)))

h3 : ∀ {a b} → q ∷ a ∷ b ∷ p ∷ Γ ⊢ₕ p
h3 = assume (there (there (there (here refl))))

h4 : ∀ {a b c} → q ∷ a ∷ b ∷ c ∷ p ∷ Γ ⊢ₕ p
h4 = assume (there (there (there (there (here refl)))))

h5 : ∀ {a b c d} → q ∷ a ∷ b ∷ c ∷ d ∷ p ∷ Γ ⊢ₕ p
h5 = assume (there (there (there (there (there (here refl))))))

h6 : ∀ {a b c d e} → q ∷ a ∷ b ∷ c ∷ d ∷ e ∷ p ∷ Γ ⊢ₕ p
h6 = assume (there (there (there (there (there (there (here refl)))))))

h7 : ∀ {a b c d e f} → q ∷ a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ p ∷ Γ ⊢ₕ p
h7 = assume (there (there (there (there (there (there (there (here refl))))))))

h8 : ∀ {a b c d e f g} → q ∷ a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ p ∷ Γ ⊢ₕ p
h8 = assume (there (there (there (there (there (there (there (there (here refl)))))))))

h9 : ∀ {a b c d e f g i} → q ∷ a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ i ∷ p ∷ Γ ⊢ₕ p
h9 = assume (there (there (there (there (there (there (there (there (there (here refl))))))))))

-- One more hypothesis, not used.
skip : Γ ⊢ₕ p → q ∷ Γ ⊢ₕ p
skip = weak λ { (here e) → here e ; (there m) → there (there m) }

infixl 6 _·_

_·_ : Γ ⊢ₕ All S → ∀ t → Γ ⊢ₕ instantiate t S
_·_ = allE

-- Equality.

≡sym : Γ ⊢ₕ Equal s t → Γ ⊢ₕ Equal t s
≡sym {s = s} {t = t} e =
  conv (cong (Equal t) (instantiate-weaken t s))
    (≡-subst (Equal (# 0F) (weaken s)) e (conv (cong (Equal s) (sym (instantiate-weaken s s))) (refl′ s)))

-- The equations, one by one.

private
  ax : p ∈ used → Γ ⊢ₕ p
  ax m = from-conj used m (hyp (here refl))

N-nil : Γ ⊢ₕ n-nil
N-nil = ax (here refl)

N-left : Γ ⊢ₕ n-left
N-left = ax (there (here refl))

N-right : Γ ⊢ₕ n-right
N-right = ax (there (there (here refl)))

N-bound : Γ ⊢ₕ n-bound
N-bound = ax (there (there (there (here refl))))

N-one : Γ ⊢ₕ n-one
N-one = ax (there (there (there (there (here refl)))))

L-atom : Γ ⊢ₕ l-atom
L-atom = ax (there (there (there (there (there (here refl))))))

L-pair : Γ ⊢ₕ l-pair
L-pair = ax (there (there (there (there (there (there (here refl)))))))

L-left : Γ ⊢ₕ l-left
L-left = ax (there (there (there (there (there (there (there (here refl))))))))

L-here : Γ ⊢ₕ l-here
L-here = ax (there (there (there (there (there (there (there (there (here refl)))))))))

L-right : Γ ⊢ₕ l-right
L-right = ax (there (there (there (there (there (there (there (there (there (here refl))))))))))

E-atom : Γ ⊢ₕ e-atom
E-atom = ax (there (there (there (there (there (there (there (there (there (there (here refl)))))))))))

E-pair : Γ ⊢ₕ e-pair
E-pair =
  ax (there (there (there (there (there (there (there (there (there (there (there (here refl))))))))))))

E-step : Γ ⊢ₕ e-step
E-step =
  ax (there (there (there (there (there (there (there (there (there (there (there (there
    (here refl)))))))))))))

-- What continues what continues p continues p.
ext-trans-motive : Fm 1
ext-trans-motive = All (All (Imp (E (# 1F) (# 0F)) (Imp (E (# 0F) (# 2F)) (E (# 1F) (# 2F)))))

ext-trans : [] ⊢ₕ All ext-trans-motive
ext-trans = induction ext-trans-motive atoms pairs
  where
    atoms : ∀ y → instantiate (‵ y) notPair ∷ [] ⊢ₕ instantiate (‵ y) ext-trans-motive
    atoms y = allI _ λ p → allI _ λ q → ⇒I (⇒I
      (∨E (impE (E-atom · ‵ q · ‵ y) h0)
        (≡-subst (E (‵ p) (# 0F)) (≡sym h0) h2)
        (∃E h0 λ l → ∃E h0 λ r → botE (impE (h5 · ‵ l · ‵ r) h0))))

    pairs : ∀ l r
      → instantiate (‵ r) ext-trans-motive ∷ instantiate (‵ l) ext-trans-motive ∷ []
        ⊢ₕ instantiate (‵ l ∙ ‵ r) ext-trans-motive
    pairs l r = allI _ λ p → allI _ λ q → ⇒I (⇒I
      (∨E (impE (E-pair · ‵ q · ‵ l · ‵ r) h0)
        (≡-subst (E (‵ p) (# 0F)) (≡sym h0) h2)
        (impE (E-step · ‵ p · ‵ l · ‵ r) (impE (impE (h4 · ‵ p · ‵ q) h2) h0))))

-- Below what continues p: what is below p, or continues p.
below-ext-motive : Fm 1
below-ext-motive =
  All (All (Imp (E (# 1F) (# 2F)) (Imp (L (# 0F) (# 2F)) (Or (L (# 0F) (# 1F)) (E (# 1F) (# 0F))))))

below-ext : [] ⊢ₕ All below-ext-motive
below-ext = induction below-ext-motive atoms pairs
  where
    atoms : ∀ y → instantiate (‵ y) notPair ∷ [] ⊢ₕ instantiate (‵ y) below-ext-motive
    atoms y = allI _ λ p → allI _ λ x → ⇒I (⇒I
      (∃E (impE (L-atom · ‵ x · ‵ y) h0) λ b → ∃E h0 λ a → botE (impE (h4 · ‵ b · ‵ a) h0)))

    pairs : ∀ l r
      → instantiate (‵ r) below-ext-motive ∷ instantiate (‵ l) below-ext-motive ∷ []
        ⊢ₕ instantiate (‵ l ∙ ‵ r) below-ext-motive
    pairs l r = allI _ λ p → allI _ λ x → ⇒I (⇒I
      (∨E (impE (E-pair · ‵ p · ‵ l · ‵ r) h1)
        (orI1 (≡-subst (L (‵ x) (# 0F)) h0 h1))
        (∨E (impE (L-pair · ‵ x · ‵ l · ‵ r) h1)
          (impE (impE (h5 · ‵ p · ‵ x) h1) h0)
          (∨E h0
            (orI2 (≡-subst (E (‵ p) (# 0F)) (≡sym h0) h2))
            (∃E h0 λ c → orI2
              (impE (impE (cite ext-trans · ‵ x · ‵ p · (‵ l ∙ ‵ c)) (impE (E-step · ‵ p · ‵ l · ‵ c) h3))
                (andE2 h0)))))))

-- The order is transitive, on all trees.
trans-motive : Fm 1
trans-motive = All (All (Imp (L (# 1F) (# 0F)) (Imp (L (# 0F) (# 2F)) (L (# 1F) (# 2F)))))

below-trans : [] ⊢ₕ All trans-motive
below-trans = induction trans-motive atoms pairs
  where
    atoms : ∀ z → instantiate (‵ z) notPair ∷ [] ⊢ₕ instantiate (‵ z) trans-motive
    atoms z = allI _ λ x → allI _ λ y → ⇒I (⇒I
      (∃E (impE (L-atom · ‵ y · ‵ z) h0) λ b → ∃E h0 λ a → botE (impE (h4 · ‵ b · ‵ a) h0)))

    pairs : ∀ b a
      → instantiate (‵ a) trans-motive ∷ instantiate (‵ b) trans-motive ∷ []
        ⊢ₕ instantiate (‵ b ∙ ‵ a) trans-motive
    pairs b a = allI _ λ x → allI _ λ y → ⇒I (⇒I
      (∨E (impE (L-pair · ‵ y · ‵ b · ‵ a) h0)
        (impE (L-left · ‵ x · ‵ b · ‵ a) (impE (impE (h4 · ‵ x · ‵ y) h2) h0))
        (∨E h0
          (impE (L-left · ‵ x · ‵ b · ‵ a) (≡-subst (L (‵ x) (# 0F)) h0 h3))
          (∃E h0 λ c →
            ∨E (impE (impE (cite below-ext · ‵ y · (‵ b ∙ ‵ c) · ‵ x) (andE2 h0)) h4)
              (∨E (impE (L-pair · ‵ x · ‵ b · ‵ c) h0)
                (impE (L-left · ‵ x · ‵ b · ‵ a) h0)
                (∨E h0
                  (≡-subst (L (# 0F) (‵ b ∙ ‵ a)) (≡sym h0) (L-here · ‵ b · ‵ a))
                  (∃E h0 λ c′ →
                    impE (impE (L-right · ‵ x · ‵ b · ‵ a · ‵ c′)
                      (impE (impE (h9 · ‵ c′ · ‵ c) (andE1 h0)) (andE1 h4)))
                      (andE2 h0))))
              (impE (impE (L-right · ‵ x · ‵ b · ‵ a · ‵ c) (andE1 h1)) h0)))))

-- Gentzen's formulas, used by their rules.

H-intro : ∀ {w} → ((x : Name) → L (‵ x) w ∷ N (‵ x) ∷ Γ ⊢ₕ instantiate (‵ x) X) → Γ ⊢ₕ H X w
H-intro {X = X} {w = w} k = allI _ λ x → conv (sym (H-at X w (‵ x))) (⇒I (⇒I (k x)))

H-elim : Γ ⊢ₕ H X w → Γ ⊢ₕ N u → Γ ⊢ₕ L u w → Γ ⊢ₕ instantiate u X
H-elim {X = X} {w = w} {u = u} d n l = impE (impE (conv (H-at X w u) (allE d u)) n) l

H-rewrite : Γ ⊢ₕ Equal s t → Γ ⊢ₕ H X s → Γ ⊢ₕ H X t
H-rewrite {s = s} {t = t} {X = X} e d =
  conv (H-sub (at t) (at-fixes t) X (# 0F))
    (≡-subst (H X (# 0F)) e (conv (sym (H-sub (at s) (at-fixes s) X (# 0F))) d))

Prog-intro : ((a : Name) → H X (‵ a) ∷ N (‵ a) ∷ Γ ⊢ₕ instantiate (‵ a) X) → Γ ⊢ₕ Prog X
Prog-intro {X = X} k = allI _ λ a → conv (sym (Prog-at X (‵ a))) (⇒I (⇒I (k a)))

Prog-elim : Γ ⊢ₕ Prog X → Γ ⊢ₕ N u → Γ ⊢ₕ H X u → Γ ⊢ₕ instantiate u X
Prog-elim {X = X} {u = u} d n h = impE (impE (conv (Prog-at X u) (allE d u)) n) h

J-intro : ∀ {a} → ((b : Name) → H X (‵ b) ∷ N (‵ b ∙ a) ∷ Γ ⊢ₕ H X (‵ b ∙ a)) → Γ ⊢ₕ J X a
J-intro {X = X} {a = a} k = allI _ λ b → conv (sym (J-at X a (‵ b))) (⇒I (⇒I (k b)))

J-elim : ∀ {a} → Γ ⊢ₕ J X a → Γ ⊢ₕ N (u ∙ a) → Γ ⊢ₕ H X u → Γ ⊢ₕ H X (u ∙ a)
J-elim {X = X} {u = u} {a = a} d n h = impE (impE (conv (J-at X a u) (allE d u)) n) h

-- Climbing from b ∙ c, c below a, along what continues it: X holds
-- below each tree on the way, whose last exponent is below a.

private
  Last : Name → Tm 0 → Fm 0
  Last a u = All (All (Imp (Equal (weaken (weaken u)) (# 1F ∙ # 0F)) (L (# 0F) (‵ a))))

  climb-motive : Fm 1 → Name → Name → Name → Fm 1
  climb-motive X a b c =
    Imp (N (# 0F))
      (Imp (E (‵ b ∙ ‵ c) (# 0F)) (And (H X (# 0F)) (All (All (Imp (Equal (# 2F) (# 1F ∙ # 0F)) (L (# 0F) (‵ a)))))))

  climb-at :
    ∀ X a b c u
    → instantiate u (climb-motive X a b c) ≡ Imp (N u) (Imp (E (‵ b ∙ ‵ c) u) (And (H X u) (Last a u)))
  climb-at X a b c u =
    cong (λ A → Imp (N u) (Imp (E (‵ b ∙ ‵ c) u) (And A (Last a u)))) (H-sub (at u) (at-fixes u) X (# 0F))

  climb :
    ∀ X a b c
    → [] ⊢ₕ Imp (H (jump X) (‵ a)) (Imp (H X (‵ b)) (Imp (L (‵ c) (‵ a)) (All (climb-motive X a b c))))
  climb X a b c = ⇒I (⇒I (⇒I (induction (climb-motive X a b c) atoms pairs)))
    where
      Δ : List (Fm 0)
      Δ = L (‵ c) (‵ a) ∷ H X (‵ b) ∷ H (jump X) (‵ a) ∷ []

      atoms : ∀ y → instantiate (‵ y) notPair ∷ Δ ⊢ₕ instantiate (‵ y) (climb-motive X a b c)
      atoms y = conv (sym (climb-at X a b c (‵ y))) (⇒I (⇒I
        (∨E (impE (E-atom · (‵ b ∙ ‵ c) · ‵ y) h0)
          (botE (impE (h3 · ‵ b · ‵ c) h0))
          (∃E h0 λ l → ∃E h0 λ r → botE (impE (h5 · ‵ l · ‵ r) h0)))))

      pairs : ∀ l r
        → instantiate (‵ r) (climb-motive X a b c) ∷ instantiate (‵ l) (climb-motive X a b c) ∷ Δ
          ⊢ₕ instantiate (‵ l ∙ ‵ r) (climb-motive X a b c)
      pairs l r = conv (sym (climb-at X a b c (‵ l ∙ ‵ r))) (⇒I (⇒I
        (∨E (impE (E-pair · (‵ b ∙ ‵ c) · ‵ l · ‵ r) h0) at-start further)))
        where
          Θ : List (Fm 0)
          Θ = E (‵ b ∙ ‵ c) (‵ l ∙ ‵ r) ∷ N (‵ l ∙ ‵ r)
            ∷ instantiate (‵ r) (climb-motive X a b c) ∷ instantiate (‵ l) (climb-motive X a b c) ∷ Δ

          -- l ∙ r is b ∙ c.
          at-start : Equal (‵ l ∙ ‵ r) (‵ b ∙ ‵ c) ∷ Θ ⊢ₕ And (H X (‵ l ∙ ‵ r)) (Last a (‵ l ∙ ‵ r))
          at-start = andI (H-rewrite (≡sym h0) (J-elim Jc (≡-subst (N (# 0F)) h0 h2) h6)) last
            where
              Nc = ≡-subst (N (# 0F)) (pairInj2 h0) (impE (N-right · ‵ l · ‵ r) h2)
              Jc = conv (jump-at X (‵ c)) (H-elim h7 Nc h5)
              last = allI _ λ y₀ → allI _ λ e → ⇒I
                (≡-subst (L (# 0F) (‵ a)) (pairInj2 h0) (≡-subst (L (# 0F) (‵ a)) (≡sym (pairInj2 h1)) h6))

          -- l continues b ∙ c.
          further : E (‵ b ∙ ‵ c) (‵ l) ∷ Θ ⊢ₕ And (H X (‵ l ∙ ‵ r)) (Last a (‵ l ∙ ‵ r))
          further = andI (J-elim Jr h2 (andE1 IHl)) last
            where
              Nl = impE (N-left · ‵ l · ‵ r) h2
              Nr = impE (N-right · ‵ l · ‵ r) h2
              IHl = impE (impE (conv (climb-at X a b c (‵ l)) h4) Nl) h0

              not-nil : Equal (‵ l) Nil ∷ E (‵ b ∙ ‵ c) (‵ l) ∷ Θ ⊢ₕ L (‵ r) (‵ a)
              not-nil = botE
                (∨E (impE (E-atom · (‵ b ∙ ‵ c) · ‵ l) h1)
                  (clash (≡-subst (Equal (# 0F) (‵ b ∙ ‵ c)) h1 h0) refl)
                  (∃E h0 λ l′ → ∃E h0 λ r′ → clash (≡-subst (Equal (# 0F) (‵ l′ ∙ ‵ r′)) h3 h0) refl))

              Lra : E (‵ b ∙ ‵ c) (‵ l) ∷ Θ ⊢ₕ L (‵ r) (‵ a)
              Lra = ∨E (impE (N-bound · ‵ l · ‵ r) h2) not-nil
                (∃E h0 λ b′ → ∃E h0 λ a′ →
                  ∨E (andE2 h0)
                    (≡-subst (L (# 0F) (‵ a)) (≡sym h0)
                      (impE (andE2 (skip (skip (skip (skip IHl)))) · ‵ b′ · ‵ a′) (andE1 h1)))
                    (impE (impE (cite below-trans · ‵ a · ‵ r · ‵ a′) h0)
                      (impE (andE2 (skip (skip (skip (skip IHl)))) · ‵ b′ · ‵ a′) (andE1 h1))))

              Jr = conv (jump-at X (‵ r)) (H-elim h7 Nr Lra)
              last = allI _ λ y₀ → allI _ λ e → ⇒I (≡-subst (L (# 0F) (‵ a)) (pairInj2 h0) (skip Lra))

-- If X is progressive, so is its jump.
jump-progressive : ∀ X → [] ⊢ₕ Imp (Prog X) (Prog (jump X))
jump-progressive X = ⇒I (Prog-intro λ a → conv (sym (jump-at X (‵ a))) (J-intro λ b → H-intro λ x →
  ∨E (impE (L-pair · ‵ x · ‵ b · ‵ a) h0)
    (H-elim h3 h2 h0)
    (∨E h0
      (Prog-elim h8 h3 (H-rewrite (≡sym h0) h4))
      (∃E h0 λ c →
        Prog-elim h9 h4
          (andE1 (impE (impE
            (conv (climb-at X a b c (‵ x))
              (impE (impE (impE (cite (climb X a b c)) h7) h5) (andE1 h0) · ‵ x)) h4) (andE2 h0)))))))

-- ω_k is a notation.
tower-notation : ∀ k → Γ ⊢ₕ N (ωᵗ k)
tower-notation zero = N-nil
tower-notation (suc k) = impE (N-one · ωᵗ k) (tower-notation k)

-- Every progressive formula holds below ω_k: by recursion on k, with the
-- jump of the formula for the next.
below-tower : ∀ k X → [] ⊢ₕ Imp (Prog X) (H X (ωᵗ k))
below-tower zero X =
  ⇒I (H-intro λ x → ∃E (impE (L-atom · ‵ x · Nil) h0) λ b → ∃E h0 λ a → botE (clash h0 refl))
below-tower (suc k) X = ⇒I (J-elim Jω (tower-notation (suc k)) (impE (cite (below-tower zero X)) h0))
  where
    PJ : Prog X ∷ [] ⊢ₕ Prog (jump X)
    PJ = impE (cite (jump-progressive X)) h0

    Jω : Prog X ∷ [] ⊢ₕ J X (ωᵗ k)
    Jω = conv (jump-at X (ωᵗ k)) (Prog-elim PJ (tower-notation k) (impE (cite (below-tower k (jump X))) PJ))

-- Transfinite induction along the notations below ω_k, for an atom.

private
  P₀ : ∀ {n} → Pred → Fm (suc n)
  P₀ p₀ = Atomic p₀ (# 0F ∷ [])

  -- The tree named y for the outer of two bound variables.
  outer : Name → Var 2 → Tm 1
  outer y = under (at (‵ y))

  below-at :
    ∀ k x y
    → instantiate (‵ x) (subst (outer y) (Below k))
      ≡ And (N (‵ x)) (And (N (‵ y)) (And (L (‵ x) (‵ y)) (L (‵ y) (ωᵗ k))))
  below-at k x y =
    cong (λ t → And (N (‵ x)) (And (N (‵ y)) (And (L (‵ x) (‵ y)) (L (‵ y) t))))
      (trans (cong (sub (at (‵ x))) (ω-sub (outer y) k)) (ω-sub (at (‵ x)) k))

  -- Progressive along the notations below ω_k.
  along : ℕ → Pred → Fm 0
  along k p₀ = All (Imp (All (Imp (Below k) (P₀ p₀))) (P₀ p₀))

  trans-at :
    ∀ z x y
    → subst (at (‵ y)) (subst (under (at (‵ x))) (subst (under (under (at z)))
        (Imp (L (# 1F) (# 0F)) (Imp (L (# 0F) (# 2F)) (L (# 1F) (# 2F))))))
      ≡ Imp (L (‵ x) (‵ y)) (Imp (L (‵ y) z) (L (‵ x) z))
  trans-at z x y =
    cong (λ t → Imp (L (‵ x) (‵ y)) (Imp (L (‵ y) t) (L (‵ x) t)))
      (trans (cong (sub (at (‵ y))) (trans (weaken-sub (at (‵ x)) (weaken z))
        (cong weaken (instantiate-weaken (‵ x) z)))) (instantiate-weaken (‵ y) z))

ti-below : ∀ k p₀ → [] ⊢ₕ TI (Below k) p₀
ti-below k p₀ = ⇒I (allI _ λ y → impE (h0 · ‵ y) (allI _ λ x → conv (below-imp x y)
  (⇒I (H-elim (skip HP) (andE1 h0)
    (impE (impE (conv (trans-at (ωᵗ k) x y) (cite below-trans · ωᵗ k · ‵ x · ‵ y)) (andE1 (andE2 (andE2 h0))))
      (andE2 (andE2 (andE2 h0))))))))
  where
    below-imp :
      ∀ x y
      → Imp (And (N (‵ x)) (And (N (‵ y)) (And (L (‵ x) (‵ y)) (L (‵ y) (ωᵗ k))))) (Atomic p₀ (‵ x ∷ []))
        ≡ instantiate (‵ x) (subst (outer y) (Imp (Below k) (P₀ p₀)))
    below-imp x y = cong (λ A → Imp A (Atomic p₀ (‵ x ∷ []))) (sym (below-at k x y))

    progressive : along k p₀ ∷ [] ⊢ₕ Prog (P₀ p₀)
    progressive = Prog-intro λ a → impE (h2 · ‵ a) (allI _ λ x → conv (below-imp x a)
      (⇒I (H-elim h1 (andE1 h0) (andE1 (andE2 (andE2 h0))))))

    HP : along k p₀ ∷ [] ⊢ₕ H (P₀ p₀) (ωᵗ k)
    HP = impE (cite (below-tower k (P₀ p₀))) progressive

-- So the fragment proves it from the equations it uses, for every k.
from-used : ∀ k p₀ → [] ⊩ Imp Used (TI (Below k) p₀)
from-used k p₀ = impI (ti-below k p₀)

private
  -- Those are among all the equations.
  picked : ∀ qs → (∀ {q} → q ∈ qs → q ∈ clauses) → Hyp ∷ [] ⊩ conj qs
  picked [] _ = refl′ Nil
  picked (q ∷ []) m = from-conj clauses (m (here refl)) (hyp (here refl))
  picked (q ∷ q′ ∷ qs) m = andI (from-conj clauses (m (here refl)) (hyp (here refl))) (picked (q′ ∷ qs) (λ k → m (there k)))

  among-all : ∀ {q} → q ∈ used → q ∈ clauses
  among-all (here e) = there (here e)
  among-all (there (here e)) = there (there (here e))
  among-all (there (there (here e))) = there (there (there (here e)))
  among-all (there (there (there (here e)))) = there (there (there (there (here e))))
  among-all (there (there (there (there (here e))))) = there (there (there (there (there (here e)))))
  among-all (there (there (there (there (there m))))) = there (there (there (there (there (there (there (rest m)))))))
    where
      rest : ∀ {q} → q ∈ l-atom ∷ l-pair ∷ l-left ∷ l-here ∷ l-right ∷ e-atom ∷ e-pair ∷ e-step ∷ []
        → q ∈ l-atom ∷ l-pair ∷ l-left ∷ l-here ∷ l-right ∷ e-atom ∷ e-pair ∷ e-refl ∷ e-step ∷ []
      rest (here e) = here e
      rest (there (here e)) = there (here e)
      rest (there (there (here e))) = there (there (here e))
      rest (there (there (there (here e)))) = there (there (there (here e)))
      rest (there (there (there (there (here e))))) = there (there (there (there (here e))))
      rest (there (there (there (there (there (here e)))))) = there (there (there (there (there (here e)))))
      rest (there (there (there (there (there (there (here e))))))) =
        there (there (there (there (there (there (here e))))))
      rest (there (there (there (there (there (there (there (here e)))))))) =
        there (there (there (there (there (there (there (there (here e))))))))

-- And from all of them.
lower-bound :
  ∀ k p₀ → Σ[ π ∈ Proof ] first-order π ≡ true × check π ≡ just ([] ⊦ Imp Hyp (TI (Below k) p₀))
lower-bound k p₀ = first (closed (impI (impE (weak (λ ()) (from-used k p₀)) (picked used among-all))))
  where
    first : ∀ {s} → Σ[ π ∈ Proof ] uses π ≡ true × check π ≡ just s → Σ[ π ∈ Proof ] first-order π ≡ true × check π ≡ just s
    first (π , f , a) = π , trans (same-test {P = FirstOrder.Holds} {keeps = FirstOrder.step-holds} π) f , a
