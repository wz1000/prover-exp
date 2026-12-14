{-# OPTIONS --safe #-}

-- The order on notations as a program of the kernel.
--
-- One closure checks the three relations of `Notations`, and one more
-- that walks down a notation; it is passed itself, with what to check,
-- and returns Nil when the check succeeds and is stuck when it fails.
-- Where a relation holds in more than one way the caller says which, by
-- a hint, so that each check makes at most one call that is not of a
-- bounded depth:
--
--   N x w        x is a notation: Nil, or b ∙ a with w = w₁ ∙ (w₂ ∙ w₃)
--                for N b w₁, N a w₂, and a no greater than the last
--                exponent a′ of b: equal when w₃ is an atom, else
--                L a a′ w′ with w₃ = h ∙ w′;
--   L x y w      x is below y = b ∙ a: x is b when w is an atom; else
--                with w = h ∙ w′, L x b w′ when h is an atom, A x b a w′
--                when it is a pair;
--   A x b a c w  x is x′ ∙ d with x′ b and L d a w when c is an atom;
--                with c = h ∙ c′, A x′ b a c′ w when it is a pair;
--   E p x        x is p, or x′ ∙ d with E p x′.
--
-- The relations are the formulas that there are a depth and a hint at
-- which the program, asked so, returns Nil.
module Base.Programs.Programs where

open import Data.Bool using (Bool; true; false; _∨_)
open import Data.Bool.Properties using (∨-identityʳ)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.List using ([]; _∷_)
open import Data.Nat using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open import Shared.Kernel.Names as Names
open import Shared.Kernel.Step as Step using (mentions; mentionsᵗ)
open import Shared.Kernel.Substitution as Substitution using (weaken-sub)
open import Shared.Kernel.Syntax as Syntax

private
  variable
    a b n : ℕ

-- Codes.

module Code where
  v : ℕ → Tree
  v i = CVar (numeral i)

  STUCK : Tree
  STUCK = atom "Stuck"

  OK : Tree
  OK = CQuote Nil

  -- Nil when the two are equal.
  same : Tree → Tree → Tree
  same x y = CEq x y OK STUCK

  -- The second when the first gives Nil.
  andThen : Tree → Tree → Tree
  andThen x y = CEq x OK y STUCK

  -- The program, at variable i, asked to check tag on payload.
  call : ℕ → Tree → Tree → Tree
  call i tag payload = CApp (v i) (CPair (v i) (CPair (CQuote tag) payload))

open Code

TN TL TA TE : Tree
TN = atom "N"
TL = atom "L"
TA = atom "A"
TE = atom "E"

-- The checks, each in the environment of its variables.

-- x ∙ w, then the tag, the payload, the program.
checkN : Tree
checkN =
  CSplit (v 1)
    (CSplit (v 0)
      (CSplit (v 3)
        (CSplit (v 1)
          (andThen (call 10 TN (CPair (v 4) (v 2)))
            (andThen (call 10 TN (CPair (v 5) (v 0)))
              (CSplit (v 4)
                (CSplit (v 3) (call 14 TL (CPair (v 9) (CPair (v 3) (v 1)))) (same (v 7) (v 1)))
                OK)))
          STUCK)
        STUCK)
      (same (v 0) (CQuote Nil)))
    STUCK

-- x ∙ (y ∙ w).
checkL : Tree
checkL =
  CSplit (v 1)
    (CSplit (v 1)
      (CSplit (v 0)
        (CSplit (v 3)
          (CSplit (v 0)
            (call 12 TA (CPair (v 8) (CPair (v 4) (CPair (v 5) (v 3)))))
            (call 10 TL (CPair (v 6) (CPair (v 2) (v 1)))))
          (same (v 4) (v 0)))
        STUCK)
      STUCK)
    STUCK

-- x ∙ (b ∙ (a ∙ (c ∙ w))).
checkA : Tree
checkA =
  CSplit (v 1)
    (CSplit (v 1)
      (CSplit (v 1)
        (CSplit (v 1)
          (CSplit (v 6)
            (CSplit (v 2)
              (call 14 TA (CPair (v 2) (CPair (v 8) (CPair (v 6) (CPair (v 1) (v 5))))))
              (andThen (same (v 0) (v 6)) (call 12 TL (CPair (v 1) (CPair (v 4) (v 3))))))
            STUCK)
          STUCK)
        STUCK)
      STUCK)
    STUCK

-- p ∙ x.
checkE : Tree
checkE = CSplit (v 1) (CEq (v 1) (v 0) OK (CSplit (v 1) (call 6 TE (CPair (v 2) (v 0))) STUCK)) STUCK

-- By the tag.
dispatch : Tree
dispatch = CEq (v 0) (CQuote TN) checkN (CEq (v 0) (CQuote TL) checkL (CEq (v 0) (CQuote TA) checkA checkE))

-- The program: it splits what it is given into itself and the question,
-- the question into the tag and the payload, and goes by the tag.
BODY : Tree
BODY = CSplit (v 0) (CSplit (v 1) dispatch STUCK) STUCK

PROGRAM : Tree
PROGRAM = Clo Nil BODY

-- The formulas.

-- The program, given itself and the tag and payload.
asked : Tree → Tm n → Tm n
asked tag payload = (embed PROGRAM ∙ (embed tag ∙ payload)) ∙ Nil

-- At depth k, in that environment, it returns Nil.
checks : Tm n → Tm n → Fm n
checks k ρ = Eval k ρ (embed BODY) Nil

private
  w² : Tm n → Tm (suc (suc n))
  w² t = weaken (weaken t)

Nᵖ : Tm n → Fm n
Nᵖ x = Ex (Ex (checks (var (bound 1F)) (asked TN (w² x ∙ var (bound 0F)))))

Lᵖ : Tm n → Tm n → Fm n
Lᵖ x y = Ex (Ex (checks (var (bound 1F)) (asked TL (w² x ∙ (w² y ∙ var (bound 0F))))))

Eᵖ : Tm n → Tm n → Fm n
Eᵖ p x = Ex (checks (var (bound 0F)) (asked TE (weaken p ∙ weaken x)))

-- They commute with substitution.

private
  w²-sub : (σ : Var a → Tm b) (t : Tm a) → sub (under (under σ)) (w² t) ≡ w² (sub σ t)
  w²-sub σ t = trans (weaken-sub (under σ) (weaken t)) (cong weaken (weaken-sub σ t))

N-sub : (σ : Var a → Tm b) (x : Tm a) → subst σ (Nᵖ x) ≡ Nᵖ (sub σ x)
N-sub σ x = cong (λ t → Ex (Ex (checks (var (bound 1F)) (asked TN (t ∙ var (bound 0F)))))) (w²-sub σ x)

L-sub : (σ : Var a → Tm b) (x y : Tm a) → subst σ (Lᵖ x y) ≡ Lᵖ (sub σ x) (sub σ y)
L-sub σ x y =
  cong₂ (λ s t → Ex (Ex (checks (var (bound 1F)) (asked TL (s ∙ (t ∙ var (bound 0F)))))))
    (w²-sub σ x) (w²-sub σ y)

E-sub : (σ : Var a → Tm b) (p x : Tm a) → subst σ (Eᵖ p x) ≡ Eᵖ (sub σ p) (sub σ x)
E-sub σ p x = cong₂ (λ s t → Ex (checks (var (bound 0F)) (asked TE (s ∙ t)))) (weaken-sub σ p) (weaken-sub σ x)

-- They mention the names their arguments do.

private
  weaken-names : ∀ z (t : Tm n) → mentionsᵗ z (weaken t) ≡ mentionsᵗ z t
  weaken-names z (atom _) = refl
  weaken-names z (l ∙ r) = cong₂ _∨_ (weaken-names z l) (weaken-names z r)
  weaken-names z (var (bound _)) = refl
  weaken-names z (var (free _)) = refl

  embed-names : ∀ z (t : Tree) → mentionsᵗ {n} z (embed t) ≡ false
  embed-names z (atom _) = refl
  embed-names {n} z (l ∙ r) rewrite embed-names {n} z l | embed-names {n} z r = refl

  asked-names : ∀ z tag (t : Tm n) → mentionsᵗ z (asked tag t) ≡ mentionsᵗ z t
  asked-names {n} z tag t
    rewrite embed-names {n} z PROGRAM | embed-names {n} z tag | ∨-identityʳ (mentionsᵗ z t) = refl

  checks-names : ∀ z k (ρ : Tm n) → mentionsᵗ z k ≡ false → mentions z (checks k ρ) ≡ mentionsᵗ z ρ
  checks-names {n} z k ρ none rewrite none | embed-names {n} z BODY | ∨-identityʳ (mentionsᵗ z ρ) = refl

N-names : ∀ z (x : Tm n) → mentions z (Nᵖ x) ≡ mentionsᵗ z x
N-names z x
  rewrite checks-names z (var (bound 1F)) (asked TN (w² x ∙ var (bound 0F))) refl
  | asked-names z TN (w² x ∙ var (bound 0F)) | weaken-names z (weaken x) | weaken-names z x
  | ∨-identityʳ (mentionsᵗ z x) = refl

L-names : ∀ z (x y : Tm n) → mentions z (Lᵖ x y) ≡ mentionsᵗ z x ∨ mentionsᵗ z y
L-names z x y
  rewrite checks-names z (var (bound 1F)) (asked TL (w² x ∙ (w² y ∙ var (bound 0F)))) refl
  | asked-names z TL (w² x ∙ (w² y ∙ var (bound 0F)))
  | weaken-names z (weaken x) | weaken-names z x | weaken-names z (weaken y) | weaken-names z y
  | ∨-identityʳ (mentionsᵗ z y) = refl

E-names : ∀ z (p x : Tm n) → mentions z (Eᵖ p x) ≡ mentionsᵗ z p ∨ mentionsᵗ z x
E-names z p x
  rewrite checks-names z (var (bound 0F)) (asked TE (weaken p ∙ weaken x)) refl
  | asked-names z TE (weaken p ∙ weaken x) | weaken-names z p | weaken-names z x = refl
