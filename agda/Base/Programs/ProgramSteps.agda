{-# OPTIONS --safe #-}

-- How the program of `Programs` checks, proved in the logic with evaluation.
--
-- Each check, asked of a payload of a given shape, is unfolded down to the
-- calls it makes, which are named, or folded up from them. These are the
-- steps by which the equations of the order are proved of the program.
module Base.Programs.ProgramSteps where

open import Data.Bool using (true)
open import Data.List using (List; _∷_)
open import Data.List.Relation.Unary.Any using (there)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Shared.Kernel.Names as Names
open import Base.Programs.Programs as Programs
open import Shared.Kernel.Step as Step using (clashing)
open import Shared.Kernel.Syntax as Syntax
open import Base.Programs.Unfolded as Unfolded
open import Shared.ProofTheory.Evaluating as Evaluating

private
  variable
    Γ : List (Fm 0)
    G : Fm 0
    k p pl pl′ x y w a b c e : Tm 0

-- The program, asked at a depth to check the tag on the payload, returns
-- Nil.
Chk : Tm 0 → Tree → Tm 0 → Fm 0
Chk k tag pl = checks k (asked tag pl)

-- Equal payloads.
payload : ∀ {tag} → Γ ⊩ Equal pl pl′ → Γ ⊩ Chk k tag pl → Γ ⊩ Chk k tag pl′
payload {tag = tag} e d =
  eval-eq (refl′ _) (left Nil (right (embed PROGRAM) (right (embed tag) e))) (refl′ _) (refl′ _) d

-- What the program goes by the tag in: the tag, the payload, itself, the
-- question, and what it was given.
inner : Tree → Tm 0 → Tm 0
inner tag pl = embed tag ∙ (pl ∙ (embed PROGRAM ∙ ((embed tag ∙ pl) ∙ asked tag pl)))

private
  differ : ∀ {s t} → clashing s t ≡ true → Γ ⊩ Imp (Equal s t) Bot
  differ c = impI (clash h0 c)

  entered⁻ : ∀ {tag v} → Γ ⊩ Eval k (asked tag pl) (embed BODY) v → Γ ⊩ Eval k (inner tag pl) (embed dispatch) v
  entered⁻ d = split-pair⁻ (split-pair⁻ d (look 0)) (look 1)

  entered⁺ : ∀ {tag v} → Γ ⊩ Eval k (inner tag pl) (embed dispatch) v → Γ ⊩ Eval k (asked tag pl) (embed BODY) v
  entered⁺ d = split-pair⁺ (gives (look 0)) (split-pair⁺ (gives (look 1)) d)

  enter-N⁻ : Γ ⊩ Chk k TN pl → Γ ⊩ Eval k (inner TN pl) (embed checkN) Nil
  enter-N⁻ d = eq-same⁻ (entered⁻ d) (look 0) quote-val

  enter-L⁻ : Γ ⊩ Chk k TL pl → Γ ⊩ Eval k (inner TL pl) (embed checkL) Nil
  enter-L⁻ d = eq-same⁻ (eq-different⁻ (entered⁻ d) (look 0) quote-val (differ refl)) (look 0) quote-val

  enter-A⁻ : Γ ⊩ Chk k TA pl → Γ ⊩ Eval k (inner TA pl) (embed checkA) Nil
  enter-A⁻ d =
    eq-same⁻
      (eq-different⁻ (eq-different⁻ (entered⁻ d) (look 0) quote-val (differ refl)) (look 0) quote-val (differ refl))
      (look 0) quote-val

  enter-E⁻ : Γ ⊩ Chk k TE pl → Γ ⊩ Eval k (inner TE pl) (embed checkE) Nil
  enter-E⁻ d =
    eq-different⁻
      (eq-different⁻ (eq-different⁻ (entered⁻ d) (look 0) quote-val (differ refl)) (look 0) quote-val (differ refl))
      (look 0) quote-val (differ refl)

  enter-N⁺ : Γ ⊩ Eval k (inner TN pl) (embed checkN) Nil → Γ ⊩ Chk k TN pl
  enter-N⁺ d = entered⁺ (eq-same⁺ (gives (look 0)) quote⁺ d)

  enter-L⁺ : Γ ⊩ Eval k (inner TL pl) (embed checkL) Nil → Γ ⊩ Chk k TL pl
  enter-L⁺ d = entered⁺ (eq-different⁺ (gives (look 0)) quote⁺ (differ refl) (eq-same⁺ (gives (look 0)) quote⁺ d))

  enter-A⁺ : Γ ⊩ Eval k (inner TA pl) (embed checkA) Nil → Γ ⊩ Chk k TA pl
  enter-A⁺ d =
    entered⁺ (eq-different⁺ (gives (look 0)) quote⁺ (differ refl)
      (eq-different⁺ (gives (look 0)) quote⁺ (differ refl) (eq-same⁺ (gives (look 0)) quote⁺ d)))

  enter-E⁺ : Γ ⊩ Eval k (inner TE pl) (embed checkE) Nil → Γ ⊩ Chk k TE pl
  enter-E⁺ d =
    entered⁺ (eq-different⁺ (gives (look 0)) quote⁺ (differ refl)
      (eq-different⁺ (gives (look 0)) quote⁺ (differ refl) (eq-different⁺ (gives (look 0)) quote⁺ (differ refl) d)))

-- Notations.

N-nil⁺ : Γ ⊩ Chk k TN (Nil ∙ w)
N-nil⁺ =
  enter-N⁺ (split-pair⁺ (gives (look 1)) (split-atom⁺ (gives (look 0)) nil-atom (eq-same⁺ (gives (look 0)) quote⁺ quote⁺)))

N-one⁺ : Γ ⊩ Chk k TN (a ∙ w) → Γ ⊩ Chk (Succ k) TN ((Nil ∙ a) ∙ (Nil ∙ (w ∙ Nil)))
N-one⁺ d =
  enter-N⁺ (split-pair⁺ (gives (look 1)) (split-pair⁺ (gives (look 0)) (split-pair⁺ (gives (look 3))
    (split-pair⁺ (gives (look 1))
      (and-then⁺ (call⁺ N-nil⁺ (look 10) (pair-val (look 4) (look 2)))
        (and-then⁺ (call⁺ d (look 10) (pair-val (look 5) (look 0)))
          (split-atom⁺ (gives (look 4)) nil-atom quote⁺)))))))

-- A notation is Nil or a pair.
N-shape⁻ :
  Γ ⊩ Chk k TN (x ∙ w) → (Equal x Nil ∷ Γ ⊩ G) → ((y z : Name) → Equal (‵ y ∙ ‵ z) x ∷ Γ ⊩ G) → Γ ⊩ G
N-shape⁻ d onNil onPair =
  split⁻ (split-pair⁻ (enter-N⁻ d) (look 1))
    (λ y z → cut (only (look 0) (andE1 h0)) (weak (keep there) (onPair y z)))
    (λ _ → cut (same⁻ (andE2 (andE2 h0)) (look 0) quote-val) (weak (keep there) onNil))

-- The parts of a notation b ∙ a are notations.

N-left⁻ : Γ ⊩ Chk k TN ((b ∙ a) ∙ w) → ((j w₁ : Name) → Chk (‵ j) TN (b ∙ ‵ w₁) ∷ Γ ⊩ G) → Γ ⊩ G
N-left⁻ d go =
  split-strict⁻ (split-pair⁻ (split-pair⁻ (enter-N⁻ d) (look 1)) (look 0)) λ w₁ _ →
  split-strict⁻ (andE2 h0) λ _ _ →
  call⁻ (andE1 (and-then⁻ (andE2 h0))) (look 10) (pair-val (look 4) (look 2)) λ j →
  weak (keep λ m → there (there m)) (go j w₁)

N-right⁻ : Γ ⊩ Chk k TN ((b ∙ a) ∙ w) → ((j w₂ : Name) → Chk (‵ j) TN (a ∙ ‵ w₂) ∷ Γ ⊩ G) → Γ ⊩ G
N-right⁻ d go =
  split-strict⁻ (split-pair⁻ (split-pair⁻ (enter-N⁻ d) (look 1)) (look 0)) λ _ _ →
  split-strict⁻ (andE2 h0) λ w₂ _ →
  call⁻ (andE1 (and-then⁻ (andE2 (and-then⁻ (andE2 h0))))) (look 10) (pair-val (look 5) (look 0)) λ j →
  weak (keep λ m → there (there m)) (go j w₂)

-- And a is no greater than the last exponent of b, if b has one.
N-bound⁻ :
  Γ ⊩ Chk k TN ((b ∙ a) ∙ w)
  → (Equal b Nil ∷ Γ ⊩ G)
  → ((b′ a′ : Name) → And (Equal (‵ b′ ∙ ‵ a′) b) (Equal a (‵ a′)) ∷ Γ ⊩ G)
  → ((b′ a′ j w′ : Name) → And (Equal (‵ b′ ∙ ‵ a′) b) (Chk (‵ j) TL (a ∙ (‵ a′ ∙ ‵ w′))) ∷ Γ ⊩ G)
  → Γ ⊩ G
N-bound⁻ d onNil onSame onBelow =
  split-strict⁻ (split-pair⁻ (split-pair⁻ (enter-N⁻ d) (look 1)) (look 0)) λ _ _ →
  split-strict⁻ (andE2 h0) λ _ _ →
  call⁻ (andE1 (and-then⁻ (andE2 h0))) (look 10) (pair-val (look 4) (look 2)) λ _ →
  split⁻ (andE2 (and-then⁻ (andE2 (and-then⁻ (andE2 h1)))))
    (λ b′ a′ →
      split⁻ (andE2 h0)
        (λ _ w′ →
          call⁻ (andE2 h0) (look 14) (pair-val (look 9) (pair-val (look 3) (look 1))) λ j →
          cut (andI (only (look 4) (andE1 h2)) h0)
            (weak (keep λ m → there (there (there (there (there (there m)))))) (onBelow b′ a′ j w′)))
        (λ _ →
          cut (andI (only (look 4) (andE1 h1)) (same⁻ (andE2 (andE2 h0)) (look 7) (look 1)))
            (weak (keep λ m → there (there (there (there (there m))))) (onSame b′ a′))))
    (λ _ →
      N-shape⁻ h1 (weak (keep λ m → there (there (there (there m)))) onNil)
        λ _ _ → botE (not-pair (andE1 (andE2 h1)) (≡trans (only (look 4) (andE1 h1)) (≡sym h0))))

-- The order.

-- What is below is below a pair.
L-shape⁻ : Γ ⊩ Chk k TL (x ∙ (y ∙ w)) → ((b a : Name) → Equal (‵ b ∙ ‵ a) y ∷ Γ ⊩ G) → Γ ⊩ G
L-shape⁻ d go =
  split-strict⁻ (split-pair⁻ (split-pair⁻ (enter-L⁻ d) (look 1)) (look 1)) λ b a →
  cut (only (look 0) (andE1 h0)) (weak (keep there) (go b a))

-- Below b ∙ a: b, what is below b, and what the walk from b with an
-- exponent below a reaches.
L-pair⁻ :
  Γ ⊩ Chk k TL (x ∙ ((b ∙ a) ∙ w))
  → (Equal x b ∷ Γ ⊩ G)
  → ((j w′ : Name) → Chk (‵ j) TL (x ∙ (b ∙ ‵ w′)) ∷ Γ ⊩ G)
  → ((j w′ : Name) → Chk (‵ j) TA (x ∙ (b ∙ (a ∙ ‵ w′))) ∷ Γ ⊩ G)
  → Γ ⊩ G
L-pair⁻ d onSame onLeft onAfter =
  split⁻ (split-pair⁻ (split-pair⁻ (split-pair⁻ (enter-L⁻ d) (look 1)) (look 1)) (look 0))
    (λ _ w′ →
      split⁻ (andE2 h0)
        (λ _ _ →
          call⁻ (andE2 h0) (look 12) (pair-val (look 8) (pair-val (look 4) (pair-val (look 5) (look 3)))) λ j →
          weak (keep λ m → there (there m)) (onAfter j w′))
        (λ _ →
          call⁻ (andE2 (andE2 h0)) (look 10) (pair-val (look 6) (pair-val (look 2) (look 1))) λ j →
          weak (keep λ m → there (there m)) (onLeft j w′)))
    (λ _ → cut (same⁻ (andE2 (andE2 h0)) (look 4) (look 0)) (weak (keep there) onSame))

L-left⁺ : Γ ⊩ Chk k TL (x ∙ (b ∙ w)) → Γ ⊩ Chk (Succ k) TL (x ∙ ((b ∙ a) ∙ (Nil ∙ w)))
L-left⁺ d =
  enter-L⁺ (split-pair⁺ (gives (look 1)) (split-pair⁺ (gives (look 1)) (split-pair⁺ (gives (look 0))
    (split-pair⁺ (gives (look 3))
      (split-atom⁺ (gives (look 0)) nil-atom (call⁺ d (look 10) (pair-val (look 6) (pair-val (look 2) (look 1)))))))))

L-here⁺ : Γ ⊩ Chk k TL (b ∙ ((b ∙ a) ∙ Nil))
L-here⁺ =
  enter-L⁺ (split-pair⁺ (gives (look 1)) (split-pair⁺ (gives (look 1)) (split-pair⁺ (gives (look 0))
    (split-atom⁺ (gives (look 3)) nil-atom (eq-same⁺ (gives (look 4)) (gives (look 0)) quote⁺)))))

L-after⁺ : Γ ⊩ Chk k TA (x ∙ (b ∙ (a ∙ w))) → Γ ⊩ Chk (Succ k) TL (x ∙ ((b ∙ a) ∙ ((Nil ∙ Nil) ∙ w)))
L-after⁺ d =
  enter-L⁺ (split-pair⁺ (gives (look 1)) (split-pair⁺ (gives (look 1)) (split-pair⁺ (gives (look 0))
    (split-pair⁺ (gives (look 3)) (split-pair⁺ (gives (look 0))
      (call⁺ d (look 12) (pair-val (look 8) (pair-val (look 4) (pair-val (look 5) (look 3))))))))))

-- The walk from b with an exponent below a: c counts its steps.

A-shape⁻ :
  Γ ⊩ Chk k TA (x ∙ (b ∙ (a ∙ w))) → ((c w′ : Name) → Chk k TA (x ∙ (b ∙ (a ∙ (‵ c ∙ ‵ w′)))) ∷ Γ ⊩ G) → Γ ⊩ G
A-shape⁻ {x = x} {b = b} {a = a} d go =
  split-strict⁻ (split-pair⁻ (split-pair⁻ (split-pair⁻ (enter-A⁻ d) (look 1)) (look 1)) (look 1)) λ c w′ →
  cut (payload (right x (right b (right a (≡sym (only (look 1) (andE1 h0)))))) (weak there d))
    (weak (keep there) (go c w′))

A-atom⁻ :
  Γ ⊩ instantiate c notPair → Γ ⊩ Chk k TA (x ∙ (b ∙ (a ∙ (c ∙ w))))
  → ((x′ d j : Name) → And (Equal (‵ x′ ∙ ‵ d) x) (And (Equal (‵ x′) b) (Chk (‵ j) TL (‵ d ∙ (a ∙ w)))) ∷ Γ ⊩ G)
  → Γ ⊩ G
A-atom⁻ np e go =
  split-strict⁻ (split-pair⁻ (split-pair⁻ (split-pair⁻ (split-pair⁻ (enter-A⁻ e) (look 1)) (look 1)) (look 1)) (look 1))
    λ x′ d →
  call⁻ (andE2 (and-then⁻ (split-atom⁻ (andE2 h0) (look 2) (weak there np))))
    (look 12) (pair-val (look 1) (pair-val (look 4) (look 3))) λ j →
  cut (andI (only (look 6) (andE1 h1))
        (andI (same⁻ (andE1 (and-then⁻ (split-atom⁻ (andE2 h1) (look 2) (weak (λ m → there (there m)) np))))
                (look 0) (look 6))
          h0))
    (weak (keep λ m → there (there m)) (go x′ d j))

A-pair⁻ :
  Γ ⊩ Chk k TA (x ∙ (b ∙ (a ∙ ((c ∙ e) ∙ w))))
  → ((x′ d j : Name) → And (Equal (‵ x′ ∙ ‵ d) x) (Chk (‵ j) TA (‵ x′ ∙ (b ∙ (a ∙ (e ∙ w))))) ∷ Γ ⊩ G)
  → Γ ⊩ G
A-pair⁻ f go =
  split-strict⁻ (split-pair⁻ (split-pair⁻ (split-pair⁻ (split-pair⁻ (enter-A⁻ f) (look 1)) (look 1)) (look 1)) (look 1))
    λ x′ d →
  call⁻ (split-pair⁻ (andE2 h0) (look 2))
    (look 14) (pair-val (look 2) (pair-val (look 8) (pair-val (look 6) (pair-val (look 1) (look 5))))) λ j →
  cut (andI (only (look 6) (andE1 h1)) h0) (weak (keep λ m → there (there m)) (go x′ d j))

A-base⁺ : Γ ⊩ Chk k TL (c ∙ (a ∙ w)) → Γ ⊩ Chk (Succ k) TA ((b ∙ c) ∙ (b ∙ (a ∙ (Nil ∙ w))))
A-base⁺ d =
  enter-A⁺ (split-pair⁺ (gives (look 1)) (split-pair⁺ (gives (look 1)) (split-pair⁺ (gives (look 1))
    (split-pair⁺ (gives (look 1)) (split-pair⁺ (gives (look 6)) (split-atom⁺ (gives (look 2)) nil-atom
      (and-then⁺ (eq-same⁺ (gives (look 0)) (gives (look 6)) quote⁺)
        (call⁺ d (look 12) (pair-val (look 1) (pair-val (look 4) (look 3)))))))))))

A-step⁺ : Γ ⊩ Chk k TA (x ∙ (b ∙ (a ∙ (c ∙ w)))) → Γ ⊩ Chk (Succ k) TA ((x ∙ e) ∙ (b ∙ (a ∙ ((Nil ∙ c) ∙ w))))
A-step⁺ d =
  enter-A⁺ (split-pair⁺ (gives (look 1)) (split-pair⁺ (gives (look 1)) (split-pair⁺ (gives (look 1))
    (split-pair⁺ (gives (look 1)) (split-pair⁺ (gives (look 6)) (split-pair⁺ (gives (look 2))
      (call⁺ d (look 14) (pair-val (look 2) (pair-val (look 8) (pair-val (look 6) (pair-val (look 1) (look 5))))))))))))

-- What continues p.

E-shape⁻ : Γ ⊩ Chk k TE (p ∙ x) → (Equal x p ∷ Γ ⊩ G) → ((y z : Name) → Equal (‵ y ∙ ‵ z) x ∷ Γ ⊩ G) → Γ ⊩ G
E-shape⁻ d onSame onPair =
  eq⁻ (split-pair⁻ (enter-E⁻ d) (look 1))
    (λ _ → cut (≡trans (≡sym (only (look 1) (andE1 h0))) (only (look 0) (andE1 (andE2 h0)))) (weak (keep there) onSame))
    λ _ _ →
      split-strict⁻ (andE2 (andE2 (andE2 h0))) λ y z →
      cut (only (look 1) (andE1 h0)) (weak (keep λ m → there (there m)) (onPair y z))

E-pair⁻ :
  Γ ⊩ Chk k TE (p ∙ (x ∙ y)) → (Equal (x ∙ y) p ∷ Γ ⊩ G) → ((j : Name) → Chk (‵ j) TE (p ∙ x) ∷ Γ ⊩ G) → Γ ⊩ G
E-pair⁻ d onSame onOn =
  eq⁻ (split-pair⁻ (enter-E⁻ d) (look 1))
    (λ _ → cut (≡trans (≡sym (only (look 1) (andE1 h0))) (only (look 0) (andE1 (andE2 h0)))) (weak (keep there) onSame))
    λ _ _ →
      call⁻ (split-pair⁻ (andE2 (andE2 (andE2 h0))) (look 1)) (look 6) (pair-val (look 2) (look 0)) λ j →
      weak (keep there) (onOn j)

E-refl⁺ : Γ ⊩ Chk k TE (p ∙ p)
E-refl⁺ = enter-E⁺ (split-pair⁺ (gives (look 1)) (eq-same⁺ (gives (look 1)) (gives (look 0)) quote⁺))

E-step⁺ : Γ ⊩ Chk k TE (p ∙ x) → Γ ⊩ Chk (Succ k) TE (p ∙ (x ∙ y))
E-step⁺ {p = p} {x = x} {y = y} d =
  enter-E⁺ (split-pair⁺ (gives (look 1))
    (orE (eqDec (x ∙ y) p)
      (eq-same⁺ (eval-eq (refl′ _) (refl′ _) (refl′ _) h0 (gives (look 1))) (gives (look 0)) quote⁺)
      (eq-different⁺ (gives (look 1)) (gives (look 0)) h0
        (split-pair⁺ (gives (look 1)) (call⁺ (weak there d) (look 6) (pair-val (look 2) (look 0)))))))
