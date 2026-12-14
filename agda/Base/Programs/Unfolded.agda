{-# OPTIONS --safe #-}

-- Proofs of the logic of trees with evaluation, built rule by rule, and
-- what the evaluation of each form of code comes to, proved in it.
--
-- Unfolding an atom of evaluation gives a disjunction of eleven ways of
-- evaluating; for code of a given form all but those of that form are
-- refuted by the equation of the code, its tag being another atom. Each
-- theorem here says so once, for every depth, environment, code and
-- value, so that it can be used at any.
module Base.Programs.Unfolded where

open import Data.Bool using (true; false; _∧_)
open import Data.Fin using (Fin)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F; 5F; 6F; 7F; 8F)
open import Data.Bool.ListAction using (any)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.Sum using (inj₁; inj₂)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ᴺ_)
open import Data.Unit using (⊤; tt)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (does)

open import Shared.Kernel.Definition as Definition using (arity; unfold)
open import Shared.Kernel.Equality as Equality using (_≟ᶠ_)
import Shared.Reflection.FirstOrder as FirstOrder
open import Shared.Kernel.Names as Names
open import Base.Programs.Passed as Passed using (does-so)
open import Shared.Kernel.Step as Step
open import Shared.Kernel.Substitution as Substitution using (instantiate-weaken; abstract-instantiate)
open import Shared.Kernel.Syntax as Syntax
open import Shared.Reflection.WithEvaluation as WithEvaluation using (allowedₑ; with-evaluation)

logicalₑ : ∀ r → FirstOrder.allowed r ≡ true → allowedₑ r ≡ true
logicalₑ (Assume _) _ = refl
logicalₑ (ImpI _ _) _ = refl
logicalₑ (ImpE _ _) _ = refl
logicalₑ (AndI _ _) _ = refl
logicalₑ (AndE1 _) _ = refl
logicalₑ (AndE2 _) _ = refl
logicalₑ (OrI1 _ _) _ = refl
logicalₑ (OrI2 _ _) _ = refl
logicalₑ (OrE _ _ _) _ = refl
logicalₑ (BotE _ _) _ = refl
logicalₑ (AllI _ _) _ = refl
logicalₑ (AllE _ _) _ = refl
logicalₑ (ExI _ _ _) _ = refl
logicalₑ (ExE _ _ _) _ = refl
logicalₑ (Refl _) _ = refl
logicalₑ (Subst _ _ _) _ = refl
logicalₑ (PairInj1 _) _ = refl
logicalₑ (PairInj2 _) _ = refl
logicalₑ (Clash _) _ = refl
logicalₑ (EqDec _ _) _ = refl
logicalₑ (Induct _ _ _) _ = refl
logicalₑ (Fold _ _ _) ()
logicalₑ (Unfold _) ()
logicalₑ (EvalRun _ _ _) ()
logicalₑ (Cited _ _) _ = refl

open import Shared.Reflection.Derivations allowedₑ logicalₑ public

private
  variable
    Γ : List (Fm 0)
    p q r : Fm 0
    s t : Tm 0

  self : (p : Fm 0) → does (p ≟ᶠ p) ≡ true
  self p = does-so (p ≟ᶠ p) refl

-- The rules of a predicate, and of running a program.

unfoldₑ : ∀ {π args} → Γ ⊩ Atomic π args → length args ≡ arity π → Γ ⊩ unfold π args
unfoldₑ {π = π} {args} (proved d g f a w) l = proved (proof (Unfold d)) g f acc w
  where
    acc : check (proof (Unfold d)) ≡ just (g ⊦ unfold π args)
    acc rewrite a | does-so (length args ≟ᴺ arity π) l = refl

foldₑ : ∀ args → length args ≡ 4 → Γ ⊩ unfold Evaluates args → Γ ⊩ Atomic Evaluates args
foldₑ args l (proved d g f a w) = proved (proof (Fold Evaluates args d)) g f acc w
  where
    acc : check (proof (Fold Evaluates args d)) ≡ just (g ⊦ Atomic Evaluates args)
    acc rewrite a | does-so (length args ≟ᴺ 4) l | self (unfold Evaluates args) = refl

-- Equality.

≡sym : Γ ⊩ Equal s t → Γ ⊩ Equal t s
≡sym {s = s} {t = t} e =
  conv (cong (Equal t) (instantiate-weaken t s))
    (≡-subst (Equal (var (bound 0F)) (weaken s)) e (conv (cong (Equal s) (sym (instantiate-weaken s s))) (refl′ s)))

infixl 6 _·_

_·_ : ∀ {S} → Γ ⊩ All S → ∀ t → Γ ⊩ instantiate t S
_·_ = allE

-- Generalising and eliminating an existential with a name given, its
-- freshness told by computing.

private
  unmentioned : ∀ x (g : List (Fm 0)) → any (mentions x) g ≡ false → ∀ {h} → h ∈ g → mentions x h ≡ false
  unmentioned x (h ∷ g) none (here refl) with mentions x h
  ... | false = refl
  unmentioned x (h ∷ g) none (there m) with mentions x h
  ... | false = unmentioned x g none m

  twice : Γ ++ Γ ⊆ Γ
  twice {Γ = Γ} m with ∈-++⁻ Γ m
  ... | inj₁ m′ = m′
  ... | inj₂ m′ = m′

for-all : ∀ x S → mentions x S ≡ false → any (mentions x) Γ ≡ false → Γ ⊩ instantiate (var (free x)) S → Γ ⊩ All S
for-all {Γ = Γ} x S unbound none d =
  conv (cong All (abstract-instantiate x S unbound)) (allI-at x d (unmentioned x Γ none))

for-some :
  ∀ x {S} → Γ ⊩ Ex S → instantiate (var (free x)) S ∷ Γ ⊩ r
  → mentions x S ≡ false → mentions x r ≡ false → any (mentions x) Γ ≡ false → Γ ⊩ r
for-some {Γ = Γ} x d e unbound not-concluded none =
  weak twice (exE-at x d e unbound not-concluded (unmentioned x Γ none))

-- The same, the proof last.
ex : ∀ x {S} → Γ ⊩ Ex S → mentions x S ≡ false → mentions x r ≡ false → any (mentions x) Γ ≡ false
  → instantiate (var (free x)) S ∷ Γ ⊩ r → Γ ⊩ r
ex x d u c n e = for-some x d e u c n

all : ∀ x {S} → mentions x S ≡ false → any (mentions x) Γ ≡ false → Γ ⊩ instantiate (var (free x)) S → Γ ⊩ All S
all x {S} u n d = for-all x S u n d

-- A proof from one hypothesis, among more.
alone : p ∷ [] ⊩ r → p ∷ Γ ⊩ r
alone = weak λ { (here e) → here e ; (there ()) }

h0 : p ∷ Γ ⊩ p
h0 = hyp (here refl)

h1 : q ∷ p ∷ Γ ⊩ p
h1 = hyp (there (here refl))

h2 : ∀ {a} → q ∷ a ∷ p ∷ Γ ⊩ p
h2 = hyp (there (there (here refl)))

h3 : ∀ {a b} → q ∷ a ∷ b ∷ p ∷ Γ ⊩ p
h3 = hyp (there (there (there (here refl))))

# : ∀ {n} → Fin n → Tm n
# i = var (bound i)

‵_ : ∀ {n} → Name → Tm n
‵ x = var (free x)

All³ : Fm 3 → Fm 0
All³ p = All (All (All p))

All⁴ : Fm 4 → Fm 0
All⁴ p = All³ (All p)

All⁵ : Fm 5 → Fm 0
All⁵ p = All⁴ (All p)

All⁶ : Fm 6 → Fm 0
All⁶ p = All⁵ (All p)

All⁷ : Fm 7 → Fm 0
All⁷ p = All⁶ (All p)

-- Code that splits.

Split-inv : Fm 0
Split-inv = All⁶ (Imp (Eval (# 5F) (# 4F) (CSplit (# 3F) (# 2F) (# 1F)) (# 0F)) (Or pair′ atom′))
  where
    pair′ : Fm 6
    pair′ = Ex (Ex (And (Eval (# 7F) (# 6F) (# 5F) (# 1F ∙ # 0F)) (Eval (# 7F) (# 1F ∙ # 0F ∙ # 6F) (# 4F) (# 2F))))

    atom′ : Fm 6
    atom′ =
      Ex (And (Eval (# 6F) (# 5F) (# 4F) (# 0F)) (And (instantiateWith (# 0F) notPair) (Eval (# 6F) (# 5F) (# 2F) (# 1F))))

-- An evaluation, its depth, environment, code and value each replaced by
-- one equal to it.

private
  w : Tm 0 → Tm 1
  w = weaken

  iw : ∀ t u → sub (at t) (w u) ≡ u
  iw = instantiate-weaken

  at-k : ∀ t r c v → instantiate t (Eval (var (bound 0F)) (w r) (w c) (w v)) ≡ Eval t r c v
  at-k t r c v rewrite iw t r | iw t c | iw t v = refl

  at-r : ∀ t k c v → instantiate t (Eval (w k) (var (bound 0F)) (w c) (w v)) ≡ Eval k t c v
  at-r t k c v rewrite iw t k | iw t c | iw t v = refl

  at-c : ∀ t k r v → instantiate t (Eval (w k) (w r) (var (bound 0F)) (w v)) ≡ Eval k r t v
  at-c t k r v rewrite iw t k | iw t r | iw t v = refl

  at-v : ∀ t k r c → instantiate t (Eval (w k) (w r) (w c) (var (bound 0F))) ≡ Eval k r c t
  at-v t k r c rewrite iw t k | iw t r | iw t c = refl

  moved : ∀ (M : Fm 1) {s t a b} → instantiate s M ≡ a → instantiate t M ≡ b → Γ ⊩ Equal s t → Γ ⊩ a → Γ ⊩ b
  moved M refl refl e d = ≡-subst M e d

eval-eq :
  ∀ {k r c v k′ r′ c′ v′} → Γ ⊩ Equal k′ k → Γ ⊩ Equal r′ r → Γ ⊩ Equal c′ c → Γ ⊩ Equal v′ v
  → Γ ⊩ Eval k′ r′ c′ v′ → Γ ⊩ Eval k r c v
eval-eq {k = k} {r} {c} {v} {k′} {r′} {c′} {v′} ek er ec ev d =
  moved (Eval (w k) (w r) (w c) (var (bound 0F))) (at-v v′ k r c) (at-v v k r c) ev
    (moved (Eval (w k) (w r) (var (bound 0F)) (w v′)) (at-c c′ k r v′) (at-c c k r v′) ec
      (moved (Eval (w k) (var (bound 0F)) (w c′) (w v′)) (at-r r′ k c′ v′) (at-r r k c′ v′) er
        (moved (Eval (var (bound 0F)) (w r′) (w c′) (w v′)) (at-k k′ r′ c′ v′) (at-k k r′ c′ v′) ek d)))

-- Equal right halves make equal pairs.
right : ∀ a {c d} → Γ ⊩ Equal c d → Γ ⊩ Equal (a ∙ c) (a ∙ d)
right a {c} {d} e = moved (Equal (w (a ∙ c)) (w a ∙ var (bound 0F))) at-c′ at-d e (refl′ (a ∙ c))
  where
    at-c′ : instantiate c (Equal (w (a ∙ c)) (w a ∙ var (bound 0F))) ≡ Equal (a ∙ c) (a ∙ c)
    at-c′ rewrite iw c (a ∙ c) | iw c a = refl

    at-d : instantiate d (Equal (w (a ∙ c)) (w a ∙ var (bound 0F))) ≡ Equal (a ∙ c) (a ∙ d)
    at-d rewrite iw d (a ∙ c) | iw d a = refl

-- Equal left halves make equal pairs.
left : ∀ {a b} c → Γ ⊩ Equal a b → Γ ⊩ Equal (a ∙ c) (b ∙ c)
left {a = a} {b} c e = moved (Equal (w (a ∙ c)) (var (bound 0F) ∙ w c)) at-a at-b e (refl′ (a ∙ c))
  where
    at-a : instantiate a (Equal (w (a ∙ c)) (var (bound 0F) ∙ w c)) ≡ Equal (a ∙ c) (a ∙ c)
    at-a rewrite iw a (a ∙ c) | iw a c = refl

    at-b : instantiate b (Equal (w (a ∙ c)) (var (bound 0F) ∙ w c)) ≡ Equal (a ∙ c) (b ∙ c)
    at-b rewrite iw b (a ∙ c) | iw b c = refl

≡trans : ∀ {a b c} → Γ ⊩ Equal a b → Γ ⊩ Equal b c → Γ ⊩ Equal a c
≡trans {a = a} {b} {c} e e′ = moved (Equal (w a) (var (bound 0F))) at-b′ at-c′ e′ e
  where
    at-b′ : instantiate b (Equal (w a) (var (bound 0F))) ≡ Equal a b
    at-b′ rewrite iw b a = refl

    at-c′ : instantiate c (Equal (w a) (var (bound 0F))) ≡ Equal a c
    at-c′ rewrite iw c a = refl

-- Parts of a conjunction.

∧₀ : Γ ⊩ And p q → Γ ⊩ p
∧₀ = andE1

∧₁ : ∀ {a} → Γ ⊩ And p (And q a) → Γ ⊩ q
∧₁ d = andE1 (andE2 d)

∧₂ : ∀ {a b} → Γ ⊩ And p (And q (And a b)) → Γ ⊩ a
∧₂ d = andE1 (andE2 (andE2 d))

∧₃ : ∀ {a b c} → Γ ⊩ And p (And q (And a (And b c))) → Γ ⊩ b
∧₃ d = andE1 (andE2 (andE2 (andE2 d)))

-- After the four equations.
∧₄ : ∀ {a b c} → Γ ⊩ And p (And q (And a (And b c))) → Γ ⊩ c
∧₄ d = andE2 (andE2 (andE2 (andE2 d)))

-- The code is not of that form: its tag is another atom.
other : ∀ {a b c d e f} → Γ ⊩ And p (And q (And (Equal (atom a ∙ b) (atom c ∙ d)) e)) → clashing (atom a) (atom c) ≡ true → Γ ⊩ f
other d differ = botE (clash (pairInj1 (∧₂ d)) differ)

-- Names for what is quantified, and for what an unfolding gives.
o₀ o₁ o₂ o₃ o₄ o₅ o₆ : Name
o₀ = slot 0
o₁ = slot 1
o₂ = slot 2
o₃ = slot 3
o₄ = slot 4
o₅ = slot 5
o₆ = slot 6

i₀ i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈ : Name
i₀ = slot 10
i₁ = slot 11
i₂ = slot 12
i₃ = slot 13
i₄ = slot 14
i₅ = slot 15
i₆ = slot 16
i₇ = slot 17
i₈ = slot 18

split-inv : [] ⊩ Split-inv
split-inv =
  all o₀ refl refl (all o₁ refl refl (all o₂ refl refl (all o₃ refl refl (all o₄ refl refl (all o₅ refl refl (impI
    (orE (unfoldₑ h0 refl)
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (other h0 refl)))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (other h0 refl)))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (other h0 refl)))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (other h0 refl))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (other h0 refl)))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (other h0 refl))))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (other h0 refl))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (orI1 (exI _ (‵ i₅) (exI _ (‵ i₆) (andI
            (eval-eq (≡sym (∧₀ h0)) (≡sym (∧₁ h0)) (≡sym (pairInj1 (pairInj2 (∧₂ h0)))) (refl′ _) (andE1 (∧₄ h0)))
            (eval-eq (≡sym (∧₀ h0)) (right (‵ i₅) (right (‵ i₆) (≡sym (∧₁ h0))))
              (≡sym (pairInj1 (pairInj2 (pairInj2 (∧₂ h0))))) (≡sym (∧₃ h0)) (andE2 (∧₄ h0))))))))))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl
          (orI2 (exI _ (‵ i₅) (andI
            (eval-eq (≡sym (∧₀ h0)) (≡sym (∧₁ h0)) (≡sym (pairInj1 (pairInj2 (∧₂ h0)))) (refl′ _) (andE1 (∧₄ h0)))
            (andI (andE1 (andE2 (∧₄ h0)))
              (eval-eq (≡sym (∧₀ h0)) (≡sym (∧₁ h0)) (≡sym (pairInj1 (pairInj2 (pairInj2 (pairInj2 (∧₂ h0))))))
                (≡sym (∧₃ h0)) (andE2 (andE2 (∧₄ h0))))))))))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (other h0 refl))))))))))
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (ex i₈ h0 refl refl refl (other h0 refl)))))))))))))))))))))))))))

-- Code that compares.

Eq-inv : Fm 0
Eq-inv = All⁷ (Imp (Eval (# 6F) (# 5F) (CEq (# 4F) (# 3F) (# 2F) (# 1F)) (# 0F)) (Or same′ different′))
  where
    same′ : Fm 7
    same′ = Ex (And (Eval (# 7F) (# 6F) (# 5F) (# 0F)) (And (Eval (# 7F) (# 6F) (# 4F) (# 0F)) (Eval (# 7F) (# 6F) (# 3F) (# 1F))))

    different′ : Fm 7
    different′ =
      Ex (Ex (And (Eval (# 8F) (# 7F) (# 6F) (# 1F)) (And (Eval (# 8F) (# 7F) (# 5F) (# 0F))
        (And (Imp (Equal (# 1F) (# 0F)) Bot) (Eval (# 8F) (# 7F) (# 3F) (# 2F))))))

eq-inv : [] ⊩ Eq-inv
eq-inv =
  all o₀ refl refl (all o₁ refl refl (all o₂ refl refl (all o₃ refl refl (all o₄ refl refl (all o₅ refl refl
  (all o₆ refl refl (impI
    (orE (unfoldₑ h0 refl)
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (other h0 refl)))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (other h0 refl)))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (other h0 refl)))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (other h0 refl))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (other h0 refl)))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (other h0 refl))))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (other h0 refl))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (other h0 refl))))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (other h0 refl)))))))))
    (orE h0
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (orI1 (exI _ (‵ i₆) (andI
            (eval-eq (≡sym (∧₀ h0)) (≡sym (∧₁ h0)) (≡sym (pairInj1 (pairInj2 (∧₂ h0)))) (refl′ _) (andE1 (∧₄ h0)))
            (andI
              (eval-eq (≡sym (∧₀ h0)) (≡sym (∧₁ h0)) (≡sym (pairInj1 (pairInj2 (pairInj2 (∧₂ h0)))))
                (refl′ _) (andE1 (andE2 (∧₄ h0))))
              (eval-eq (≡sym (∧₀ h0)) (≡sym (∧₁ h0)) (≡sym (pairInj1 (pairInj2 (pairInj2 (pairInj2 (∧₂ h0))))))
                (≡sym (∧₃ h0)) (andE2 (andE2 (∧₄ h0)))))))))))))))))
      (alone (ex i₀ h0 refl refl refl (ex i₁ h0 refl refl refl (ex i₂ h0 refl refl refl (ex i₃ h0 refl refl refl
        (ex i₄ h0 refl refl refl (ex i₅ h0 refl refl refl (ex i₆ h0 refl refl refl (ex i₇ h0 refl refl refl
          (ex i₈ h0 refl refl refl
          (orI2 (exI _ (‵ i₆) (exI _ (‵ i₇) (andI
            (eval-eq (≡sym (∧₀ h0)) (≡sym (∧₁ h0)) (≡sym (pairInj1 (pairInj2 (∧₂ h0)))) (refl′ _) (andE1 (∧₄ h0)))
            (andI
              (eval-eq (≡sym (∧₀ h0)) (≡sym (∧₁ h0)) (≡sym (pairInj1 (pairInj2 (pairInj2 (∧₂ h0)))))
                (refl′ _) (andE1 (andE2 (∧₄ h0))))
              (andI (andE1 (andE2 (andE2 (∧₄ h0))))
                (eval-eq (≡sym (∧₀ h0)) (≡sym (∧₁ h0))
                  (≡sym (pairInj1 (pairInj2 (pairInj2 (pairInj2 (pairInj2 (∧₂ h0)))))))
                  (≡sym (∧₃ h0)) (andE2 (andE2 (andE2 (∧₄ h0))))))))))))))))))))))))))))))))))))))

