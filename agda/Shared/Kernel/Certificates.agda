{-# OPTIONS --safe #-}

module Shared.Kernel.Certificates where

open import Data.Bool using (true; false)
open import Data.Bool.ListAction using (any)
open import Data.List using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using ([]; _∷_) renaming (All to Every)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ᴺ_)
open import Data.Product using (_,_)
open import Data.String.Properties using () renaming (_≟_ to _≟ˢ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)

open import Base.Programs.Passed using (does-so)
open import Shared.Kernel.Definition using (arity; unfold)
open import Shared.Kernel.Equality using (_≟ᶠ_)
open import Shared.Kernel.Names using (_≟ⁿ_)
open import Shared.Kernel.Rules
open import Shared.Kernel.Step
open import Shared.Kernel.Syntax

private
  variable
    n : ℕ
    m : Logic
    g : Hyps
    p : Fm 0

  fails : ∀ {P : Set} (d : Dec P) → ¬ P → does d ≡ false
  fails (no _) _ = refl
  fails (yes a) f with () ← f a

  absentᵗ : ∀ x (t : Tm n) → Freshᵗ x t → mentionsᵗ x t ≡ false
  absentᵗ x (atom _) _ = refl
  absentᵗ x (l ∙ r) (a , b) rewrite absentᵗ x l a | absentᵗ x r b = refl
  absentᵗ x (var (bound _)) _ = refl
  absentᵗ x (var (free y)) f = fails (y ≟ⁿ x) f

  absentˢ : ∀ x (ts : List (Tm n)) → Freshˢ x ts → mentionsˢ x ts ≡ false
  absentˢ x [] _ = refl
  absentˢ x (t ∷ ts) (a , b) rewrite absentᵗ x t a | absentˢ x ts b = refl

  absent : ∀ x (q : Fm n) → Fresh x q → mentions x q ≡ false
  absent x (Equal s t) (a , b) rewrite absentᵗ x s a | absentᵗ x t b = refl
  absent x (Atomic _ ts) f = absentˢ x ts f
  absent x Bot _ = refl
  absent x (And q r) (a , b) rewrite absent x q a | absent x r b = refl
  absent x (Or q r) (a , b) rewrite absent x q a | absent x r b = refl
  absent x (Imp q r) (a , b) rewrite absent x q a | absent x r b = refl
  absent x (All q) f = absent x q f
  absent x (Ex q) f = absent x q f

  absent-all : ∀ x → Every (Fresh x) g → any (mentions x) g ≡ false
  absent-all x [] = refl
  absent-all x (_∷_ {x = q} f fs) rewrite absent x q f | absent-all x fs = refl

  same : (q : Fm 0) → does (q ≟ᶠ q) ≡ true
  same q = does-so (q ≟ᶠ q) refl

  differs : ∀ {s t} → Clashes s t → clashing s t ≡ true
  differs (atoms {s} {t} ne) rewrite fails (s ≟ˢ t) ne = refl
  differs atomPair = refl
  differs pairAtom = refl

certificate : g ⊢[ m ] p → ProofFor m
certificate (assume q) = proof (Assume q)
certificate (impI q d) = proof (ImpI q (certificate d))
certificate (impE d e) = proof (ImpE (certificate d) (certificate e))
certificate (andI d e) = proof (AndI (certificate d) (certificate e))
certificate (andE1 d) = proof (AndE1 (certificate d))
certificate (andE2 d) = proof (AndE2 (certificate d))
certificate (orI1 d q) = proof (OrI1 (certificate d) q)
certificate (orI2 q d) = proof (OrI2 q (certificate d))
certificate (orE d e f) = proof (OrE (certificate d) (certificate e) (certificate f))
certificate (botE q d) = proof (BotE q (certificate d))
certificate (allI x _ d) = proof (AllI x (certificate d))
certificate (allE t d) = proof (AllE t (certificate d))
certificate (exI q t d) = proof (ExI q t (certificate d))
certificate (exE x d e _ _ _) = proof (ExE x (certificate d) (certificate e))
certificate (refl′ t) = proof (Refl t)
certificate (subst′ q d e) = proof (Subst q (certificate d) (certificate e))
certificate (pairInj1 d) = proof (PairInj1 (certificate d))
certificate (pairInj2 d) = proof (PairInj2 (certificate d))
certificate (clash d _) = proof (Clash (certificate d))
certificate (eqDec s t) = proof (EqDec s t)
certificate (induct q d e) = proof (Induct q (certificate d) (certificate e))
certificate (fold q ts _ d) = proof (Fold q ts (certificate d))
certificate (unfold′ d _) = proof (Unfold (certificate d))
certificate (evalRun k r c _) = proof (EvalRun k r c)
certificate markov = MarkovNil

accepted : (d : g ⊢[ m ] p) → replay (certificate d) ≡ just (g ⊦ p)
accepted (assume _) = refl
accepted (impI _ d) rewrite accepted d = refl
accepted (impE {p = q} d e) rewrite accepted d | accepted e | same q = refl
accepted (andI d e) rewrite accepted d | accepted e = refl
accepted (andE1 d) rewrite accepted d = refl
accepted (andE2 d) rewrite accepted d = refl
accepted (orI1 d _) rewrite accepted d = refl
accepted (orI2 _ d) rewrite accepted d = refl
accepted (orE {r = r} d e f) rewrite accepted d | accepted e | accepted f | same r = refl
accepted (botE _ d) rewrite accepted d = refl
accepted (allI x fs d) rewrite accepted d | absent-all x fs = refl
accepted (allE _ d) rewrite accepted d = refl
accepted (exI q t d) rewrite accepted d | same (instantiate t q) = refl
accepted (exE {r = r} x {q} d e fq fr fs)
  rewrite accepted d | accepted e | absent x q fq | absent x r fr | absent-all x fs = refl
accepted (refl′ _) = refl
accepted (subst′ {s = s} q d e) rewrite accepted d | accepted e | same (instantiate s q) = refl
accepted (pairInj1 d) rewrite accepted d = refl
accepted (pairInj2 d) rewrite accepted d = refl
accepted (clash d c) rewrite accepted d | differs c = refl
accepted (eqDec _ _) = refl
accepted (induct q d e)
  rewrite accepted d | accepted e | same (All (Imp notPair q)) | same (forPairs q) = refl
accepted (fold q ts ar d)
  rewrite accepted d | does-so (length ts ≟ᴺ arity q) ar | same (unfold q ts) = refl
accepted (unfold′ {predicate = q} {args = ts} d ar)
  rewrite accepted d | does-so (length ts ≟ᴺ arity q) ar = refl
accepted (evalRun _ _ _ eq) rewrite eq = refl
accepted markov = refl
