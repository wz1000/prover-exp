{-# OPTIONS --safe #-}

module Shared.Kernel.Discharge where

open import Data.Bool using (true; false; if_then_else_; _∨_; _∧_)
open import Data.Bool.ListAction using (any)
open import Data.List using ([]; _∷_; length)
open import Data.Maybe using (Maybe; just; nothing; _>>=_)
open import Data.Nat using (ℕ)
open import Data.Nat.Properties using (_≟_)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Relation.Nullary using (yes; no; does)

open import Shared.Kernel.Assumptions using (module Hypotheses)
open import Shared.Kernel.Bundle hiding (exact)
open import Shared.Kernel.Definition using (arity; unfold)
open import Shared.Kernel.Equality using (_≟ᶠ_)
open import Shared.Kernel.Rules
open import Shared.Kernel.Step
open Partial
open import Shared.Kernel.Syntax

private
  module C = Cached withoutMP
  variable
    g h : Hyps
    p : Fm 0
    u v : Maybe Sequent

module _ (a : Fm 0) (key : ℕ) where
  grant : Bundle → Maybe Sequent
  grant (bundle es d) =
    C.given (C.all (extend key (just ([] ⊦ a)) (λ _ → nothing)) es) d

  discharge : Bundle → Bundle
  discharge (bundle es d) = bundle ((key , apply (Assume a)) ∷ es) (apply (ImpI a d))

discharge-result : Fm 0 → Maybe Sequent → Maybe Sequent
discharge-result a s = (ImpI a <$> s) >>= step

module _ (a : Fm 0) (closed : ∀ x → mentions x a ≡ false) where
  private
    open Hypotheses a

    occurs : ∀ x → Inserts h g → any (mentions x) h ≡ any (mentions x) g
    occurs x empty = refl
    occurs x (keep {p = r} i) = cong (mentions x r ∨_) (occurs x i)
    occurs x (extra i) rewrite closed x = occurs x i

    infix 3 _~_
    data _~_ : Maybe Sequent → Maybe Sequent → Set where
      refused : nothing ~ nothing
      proved : Inserts h g → just (g ⊦ p) ~ just (h ⊦ p)

    same : ∀ s → s ~ s
    same nothing = refused
    same (just (g ⊦ p)) = proved (copies g)
      where
        copies : ∀ g → Inserts g g
        copies [] = empty
        copies (_ ∷ g) = keep (copies g)

    accept : ∀ b → Inserts h g →
      (if b then just (g ⊦ p) else nothing) ~ (if b then just (h ⊦ p) else nothing)
    accept true i = proved i
    accept false _ = refused

    reject : ∀ {b c} → c ≡ b → Inserts h g →
      (if b then nothing else just (g ⊦ p)) ~ (if c then nothing else just (h ⊦ p))
    reject {b = true} refl _ = refused
    reject {b = false} refl i = proved i

    data Hit : Maybe Sequent → Maybe Sequent → Set where
      left : ∀ {s} → Hit (just s) v
      right : ∀ {s} → Hit u (just s)

    compare : (Hit u v → u ~ v) → u ~ v
    compare {just _} ok = ok left
    compare {nothing} {just _} ok = ok right
    compare {nothing} {nothing} _ = refused

    one : ∀ (f : Sequent → Rule Sequent) → u ~ v →
          (∀ {g h} r → Inserts h g → let x = step (f (g ⊦ r)); y = step (f (h ⊦ r))
                                    in Hit x y → x ~ y) →
          ((f <$> u) >>= step) ~ ((f <$> v) >>= step)
    one f refused _ = refused
    one f (proved i) ok = compare (ok _ i)

    two : ∀ {w z} (f : Sequent → Sequent → Rule Sequent) → u ~ v → w ~ z →
          (∀ {g h j k} r s → Inserts h g → Inserts k j →
            let x = step (f (g ⊦ r) (j ⊦ s)); y = step (f (h ⊦ r) (k ⊦ s))
            in Hit x y → x ~ y) →
          ((f <$> u <*> w) >>= step) ~ ((f <$> v <*> z) >>= step)
    two f refused _ _ = refused
    two f (proved _) refused _ = refused
    two f (proved i) (proved j) ok = compare (ok _ _ i j)

    three : ∀ {w z l r} → u ~ v → w ~ z → l ~ r →
            ((OrE <$> u <*> w <*> l) >>= step) ~ ((OrE <$> v <*> z <*> r) >>= step)
    three refused _ _ = refused
    three (proved _) refused _ = refused
    three (proved _) (proved _) refused = refused
    three (proved {p = Or p q} i) (proved {p = r} j) (proved {p = s} k) =
      accept (does (r ≟ᶠ s)) (join i (join (remove p j) (remove q k)))
    three (proved {p = Equal _ _} _) (proved _) (proved _) = refused
    three (proved {p = Atomic _ _} _) (proved _) (proved _) = refused
    three (proved {p = Imp _ _} _) (proved _) (proved _) = refused
    three (proved {p = And _ _} _) (proved _) (proved _) = refused
    three (proved {p = All _} _) (proved _) (proved _) = refused
    three (proved {p = Ex _} _) (proved _) (proved _) = refused
    three (proved {p = Bot} _) (proved _) (proved _) = refused

    record Agree (t b : Table Sequent) : Set where
      constructor agree
      field lookup : ∀ n → t n ~ b n
    open Agree

    body : ∀ {t b} → Agree t b → ∀ d → C.given t d ~ C.given b d
    body t (cite n) = lookup t n
    body t mp = refused
    body t (apply (Assume p)) = proved (keep empty)
    body t (apply (ImpI p d)) = one (ImpI p) (body t d) λ _ i _ → proved (remove p i)
    body t (apply (ImpE d e)) = two ImpE (body t d) (body t e) λ where
      (Imp p q) r i j _ → accept (does (r ≟ᶠ p)) (join i j)
    body t (apply (AndI d e)) = two AndI (body t d) (body t e) λ _ _ i j _ → proved (join i j)
    body t (apply (AndE1 d)) = one AndE1 (body t d) λ where
      (And _ _) i _ → proved i
    body t (apply (AndE2 d)) = one AndE2 (body t d) λ where
      (And _ _) i _ → proved i
    body t (apply (OrI1 d q)) = one (λ z → OrI1 z q) (body t d) λ _ i _ → proved i
    body t (apply (OrI2 p d)) = one (OrI2 p) (body t d) λ _ i _ → proved i
    body t (apply (OrE d e f)) = three (body t d) (body t e) (body t f)
    body t (apply (BotE p d)) = one (BotE p) (body t d) λ where
      Bot i _ → proved i
    body t (apply (AllI x d)) = one (AllI x) (body t d) λ where
      r i _ → reject (occurs x i) i
    body t (apply (AllE s d)) = one (AllE s) (body t d) λ where
      (All _) i _ → proved i
    body t (apply (ExI q s d)) = one (ExI q s) (body t d) λ r i _ →
      accept (does (r ≟ᶠ instantiate s q)) i
    body t (apply (ExE x d e)) = two (ExE x) (body t d) (body t e) λ where
      (Ex q) r i j _ →
        let rest = remove (instantiate (var (free x)) q) j in
        reject (cong (λ b → mentions x q ∨ mentions x r ∨ b) (occurs x rest)) (join i rest)
    body t (apply (Refl s)) = proved empty
    body t (apply (Subst q d e)) = two (Subst q) (body t d) (body t e) λ where
      (Equal s _) r i j _ → accept (does (r ≟ᶠ instantiate s q)) (join i j)
    body t (apply (PairInj1 d)) = one PairInj1 (body t d) λ where
      (Equal (_ ∙ _) (_ ∙ _)) i _ → proved i
    body t (apply (PairInj2 d)) = one PairInj2 (body t d) λ where
      (Equal (_ ∙ _) (_ ∙ _)) i _ → proved i
    body t (apply (Clash d)) = one Clash (body t d) λ where
      (Equal s u) i _ → accept (clashing s u) i
    body t (apply (EqDec s r)) = proved empty
    body t (apply (Induct q d e)) = two (Induct q) (body t d) (body t e) λ r s i j _ →
      accept (does (r ≟ᶠ All (Imp notPair q)) ∧ does (s ≟ᶠ forPairs q)) (join i j)
    body t (apply (Fold q ts d)) = one (Fold q ts) (body t d) λ r i _ →
      accept (does (length ts ≟ arity q) ∧ does (r ≟ᶠ unfold q ts)) i
    body t (apply (Unfold d)) = one Unfold (body t d) λ where
      (Atomic q ts) i _ → accept (does (length ts ≟ arity q)) i
    body t (apply (EvalRun n env code)) = same (step (EvalRun n env code))
    body t (apply (Cited n d)) = one (Cited n) (body t d) λ _ i _ → proved i

    push : ∀ {t b} → Agree t b → ∀ n → u ~ v → Agree (extend n u t) (extend n v b)
    lookup (push t n e) k with n ≟ k
    ... | yes _ = e
    ... | no _ = lookup t k

    entries : ∀ {t b} → Agree t b → ∀ es → Agree (C.all t es) (C.all b es)
    entries t [] = t
    entries t ((n , d) ∷ es) = entries (push t n (body t d)) es

    final : u ~ v → discharge-result a u ≡ discharge-result a v
    final refused = refl
    final (proved i) rewrite cancel i = refl

  exact : ∀ key b → checkBundle withoutMP (discharge a key b) ≡ discharge-result a (grant a key b)
  exact key (bundle es d) = sym (final (body (entries initial es) d))
    where
      initial = push (agree (λ _ → refused)) key (proved (extra empty))

  conditional : ∀ key b → grant a key b ≡ just ([] ⊦ p) →
                checkBundle withoutMP (discharge a key b) ≡ just ([] ⊦ Imp a p)
  conditional key b ok = trans (exact key b) (cong (discharge-result a) ok)

necessary : ∀ a key →
  (∀ b → checkBundle withoutMP (discharge a key b) ≡ discharge-result a (grant a key b)) →
  ∀ x → mentions x a ≡ false
necessary a key law x with law (bundle [] (apply (AllI x (cite key))))
... | test with key ≟ key
...   | no bad with () ← bad refl
...   | yes _ with mentions x a
...     | false = refl
...     | true with () ← test
