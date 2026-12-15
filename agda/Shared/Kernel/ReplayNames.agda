{-# OPTIONS --safe #-}

module Shared.Kernel.ReplayNames where

open import Data.Bool using (Bool; true; false; _∨_; _∧_; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; length; map; _++_)
open import Data.List.Properties using (map-++)
open import Data.Maybe using (Maybe; nothing; just; _>>=_)
open import Data.Nat using (ℕ; suc)
open import Data.Nat.Properties using (_≟_)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂)
open import Relation.Nullary using (does; yes; no)

open import Shared.Kernel.Bundle
open import Shared.Kernel.Definition using (arity; unfold)
open import Shared.Kernel.Equality using (_≟ᶠ_)
open import Shared.Kernel.Names
open import Shared.Kernel.Parameters
open import Shared.Kernel.Renaming
open import Shared.Kernel.Rules using (Logic; withoutMP; withMP; delete; forPairs)
open import Shared.Kernel.Step
open Partial
open import Shared.Kernel.Syntax
open import Shared.Evaluation.Evaluator using (eval)

private
  variable
    n : ℕ

module Replay (f : Name → Name) (inj : ∀ {x y} → f x ≡ f y → x ≡ y) where
  open Rename f inj

  sequent : Sequent → Sequent
  sequent (g ⊦ p) = context g ⊦ form p

  private
    data Stage : Set where
      source checked : Stage

    Input : Stage → Set
    Input source = Body
    Input checked = Sequent

    mutual
      translate : ∀ i → Input i → Input i
      translate source (apply r) = apply (translate-rule source r)
      translate source (cite i) = cite i
      translate source mp = mp
      translate checked s = sequent s

      translate-rule : ∀ i → Rule (Input i) → Rule (Input i)
      translate-rule i (Assume p) = Assume (form p)
      translate-rule i (ImpI p a) = ImpI (form p) (translate i a)
      translate-rule i (ImpE a b) = ImpE (translate i a) (translate i b)
      translate-rule i (AndI a b) = AndI (translate i a) (translate i b)
      translate-rule i (AndE1 a) = AndE1 (translate i a)
      translate-rule i (AndE2 a) = AndE2 (translate i a)
      translate-rule i (OrI1 a q) = OrI1 (translate i a) (form q)
      translate-rule i (OrI2 p a) = OrI2 (form p) (translate i a)
      translate-rule i (OrE a b c) = OrE (translate i a) (translate i b) (translate i c)
      translate-rule i (BotE p a) = BotE (form p) (translate i a)
      translate-rule i (AllI x a) = AllI (f x) (translate i a)
      translate-rule i (AllE t a) = AllE (term t) (translate i a)
      translate-rule i (ExI q t a) = ExI (form q) (term t) (translate i a)
      translate-rule i (ExE x a b) = ExE (f x) (translate i a) (translate i b)
      translate-rule i (Refl t) = Refl (term t)
      translate-rule i (Subst q a b) = Subst (form q) (translate i a) (translate i b)
      translate-rule i (PairInj1 a) = PairInj1 (translate i a)
      translate-rule i (PairInj2 a) = PairInj2 (translate i a)
      translate-rule i (Clash a) = Clash (translate i a)
      translate-rule i (EqDec s t) = EqDec (term s) (term t)
      translate-rule i (Induct q a b) = Induct (form q) (translate i a) (translate i b)
      translate-rule i (Fold p ts a) = Fold p (subs ρ ts) (translate i a)
      translate-rule i (Unfold a) = Unfold (translate i a)
      translate-rule i (EvalRun k env c) = EvalRun k env c
      translate-rule i (Cited k a) = Cited k (translate i a)

    rule = translate-rule checked
    arguments = translate-rule source

  body : Body → Body
  body = translate source

  rename : Bundle → Bundle
  rename (bundle es root) = bundle (map (λ (i , b) → i , body b) es) (body root)

  private
    same : ∀ (p q : Fm n) → does (form p ≟ᶠ form q) ≡ does (p ≟ᶠ q)
    same p q with form p ≟ᶠ form q | p ≟ᶠ q
    ... | yes _ | yes _ = refl
    ... | yes e | no ne = ⊥-elim (ne (reflects e))
    ... | no ne | yes e = ⊥-elim (ne (cong form e))
    ... | no _ | no _ = refl

    occursᵗ : ∀ x (t : Tm n) → mentionsᵗ (f x) (term t) ≡ mentionsᵗ x t
    occursᵗ x (atom _) = refl
    occursᵗ x (l ∙ r) = cong₂ _∨_ (occursᵗ x l) (occursᵗ x r)
    occursᵗ x (var (bound _)) = refl
    occursᵗ x (var (free y)) with f y ≟ⁿ f x | y ≟ⁿ x
    ... | yes _ | yes _ = refl
    ... | yes e | no ne = ⊥-elim (ne (inj e))
    ... | no ne | yes e = ⊥-elim (ne (cong f e))
    ... | no _ | no _ = refl

    occursˢ : ∀ x (ts : List (Tm n)) → mentionsˢ (f x) (subs ρ ts) ≡ mentionsˢ x ts
    occursˢ x [] = refl
    occursˢ x (t ∷ ts) = cong₂ _∨_ (occursᵗ x t) (occursˢ x ts)

    occurs : ∀ x (p : Fm n) → mentions (f x) (form p) ≡ mentions x p
    occurs x (Equal s t) = cong₂ _∨_ (occursᵗ x s) (occursᵗ x t)
    occurs x (Atomic _ ts) = occursˢ x ts
    occurs x Bot = refl
    occurs x (And p q) = cong₂ _∨_ (occurs x p) (occurs x q)
    occurs x (Or p q) = cong₂ _∨_ (occurs x p) (occurs x q)
    occurs x (Imp p q) = cong₂ _∨_ (occurs x p) (occurs x q)
    occurs x (All p) rewrite lifted p = occurs x p
    occurs x (Ex p) rewrite lifted p = occurs x p

    occurs-in : ∀ x g → any (mentions (f x)) (context g) ≡ any (mentions x) g
    occurs-in x [] = refl
    occurs-in x (p ∷ g) = cong₂ _∨_ (occurs x p) (occurs-in x g)

    distinct : ∀ s t → clashing (term s) (term t) ≡ clashing s t
    distinct (atom _) (atom _) = refl
    distinct (atom _) (_ ∙ _) = refl
    distinct (atom _) (var (free _)) = refl
    distinct (_ ∙ _) (atom _) = refl
    distinct (_ ∙ _) (_ ∙ _) = refl
    distinct (_ ∙ _) (var (free _)) = refl
    distinct (var (free _)) _ = refl

    accept : ∀ b s s′ → s′ ≡ sequent s →
      (if b then just s′ else nothing) ≡ (sequent <$> (if b then just s else nothing))
    accept true _ _ e = cong just e
    accept false _ _ _ = refl

    reject : ∀ b s s′ → s′ ≡ sequent s →
      (if b then nothing else just s′) ≡ (sequent <$> (if b then nothing else just s))
    reject true _ _ _ = refl
    reject false _ _ e = cong just e

    size : ∀ (ts : List (Tm 0)) → length (subs ρ ts) ≡ length ts
    size [] = refl
    size (_ ∷ ts) = cong suc (size ts)

    discharge : ∀ x q h → context (delete (instantiate (var (free x)) q) h) ≡
      delete (instantiate (var (free (f x))) (form q)) (context h)
    discharge x q h = trans (deletes _ h)
      (cong (λ p → delete p (context h)) (filling (var (free x)) q))

    base : ∀ q → form (All (Imp notPair q)) ≡ All (Imp notPair (form q))
    base q = cong All (lifted (Imp notPair q))

    -- Hit rules out premise shapes rejected on both sides.
    data Hit : Maybe Sequent → Maybe Sequent → Set where
      original : ∀ {a b} → Hit (just a) b
      renamed : ∀ {a b} → Hit a (just b)

    compare-results : ∀ a b → (Hit a b → b ≡ (sequent <$> a)) → b ≡ (sequent <$> a)
    compare-results (just _) _ ok = ok original
    compare-results nothing (just _) ok = ok renamed
    compare-results nothing nothing _ = refl

    hit-ok : ∀ r → Hit (step r) (step (rule r)) → step (rule r) ≡ (sequent <$> step r)
    hit-ok (Assume p) _ = refl
    hit-ok (ImpI p (g ⊦ q)) _ rewrite deletes p g = refl
    hit-ok (ImpE (g ⊦ Imp p q) (h ⊦ r)) _ rewrite same r p =
      accept _ _ _ (cong (_⊦ form q) (sym (map-++ form g h)))
    hit-ok (AndI (g ⊦ p) (h ⊦ q)) _ rewrite map-++ form g h = refl
    hit-ok (AndE1 (_ ⊦ And _ _)) _ = refl
    hit-ok (AndE2 (_ ⊦ And _ _)) _ = refl
    hit-ok (OrI1 a q) _ = refl
    hit-ok (OrI2 p a) _ = refl
    hit-ok (OrE (g ⊦ Or p q) (h ⊦ r) (k ⊦ s)) _ rewrite same r s =
      accept _ _ _ (cong (_⊦ form r) (sym joined))
      where
        joined : context (g ++ delete p h ++ delete q k)
          ≡ context g ++ delete (form p) (context h) ++ delete (form q) (context k)
        joined rewrite map-++ form g (delete p h ++ delete q k)
                     | map-++ form (delete p h) (delete q k) | deletes p h | deletes q k = refl
    hit-ok (BotE p (_ ⊦ Bot)) _ = refl
    hit-ok (AllI x (g ⊦ p)) _ rewrite occurs-in x g =
      reject _ _ _ (cong (context g ⊦_) (cong All
        (sym (trans (lifted (abstract′ x p)) (binding-commutes x p)))))
    hit-ok (AllE t (g ⊦ All q)) _ rewrite lifted q | filling t q = refl
    hit-ok (ExI q t (g ⊦ p)) _ rewrite sym (filling t q) | same p (instantiate t q) =
      accept _ _ _ (cong (context g ⊦_) (cong Ex (sym (lifted q))))
    hit-ok (ExE x (g ⊦ Ex q) (h ⊦ r)) _
      rewrite lifted q | sym (discharge x q h)
            | occurs x q | occurs x r | occurs-in x (delete (instantiate (var (free x)) q) h) =
      reject _ _ _ (cong (_⊦ form r) (sym (map-++ form g (delete (instantiate (var (free x)) q) h))))
    hit-ok (Refl t) _ = refl
    hit-ok (Subst q (g ⊦ Equal s t) (h ⊦ p)) _
      rewrite sym (filling s q) | same p (instantiate s q) =
      accept _ _ _ (cong₂ _⊦_ (sym (map-++ form g h)) (sym (filling t q)))
    hit-ok (PairInj1 (_ ⊦ Equal (_ ∙ _) (_ ∙ _))) _ = refl
    hit-ok (PairInj2 (_ ⊦ Equal (_ ∙ _) (_ ∙ _))) _ = refl
    hit-ok (PairInj1 (_ ⊦ Equal (var (free _)) _)) ()
    hit-ok (PairInj1 (_ ⊦ Equal (atom _) _)) ()
    hit-ok (PairInj1 (_ ⊦ Equal (_ ∙ _) (var (free _)))) ()
    hit-ok (PairInj1 (_ ⊦ Equal (_ ∙ _) (atom _))) ()
    hit-ok (PairInj2 (_ ⊦ Equal (var (free _)) _)) ()
    hit-ok (PairInj2 (_ ⊦ Equal (atom _) _)) ()
    hit-ok (PairInj2 (_ ⊦ Equal (_ ∙ _) (var (free _)))) ()
    hit-ok (PairInj2 (_ ⊦ Equal (_ ∙ _) (atom _))) ()
    hit-ok (Clash (_ ⊦ Equal s t)) _ rewrite distinct s t = accept _ _ _ refl
    hit-ok (EqDec s t) _ = refl
    hit-ok (Induct q (g ⊦ p) (h ⊦ r)) _
      rewrite sym (base q) | sym (pairs q)
            | same p (All (Imp notPair q)) | same r (forPairs q) =
      accept _ _ _ (cong₂ _⊦_ (sym (map-++ form g h)) (cong All (sym (lifted q))))
    hit-ok (Fold p ts (g ⊦ q)) _ rewrite size ts with length ts ≟ arity p in test
    ... | no _ rewrite cong does test = refl
    ... | yes ar rewrite cong does test | sym (unfold-sub ρ p ts ar)
                       | same q (unfold p ts) = accept _ _ _ refl
    hit-ok (Unfold (g ⊦ Atomic p ts)) _ rewrite size ts with length ts ≟ arity p in test
    ... | no _ rewrite cong does test = refl
    ... | yes ar rewrite cong does test | unfold-sub ρ p ts ar = refl
    hit-ok (EvalRun k env c) _ with eval k env c
    ... | nothing = refl
    ... | just (v , d)
      rewrite sub-embed (ρ {0}) (numeral d) | sub-embed (ρ {0}) env
            | sub-embed (ρ {0}) c | sub-embed (ρ {0}) v = refl
    hit-ok (Cited _ a) _ = refl

    step-ok : ∀ r → step (rule r) ≡ (sequent <$> step r)
    step-ok r = compare-results _ _ (hit-ok r)

    infix 3 _~_ _≈_
    data _~_ (a : Maybe Sequent) : Maybe Sequent → Set where
      matches : a ~ (sequent <$> a)

    data _≈_ (r : Maybe (Rule Sequent)) : Maybe (Rule Sequent) → Set where
      ready : r ≈ (rule <$> r)

    equal : ∀ {a b} → a ~ b → b ≡ (sequent <$> a)
    equal matches = refl

    one : (g h : Sequent → Rule Sequent)
        → (∀ a → h (sequent a) ≡ rule (g a))
        → ∀ {a a′} → a ~ a′ → (g <$> a) ≈ (h <$> a′)
    one g h law {nothing} matches = ready
    one g h law {just a} matches rewrite law a = ready

    two : (g h : Sequent → Sequent → Rule Sequent)
        → (∀ a b → h (sequent a) (sequent b) ≡ rule (g a b))
        → ∀ {a b a′ b′} → a ~ a′ → b ~ b′ → (g <$> a <*> b) ≈ (h <$> a′ <*> b′)
    two g h law {nothing} matches matches = ready
    two g h law {just a} {nothing} matches matches = ready
    two g h law {just a} {just b} matches matches rewrite law a b = ready

    three : ∀ {a b c a′ b′ c′} → a ~ a′ → b ~ b′ → c ~ c′ →
      (OrE <$> a <*> b <*> c) ≈ (OrE <$> a′ <*> b′ <*> c′)
    three {nothing} matches matches matches = ready
    three {just _} {nothing} matches matches matches = ready
    three {just _} {just _} {nothing} matches matches matches = ready
    three {just _} {just _} {just _} matches matches matches = ready

    apply-ok : ∀ {r r′} → r ≈ r′ → (r >>= step) ~ (r′ >>= step)
    apply-ok {nothing} ready = matches
    apply-ok {just r} ready rewrite step-ok r = matches

    record Agree (t u : Table Sequent) : Set where
      constructor agree
      field lookup : ∀ i → t i ~ u i
    open Agree

    mp-ok : ∀ m → (leaf m >>= replay) ~ (leaf m >>= replay)
    mp-ok withoutMP = matches
    mp-ok withMP = matches

  module _ (m : Logic) where
    private
      module C = Cached m

      mutual
        body-ok : ∀ {t u} → Agree t u → ∀ b → C.given t b ~ C.given u (body b)
        body-ok t (cite i) = lookup t i
        body-ok t mp = mp-ok m
        body-ok t (apply r) = apply-ok (children-ok t r)

        children-ok : ∀ {t u} → Agree t u → ∀ r → C.children t r ≈ C.children u (arguments r)
        children-ok tables (Assume p) = ready
        children-ok tables (ImpI p a) =
          one (ImpI p) (ImpI (form p)) (λ _ → refl) (body-ok tables a)
        children-ok tables (ImpE a b) =
          two ImpE ImpE (λ _ _ → refl) (body-ok tables a) (body-ok tables b)
        children-ok tables (AndI a b) =
          two AndI AndI (λ _ _ → refl) (body-ok tables a) (body-ok tables b)
        children-ok tables (AndE1 a) =
          one AndE1 AndE1 (λ _ → refl) (body-ok tables a)
        children-ok tables (AndE2 a) =
          one AndE2 AndE2 (λ _ → refl) (body-ok tables a)
        children-ok tables (OrI1 a q) =
          one (λ s → OrI1 s q) (λ s → OrI1 s (form q)) (λ _ → refl) (body-ok tables a)
        children-ok tables (OrI2 p a) =
          one (OrI2 p) (OrI2 (form p)) (λ _ → refl) (body-ok tables a)
        children-ok tables (OrE a b c) =
          three (body-ok tables a) (body-ok tables b) (body-ok tables c)
        children-ok tables (BotE p a) =
          one (BotE p) (BotE (form p)) (λ _ → refl) (body-ok tables a)
        children-ok tables (AllI x a) =
          one (AllI x) (AllI (f x)) (λ _ → refl) (body-ok tables a)
        children-ok tables (AllE t a) =
          one (AllE t) (AllE (term t)) (λ _ → refl) (body-ok tables a)
        children-ok tables (ExI q t a) =
          one (ExI q t) (ExI (form q) (term t)) (λ _ → refl) (body-ok tables a)
        children-ok tables (ExE x a b) =
          two (ExE x) (ExE (f x)) (λ _ _ → refl) (body-ok tables a) (body-ok tables b)
        children-ok tables (Refl t) = ready
        children-ok tables (Subst motive a b) =
          two (Subst motive) (Subst (form motive)) (λ _ _ → refl) (body-ok tables a) (body-ok tables b)
        children-ok tables (PairInj1 a) =
          one PairInj1 PairInj1 (λ _ → refl) (body-ok tables a)
        children-ok tables (PairInj2 a) =
          one PairInj2 PairInj2 (λ _ → refl) (body-ok tables a)
        children-ok tables (Clash a) =
          one Clash Clash (λ _ → refl) (body-ok tables a)
        children-ok tables (EqDec s t) = ready
        children-ok tables (Induct motive a b) =
          two (Induct motive) (Induct (form motive)) (λ _ _ → refl) (body-ok tables a) (body-ok tables b)
        children-ok tables (Fold predicate args a) =
          one (Fold predicate args) (Fold predicate (subs ρ args)) (λ _ → refl) (body-ok tables a)
        children-ok tables (Unfold a) =
          one Unfold Unfold (λ _ → refl) (body-ok tables a)
        children-ok tables (EvalRun budget env code) = ready
        children-ok tables (Cited name a) =
          one (Cited name) (Cited name) (λ _ → refl) (body-ok tables a)

      extend-ok : ∀ {t u} → Agree t u → ∀ i b →
        Agree (extend i (C.given t b) t) (extend i (C.given u (body b)) u)
      lookup (extend-ok t i b) j with i ≟ j
      ... | yes _ = body-ok t b
      ... | no _ = lookup t j

      all-ok : ∀ {t u} → Agree t u → ∀ es →
        Agree (C.all t es) (C.all u (map (λ (i , b) → i , body b) es))
      all-ok t [] = t
      all-ok t ((i , b) ∷ rest) = all-ok (extend-ok t i b) rest

    replay-names : ∀ d → checkBundle m (rename d) ≡ (sequent <$> checkBundle m d)
    replay-names (bundle es b) = equal (body-ok (all-ok (agree (λ _ → matches)) es) b)

    replay-closed : ∀ d p → (∀ x → Fresh x p) → checkBundle m d ≡ just ([] ⊦ p) →
      checkBundle m (rename d) ≡ just ([] ⊦ p)
    replay-closed d p closed ok rewrite replay-names d | ok | closed-form p closed = refl
