{-# OPTIONS --safe #-}

-- The kernel's checker, as the function it is: Kernel.Thm.
--
-- `step` here is `step` there, case for case, and `check` replays a
-- proof with it. What they accept is derivable by the rules.
module Step where

open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; _∨_; not)
open import Data.Bool.ListAction using (any)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using ([]; _∷_) renaming (All to Every)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ᴺ_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.String using (String)
open import Data.String.Properties using () renaming (_≟_ to _≟ˢ_)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; trans)
open import Relation.Nullary using (Dec; yes; no; does)

open import Definition using (arity; unfold)
open import Equality
open import Evaluator using (eval)
open import Names
open import Passed
open import Rules
open import Syntax

private
  variable
    n : ℕ

data Rule (R : Set) : Set where
  Assume : Fm 0 → Rule R
  ImpI : Fm 0 → R → Rule R
  ImpE : R → R → Rule R
  AndI : R → R → Rule R
  AndE1 : R → Rule R
  AndE2 : R → Rule R
  OrI1 : R → Fm 0 → Rule R
  OrI2 : Fm 0 → R → Rule R
  OrE : R → R → R → Rule R
  BotE : Fm 0 → R → Rule R
  AllI : Name → R → Rule R
  AllE : Tm 0 → R → Rule R
  ExI : Fm 1 → Tm 0 → R → Rule R
  ExE : Name → R → R → Rule R
  Refl : Tm 0 → Rule R
  Subst : Fm 1 → R → R → Rule R
  PairInj1 : R → Rule R
  PairInj2 : R → Rule R
  Clash : R → Rule R
  EqDec : Tm 0 → Tm 0 → Rule R
  Induct : Fm 1 → R → R → Rule R
  Fold : Pred → List (Tm 0) → R → Rule R
  Unfold : R → Rule R
  EvalRun : ℕ → Tree → Tree → Rule R
  Cited : String → R → Rule R

infix 3 _⊦_

record Sequent : Set where
  constructor _⊦_
  field
    hyps : Hyps
    concl : Fm 0

open Sequent public

-- Whether a name is free in a term, or a formula.

mentionsᵗ : Name → Tm n → Bool
mentionsᵗ x (atom _) = false
mentionsᵗ x (l ∙ r) = mentionsᵗ x l ∨ mentionsᵗ x r
mentionsᵗ x (var (bound _)) = false
mentionsᵗ x (var (free y)) = does (y ≟ⁿ x)

mentionsˢ : Name → List (Tm n) → Bool
mentionsˢ x [] = false
mentionsˢ x (t ∷ ts) = mentionsᵗ x t ∨ mentionsˢ x ts

mentions : Name → Fm n → Bool
mentions x (Equal s t) = mentionsᵗ x s ∨ mentionsᵗ x t
mentions x (Atomic _ ts) = mentionsˢ x ts
mentions x Bot = false
mentions x (And p q) = mentions x p ∨ mentions x q
mentions x (Or p q) = mentions x p ∨ mentions x q
mentions x (Imp p q) = mentions x p ∨ mentions x q
mentions x (All p) = mentions x p
mentions x (Ex p) = mentions x p

clashing : Tm 0 → Tm 0 → Bool
clashing (atom a) (atom b) = not (does (a ≟ˢ b))
clashing (atom _) (_ ∙ _) = true
clashing (_ ∙ _) (atom _) = true
clashing _ _ = false

private
  ok : Hyps → Fm 0 → Maybe Sequent
  ok g p = just (g ⊦ p)

  _==_ : Fm n → Fm n → Bool
  p == q = does (p ≟ᶠ q)

  ran : Maybe (Tree × ℕ) → Tree → Tree → Maybe Sequent
  ran (just (v , depth)) env code = ok [] (Eval (embed (numeral depth)) (embed env) (embed code) (embed v))
  ran nothing env code = nothing

step : Rule Sequent → Maybe Sequent
step (Assume p) = ok (p ∷ []) p
step (ImpI p (g ⊦ q)) = ok (delete p g) (Imp p q)
step (ImpE (g ⊦ Imp p′ q) (d ⊦ p)) = if p == p′ then ok (g ++ d) q else nothing
step (ImpE _ _) = nothing
step (AndI (g ⊦ p) (d ⊦ q)) = ok (g ++ d) (And p q)
step (AndE1 (g ⊦ And p _)) = ok g p
step (AndE1 _) = nothing
step (AndE2 (g ⊦ And _ q)) = ok g q
step (AndE2 _) = nothing
step (OrI1 (g ⊦ p) q) = ok g (Or p q)
step (OrI2 p (g ⊦ q)) = ok g (Or p q)
step (OrE (g ⊦ Or p q) (d₁ ⊦ r₁) (d₂ ⊦ r₂)) =
  if r₁ == r₂ then ok (g ++ delete p d₁ ++ delete q d₂) r₁ else nothing
step (OrE _ _ _) = nothing
step (BotE p (g ⊦ Bot)) = ok g p
step (BotE _ _) = nothing
step (AllI x (g ⊦ p)) = if any (mentions x) g then nothing else ok g (All (abstract′ x p))
step (AllE t (g ⊦ All q)) = ok g (instantiate t q)
step (AllE _ _) = nothing
step (ExI q t (g ⊦ p)) = if p == instantiate t q then ok g (Ex q) else nothing
step (ExE x (g ⊦ Ex q) (d ⊦ r)) =
  if mentions x q ∨ mentions x r ∨ any (mentions x) rest then nothing else ok (g ++ rest) r
  where
    rest = delete (instantiate (var (free x)) q) d
step (ExE _ _ _) = nothing
step (Refl t) = ok [] (Equal t t)
step (Subst motive (g ⊦ Equal s t) (d ⊦ p)) =
  if p == instantiate s motive then ok (g ++ d) (instantiate t motive) else nothing
step (Subst _ _ _) = nothing
step (PairInj1 (g ⊦ Equal (a ∙ _) (c ∙ _))) = ok g (Equal a c)
step (PairInj1 _) = nothing
step (PairInj2 (g ⊦ Equal (_ ∙ b) (_ ∙ d))) = ok g (Equal b d)
step (PairInj2 _) = nothing
step (Clash (g ⊦ Equal s t)) = if clashing s t then ok g Bot else nothing
step (Clash _) = nothing
step (EqDec s t) = ok [] (Or (Equal s t) (Imp (Equal s t) Bot))
step (Induct motive (g ⊦ atomCase) (d ⊦ pairCase)) =
  if (atomCase == All (Imp notPair motive)) ∧ (pairCase == forPairs motive)
    then ok (g ++ d) (All motive)
    else nothing
step (Fold predicate args (g ⊦ p)) =
  if does (length args ≟ᴺ arity predicate) ∧ (p == unfold predicate args)
    then ok g (Atomic predicate args)
    else nothing
step (Unfold (g ⊦ Atomic predicate args)) =
  if does (length args ≟ᴺ arity predicate) then ok g (unfold predicate args) else nothing
step (Unfold _) = nothing
step (EvalRun budget env code) = ran (eval budget env code) env code
step (Cited _ s) = just s

data Proof : Set where
  proof : Rule Proof → Proof

private
  infixl 4 _<$>_ _<*>_

  _<$>_ : ∀ {A B : Set} → (A → B) → Maybe A → Maybe B
  f <$> just x = just (f x)
  f <$> nothing = nothing

  _<*>_ : ∀ {A B : Set} → Maybe (A → B) → Maybe A → Maybe B
  just f <*> just x = just (f x)
  _ <*> _ = nothing

  after : Maybe (Rule Sequent) → Maybe Sequent
  after (just r) = step r
  after nothing = nothing

mutual
  check : Proof → Maybe Sequent
  check (proof r) = after (premises r)

  -- The sequents of the premises, if they all have one.
  premises : Rule Proof → Maybe (Rule Sequent)
  premises (Assume p) = just (Assume p)
  premises (ImpI p a) = ImpI p <$> check a
  premises (ImpE a b) = ImpE <$> check a <*> check b
  premises (AndI a b) = AndI <$> check a <*> check b
  premises (AndE1 a) = AndE1 <$> check a
  premises (AndE2 a) = AndE2 <$> check a
  premises (OrI1 a q) = (λ s → OrI1 s q) <$> check a
  premises (OrI2 p a) = OrI2 p <$> check a
  premises (OrE a b c) = OrE <$> check a <*> check b <*> check c
  premises (BotE p a) = BotE p <$> check a
  premises (AllI x a) = AllI x <$> check a
  premises (AllE t a) = AllE t <$> check a
  premises (ExI q t a) = ExI q t <$> check a
  premises (ExE x a b) = ExE x <$> check a <*> check b
  premises (Refl t) = just (Refl t)
  premises (Subst motive a b) = Subst motive <$> check a <*> check b
  premises (PairInj1 a) = PairInj1 <$> check a
  premises (PairInj2 a) = PairInj2 <$> check a
  premises (Clash a) = Clash <$> check a
  premises (EqDec s t) = just (EqDec s t)
  premises (Induct motive a b) = Induct motive <$> check a <*> check b
  premises (Fold predicate args a) = Fold predicate args <$> check a
  premises (Unfold a) = Unfold <$> check a
  premises (EvalRun budget env code) = just (EvalRun budget env code)
  premises (Cited name a) = Cited name <$> check a

-- What is accepted is derivable.

Derivable : Sequent → Set
Derivable (g ⊦ p) = g ⊢ p

-- Of each premise.
Premises : (Sequent → Set) → Rule Sequent → Set
Premises P (Assume p) = ⊤
Premises P (ImpI p a) = P a
Premises P (ImpE a b) = P a × P b
Premises P (AndI a b) = P a × P b
Premises P (AndE1 a) = P a
Premises P (AndE2 a) = P a
Premises P (OrI1 a q) = P a
Premises P (OrI2 p a) = P a
Premises P (OrE a b c) = P a × P b × P c
Premises P (BotE p a) = P a
Premises P (AllI x a) = P a
Premises P (AllE t a) = P a
Premises P (ExI q t a) = P a
Premises P (ExE x a b) = P a × P b
Premises P (Refl t) = ⊤
Premises P (Subst motive a b) = P a × P b
Premises P (PairInj1 a) = P a
Premises P (PairInj2 a) = P a
Premises P (Clash a) = P a
Premises P (EqDec s t) = ⊤
Premises P (Induct motive a b) = P a × P b
Premises P (Fold predicate args a) = P a
Premises P (Unfold a) = P a
Premises P (EvalRun budget env code) = ⊤
Premises P (Cited name a) = P a

private
  variable
    A : Set
    b c : Bool
    s : Sequent

  freshᵗ : ∀ x (t : Tm n) → mentionsᵗ x t ≡ false → Freshᵗ x t
  freshᵗ x (atom _) eq = tt
  freshᵗ x (l ∙ r) eq with both-false (mentionsᵗ x l) eq
  ... | eqˡ , eqʳ = freshᵗ x l eqˡ , freshᵗ x r eqʳ
  freshᵗ x (var (bound _)) eq = tt
  freshᵗ x (var (free y)) eq = is-not (y ≟ⁿ x) eq

  freshˢ : ∀ x (ts : List (Tm n)) → mentionsˢ x ts ≡ false → Freshˢ x ts
  freshˢ x [] eq = tt
  freshˢ x (t ∷ ts) eq with both-false (mentionsᵗ x t) eq
  ... | eqᵗ , eqˢ = freshᵗ x t eqᵗ , freshˢ x ts eqˢ

-- What the tests of a rule establish, for any account of the rules.
fresh : ∀ x (p : Fm n) → mentions x p ≡ false → Fresh x p
fresh x (Equal s t) eq with both-false (mentionsᵗ x s) eq
... | eqˢ , eqᵗ = freshᵗ x s eqˢ , freshᵗ x t eqᵗ
fresh x (Atomic _ ts) eq = freshˢ x ts eq
fresh x Bot eq = tt
fresh x (And p q) eq with both-false (mentions x p) eq
... | eqᵖ , eqᵠ = fresh x p eqᵖ , fresh x q eqᵠ
fresh x (Or p q) eq with both-false (mentions x p) eq
... | eqᵖ , eqᵠ = fresh x p eqᵖ , fresh x q eqᵠ
fresh x (Imp p q) eq with both-false (mentions x p) eq
... | eqᵖ , eqᵠ = fresh x p eqᵖ , fresh x q eqᵠ
fresh x (All p) eq = fresh x p eq
fresh x (Ex p) eq = fresh x p eq

all-fresh : ∀ x (g : Hyps) → any (mentions x) g ≡ false → Every (Fresh x) g
all-fresh x [] eq = []
all-fresh x (p ∷ g) eq with both-false (mentions x p) eq
... | eqᵖ , eqᵍ = fresh x p eqᵖ ∷ all-fresh x g eqᵍ

clashes : ∀ s t → clashing s t ≡ true → Clashes s t
clashes (atom a) (atom b) eq = atoms (is-not (a ≟ˢ b) (not-true _ eq))
clashes (atom _) (_ ∙ _) eq = atomPair
clashes (_ ∙ _) (atom _) eq = pairAtom

step-derives : ∀ r → Premises Derivable r → step r ≡ just s → Derivable s
step-derives (Assume p) _ refl = assume p
step-derives (ImpI p (g ⊦ q)) d refl = impI p d
step-derives (ImpE (g ⊦ Imp p′ q) (d ⊦ p)) (dᵍ , dᵈ) eq with then-just (p == p′) eq
... | same , refl with is (p ≟ᶠ p′) same
... | refl = impE dᵍ dᵈ
step-derives (AndI (g ⊦ p) (d ⊦ q)) (dᵍ , dᵈ) refl = andI dᵍ dᵈ
step-derives (AndE1 (g ⊦ And p _)) d refl = andE1 d
step-derives (AndE2 (g ⊦ And _ q)) d refl = andE2 d
step-derives (OrI1 (g ⊦ p) q) d refl = orI1 d q
step-derives (OrI2 p (g ⊦ q)) d refl = orI2 p d
step-derives (OrE (g ⊦ Or p q) (d₁ ⊦ r₁) (d₂ ⊦ r₂)) (dᵍ , d¹ , d²) eq with then-just (r₁ == r₂) eq
... | same , refl with is (r₁ ≟ᶠ r₂) same
... | refl = orE dᵍ d¹ d²
step-derives (BotE p (g ⊦ Bot)) d refl = botE p d
step-derives (AllI x (g ⊦ p)) d eq with else-just (any (mentions x) g) eq
... | none , refl = allI x (all-fresh x g none) d
step-derives (AllE t (g ⊦ All q)) d refl = allE t d
step-derives (ExI q t (g ⊦ p)) d eq with then-just (p == instantiate t q) eq
... | same , refl with is (p ≟ᶠ instantiate t q) same
... | refl = exI q t d
step-derives (ExE x (g ⊦ Ex q) (d ⊦ r)) (dᵍ , dᵈ) eq
  with else-just (mentions x q ∨ mentions x r ∨ any (mentions x) (delete (instantiate (var (free x)) q) d)) eq
... | none , refl with both-false (mentions x q) none
... | noneᵠ , others with both-false (mentions x r) others
... | noneʳ , noneᵈ = exE x dᵍ dᵈ (fresh x q noneᵠ) (fresh x r noneʳ) (all-fresh x _ noneᵈ)
step-derives (Refl t) _ refl = refl′ t
step-derives (Subst motive (g ⊦ Equal s t) (d ⊦ p)) (dᵍ , dᵈ) eq
  with then-just (p == instantiate s motive) eq
... | same , refl with is (p ≟ᶠ instantiate s motive) same
... | refl = subst′ motive dᵍ dᵈ
step-derives (PairInj1 (g ⊦ Equal (a ∙ _) (c ∙ _))) d refl = pairInj1 d
step-derives (PairInj2 (g ⊦ Equal (_ ∙ b) (_ ∙ e))) d refl = pairInj2 d
step-derives (Clash (g ⊦ Equal s t)) d eq with then-just (clashing s t) eq
... | differ , refl = clash d (clashes s t differ)
step-derives (EqDec s t) _ refl = eqDec s t
step-derives (Induct motive (g ⊦ atomCase) (d ⊦ pairCase)) (dᵍ , dᵈ) eq
  with then-just ((atomCase == All (Imp notPair motive)) ∧ (pairCase == forPairs motive)) eq
... | same , refl with both-true (atomCase == All (Imp notPair motive)) same
... | sameᵃ , sameᵖ with is (atomCase ≟ᶠ All (Imp notPair motive)) sameᵃ | is (pairCase ≟ᶠ forPairs motive) sameᵖ
... | refl | refl = induct motive dᵍ dᵈ
step-derives (Fold predicate args (g ⊦ p)) d eq
  with then-just (does (length args ≟ᴺ arity predicate) ∧ (p == unfold predicate args)) eq
... | same , refl with both-true (does (length args ≟ᴺ arity predicate)) same
... | sameˡ , sameᵖ with is (p ≟ᶠ unfold predicate args) sameᵖ
... | refl = fold predicate args (is (length args ≟ᴺ arity predicate) sameˡ) d
step-derives (Unfold (g ⊦ Atomic predicate args)) d eq
  with then-just (does (length args ≟ᴺ arity predicate)) eq
... | same , refl = unfold′ d (is (length args ≟ᴺ arity predicate) same)
step-derives (EvalRun budget env code) _ eq with eval budget env code in returned
step-derives (EvalRun budget env code) _ refl | just (v , depth) = evalRun budget env code returned
step-derives (Cited _ s) d refl = d

mutual
  check-derives : ∀ π → check π ≡ just s → Derivable s
  check-derives (proof r) eq with premises r in found
  ... | just sequents = step-derives sequents (premises-derive r found) eq

  premises-derive : ∀ r {sequents} → premises r ≡ just sequents → Premises Derivable sequents
  premises-derive (Assume p) refl = tt
  premises-derive (ImpI p a) eq with check a in eqᵃ
  premises-derive (ImpI p a) refl | just _ = check-derives a eqᵃ
  premises-derive (ImpE a b) eq with check a in eqᵃ | check b in eqᵇ
  premises-derive (ImpE a b) refl | just _ | just _ = check-derives a eqᵃ , check-derives b eqᵇ
  premises-derive (AndI a b) eq with check a in eqᵃ | check b in eqᵇ
  premises-derive (AndI a b) refl | just _ | just _ = check-derives a eqᵃ , check-derives b eqᵇ
  premises-derive (AndE1 a) eq with check a in eqᵃ
  premises-derive (AndE1 a) refl | just _ = check-derives a eqᵃ
  premises-derive (AndE2 a) eq with check a in eqᵃ
  premises-derive (AndE2 a) refl | just _ = check-derives a eqᵃ
  premises-derive (OrI1 a q) eq with check a in eqᵃ
  premises-derive (OrI1 a q) refl | just _ = check-derives a eqᵃ
  premises-derive (OrI2 p a) eq with check a in eqᵃ
  premises-derive (OrI2 p a) refl | just _ = check-derives a eqᵃ
  premises-derive (OrE a b c) eq with check a in eqᵃ | check b in eqᵇ | check c in eqᶜ
  premises-derive (OrE a b c) refl | just _ | just _ | just _ =
    check-derives a eqᵃ , check-derives b eqᵇ , check-derives c eqᶜ
  premises-derive (BotE p a) eq with check a in eqᵃ
  premises-derive (BotE p a) refl | just _ = check-derives a eqᵃ
  premises-derive (AllI x a) eq with check a in eqᵃ
  premises-derive (AllI x a) refl | just _ = check-derives a eqᵃ
  premises-derive (AllE t a) eq with check a in eqᵃ
  premises-derive (AllE t a) refl | just _ = check-derives a eqᵃ
  premises-derive (ExI q t a) eq with check a in eqᵃ
  premises-derive (ExI q t a) refl | just _ = check-derives a eqᵃ
  premises-derive (ExE x a b) eq with check a in eqᵃ | check b in eqᵇ
  premises-derive (ExE x a b) refl | just _ | just _ = check-derives a eqᵃ , check-derives b eqᵇ
  premises-derive (Refl t) refl = tt
  premises-derive (Subst motive a b) eq with check a in eqᵃ | check b in eqᵇ
  premises-derive (Subst motive a b) refl | just _ | just _ = check-derives a eqᵃ , check-derives b eqᵇ
  premises-derive (PairInj1 a) eq with check a in eqᵃ
  premises-derive (PairInj1 a) refl | just _ = check-derives a eqᵃ
  premises-derive (PairInj2 a) eq with check a in eqᵃ
  premises-derive (PairInj2 a) refl | just _ = check-derives a eqᵃ
  premises-derive (Clash a) eq with check a in eqᵃ
  premises-derive (Clash a) refl | just _ = check-derives a eqᵃ
  premises-derive (EqDec s t) refl = tt
  premises-derive (Induct motive a b) eq with check a in eqᵃ | check b in eqᵇ
  premises-derive (Induct motive a b) refl | just _ | just _ = check-derives a eqᵃ , check-derives b eqᵇ
  premises-derive (Fold predicate args a) eq with check a in eqᵃ
  premises-derive (Fold predicate args a) refl | just _ = check-derives a eqᵃ
  premises-derive (Unfold a) eq with check a in eqᵃ
  premises-derive (Unfold a) refl | just _ = check-derives a eqᵃ
  premises-derive (EvalRun budget env code) refl = tt
  premises-derive (Cited name a) eq with check a in eqᵃ
  premises-derive (Cited name a) refl | just _ = check-derives a eqᵃ

-- A rule as it is applied, without what it is applied to.
forget : ∀ {R : Set} → Rule R → Rule ⊤
forget (Assume p) = Assume p
forget (ImpI p _) = ImpI p tt
forget (ImpE _ _) = ImpE tt tt
forget (AndI _ _) = AndI tt tt
forget (AndE1 _) = AndE1 tt
forget (AndE2 _) = AndE2 tt
forget (OrI1 _ q) = OrI1 tt q
forget (OrI2 p _) = OrI2 p tt
forget (OrE _ _ _) = OrE tt tt tt
forget (BotE p _) = BotE p tt
forget (AllI x _) = AllI x tt
forget (AllE t _) = AllE t tt
forget (ExI q t _) = ExI q t tt
forget (ExE x _ _) = ExE x tt tt
forget (Refl t) = Refl t
forget (Subst motive _ _) = Subst motive tt tt
forget (PairInj1 _) = PairInj1 tt
forget (PairInj2 _) = PairInj2 tt
forget (Clash _) = Clash tt
forget (EqDec s t) = EqDec s t
forget (Induct motive _ _) = Induct motive tt tt
forget (Fold predicate args _) = Fold predicate args tt
forget (Unfold _) = Unfold tt
forget (EvalRun budget env code) = EvalRun budget env code
forget (Cited name _) = Cited name tt

-- Induction on what is accepted, for proofs made with some of the rules
-- only: what holds of what a rule gives whenever it holds of what the
-- rule is given, holds of what such a proof proves.
module Using
  (allowed : Rule ⊤ → Bool)
  (P : Sequent → Set)
  (step-keeps : ∀ r {s} → allowed (forget r) ≡ true → Premises P r → step r ≡ just s → P s)
  where

  mutual
    -- Whether a proof is made with those rules only.
    uses : Proof → Bool
    uses (proof r) = allowed (forget r) ∧ within r

    within : Rule Proof → Bool
    within (Assume p) = true
    within (ImpI p a) = uses a
    within (ImpE a b) = uses a ∧ uses b
    within (AndI a b) = uses a ∧ uses b
    within (AndE1 a) = uses a
    within (AndE2 a) = uses a
    within (OrI1 a q) = uses a
    within (OrI2 p a) = uses a
    within (OrE a b c) = uses a ∧ uses b ∧ uses c
    within (BotE p a) = uses a
    within (AllI x a) = uses a
    within (AllE t a) = uses a
    within (ExI q t a) = uses a
    within (ExE x a b) = uses a ∧ uses b
    within (Refl t) = true
    within (Subst motive a b) = uses a ∧ uses b
    within (PairInj1 a) = uses a
    within (PairInj2 a) = uses a
    within (Clash a) = uses a
    within (EqDec s t) = true
    within (Induct motive a b) = uses a ∧ uses b
    within (Fold predicate args a) = uses a
    within (Unfold a) = uses a
    within (EvalRun budget env code) = true
    within (Cited name a) = uses a

  private
    Kept : Rule Proof → Rule Sequent → Set
    Kept r sequents = (forget sequents ≡ forget r) × Premises P sequents

  mutual
    checked : ∀ π → uses π ≡ true → check π ≡ just s → P s
    checked (proof r) used eq with premises r in found
    ... | just sequents with both-true (allowed (forget r)) used
    ... | isAllowed , inside with kept r inside found
    ... | same , held = step-keeps sequents (trans (cong allowed same) isAllowed) held eq

    kept : ∀ r {sequents} → within r ≡ true → premises r ≡ just sequents → Kept r sequents
    kept (Assume p) _ refl = refl , tt
    kept (ImpI p a) used eq with check a in eqᵃ
    kept (ImpI p a) used refl | just _ = refl , checked a used eqᵃ
    kept (ImpE a b) used eq with check a in eqᵃ | check b in eqᵇ
    kept (ImpE a b) used refl | just _ | just _ with both-true (uses a) used
    ... | usedᵃ , usedᵇ = refl , checked a usedᵃ eqᵃ , checked b usedᵇ eqᵇ
    kept (AndI a b) used eq with check a in eqᵃ | check b in eqᵇ
    kept (AndI a b) used refl | just _ | just _ with both-true (uses a) used
    ... | usedᵃ , usedᵇ = refl , checked a usedᵃ eqᵃ , checked b usedᵇ eqᵇ
    kept (AndE1 a) used eq with check a in eqᵃ
    kept (AndE1 a) used refl | just _ = refl , checked a used eqᵃ
    kept (AndE2 a) used eq with check a in eqᵃ
    kept (AndE2 a) used refl | just _ = refl , checked a used eqᵃ
    kept (OrI1 a q) used eq with check a in eqᵃ
    kept (OrI1 a q) used refl | just _ = refl , checked a used eqᵃ
    kept (OrI2 p a) used eq with check a in eqᵃ
    kept (OrI2 p a) used refl | just _ = refl , checked a used eqᵃ
    kept (OrE a b c) used eq with check a in eqᵃ | check b in eqᵇ | check c in eqᶜ
    kept (OrE a b c) used refl | just _ | just _ | just _ with both-true (uses a) used
    ... | usedᵃ , others with both-true (uses b) others
    ... | usedᵇ , usedᶜ = refl , checked a usedᵃ eqᵃ , checked b usedᵇ eqᵇ , checked c usedᶜ eqᶜ
    kept (BotE p a) used eq with check a in eqᵃ
    kept (BotE p a) used refl | just _ = refl , checked a used eqᵃ
    kept (AllI x a) used eq with check a in eqᵃ
    kept (AllI x a) used refl | just _ = refl , checked a used eqᵃ
    kept (AllE t a) used eq with check a in eqᵃ
    kept (AllE t a) used refl | just _ = refl , checked a used eqᵃ
    kept (ExI q t a) used eq with check a in eqᵃ
    kept (ExI q t a) used refl | just _ = refl , checked a used eqᵃ
    kept (ExE x a b) used eq with check a in eqᵃ | check b in eqᵇ
    kept (ExE x a b) used refl | just _ | just _ with both-true (uses a) used
    ... | usedᵃ , usedᵇ = refl , checked a usedᵃ eqᵃ , checked b usedᵇ eqᵇ
    kept (Refl t) _ refl = refl , tt
    kept (Subst motive a b) used eq with check a in eqᵃ | check b in eqᵇ
    kept (Subst motive a b) used refl | just _ | just _ with both-true (uses a) used
    ... | usedᵃ , usedᵇ = refl , checked a usedᵃ eqᵃ , checked b usedᵇ eqᵇ
    kept (PairInj1 a) used eq with check a in eqᵃ
    kept (PairInj1 a) used refl | just _ = refl , checked a used eqᵃ
    kept (PairInj2 a) used eq with check a in eqᵃ
    kept (PairInj2 a) used refl | just _ = refl , checked a used eqᵃ
    kept (Clash a) used eq with check a in eqᵃ
    kept (Clash a) used refl | just _ = refl , checked a used eqᵃ
    kept (EqDec s t) _ refl = refl , tt
    kept (Induct motive a b) used eq with check a in eqᵃ | check b in eqᵇ
    kept (Induct motive a b) used refl | just _ | just _ with both-true (uses a) used
    ... | usedᵃ , usedᵇ = refl , checked a usedᵃ eqᵃ , checked b usedᵇ eqᵇ
    kept (Fold predicate args a) used eq with check a in eqᵃ
    kept (Fold predicate args a) used refl | just _ = refl , checked a used eqᵃ
    kept (Unfold a) used eq with check a in eqᵃ
    kept (Unfold a) used refl | just _ = refl , checked a used eqᵃ
    kept (EvalRun budget env code) _ refl = refl , tt
    kept (Cited name a) used eq with check a in eqᵃ
    kept (Cited name a) used refl | just _ = refl , checked a used eqᵃ
