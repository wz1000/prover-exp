{-# OPTIONS --safe #-}

-- The rules of the connectives and of equality prove nothing false: by
-- a truth that is computed.
--
-- `Consistency` gets this of all the rules from a model, in which a
-- formula means a set. For a formula built from equations by the
-- connectives no model is needed: whether it holds is a matter of
-- comparing trees. So for the proofs that use only those rules the
-- argument can be made with nothing but a program for truth, by
-- induction on the proof; and it is the argument that the language
-- makes about its own checker in `theories/Base/Reflection/consistency.px`.
module Shared.ProofTheory.Plain where

open import Data.Bool using (Bool; true; false; _∧_; _∨_; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero)
open import Data.List using ([]; _∷_; _++_)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.String.Properties using () renaming (_≟_ to _≟ˢ_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong₂)
open import Relation.Nullary using (does; yes; no)

open import Shared.Kernel.Equality as Equality
open import Base.Programs.Passed as Passed
open import Shared.Kernel.Rules as Rules using (Hyps; delete)
open import Shared.Kernel.Step as Step
open import Shared.Kernel.Syntax as Syntax

private
  variable
    n : ℕ

-- The tree a term stands for, a variable read as the empty list.
value : Tm n → Tree
value (atom s) = atom s
value (l ∙ r) = value l ∙ value r
value (var _) = Nil

-- Whether a formula holds. One with a quantifier or a predicate counts
-- as one that does not.
truth : Fm n → Bool
truth (Equal s t) = does (value s ≟ᵗʳᵉᵉ value t)
truth (Atomic _ _) = false
truth Bot = false
truth (And p q) = truth p ∧ truth q
truth (Or p q) = truth p ∨ truth q
truth (Imp p q) = not (truth p) ∨ truth q
truth (All _) = false
truth (Ex _) = false

allTrue : Hyps → Bool
allTrue [] = true
allTrue (p ∷ g) = truth p ∧ allTrue g

-- The rules of the connectives and of equality.
allowed : Rule ⊤ → Bool
allowed (Assume _) = true
allowed (ImpI _ _) = true
allowed (ImpE _ _) = true
allowed (AndI _ _) = true
allowed (AndE1 _) = true
allowed (AndE2 _) = true
allowed (OrI1 _ _) = true
allowed (OrI2 _ _) = true
allowed (OrE _ _ _) = true
allowed (BotE _ _) = true
allowed (Refl _) = true
allowed (Subst _ _ _) = true
allowed (PairInj1 _) = true
allowed (PairInj2 _) = true
allowed (Clash _) = true
allowed (EqDec _ _) = true
allowed (Cited _ _) = true
allowed _ = false

-- What is proved holds if its hypotheses do.
Holds : Sequent → Set
Holds (g ⊦ p) = allTrue g ≡ true → truth p ≡ true

private
  mp : ∀ a {b} → a ≡ true → not a ∨ b ≡ true → b ≡ true
  mp true refl eq = eq

  and : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
  and refl refl = refl

  first : ∀ {a} b → a ≡ true → a ∨ b ≡ true
  first b refl = refl

  second : ∀ a {b} → b ≡ true → a ∨ b ≡ true
  second true refl = refl
  second false refl = refl

  either : ∀ a {b} → a ∨ b ≡ true → (a ≡ true) ⊎ (b ≡ true)
  either true eq = inj₁ refl
  either false eq = inj₂ eq

  decided : ∀ e → e ∨ (not e ∨ false) ≡ true
  decided true = refl
  decided false = refl

  same : ∀ (x y : Tree) → x ≡ y → does (x ≟ᵗʳᵉᵉ y) ≡ true
  same x y = does-so (x ≟ᵗʳᵉᵉ y)

  atomic : ∀ {a b} → Tree.atom a ≡ atom b → a ≡ b
  atomic refl = refl

  pairˡ : ∀ {l r l′ r′ : Tree} → l ∙ r ≡ l′ ∙ r′ → l ≡ l′
  pairˡ refl = refl

  pairʳ : ∀ {l r l′ r′ : Tree} → l ∙ r ≡ l′ ∙ r′ → r ≡ r′
  pairʳ refl = refl

  -- Hypotheses all hold through what the rules do with them.

  joined : ∀ g {d} → allTrue (g ++ d) ≡ true → (allTrue g ≡ true) × (allTrue d ≡ true)
  joined [] eq = refl , eq
  joined (p ∷ g) eq with both-true (truth p) eq
  ... | tp , rest with joined g rest
  ... | tg , td = and tp tg , td

  restored : ∀ p g → truth p ≡ true → allTrue (delete p g) ≡ true → allTrue g ≡ true
  restored p [] tp eq = refl
  restored p (h ∷ g) tp eq with h ≟ᶠ p
  ... | yes refl = and tp (restored p g tp eq)
  ... | no _ with both-true (truth h) eq
  ... | th , rest = and th (restored p g tp rest)

  -- One of two terms for the variable, or the other, when the two stand
  -- for the same tree.

  value-at :
    ∀ {s t : Tm 0} → value s ≡ value t → (u : Tm 1) → value (sub (at s) u) ≡ value (sub (at t) u)
  value-at eq (atom _) = refl
  value-at eq (l ∙ r) = cong₂ _∙_ (value-at eq l) (value-at eq r)
  value-at eq (var (bound zero)) = eq
  value-at eq (var (free _)) = refl

  truth-at :
    ∀ {s t : Tm 0}
    → value s ≡ value t
    → (m : Fm 1)
    → truth (instantiate s m) ≡ truth (instantiate t m)
  truth-at eq (Equal a b) = cong₂ (λ x y → does (x ≟ᵗʳᵉᵉ y)) (value-at eq a) (value-at eq b)
  truth-at eq (Atomic _ _) = refl
  truth-at eq Bot = refl
  truth-at eq (And p q) = cong₂ _∧_ (truth-at eq p) (truth-at eq q)
  truth-at eq (Or p q) = cong₂ _∨_ (truth-at eq p) (truth-at eq q)
  truth-at eq (Imp p q) = cong₂ (λ x y → not x ∨ y) (truth-at eq p) (truth-at eq q)
  truth-at eq (All _) = refl
  truth-at eq (Ex _) = refl

  -- An atom and a different atom, or an atom and a pair.
  differ : ∀ (s t : Tm 0) → clashing s t ≡ true → value s ≢ value t
  differ (atom a) (atom b) eq equal = is-not (a ≟ˢ b) (not-true _ eq) (atomic equal)
  differ (atom _) (_ ∙ _) eq ()
  differ (_ ∙ _) (atom _) eq ()

-- Each rule keeps it so.
step-holds : ∀ r {s} → allowed (forget r) ≡ true → Premises Holds r → step r ≡ just s → Holds s
step-holds (Assume p) _ _ refl hyps = proj₁ (both-true (truth p) hyps)
step-holds (ImpI p (g ⊦ q)) _ h refl hyps with truth p in tp
... | false = refl
... | true = h (restored p g tp hyps)
step-holds (ImpE (g ⊦ Imp p′ q) (d ⊦ p)) _ (h₁ , h₂) eq hyps with then-just (does (p ≟ᶠ p′)) eq
... | agree , refl with is (p ≟ᶠ p′) agree
... | refl with joined g hyps
... | tg , td = mp (truth p) (h₂ td) (h₁ tg)
step-holds (AndI (g ⊦ p) (d ⊦ q)) _ (h₁ , h₂) refl hyps with joined g hyps
... | tg , td = and (h₁ tg) (h₂ td)
step-holds (AndE1 (g ⊦ And p _)) _ h refl hyps = proj₁ (both-true (truth p) (h hyps))
step-holds (AndE2 (g ⊦ And p _)) _ h refl hyps = proj₂ (both-true (truth p) (h hyps))
step-holds (OrI1 (g ⊦ p) q) _ h refl hyps = first (truth q) (h hyps)
step-holds (OrI2 p (g ⊦ q)) _ h refl hyps = second (truth p) (h hyps)
step-holds (OrE (g ⊦ Or p q) (d₁ ⊦ r₁) (d₂ ⊦ r₂)) _ (h₀ , h₁ , h₂) eq hyps
  with then-just (does (r₁ ≟ᶠ r₂)) eq
... | agree , refl with is (r₁ ≟ᶠ r₂) agree
... | refl with joined g hyps
... | tg , rest with joined (delete p d₁) rest
... | t₁ , t₂ with either (truth p) (h₀ tg)
... | inj₁ tp = h₁ (restored p d₁ tp t₁)
... | inj₂ tq = h₂ (restored q d₂ tq t₂)
step-holds (BotE p (g ⊦ Bot)) _ h refl hyps with () ← h hyps
step-holds (Refl t) _ _ refl _ = same (value t) (value t) refl
step-holds (Subst motive (g ⊦ Equal s t) (d ⊦ p)) _ (h₁ , h₂) eq hyps
  with then-just (does (p ≟ᶠ instantiate s motive)) eq
... | agree , refl with is (p ≟ᶠ instantiate s motive) agree
... | refl with joined g hyps
... | tg , td = trans (sym (truth-at (is (value s ≟ᵗʳᵉᵉ value t) (h₁ tg)) motive)) (h₂ td)
step-holds (PairInj1 (g ⊦ Equal (a ∙ b) (c ∙ e))) _ h refl hyps =
  same (value a) (value c) (pairˡ (is (value (a ∙ b) ≟ᵗʳᵉᵉ value (c ∙ e)) (h hyps)))
step-holds (PairInj2 (g ⊦ Equal (a ∙ b) (c ∙ e))) _ h refl hyps =
  same (value b) (value e) (pairʳ (is (value (a ∙ b) ≟ᵗʳᵉᵉ value (c ∙ e)) (h hyps)))
step-holds (Clash (g ⊦ Equal s t)) _ h eq hyps with then-just (clashing s t) eq
... | differs , refl = ⊥-elim (differ s t differs (is (value s ≟ᵗʳᵉᵉ value t) (h hyps)))
step-holds (EqDec s t) _ _ refl _ = decided (does (value s ≟ᵗʳᵉᵉ value t))
step-holds (Cited _ _) _ h refl = h

open Using allowed Holds step-holds public using () renaming (uses to plain; checked to plain-holds)

-- So no proof with those rules only is accepted as one of what is false.
plain-consistent : ∀ π → plain π ≡ true → check π ≡ just ([] ⊦ Bot) → ⊥
plain-consistent π used accepted with () ← plain-holds π used accepted refl
