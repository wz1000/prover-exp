{-# OPTIONS --safe #-}

-- The parts of the forward translation that run programs, as PX programs.
-- A certificate of the forward family names, for each pair of candidates,
-- a record of the switching program built from the test and three
-- candidates: a stage at which its least rank drops to a given value. Here:
-- building that program, deciding whether a stage is such a record, and
-- listing the observations the program emits before that stage.
module Shared.Difference.Omega.PX.Cells where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _<_; _<?_; s≤s) renaming (_≟_ to _≟ℕ_)
open import Data.Nat.Properties using (≤-refl; m≤n⇒m≤1+n; ≤∧≢⇒<)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no; does)

open import Shared.Kernel.Syntax hiding (subst)
open import Shared.Kernel.Equality using (_≟ᵗʳᵉᵉ_)
open import Shared.Difference.Omega.Programs using (select)
open import Shared.Difference.Omega.PX.Run
open import Shared.Difference.Omega.PX.Stages
open import Shared.Difference.Omega.PX.Fixed using (fix; body; maker; builder; parameters)

-- The switching program for the test and three candidates is built by a program.
opaque
  unfolding fix body maker builder

  fixer : Tree
  fixer = program
    (K (atom "Clo") ⊗ (((K (atom "Clo") ⊗ (V "arg" ⊗ (K maker ⊗ K Nil))) ⊗ V "arg") ⊗ (K body ⊗ K Nil)))

  builds : ∀ p a i j → Gives fixer (parameters p a i j) (fix p a i j)
  builds p a i j = gives (computed refl)

-- Everything the program e, switching among a, i and j by the ranks of p,
-- emits at the stages below t.
prefix : Tree → Tree → Tree → Tree → Tree → ℕ → Tree
prefix p e a i j zero = Nil
prefix p e a i j (suc t) = append (history (select (Read.best p e t) a i j) t) (prefix p e a i j t)

prefix-member : ∀ p e a i j t x → x ∈ elements (prefix p e a i j t) →
  ∃ λ s → s < t × x ∈ Read.history (select (Read.best p e s) a i j) s
prefix-member p e a i j (suc t) x mem
  with ∈-++⁻ (elements (history (select (Read.best p e t) a i j) t))
    (subst (x ∈_) (elements-append (history (select (Read.best p e t) a i j) t) (prefix p e a i j t)) mem)
... | inj₁ now = t , ≤-refl , subst (x ∈_) (elements-history _ t) now
... | inj₂ before with prefix-member p e a i j t x before
...   | s , lt , seen = s , m≤n⇒m≤1+n lt , seen

member-prefix : ∀ p e a i j t x s → s < t → x ∈ Read.history (select (Read.best p e s) a i j) s →
  x ∈ elements (prefix p e a i j t)
member-prefix p e a i j (suc t) x s (s≤s le) seen with s ≟ℕ t
... | yes refl = subst (x ∈_) (sym (elements-append (history (select (Read.best p e s) a i j) s)
    (prefix p e a i j s)))
  (∈-++⁺ˡ (subst (x ∈_) (sym (elements-history _ s)) seen))
... | no ne = subst (x ∈_) (sym (elements-append (history (select (Read.best p e t) a i j) t)
    (prefix p e a i j t)))
  (∈-++⁺ʳ (elements (history (select (Read.best p e t) a i j) t))
    (member-prefix p e a i j t x s (≤∧≢⇒< le ne) seen))

opaque
  prefixer : Tree
  prefixer = program
    (split (V "arg") "self" "rest"
      (split (V "rest") "pe" "aijt"
        (split (V "pe") "p" "e"
          (split (V "aijt") "aij" "t"
            (split (V "t") "_" "t′"
              (K appender ⋆ (K appender ⊗
                ((K historian ⋆ (K historian ⊗
                  ((K selector ⋆ ((K ranker ⋆ (K ranker ⊗ (V "p" ⊗ (V "e" ⊗ V "t′")))) ⊗ V "aij")) ⊗ V "t′")))
                ⊗ (V "self" ⋆ (V "self" ⊗ (V "pe" ⊗ (V "aij" ⊗ V "t′")))))))
              (K Nil))
            (K Nil))
          (K Nil))
        (K Nil))
      (K Nil))

  prefixes : ∀ p e a i j t →
    Gives prefixer (prefixer ∙ (p ∙ e) ∙ (a ∙ i ∙ j) ∙ numeral t) (prefix p e a i j t)
  prefixes p e a i j zero = gives (computed refl)
  prefixes p e a i j (suc t) = gives $ step refl $ step refl $ step refl $ step refl $ step refl $
    callᵉ quoteᵉ
      (pairᵉ quoteᵉ
        (pairᵉ
          (callᵉ quoteᵉ
            (pairᵉ quoteᵉ
              (pairᵉ (callᵉ quoteᵉ (pairᵉ (callᵉ quoteᵉ (computed refl) (ranks p e t)) (computed refl))
                (selects _ a i j)) (computed refl)))
            (histories _ t))
          (invoke refl refl (prefixes p e a i j t))))
      (appends _ _)

-- Whether stage t is a record of rank r: the least rank is r at t and was
-- higher, or absent, just before.
Below : Maybe ℕ → ℕ → Set
Below nothing r = ⊤
Below (just r′) r = r < r′

matches : Maybe ℕ → ℕ → Bool
matches nothing r = false
matches (just q) r with q ≟ℕ r
... | yes _ = true
... | no _ = false

lowered : Maybe ℕ → ℕ → Bool
lowered nothing r = true
lowered (just r′) r with r <? r′
... | yes _ = true
... | no _ = false

record? : Tree → Tree → ℕ → ℕ → Bool
record? p e r zero = false
record? p e r (suc s) = matches (Read.best p e (suc s)) r ∧ lowered (Read.best p e s) r

private
  numeral-injective : ∀ q r → numeral q ≡ numeral r → q ≡ r
  numeral-injective zero zero _ = refl
  numeral-injective (suc q) (suc r) eq = cong suc (numeral-injective q r (cong tail eq))
    where
      tail : Tree → Tree
      tail (_ ∙ y) = y
      tail t = t
  numeral-injective zero (suc r) ()
  numeral-injective (suc q) zero ()

  differ : ∀ q r → q ≢ r → numeral q ∙ Nil ≢ numeral r ∙ Nil
  differ q r ne eq = ne (numeral-injective q r (cong head eq))
    where
      head : Tree → Tree
      head (x ∙ _) = x
      head t = t

  checked-sound : ∀ m₀ m₁ r → (matches m₁ r ∧ lowered m₀ r) ≡ true → m₁ ≡ just r × Below m₀ r
  checked-sound m₀ (just q) r eq with q ≟ℕ r | eq
  checked-sound nothing (just q) .q eq | yes refl | _ = refl , tt
  checked-sound (just r′) (just q) .q eq | yes refl | eq′ with q <? r′ | eq′
  ... | yes lt | _ = refl , lt

  checked-complete : ∀ m₀ r → Below m₀ r → (matches (just r) r ∧ lowered m₀ r) ≡ true
  checked-complete m₀ r below with r ≟ℕ r
  ... | no ne = ⊥-elim (ne refl)
  checked-complete nothing r below | yes _ = refl
  checked-complete (just r′) r below | yes _ with r <? r′
  ... | yes _ = refl
  ... | no ge = ⊥-elim (ge below)

record-sound : ∀ p e r t → record? p e r t ≡ true →
  ∃ λ s → t ≡ suc s × Read.best p e (suc s) ≡ just r × Below (Read.best p e s) r
record-sound p e r (suc s) eq = s , refl , checked-sound _ _ r eq

record-complete : ∀ p e r s → Read.best p e (suc s) ≡ just r → Below (Read.best p e s) r →
  record? p e r (suc s) ≡ true
record-complete p e r s now before =
  subst (λ m → (matches m r ∧ lowered (Read.best p e s) r) ≡ true) (sym now) (checked-complete _ r before)

opaque
  recorder : Tree
  recorder = program
    (split (V "arg") "pe" "rt"
      (split (V "pe") "p" "e"
        (split (V "rt") "r" "t"
          (split (V "t") "_" "s"
            (bind "now" (K ranker ⋆ (K ranker ⊗ (V "p" ⊗ (V "e" ⊗ V "t"))))
              (same (V "now") (V "r" ⊗ K Nil)
                (bind "before" (K ranker ⋆ (K ranker ⊗ (V "p" ⊗ (V "e" ⊗ V "s"))))
                  (split (V "before") "r′" "_"
                    (K comparer ⋆ (K comparer ⊗ (V "r" ⊗ V "r′")))
                    (K (atom "True"))))
                (K (atom "False"))))
            (K (atom "False")))
          (K Nil))
        (K Nil))
      (K Nil))

  private
    compared : ∀ r r′ → Gives comparer (comparer ∙ numeral r ∙ numeral r′) (truth (lowered (just r′) r))
    compared r r′ with r <? r′ in decided
    ... | yes _ = answered decided
      where
        answered : ∀ {d} → (r <? r′) ≡ d → Gives comparer (comparer ∙ numeral r ∙ numeral r′) (truth (does d))
        answered refl = compares r r′
    ... | no _ = answered decided
      where
        answered : ∀ {d} → (r <? r′) ≡ d → Gives comparer (comparer ∙ numeral r ∙ numeral r′) (truth (does d))
        answered refl = compares r r′

    checked : ∀ p e r s m₀ m₁ → Gives ranker (ranker ∙ p ∙ e ∙ numeral (suc s)) (rank m₁) →
      Gives ranker (ranker ∙ p ∙ e ∙ numeral s) (rank m₀) →
      Gives recorder ((p ∙ e) ∙ numeral r ∙ numeral (suc s)) (truth (matches m₁ r ∧ lowered m₀ r))
    checked p e r s m₀ nothing g₁ g₀ = gives $ step refl $ step refl $ step refl $ step refl $
      letᵉ (invoke refl refl g₁) $ otherᵉ (computed refl) (computed refl) (λ ()) quoteᵉ
    checked p e r s m₀ (just q) g₁ g₀ with q ≟ℕ r
    ... | no ne = gives $ step refl $ step refl $ step refl $ step refl $
      letᵉ (invoke refl refl g₁) $ otherᵉ (computed refl) (computed refl) (differ q r ne) quoteᵉ
    checked p e r s nothing (just q) g₁ g₀ | yes refl = gives $ step refl $ step refl $ step refl $
      step refl $ letᵉ (invoke refl refl g₁) $ sameᵉ (computed refl) (computed refl) $
        letᵉ (invoke refl refl g₀) (computed refl)
    checked p e r s (just r′) (just q) g₁ g₀ | yes refl = gives $ step refl $ step refl $ step refl $
      step refl $ letᵉ (invoke refl refl g₁) $ sameᵉ (computed refl) (computed refl) $
        letᵉ (invoke refl refl g₀) $ step refl $ invoke refl refl (compared q r′)

  records : ∀ p e r t → Gives recorder ((p ∙ e) ∙ numeral r ∙ numeral t) (truth (record? p e r t))
  records p e r zero = gives (computed refl)
  records p e r (suc s) = checked p e r s _ _ (ranks p e (suc s)) (ranks p e s)
