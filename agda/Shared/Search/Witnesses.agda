{-# OPTIONS --safe #-}

module Shared.Search.Witnesses where

open import Data.Bool using (true)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Patterns using (0F)
open import Data.List using ([]; _∷_)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (zero; suc)
open import Data.Product using (∃; _,_; _×_)
open import Data.String using (String)
open import Data.String.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong)
open import Relation.Nullary using (does; yes; no; ¬_)

open import Base.Programs.Passed using (does-so; then-just; is)
open import Shared.Kernel.Bundle
open import Shared.Kernel.Equality using (_≟ᶠ_)
open import Shared.Kernel.Names using (slot)
open import Shared.Kernel.Rules
open import Shared.Kernel.Step
open import Shared.Kernel.Substitution using (abstract-instantiate; weaken-sub; instantiate-weaken)
open import Shared.Kernel.Syntax
open import Shared.Search.AtomSearch using (Stock; names; spare)
open import Shared.Search.Support using (Built; build; contains; call-support)
open import Shared.Evaluation.Evaluation using (Evalᵣ)

-- The last conjunct excludes pairs, including pair codes for numbers.
outside : Stock → Fm 1
outside [] = notPair
outside (a ∷ xs) = And (Imp (Equal (var (bound 0F)) (atom a)) Bot) (outside xs)

private
  refute : String → Tm 0 → Body
  refute a t = apply (ImpI p (apply (Clash (apply (Assume p)))))
    where p = Equal (atom a) t

  evidence : String → Stock → Body
  evidence a [] = apply (AllI (slot 0) (apply (AllI (slot 1)
    (refute a (var (free (slot 0)) ∙ var (free (slot 1)))))))
  evidence a (b ∷ xs) = apply (AndI (refute a (atom b)) (evidence a xs))

  deletes : ∀ p → delete p (p ∷ []) ≡ []
  deletes p with p ≟ᶠ p
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)

  different : ∀ a b → a ≢ b → clashing (atom a) (atom b) ≡ true
  different a b ne with a ≟ b in test
  ... | yes e = ⊥-elim (ne e)
  ... | no _ rewrite cong does test = refl

  refuted : ∀ m a t → clashing (atom a) t ≡ true →
    checkBundle m (bundle [] (refute a t)) ≡ just ([] ⊦ Imp (Equal (atom a) t) Bot)
  refuted m a t ok rewrite ok | deletes (Equal (atom a) t) = refl

  verified : ∀ m a xs → a ∉ xs →
    checkBundle m (bundle [] (evidence a xs)) ≡ just ([] ⊦ instantiate (atom a) (outside xs))
  verified m a [] _ rewrite deletes (Equal (atom a) (var (free (slot 0)) ∙ var (free (slot 1)))) = refl
  verified m a (b ∷ xs) fresh-a
    rewrite refuted m a (atom b) (different a b λ e → fresh-a (here e))
          | verified m a xs (λ p → fresh-a (there p)) = refl

direct : Stock → Tm 0 → Entries → Body → Bundle
direct xs t es b = bundle es (apply (ExI (outside xs) t b))

accepted-literal : ∀ m xs a → a ∉ xs →
  checkBundle m (direct xs (atom a) [] (evidence a xs)) ≡ just ([] ⊦ Ex (outside xs))
accepted-literal m xs a away
  rewrite verified m a xs away
        | does-so (instantiate (atom a) (outside xs) ≟ᶠ instantiate (atom a) (outside xs)) refl = refl

Explicit : Logic → Stock → Tm 0 → Set
Explicit m xs t = ∃ λ es → ∃ λ b →
  checkBundle m (direct xs t es b) ≡ just ([] ⊦ Ex (outside xs))

provable : ∀ m xs → ∃ λ t → Explicit m xs t
provable m xs with spare xs
... | a , away = atom a , [] , evidence a xs , accepted-literal m xs a away

private
  premise : ∀ m xs t es b →
    checkBundle m (direct xs t es b) ≡ just ([] ⊦ Ex (outside xs)) →
    [] ⊢[ m ] instantiate t (outside xs)
  premise m xs t es b ok with checkBundle m (bundle es b) in run | ok
  ... | nothing | ()
  ... | just (g ⊦ p) | applied with then-just (does (p ≟ᶠ instantiate t (outside xs))) applied
  ...   | same , refl with is (p ≟ᶠ instantiate t (outside xs)) same
  ...     | refl = derives m (bundle es b) run

  is-leaf : ∀ {m t} xs → [] ⊢[ m ] instantiate t (outside xs) → [] ⊢[ m ] instantiate t notPair
  is-leaf [] d = d
  is-leaf (_ ∷ xs) d = is-leaf xs (andE2 d)

  excluded : ∀ {m a} xs → [] ⊢[ m ] instantiate (atom a) (outside xs) →
    a ∈ xs → [] ⊢[ m ] Bot
  excluded (_ ∷ xs) d (here refl) = impE (andE1 d) (refl′ _)
  excluded (_ ∷ xs) d (there e) = excluded xs (andE2 d) e

  halves : ∀ {m} l r → [] ⊢[ m ] instantiate (l ∙ r) notPair → [] ⊢[ m ] Bot
  halves l r d with allE r (allE l d)
  ... | e rewrite weaken-sub (at l) (weaken l) | weaken-sub (at l) (weaken r)
                | instantiate-weaken l l | instantiate-weaken l r
                | instantiate-weaken r l | instantiate-weaken r r = impE e (refl′ _)

  arbitrary : ∀ {m} x → [] ⊢[ m ] instantiate (var (free x)) notPair → [] ⊢[ m ] Bot
  arbitrary x d with allI x [] d
  ... | e rewrite abstract-instantiate x notPair refl = halves Nil Nil (allE (Nil ∙ Nil) e)

New : Stock → Tm 0 → Set
New xs t = ∃ λ a → t ≡ atom a × a ∉ xs

sufficient : ∀ m xs t → New xs t → Explicit m xs t
sufficient m xs .(atom a) (a , refl , away) = [] , evidence a xs , accepted-literal m xs a away

-- Any representation that includes the literal of a direct witness.
Reports : Logic → Stock → Tree → Set
Reports m xs v = ∃ λ t → Explicit m xs t × (∀ a → t ≡ atom a → a ∈ names v)

challenge : Tree → Tree
challenge f = atom "S" ∙ Zero ∙ f

private
  numbers : ∀ f i → Built (names (challenge f)) (numeral i)
  numbers f zero = there (here refl)
  numbers f (suc i) = here refl , numbers f i

module Consistent (m : Logic) (con : ¬ ([] ⊢[ m ] Bot)) where
  necessary : ∀ xs t → Explicit m xs t → New xs t
  necessary xs (atom a) (es , b , ok) =
    a , refl , λ old → con (excluded xs (premise m xs (atom a) es b ok) old)
  necessary xs (l ∙ r) (es , b , ok) =
    ⊥-elim (con (halves l r (is-leaf xs (premise m xs (l ∙ r) es b ok))))
  necessary xs (var (free x)) (es , b , ok) =
    ⊥-elim (con (arbitrary x (is-leaf xs (premise m xs (var (free x)) es b ok))))

  missed : ∀ f {u k v} → Built (names (challenge f)) u →
    Evalᵣ k Nil (CApp (CQuote f) (CQuote u)) v → ¬ Reports m (names (challenge f)) v
  missed f {v = v} input run (t , accepted′ , literal) with necessary _ t accepted′
  ... | a , eq , absent = absent (contains v output (literal a eq))
    where
      output = call-support run (build f (λ p → there (there p))) input

  no-stream : ∀ f i {k v} → Evalᵣ k Nil (CApp (CQuote f) (CQuote (numeral i))) v →
    ¬ Reports m (names (challenge f)) v
  no-stream f i = missed f (numbers f i)

  no-search : ∀ f i {k v} →
    Evalᵣ k Nil (CApp (CQuote f) (CQuote (challenge f ∙ numeral i))) v →
    ¬ Reports m (names (challenge f)) v
  no-search f i = missed f (build (challenge f) (λ p → p) , numbers f i)
