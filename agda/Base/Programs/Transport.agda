{-# OPTIONS --safe #-}

-- Formulas put for the atoms of the order on notations.
--
-- Each of the three atoms of the order is replaced by a formula of its
-- arguments: for N x one of x, for L x y and E p x ones of both. If the
-- formulas commute with substitution and mention no name but their
-- arguments', a first-order proof stays one: every test a rule makes of
-- formulas is one that the replacement keeps, and the hypotheses it
-- leaves are among the hypotheses replaced.
open import Data.Bool using (Bool; true; false; _∨_)
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Shared.Kernel.Names as Names using (Name)
open import Shared.Kernel.Step as Step using (mentions; mentionsᵗ)
open import Shared.Kernel.Syntax as Syntax using (Tm; Fm; Var; sub; subst)

module Base.Programs.Transport
  (Nᶠ : ∀ {n} → Tm n → Fm n)
  (Lᶠ Eᶠ : ∀ {n} → Tm n → Tm n → Fm n)
  (N-sub : ∀ {a b} (σ : Var a → Tm b) x → subst σ (Nᶠ x) ≡ Nᶠ (sub σ x))
  (L-sub : ∀ {a b} (σ : Var a → Tm b) x y → subst σ (Lᶠ x y) ≡ Lᶠ (sub σ x) (sub σ y))
  (E-sub : ∀ {a b} (σ : Var a → Tm b) x y → subst σ (Eᶠ x y) ≡ Eᶠ (sub σ x) (sub σ y))
  (N-names : ∀ {n} z (x : Tm n) → mentions z (Nᶠ x) ≡ mentionsᵗ z x)
  (L-names : ∀ {n} z (x y : Tm n) → mentions z (Lᶠ x y) ≡ mentionsᵗ z x ∨ mentionsᵗ z y)
  (E-names : ∀ {n} z (x y : Tm n) → mentions z (Eᶠ x y) ≡ mentionsᵗ z x ∨ mentionsᵗ z y)
  where

open import Data.Bool using (_∧_)
open import Data.Bool.Properties using (∨-identityʳ)
open import Data.Bool.ListAction using (any)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Integer using (+_; -[1+_])
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻; ∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (yes; no; does)

open import Shared.Kernel.Equality as Equality using (_≟ᶠ_)
open import Shared.Reflection.FirstOrder as FirstOrder using (allowed; first-order; Holds; step-holds)
open import Shared.Reflection.Derivations allowed (λ _ e → e)
open import Base.Programs.Passed as Passed
open import Shared.Kernel.Rules as Rules using (delete; forPairs)
open import Shared.Kernel.Step as Step
open import Shared.Kernel.Syntax as Syntax hiding (Tm; Fm; Var; sub; subst)
import Shared.Kernel.Syntax as S

private
  variable
    n a b : ℕ

-- The replacement.

put₂ : S.Pred → S.Tm n → S.Tm n → S.Fm n
put₂ (SameType (+ 0)) x y = Lᶠ x y
put₂ (SameType (+ 1)) x y = Nᶠ x
put₂ (SameType (+ 2)) x y = Eᶠ x y
put₂ p x y = Atomic p (x ∷ y ∷ [])

put : S.Fm n → S.Fm n
put (Equal s t) = Equal s t
put (Atomic p (x ∷ y ∷ [])) = put₂ p x y
put (Atomic p ts) = Atomic p ts
put Bot = Bot
put (And p q) = And (put p) (put q)
put (Or p q) = Or (put p) (put q)
put (Imp p q) = Imp (put p) (put q)
put (All p) = All (put p)
put (Ex p) = Ex (put p)

-- It commutes with substitution.

private
  put₂-sub : ∀ (σ : S.Var a → S.Tm b) (p : S.Pred) x y → S.subst σ (put₂ p x y) ≡ put₂ p (S.sub σ x) (S.sub σ y)
  put₂-sub σ (SameType (+ 0)) x y = L-sub σ x y
  put₂-sub σ (SameType (+ 1)) x y = N-sub σ x
  put₂-sub σ (SameType (+ 2)) x y = E-sub σ x y
  put₂-sub σ (SameType (+ ℕ.suc (ℕ.suc (ℕ.suc _)))) x y = refl
  put₂-sub σ (SameType -[1+ _ ]) x y = refl
  put₂-sub σ Evaluates x y = refl
  put₂-sub σ (SameMember _) x y = refl

put-sub : (σ : S.Var a → S.Tm b) (p : S.Fm a) → S.subst σ (put p) ≡ put (S.subst σ p)
put-sub σ (Equal s t) = refl
put-sub σ (Atomic p []) = refl
put-sub σ (Atomic p (x ∷ [])) = refl
put-sub σ (Atomic p (x ∷ y ∷ [])) = put₂-sub σ p x y
put-sub σ (Atomic p (x ∷ y ∷ z ∷ zs)) = refl
put-sub σ Bot = refl
put-sub σ (And p q) = cong₂ And (put-sub σ p) (put-sub σ q)
put-sub σ (Or p q) = cong₂ Or (put-sub σ p) (put-sub σ q)
put-sub σ (Imp p q) = cong₂ Imp (put-sub σ p) (put-sub σ q)
put-sub σ (All p) = cong All (put-sub (under σ) p)
put-sub σ (Ex p) = cong Ex (put-sub (under σ) p)

put-instantiate : ∀ t (q : S.Fm 1) → put (instantiate t q) ≡ instantiate t (put q)
put-instantiate t q = sym (put-sub (at t) q)

put-abstract : ∀ x (p : S.Fm 0) → put (abstract′ x p) ≡ abstract′ x (put p)
put-abstract x p = sym (put-sub (binding x) p)

put-forPairs : ∀ (M : S.Fm 1) → put (forPairs M) ≡ forPairs (put M)
put-forPairs M =
  cong₂ (λ A B → All (All (Imp A B))) (sym (put-sub (at (var (bound 1F))) M))
    (cong₂ Imp (sym (put-sub (at (var (bound 0F))) M)) (sym (put-sub (at (var (bound 1F) ∙ var (bound 0F))) M)))

-- It mentions no name the formula does not.

private
  neither : ∀ {b c} → b ≡ false → c ≡ false → b ∨ c ≡ false
  neither refl refl = refl

  put₂-names :
    ∀ z p (x y : S.Tm n) → mentionsᵗ z x ≡ false → mentionsᵗ z y ≡ false → mentions z (put₂ p x y) ≡ false
  put₂-names z (SameType (+ 0)) x y nx ny = trans (L-names z x y) (neither nx ny)
  put₂-names z (SameType (+ 1)) x y nx ny = trans (N-names z x) nx
  put₂-names z (SameType (+ 2)) x y nx ny = trans (E-names z x y) (neither nx ny)
  put₂-names z (SameType (+ ℕ.suc (ℕ.suc (ℕ.suc _)))) x y nx ny = neither nx (neither ny refl)
  put₂-names z (SameType -[1+ _ ]) x y nx ny = neither nx (neither ny refl)
  put₂-names z Evaluates x y nx ny = neither nx (neither ny refl)
  put₂-names z (SameMember _) x y nx ny = neither nx (neither ny refl)

put-names : ∀ z (p : S.Fm n) → mentions z p ≡ false → mentions z (put p) ≡ false
put-names z (Equal s t) none = none
put-names z (Atomic p []) none = none
put-names z (Atomic p (x ∷ [])) none = none
put-names z (Atomic p (x ∷ y ∷ [])) none with both-false (mentionsᵗ z x) none
... | nx , rest with both-false (mentionsᵗ z y) rest
... | ny , _ = put₂-names z p x y nx ny
put-names z (Atomic p (x ∷ y ∷ w ∷ ws)) none = none
put-names z Bot none = none
put-names z (And p q) none with both-false (mentions z p) none
... | np , nq = neither (put-names z p np) (put-names z q nq)
put-names z (Or p q) none with both-false (mentions z p) none
... | np , nq = neither (put-names z p np) (put-names z q nq)
put-names z (Imp p q) none with both-false (mentions z p) none
... | np , nq = neither (put-names z p np) (put-names z q nq)
put-names z (All p) none = put-names z p none
put-names z (Ex p) none = put-names z p none

-- The hypotheses replaced.

private
  ++ˡ : ∀ (g d : List (S.Fm 0)) → map put g ⊆ map put (g ++ d)
  ++ˡ g d m with ∈-map⁻ put m
  ... | h , k , refl = ∈-map⁺ put (∈-++⁺ˡ k)

  ++ʳ : ∀ (g d : List (S.Fm 0)) → map put d ⊆ map put (g ++ d)
  ++ʳ g d m with ∈-map⁻ put m
  ... | h , k , refl = ∈-map⁺ put (∈-++⁺ʳ g k)

  -- Those of g, past p.
  spread : ∀ p (g : List (S.Fm 0)) → map put g ⊆ put p ∷ map put (delete p g)
  spread p (h ∷ g) m with h ≟ᶠ p | m
  ... | yes refl | here e = here e
  ... | yes refl | there m′ = spread p g m′
  ... | no _ | here e = there (here e)
  ... | no _ | there m′ with spread p g m′
  ...   | here e = here e
  ...   | there m″ = there (there m″)

  unmentioned : ∀ x (g : List (S.Fm 0)) → any (mentions x) g ≡ false → ∀ {h} → h ∈ map put g → mentions x h ≡ false
  unmentioned x (h ∷ g) none (here refl) with both-false (mentions x h) none
  ... | here-none , _ = put-names x h here-none
  unmentioned x (h ∷ g) none (there m) with both-false (mentions x h) none
  ... | _ , rest = unmentioned x g rest m

-- Each rule, replaced.

Moved : Sequent → Set
Moved (g ⊦ p) = map put g ⊩ put p

private
  step-moves : ∀ r {s} → allowed (forget r) ≡ true → Premises Moved r → step r ≡ just s → Moved s
  step-moves (Assume p) _ _ refl = hyp (here refl)
  step-moves (ImpI p (g ⊦ q)) _ d refl = impI (weak (spread p g) d)
  step-moves (ImpE (g ⊦ Imp p′ q) (d ⊦ p)) _ (d₁ , d₂) ok with then-just (does (p ≟ᶠ p′)) ok
  ... | agree , refl with is (p ≟ᶠ p′) agree
  ... | refl = impE (weak (++ˡ g d) d₁) (weak (++ʳ g d) d₂)
  step-moves (AndI (g ⊦ p) (d ⊦ q)) _ (d₁ , d₂) refl = andI (weak (++ˡ g d) d₁) (weak (++ʳ g d) d₂)
  step-moves (AndE1 (g ⊦ And p _)) _ d refl = andE1 d
  step-moves (AndE2 (g ⊦ And _ q)) _ d refl = andE2 d
  step-moves (OrI1 (g ⊦ p) q) _ d refl = orI1 d
  step-moves (OrI2 p (g ⊦ q)) _ d refl = orI2 d
  step-moves (OrE (g ⊦ Or p q) (d₁ ⊦ r₁) (d₂ ⊦ r₂)) _ (e₀ , e₁ , e₂) ok with then-just (does (r₁ ≟ᶠ r₂)) ok
  ... | agree , refl with is (r₁ ≟ᶠ r₂) agree
  ... | refl =
    orE (weak (++ˡ g _) e₀)
      (weak (λ m → into-p (spread p d₁ m)) e₁)
      (weak (λ m → into-q (spread q d₂ m)) e₂)
    where
      Λ = g ++ delete p d₁ ++ delete q d₂

      into-p : ∀ {h} → h ∈ put p ∷ map put (delete p d₁) → h ∈ put p ∷ map put Λ
      into-p (here e) = here e
      into-p (there m) = there (++ʳ g _ (++ˡ (delete p d₁) (delete q d₂) m))

      into-q : ∀ {h} → h ∈ put q ∷ map put (delete q d₂) → h ∈ put q ∷ map put Λ
      into-q (here e) = here e
      into-q (there m) = there (++ʳ g _ (++ʳ (delete p d₁) (delete q d₂) m))
  step-moves (BotE p (g ⊦ Bot)) _ d refl = botE d
  step-moves (AllI x (g ⊦ p)) _ d ok with else-just (any (mentions x) g) ok
  ... | none , refl = conv (cong All (sym (put-abstract x p))) (allI-at x d (unmentioned x g none))
  step-moves (AllE t (g ⊦ All q)) _ d refl = conv (sym (put-instantiate t q)) (allE d t)
  step-moves (ExI q t (g ⊦ p)) _ d ok with then-just (does (p ≟ᶠ instantiate t q)) ok
  ... | agree , refl with is (p ≟ᶠ instantiate t q) agree
  ... | refl = exI (put q) t (conv (put-instantiate t q) d)
  step-moves (ExE x (g ⊦ Ex q) (d ⊦ r)) _ (d₁ , d₂) ok
    with else-just (mentions x q ∨ mentions x r ∨ any (mentions x) (delete (instantiate (var (free x)) q) d)) ok
  ... | none , refl with both-false (mentions x q) none
  ... | noneᵠ , others with both-false (mentions x r) others
  ... | noneʳ , noneᵈ =
    weak joined
      (exE-at x d₁ (weak into d₂) (put-names x q noneᵠ) (put-names x r noneʳ) (unmentioned x rest noneᵈ))
    where
      inst = instantiate (var (free x)) q
      rest = delete inst d

      into : ∀ {h} → h ∈ map put d → h ∈ instantiate (var (free x)) (put q) ∷ map put rest
      into m with spread inst d m
      ... | here e = here (trans e (put-instantiate (var (free x)) q))
      ... | there m′ = there m′

      joined : map put g ++ map put rest ⊆ map put (g ++ rest)
      joined m with ∈-++⁻ (map put g) m
      ... | inj₁ k = ++ˡ g rest k
      ... | inj₂ k = ++ʳ g rest k
  step-moves (Refl t) _ _ refl = refl′ t
  step-moves (Subst motive (g ⊦ Equal s t) (d ⊦ p)) _ (d₁ , d₂) ok
    with then-just (does (p ≟ᶠ instantiate s motive)) ok
  ... | agree , refl with is (p ≟ᶠ instantiate s motive) agree
  ... | refl =
    conv (sym (put-instantiate t motive))
      (≡-subst (put motive) (weak (++ˡ g d) d₁) (conv (put-instantiate s motive) (weak (++ʳ g d) d₂)))
  step-moves (PairInj1 (g ⊦ Equal (_ ∙ _) (_ ∙ _))) _ d refl = pairInj1 d
  step-moves (PairInj2 (g ⊦ Equal (_ ∙ _) (_ ∙ _))) _ d refl = pairInj2 d
  step-moves (Clash (g ⊦ Equal s t)) _ d ok with then-just (clashing s t) ok
  ... | differ , refl = clash d differ
  step-moves (EqDec s t) _ _ refl = eqDec s t
  step-moves (Induct motive (g ⊦ atomCase) (d ⊦ pairCase)) _ (d₁ , d₂) ok
    with then-just (does (atomCase ≟ᶠ All (Imp notPair motive)) ∧ does (pairCase ≟ᶠ forPairs motive)) ok
  ... | agree , refl with both-true (does (atomCase ≟ᶠ All (Imp notPair motive))) agree
  ... | agreeᵃ , agreeᵖ
    with is (atomCase ≟ᶠ All (Imp notPair motive)) agreeᵃ | is (pairCase ≟ᶠ forPairs motive) agreeᵖ
  ... | refl | refl =
    by-induction (put motive) (weak (++ˡ g d) d₁) (conv (put-forPairs motive) (weak (++ʳ g d) d₂))
  step-moves (Cited _ _) _ d refl = d

-- So what a first-order proof proves, replaced, a first-order proof
-- proves from the hypotheses replaced.
transported : ∀ π {g p} → first-order π ≡ true → check π ≡ just (g ⊦ p) → map put g ⊩ put p
transported π used accepted =
  Using.checked allowed Moved step-moves π
    (trans (same-test {P = Moved} {keeps = step-moves} π) (trans (sym (same-test {P = Holds} {keeps = step-holds} π)) used))
    accepted

moved : ∀ {p} → [] ⊩ p → [] ⊩ put p
moved (proved π g f a w) = weak empty (transported π (trans (same-test {P = Holds} {keeps = step-holds} π) f) a)
  where
    empty : map put g ⊆ []
    empty m with ∈-map⁻ put m
    ... | _ , k , _ with w k
    ... | ()
