{-# OPTIONS --safe #-}

-- Proofs built rule by rule.
--
-- `Γ ⊩ p` is a proof made with the rules allowed, among them those of the
-- connectives, the quantifiers, equality and induction, that the checker
-- accepts as proving p from hypotheses among Γ. Each of those rules gives
-- a way to build one. Generalising and eliminating an existential take a
-- proof for every name, and use one that nothing proved so far mentions.
open import Data.Bool using (Bool; true)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Shared.Reflection.FirstOrder as FirstOrder
open import Shared.Kernel.Step as Step using (Rule)

module Shared.Reflection.Derivations
  (allowed : Rule ⊤ → Bool)
  (logical : ∀ r → FirstOrder.allowed r ≡ true → allowed r ≡ true)
  where

open import Data.Bool using (true; false; _∧_; _∨_)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.Bool.ListAction using (any)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻; ∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc; _⊔_; _≤_; _<_)
import Data.Nat.Properties as ℕₚ
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)

open import Shared.Kernel.Equality as Equality using (_≟ᶠ_)
open import Shared.Kernel.Names as Names
open import Base.Programs.Passed as Passed using (does-so)
open import Shared.Kernel.Rules as Rules using (delete; forPairs)
open import Shared.Kernel.Step as Step
open import Shared.Kernel.Substitution as Substitution
open import Shared.Kernel.Syntax as Syntax

-- Whether a proof is made with those rules only.
open Using allowed (λ _ → ⊤) (λ _ _ _ _ → tt) public using (uses)

infix 2 _⊩_

record _⊩_ (Γ : List (Fm 0)) (p : Fm 0) : Set where
  constructor proved
  field
    made : Proof
    from : List (Fm 0)
    first : uses made ≡ true
    accepted : check made ≡ just (from ⊦ p)
    among : from ⊆ Γ

private
  variable
    n : ℕ
    Γ Δ : List (Fm 0)
    p q r : Fm 0
    s t a b c e : Tm 0

  self : (p : Fm 0) → does (p ≟ᶠ p) ≡ true
  self p = does-so (p ≟ᶠ p) refl

  -- A rule of the logic, with what its premises use.
  rule : ∀ r {b} → FirstOrder.allowed r ≡ true → b ≡ true → allowed r ∧ b ≡ true
  rule r a f rewrite logical r a | f = refl

  both : ∀ {b c} → b ≡ true → c ≡ true → b ∧ c ≡ true
  both refl refl = refl

  does-not : ∀ {P : Set} (d : Dec P) → ¬ P → does d ≡ false
  does-not (yes x) n = ⊥-elim (n x)
  does-not (no _) n = refl

  ++⊆ : ∀ {g d : List (Fm 0)} → g ⊆ Γ → d ⊆ Γ → g ++ d ⊆ Γ
  ++⊆ {g = g} sg sd m with ∈-++⁻ g m
  ... | inj₁ m′ = sg m′
  ... | inj₂ m′ = sd m′

  past : p ≢ q → p ∈ q ∷ Γ → p ∈ Γ
  past d (here e) = ⊥-elim (d e)
  past d (there m) = m

  delete-⊆ : ∀ p (g : List (Fm 0)) → g ⊆ p ∷ Γ → delete p g ⊆ Γ
  delete-⊆ p (h ∷ g) s m with h ≟ᶠ p | m
  ... | yes _ | m′ = delete-⊆ p g (λ m″ → s (there m″)) m′
  ... | no d | here refl = past d (s (here refl))
  ... | no d | there m′ = delete-⊆ p g (λ m″ → s (there m″)) m′

-- A name that a list of formulas does not mention: a slot past those
-- they mention.

slotᵗ : Tm n → ℕ
slotᵗ (atom _) = 0
slotᵗ (l ∙ r) = slotᵗ l ⊔ slotᵗ r
slotᵗ (var (bound _)) = 0
slotᵗ (var (free (named _))) = 0
slotᵗ (var (free (slot k))) = suc k

slotˢ : List (Tm n) → ℕ
slotˢ [] = 0
slotˢ (t ∷ ts) = slotᵗ t ⊔ slotˢ ts

slotᶠ : Fm n → ℕ
slotᶠ (Equal s t) = slotᵗ s ⊔ slotᵗ t
slotᶠ (Atomic _ ts) = slotˢ ts
slotᶠ Bot = 0
slotᶠ (And p q) = slotᶠ p ⊔ slotᶠ q
slotᶠ (Or p q) = slotᶠ p ⊔ slotᶠ q
slotᶠ (Imp p q) = slotᶠ p ⊔ slotᶠ q
slotᶠ (All p) = slotᶠ p
slotᶠ (Ex p) = slotᶠ p

slots : List (Fm 0) → ℕ
slots [] = 0
slots (p ∷ g) = slotᶠ p ⊔ slots g

new : List (Fm 0) → Name
new Γ = slot (slots Γ)

private
  left : ∀ {i j k} → i ⊔ j ≤ k → i ≤ k
  left le = ℕₚ.≤-trans (ℕₚ.m≤m⊔n _ _) le

  right : ∀ {i j k} → i ⊔ j ≤ k → j ≤ k
  right le = ℕₚ.≤-trans (ℕₚ.m≤n⊔m _ _) le

  not-slotᵗ : ∀ {k} (t : Tm n) → slotᵗ t ≤ k → mentionsᵗ (slot k) t ≡ false
  not-slotᵗ (atom _) _ = refl
  not-slotᵗ (l ∙ r) le rewrite not-slotᵗ l (left le) | not-slotᵗ r (right le) = refl
  not-slotᵗ (var (bound _)) _ = refl
  not-slotᵗ (var (free (named _))) _ = refl
  not-slotᵗ {k = k} (var (free (slot j))) le =
    does-not (slot j ≟ⁿ slot k) λ { refl → ℕₚ.<-irrefl refl le }

  not-slotˢ : ∀ {k} (ts : List (Tm n)) → slotˢ ts ≤ k → mentionsˢ (slot k) ts ≡ false
  not-slotˢ [] _ = refl
  not-slotˢ (t ∷ ts) le rewrite not-slotᵗ t (left le) | not-slotˢ ts (right le) = refl

  not-slotᶠ : ∀ {k} (p : Fm n) → slotᶠ p ≤ k → mentions (slot k) p ≡ false
  not-slotᶠ (Equal s t) le rewrite not-slotᵗ s (left le) | not-slotᵗ t (right le) = refl
  not-slotᶠ (Atomic _ ts) le = not-slotˢ ts le
  not-slotᶠ Bot _ = refl
  not-slotᶠ (And p q) le rewrite not-slotᶠ p (left le) | not-slotᶠ q (right le) = refl
  not-slotᶠ (Or p q) le rewrite not-slotᶠ p (left le) | not-slotᶠ q (right le) = refl
  not-slotᶠ (Imp p q) le rewrite not-slotᶠ p (left le) | not-slotᶠ q (right le) = refl
  not-slotᶠ (All p) le = not-slotᶠ p le
  not-slotᶠ (Ex p) le = not-slotᶠ p le

  within-slots : ∀ Γ {p} → p ∈ Γ → slotᶠ p ≤ slots Γ
  within-slots (p ∷ Γ) (here refl) = ℕₚ.m≤m⊔n _ _
  within-slots (q ∷ Γ) (there m) = ℕₚ.≤-trans (within-slots Γ m) (ℕₚ.m≤n⊔m _ _)

new-not-in : ∀ Γ {p} → p ∈ Γ → mentions (new Γ) p ≡ false
new-not-in Γ {p} m = not-slotᶠ p (within-slots Γ m)

none-of : ∀ x (g : List (Fm 0)) → (∀ {p} → p ∈ g → mentions x p ≡ false) → any (mentions x) g ≡ false
none-of x [] _ = refl
none-of x (p ∷ g) f rewrite f (here refl) = none-of x g (λ m → f (there m))

-- The rules.

weak : Γ ⊆ Δ → Γ ⊩ p → Δ ⊩ p
weak s (proved π g f a w) = proved π g f a (λ m → s (w m))

conv : p ≡ q → Γ ⊩ p → Γ ⊩ q
conv refl d = d

hyp : p ∈ Γ → Γ ⊩ p
hyp {p = p} m = proved (proof (Assume p)) (p ∷ []) (rule (Assume p) refl refl) refl λ { (here refl) → m }

impI : p ∷ Γ ⊩ q → Γ ⊩ Imp p q
impI {p = p} {q = q} (proved π g f a w) =
  proved (proof (ImpI p π)) (delete p g) (rule (ImpI p tt) refl f) acc (delete-⊆ p g w)
  where
    acc : check (proof (ImpI p π)) ≡ just (delete p g ⊦ Imp p q)
    acc rewrite a = refl

impE : Γ ⊩ Imp p q → Γ ⊩ p → Γ ⊩ q
impE {p = p} {q = q} (proved π g f a w) (proved π′ d f′ a′ w′) =
  proved (proof (ImpE π π′)) (g ++ d) (rule (ImpE tt tt) refl (both f f′)) acc (++⊆ w w′)
  where
    acc : check (proof (ImpE π π′)) ≡ just (g ++ d ⊦ q)
    acc rewrite a | a′ | self p = refl

andI : Γ ⊩ p → Γ ⊩ q → Γ ⊩ And p q
andI {p = p} {q = q} (proved π g f a w) (proved π′ d f′ a′ w′) =
  proved (proof (AndI π π′)) (g ++ d) (rule (AndI tt tt) refl (both f f′)) acc (++⊆ w w′)
  where
    acc : check (proof (AndI π π′)) ≡ just (g ++ d ⊦ And p q)
    acc rewrite a | a′ = refl

andE1 : Γ ⊩ And p q → Γ ⊩ p
andE1 {p = p} (proved π g f a w) = proved (proof (AndE1 π)) g (rule (AndE1 tt) refl f) acc w
  where
    acc : check (proof (AndE1 π)) ≡ just (g ⊦ p)
    acc rewrite a = refl

andE2 : Γ ⊩ And p q → Γ ⊩ q
andE2 {q = q} (proved π g f a w) = proved (proof (AndE2 π)) g (rule (AndE2 tt) refl f) acc w
  where
    acc : check (proof (AndE2 π)) ≡ just (g ⊦ q)
    acc rewrite a = refl

orI1 : Γ ⊩ p → Γ ⊩ Or p q
orI1 {p = p} {q = q} (proved π g f a w) = proved (proof (OrI1 π q)) g (rule (OrI1 tt q) refl f) acc w
  where
    acc : check (proof (OrI1 π q)) ≡ just (g ⊦ Or p q)
    acc rewrite a = refl

orI2 : Γ ⊩ q → Γ ⊩ Or p q
orI2 {q = q} {p = p} (proved π g f a w) = proved (proof (OrI2 p π)) g (rule (OrI2 p tt) refl f) acc w
  where
    acc : check (proof (OrI2 p π)) ≡ just (g ⊦ Or p q)
    acc rewrite a = refl

orE : Γ ⊩ Or p q → p ∷ Γ ⊩ r → q ∷ Γ ⊩ r → Γ ⊩ r
orE {p = p} {q = q} {r = r} (proved π g f a w) (proved π₁ d₁ f₁ a₁ w₁) (proved π₂ d₂ f₂ a₂ w₂) =
  proved (proof (OrE π π₁ π₂)) (g ++ delete p d₁ ++ delete q d₂)
    (rule (OrE tt tt tt) refl (both f (both f₁ f₂))) acc
    (++⊆ w (++⊆ (delete-⊆ p d₁ w₁) (delete-⊆ q d₂ w₂)))
  where
    acc : check (proof (OrE π π₁ π₂)) ≡ just (g ++ delete p d₁ ++ delete q d₂ ⊦ r)
    acc rewrite a | a₁ | a₂ | self r = refl

botE : Γ ⊩ Bot → Γ ⊩ p
botE {p = p} (proved π g f a w) = proved (proof (BotE p π)) g (rule (BotE p tt) refl f) acc w
  where
    acc : check (proof (BotE p π)) ≡ just (g ⊦ p)
    acc rewrite a = refl

allE : ∀ {S} → Γ ⊩ All S → ∀ t → Γ ⊩ instantiate t S
allE {S = S} (proved π g f a w) t = proved (proof (AllE t π)) g (rule (AllE t tt) refl f) acc w
  where
    acc : check (proof (AllE t π)) ≡ just (g ⊦ instantiate t S)
    acc rewrite a = refl

exI : ∀ S t → Γ ⊩ instantiate t S → Γ ⊩ Ex S
exI S t (proved π g f a w) = proved (proof (ExI S t π)) g (rule (ExI S t tt) refl f) acc w
  where
    acc : check (proof (ExI S t π)) ≡ just (g ⊦ Ex S)
    acc rewrite a | self (instantiate t S) = refl

-- For every name, so for one not in the hypotheses.
allI : ∀ S → ((x : Name) → Γ ⊩ instantiate (var (free x)) S) → Γ ⊩ All S
allI {Γ = Γ} S k = go (k x)
  where
    x : Name
    x = new (All S ∷ Γ)

    go : Γ ⊩ instantiate (var (free x)) S → Γ ⊩ All S
    go (proved π g f a w) = proved (proof (AllI x π)) g (rule (AllI x tt) refl f) acc w
      where
        none : any (mentions x) g ≡ false
        none = none-of x g λ m → new-not-in (All S ∷ Γ) (there (w m))

        unbound : mentions x S ≡ false
        unbound = new-not-in (All S ∷ Γ) (here refl)

        acc : check (proof (AllI x π)) ≡ just (g ⊦ All S)
        acc rewrite a | none | abstract-instantiate x S unbound = refl

exE : ∀ {S} → Γ ⊩ Ex S → ((x : Name) → instantiate (var (free x)) S ∷ Γ ⊩ r) → Γ ⊩ r
exE {Γ = Γ} {r = r} {S = S} (proved π g f a w) k = go (k x)
  where
    x : Name
    x = new (Ex S ∷ r ∷ Γ)

    inst : Fm 0
    inst = instantiate (var (free x)) S

    go : inst ∷ Γ ⊩ r → Γ ⊩ r
    go (proved π′ d f′ a′ w′) =
      proved (proof (ExE x π π′)) (g ++ delete inst d) (rule (ExE x tt tt) refl (both f f′)) acc
        (++⊆ w (delete-⊆ inst d w′))
      where
        unbound : mentions x S ≡ false
        unbound = new-not-in (Ex S ∷ r ∷ Γ) (here refl)

        not-concluded : mentions x r ≡ false
        not-concluded = new-not-in (Ex S ∷ r ∷ Γ) (there (here refl))

        none : any (mentions x) (delete inst d) ≡ false
        none = none-of x (delete inst d) λ m →
          new-not-in (Ex S ∷ r ∷ Γ) (there (there (delete-⊆ inst d w′ m)))

        acc : check (proof (ExE x π π′)) ≡ just (g ++ delete inst d ⊦ r)
        acc rewrite a | a′ | unbound | not-concluded | none = refl

refl′ : ∀ t → Γ ⊩ Equal t t
refl′ t = proved (proof (Refl t)) [] (rule (Refl t) refl refl) refl λ ()

≡-subst : ∀ M → Γ ⊩ Equal s t → Γ ⊩ instantiate s M → Γ ⊩ instantiate t M
≡-subst {s = s} {t = t} M (proved π g f a w) (proved π′ d f′ a′ w′) =
  proved (proof (Subst M π π′)) (g ++ d) (rule (Subst M tt tt) refl (both f f′)) acc (++⊆ w w′)
  where
    acc : check (proof (Subst M π π′)) ≡ just (g ++ d ⊦ instantiate t M)
    acc rewrite a | a′ | self (instantiate s M) = refl

pairInj1 : Γ ⊩ Equal (a ∙ b) (c ∙ e) → Γ ⊩ Equal a c
pairInj1 {a = a} {c = c} (proved π g f acc′ w) = proved (proof (PairInj1 π)) g (rule (PairInj1 tt) refl f) acc w
  where
    acc : check (proof (PairInj1 π)) ≡ just (g ⊦ Equal a c)
    acc rewrite acc′ = refl

pairInj2 : Γ ⊩ Equal (a ∙ b) (c ∙ e) → Γ ⊩ Equal b e
pairInj2 {b = b} {e = e} (proved π g f acc′ w) = proved (proof (PairInj2 π)) g (rule (PairInj2 tt) refl f) acc w
  where
    acc : check (proof (PairInj2 π)) ≡ just (g ⊦ Equal b e)
    acc rewrite acc′ = refl

clash : Γ ⊩ Equal s t → clashing s t ≡ true → Γ ⊩ Bot
clash (proved π g f a w) differ = proved (proof (Clash π)) g (rule (Clash tt) refl f) acc w
  where
    acc : check (proof (Clash π)) ≡ just (g ⊦ Bot)
    acc rewrite a | differ = refl

-- Generalising, and eliminating an existential, with a name given: one
-- that the hypotheses do not mention.

allI-at : ∀ x → Γ ⊩ p → (∀ {h} → h ∈ Γ → mentions x h ≡ false) → Γ ⊩ All (abstract′ x p)
allI-at {p = p} x (proved π g f a w) fresh =
  proved (proof (AllI x π)) g (rule (AllI x tt) refl f) acc w
  where
    acc : check (proof (AllI x π)) ≡ just (g ⊦ All (abstract′ x p))
    acc rewrite a | none-of x g (λ m → fresh (w m)) = refl

exE-at :
  ∀ x {S} → Γ ⊩ Ex S → instantiate (var (free x)) S ∷ Δ ⊩ r
  → mentions x S ≡ false → mentions x r ≡ false → (∀ {h} → h ∈ Δ → mentions x h ≡ false) → Γ ++ Δ ⊩ r
exE-at {Γ = Γ} {r = r} x {S} (proved π g f a w) (proved π′ d f′ a′ w′) unbound not-concluded fresh =
  proved (proof (ExE x π π′)) (g ++ delete inst d) (rule (ExE x tt tt) refl (both f f′)) acc
    (++⊆ (λ m → ∈-++⁺ˡ (w m)) (λ m → ∈-++⁺ʳ Γ (delete-⊆ inst d w′ m)))
  where
    inst : Fm 0
    inst = instantiate (var (free x)) S

    acc : check (proof (ExE x π π′)) ≡ just (g ++ delete inst d ⊦ r)
    acc rewrite a | a′ | unbound | not-concluded | none-of x (delete inst d) (λ m → fresh (delete-⊆ inst d w′ m))
      = refl

-- Induction, the instances asked for as they are.
by-induction : ∀ M → Γ ⊩ All (Imp notPair M) → Γ ⊩ forPairs M → Γ ⊩ All M
by-induction M (proved π g f a w) (proved π′ d f′ a′ w′) =
  proved (proof (Induct M π π′)) (g ++ d) (rule (Induct M tt tt) refl (both f f′)) acc (++⊆ w w′)
  where
    acc : check (proof (Induct M π π′)) ≡ just (g ++ d ⊦ All M)
    acc rewrite a | a′ | self (All (Imp notPair M)) | self (forPairs M) = refl

-- Induction, with the instances that it asks for put plainly: the
-- motive of an atom, given that it is not a pair, and of a pair, given
-- the motive of its right half and of its left.
induct :
  ∀ M
  → ((y : Name) → instantiate (var (free y)) notPair ∷ Γ ⊩ instantiate (var (free y)) M)
  → ((l r : Name)
     → instantiate (var (free r)) M ∷ instantiate (var (free l)) M ∷ Γ
       ⊩ instantiate (var (free l) ∙ var (free r)) M)
  → Γ ⊩ All M
induct {Γ = Γ} M atoms pairs =
  make (allI (Imp notPair M) λ y → impI (atoms y))
    (allI _ λ l → allI _ λ r → conv (sym (alike l r)) (impI (impI (pairs l r))))
  where
    inside : ∀ l r (t : Tm 2)
      → subst (at (var (free r))) (subst (under (at (var (free l)))) (instantiateWith t M))
        ≡ instantiateWith (sub (at (var (free r))) (sub (under (at (var (free l)))) t)) M
    inside l r t =
      trans (cong (subst (at (var (free r)))) (instantiate-sub σ fixes t M))
        (instantiate-sub (at (var (free r))) (at-fixes {0} (var (free r))) (sub σ t) M)
      where
        σ : Var 2 → Tm 1
        σ = under (at (var (free l)))

        fixes : Fixes σ
        fixes = under-fixes (at (var (free l))) (at-fixes (var (free l)))

    alike : ∀ l r
      → subst (at (var (free r)))
          (subst (under (at (var (free l))))
            (Imp (instantiateWith (var (bound 1F)) M)
              (Imp (instantiateWith (var (bound 0F)) M)
                (instantiateWith (var (bound 1F) ∙ var (bound 0F)) M))))
        ≡ Imp (instantiate (var (free l)) M)
            (Imp (instantiate (var (free r)) M) (instantiate (var (free l) ∙ var (free r)) M))
    alike l r =
      cong₂ Imp (inside l r _) (cong₂ Imp (inside l r _) (inside l r (var (bound 1F) ∙ var (bound 0F))))

    make : Γ ⊩ All (Imp notPair M) → Γ ⊩ forPairs M → Γ ⊩ All M
    make = by-induction M

-- Whether two trees are equal.
eqDec : ∀ s t → Γ ⊩ Or (Equal s t) (Imp (Equal s t) Bot)
eqDec s t = proved (proof (EqDec s t)) [] (rule (EqDec s t) refl refl) refl λ ()

-- Proved from no hypotheses.
closed : [] ⊩ p → Σ[ π ∈ Proof ] uses π ≡ true × check π ≡ just ([] ⊦ p)
closed (proved π [] f a w) = π , f , a
closed (proved π (h ∷ g) f a w) with w (here refl)
... | ()

-- Whatever else it is said to keep, the test is the same.
module _
  {P : Sequent → Set}
  {keeps : ∀ r {s} → allowed (forget r) ≡ true → Premises P r → step r ≡ just s → P s}
  where

  mutual
    same-test : ∀ π → Using.uses allowed P keeps π ≡ uses π
    same-test (proof r) = cong (allowed (forget r) ∧_) (same-within r)

    same-within : ∀ r → Using.within allowed P keeps r ≡ Using.within allowed (λ _ → ⊤) (λ _ _ _ _ → tt) r
    same-within (Assume p) = refl
    same-within (ImpI p a) = same-test a
    same-within (ImpE a b) = cong₂ _∧_ (same-test a) (same-test b)
    same-within (AndI a b) = cong₂ _∧_ (same-test a) (same-test b)
    same-within (AndE1 a) = same-test a
    same-within (AndE2 a) = same-test a
    same-within (OrI1 a q) = same-test a
    same-within (OrI2 p a) = same-test a
    same-within (OrE a b c) = cong₂ _∧_ (same-test a) (cong₂ _∧_ (same-test b) (same-test c))
    same-within (BotE p a) = same-test a
    same-within (AllI x a) = same-test a
    same-within (AllE t a) = same-test a
    same-within (ExI q t a) = same-test a
    same-within (ExE x a b) = cong₂ _∧_ (same-test a) (same-test b)
    same-within (Refl t) = refl
    same-within (Subst motive a b) = cong₂ _∧_ (same-test a) (same-test b)
    same-within (PairInj1 a) = same-test a
    same-within (PairInj2 a) = same-test a
    same-within (Clash a) = same-test a
    same-within (EqDec s t) = refl
    same-within (Induct motive a b) = cong₂ _∧_ (same-test a) (same-test b)
    same-within (Fold predicate args a) = same-test a
    same-within (Unfold a) = same-test a
    same-within (EvalRun budget env code) = refl
    same-within (Cited name a) = same-test a
