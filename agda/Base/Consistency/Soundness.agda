{-# OPTIONS --safe #-}

open import Data.Integer using (ℤ)
open import Data.Nat using (ℕ; zero; suc)

open import Shared.Kernel.Syntax as Syntax

-- Whatever is derived holds: if the three predicates are fixed points of
-- their clauses, and what the evaluator returns is an evaluation.
module Base.Consistency.Soundness
  (Evalᴹ : Tree → Tree → Tree → Tree → Set)
  (Typeᴹ : ℤ → Tree → Tree → Set)
  (Memberᴹ : ℤ → Tree → Tree → Tree → Set)
  where

open import Data.Empty using (⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using ([]; _∷_) renaming (All to Every)
open import Data.List.Relation.Unary.All.Properties using (++⁻ˡ; ++⁻ʳ)
open import Data.Maybe using (just)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans)
  renaming (subst to transport)
open import Relation.Nullary using (yes; no)

open import Shared.Kernel.Definition as Definition
open import Shared.Kernel.Equality as Equality
open import Shared.Evaluation.Evaluator as Evaluator
open import Shared.Kernel.Names as Names
open import Shared.Kernel.Rules as Rules
open import Shared.Semantics.Semantics Evalᴹ Typeᴹ Memberᴹ

-- A sequent holds when its conclusion does wherever its hypotheses do.
record Valid (g : Hyps) (p : Fm 0) : Set where
  field
    wherever : ∀ η → Every (λ h → ⟦ h ⟧ η) g → ⟦ p ⟧ η

open Valid public

private
  -- A hypothesis that was discharged, back among the others.
  restore : ∀ {η} p {g} → ⟦ p ⟧ η → Every (λ h → ⟦ h ⟧ η) (delete p g) → Every (λ h → ⟦ h ⟧ η) g
  restore p {[]} x [] = []
  restore p {h ∷ g} x hs with h ≟ᶠ p
  restore p {h ∷ g} x hs | yes refl = x ∷ restore p x hs
  restore p {h ∷ g} x (y ∷ hs) | no _ = y ∷ restore p x hs

  -- Hypotheses that do not mention a name hold whatever it is.
  refresh :
    ∀ {x g} (η : Env 0) v
    → Every (Fresh x) g
    → Every (λ h → ⟦ h ⟧ η) g
    → Every (λ h → ⟦ h ⟧ (η [ x ↦ v ])) g
  refresh η v [] [] = []
  refresh η v (_∷_ {x = h} fr frs) (y ∷ ys) = proj₂ (fresh-update h fr η v) y ∷ refresh η v frs ys

  pairˡ : ∀ {l r l′ r′ : Tree} → l ∙ r ≡ l′ ∙ r′ → l ≡ l′
  pairˡ refl = refl

  pairʳ : ∀ {l r l′ r′ : Tree} → l ∙ r ≡ l′ ∙ r′ → r ≡ r′
  pairʳ refl = refl

  atomic : ∀ {s t} → Tree.atom s ≡ atom t → s ≡ t
  atomic refl = refl

  -- The motive at a term, under the two binders of the case for pairs.
  of-sem :
    ∀ (t : Tm 2) (motive : Fm 1) (η : Env 0) l r
    → ⟦ instantiateWith t motive ⟧ (η ▹ l ▹ r) ↔ ⟦ motive ⟧ (η ▹ ⟦ t ⟧ᵗ (η ▹ l ▹ r))
  of-sem t motive η l r =
    (λ x → proj₁ (ext motive same) (proj₁ (instantiate-sem t motive (η ▹ l ▹ r)) x))
      , (λ x → proj₂ (instantiate-sem t motive (η ▹ l ▹ r)) (proj₂ (ext motive same) x))
    where
      same : ∀ x → (frees (η ▹ l ▹ r) ▹ ⟦ t ⟧ᵗ (η ▹ l ▹ r)) x ≡ (η ▹ ⟦ t ⟧ᵗ (η ▹ l ▹ r)) x
      same (bound zero) = refl
      same (free x) = refl

private
  variable
    g d d₁ d₂ : Hyps
    p q r : Fm 0
    s t a b c e : Tm 0

-- Each rule of the connectives, the quantifiers, equality and induction
-- takes valid sequents to a valid one, whatever the predicates mean.

assume-valid : ∀ p → Valid (p ∷ []) p
assume-valid p .wherever η (h ∷ []) = h

impI-valid : ∀ p → Valid g q → Valid (delete p g) (Imp p q)
impI-valid p h .wherever η hs x = h .wherever η (restore p x hs)

impE-valid : Valid g (Imp p q) → Valid d p → Valid (g ++ d) q
impE-valid {g = g} h₁ h₂ .wherever η hs =
  h₁ .wherever η (++⁻ˡ g hs) (h₂ .wherever η (++⁻ʳ g hs))

andI-valid : Valid g p → Valid d q → Valid (g ++ d) (And p q)
andI-valid {g = g} h₁ h₂ .wherever η hs =
  h₁ .wherever η (++⁻ˡ g hs) , h₂ .wherever η (++⁻ʳ g hs)

andE1-valid : Valid g (And p q) → Valid g p
andE1-valid h .wherever η hs = proj₁ (h .wherever η hs)

andE2-valid : Valid g (And p q) → Valid g q
andE2-valid h .wherever η hs = proj₂ (h .wherever η hs)

orI1-valid : ∀ q → Valid g p → Valid g (Or p q)
orI1-valid q h .wherever η hs = inj₁ (h .wherever η hs)

orI2-valid : ∀ p → Valid g q → Valid g (Or p q)
orI2-valid p h .wherever η hs = inj₂ (h .wherever η hs)

orE-valid : Valid g (Or p q) → Valid d₁ r → Valid d₂ r → Valid (g ++ delete p d₁ ++ delete q d₂) r
orE-valid {g = g} {p = p} {q = q} {d₁ = d₁} h h₁ h₂ .wherever η hs with h .wherever η (++⁻ˡ g hs)
... | inj₁ x = h₁ .wherever η (restore p x (++⁻ˡ (delete p d₁) (++⁻ʳ g hs)))
... | inj₂ y = h₂ .wherever η (restore q y (++⁻ʳ (delete p d₁) (++⁻ʳ g hs)))

botE-valid : ∀ p → Valid g Bot → Valid g p
botE-valid p h .wherever η hs = ⊥-elim (h .wherever η hs)

allI-valid : ∀ x → Every (Fresh x) g → Valid g p → Valid g (All (abstract′ x p))
allI-valid {p = p} x fresh h .wherever η hs v =
  proj₂ (abstract-sem x p η v) (h .wherever (η [ x ↦ v ]) (refresh η v fresh hs))

allE-valid : ∀ t {q} → Valid g (All q) → Valid g (instantiate t q)
allE-valid t {q} h .wherever η hs = proj₂ (instantiate₀-sem t q η) (h .wherever η hs (⟦ t ⟧ᵗ η))

exI-valid : ∀ q t → Valid g (instantiate t q) → Valid g (Ex q)
exI-valid q t h .wherever η hs = ⟦ t ⟧ᵗ η , proj₁ (instantiate₀-sem t q η) (h .wherever η hs)

exE-valid :
  ∀ x {q}
  → Valid g (Ex q)
  → Valid d r
  → Fresh x q
  → Fresh x r
  → Every (Fresh x) (delete (instantiate (var (free x)) q) d)
  → Valid (g ++ delete (instantiate (var (free x)) q) d) r
exE-valid {g = g} {d = ds} {r = r} x {q} h₁ h₂ freshQ freshR freshRest .wherever η hs
  with h₁ .wherever η (++⁻ˡ g hs)
... | v , body = proj₁ (fresh-update r freshR η v) (h₂ .wherever η′ (restore witness here rest))
  where
    η′ : Env 0
    η′ = η [ x ↦ v ]

    witness : Fm 0
    witness = instantiate (var (free x)) q

    rest : Every (λ h → ⟦ h ⟧ η′) (delete witness ds)
    rest = refresh η v freshRest (++⁻ʳ g hs)

    -- The body at the name, where the name is what the body is at.
    atName : ⟦ q ⟧ (η′ ▹ η′ (free x))
    atName =
      transport
        (λ z → ⟦ q ⟧ (η′ ▹ z))
        (sym (update-same η x v))
        (fresh→ q freshQ (λ { zero → refl }) (λ y ne → sym (update-other η x v y ne)) body)

    here : ⟦ witness ⟧ η′
    here = proj₂ (instantiate₀-sem (var (free x)) q η′) atName

refl-valid : ∀ t → Valid [] (Equal t t)
refl-valid t .wherever η hs = refl

subst-valid :
  ∀ motive → Valid g (Equal s t) → Valid d (instantiate s motive) → Valid (g ++ d) (instantiate t motive)
subst-valid {g = g} {s = s} {t = t} motive h₁ h₂ .wherever η hs =
  proj₂
    (instantiate₀-sem t motive η)
    ( transport
        (λ z → ⟦ motive ⟧ (η ▹ z))
        (h₁ .wherever η (++⁻ˡ g hs))
        (proj₁ (instantiate₀-sem s motive η) (h₂ .wherever η (++⁻ʳ g hs)))
    )

pairInj1-valid : Valid g (Equal (a ∙ b) (c ∙ e)) → Valid g (Equal a c)
pairInj1-valid h .wherever η hs = pairˡ (h .wherever η hs)

pairInj2-valid : Valid g (Equal (a ∙ b) (c ∙ e)) → Valid g (Equal b e)
pairInj2-valid h .wherever η hs = pairʳ (h .wherever η hs)

clash-valid : Clashes s t → Valid g (Equal s t) → Valid g Bot
clash-valid (atoms ne) h .wherever η hs = ne (atomic (h .wherever η hs))
clash-valid atomPair h .wherever η hs with h .wherever η hs
... | ()
clash-valid pairAtom h .wherever η hs with h .wherever η hs
... | ()

eqDec-valid : ∀ s t → Valid [] (Or (Equal s t) (Imp (Equal s t) Bot))
eqDec-valid s t .wherever η hs with ⟦ s ⟧ᵗ η ≟ᵗʳᵉᵉ ⟦ t ⟧ᵗ η
... | yes eq = inj₁ eq
... | no ne = inj₂ ne

induct-valid :
  ∀ motive → Valid g (All (Imp notPair motive)) → Valid d (forPairs motive) → Valid (g ++ d) (All motive)
induct-valid {g = g} motive h₁ h₂ .wherever η hs = everywhere
  where
    forAtoms : ∀ v → ⟦ notPair ⟧ (η ▹ v) → ⟦ motive ⟧ (η ▹ v)
    forAtoms = h₁ .wherever η (++⁻ˡ g hs)

    forBoth : ⟦ forPairs motive ⟧ η
    forBoth = h₂ .wherever η (++⁻ʳ g hs)

    everywhere : ∀ v → ⟦ motive ⟧ (η ▹ v)
    everywhere (atom s) = forAtoms (atom s) (λ x y ())
    everywhere (l ∙ r) =
      proj₁
        (of-sem (var (bound 1F) ∙ var (bound 0F)) motive η l r)
        ( forBoth
            l
            r
            (proj₂ (of-sem (var (bound 1F)) motive η l r) (everywhere l))
            (proj₂ (of-sem (var (bound 0F)) motive η l r) (everywhere r))
        )

-- The rules of a predicate and of running a program: if the three
-- predicates are fixed points of their clauses, and what the evaluator
-- returns is an evaluation.
module _
  (unfolds : ∀ p args → length args ≡ arity p → ∀ η → ⟦ unfold p args ⟧ η ↔ ⟦ Atomic p args ⟧ η)
  (runs : ∀ budget env code {v depth} → eval budget env code ≡ just (v , depth) → Evalᴹ (numeral depth) env code v)
  where

  soundness : g ⊢ p → Valid g p
  soundness (assume p) = assume-valid p
  soundness (impI p d) = impI-valid p (soundness d)
  soundness (impE d e) = impE-valid (soundness d) (soundness e)
  soundness (andI d e) = andI-valid (soundness d) (soundness e)
  soundness (andE1 d) = andE1-valid (soundness d)
  soundness (andE2 d) = andE2-valid (soundness d)
  soundness (orI1 d q) = orI1-valid q (soundness d)
  soundness (orI2 p d) = orI2-valid p (soundness d)
  soundness (orE d e₁ e₂) = orE-valid (soundness d) (soundness e₁) (soundness e₂)
  soundness (botE p d) = botE-valid p (soundness d)
  soundness (allI x fresh d) = allI-valid x fresh (soundness d)
  soundness (allE t d) = allE-valid t (soundness d)
  soundness (exI q t d) = exI-valid q t (soundness d)
  soundness (exE x d e freshQ freshR freshRest) =
    exE-valid x (soundness d) (soundness e) freshQ freshR freshRest
  soundness (refl′ t) = refl-valid t
  soundness (subst′ motive d e) = subst-valid motive (soundness d) (soundness e)
  soundness (pairInj1 d) = pairInj1-valid (soundness d)
  soundness (pairInj2 d) = pairInj2-valid (soundness d)
  soundness (clash d differ) = clash-valid differ (soundness d)
  soundness (eqDec s t) = eqDec-valid s t
  soundness (induct motive d e) = induct-valid motive (soundness d) (soundness e)
  soundness (fold p args len d) .wherever η hs =
    proj₁ (unfolds p args len η) (soundness d .wherever η hs)
  soundness (unfold′ {predicate = p} {args = args} d len) .wherever η hs =
    proj₂ (unfolds p args len η) (soundness d .wherever η hs)
  soundness (evalRun budget env code {v} {depth} eq) .wherever η hs
    rewrite embed-sem (numeral depth) η | embed-sem env η | embed-sem code η | embed-sem v η =
    runs budget env code eq

  -- Nothing is derived from no hypotheses that does not hold; so not
  -- what is false.
  consistency : [] ⊢ Bot → Data.Empty.⊥
  consistency d = soundness d .wherever (λ { (free x) → Nil }) []
