{-# OPTIONS --safe #-}

-- The ordinal of the first-order fragment is ε₀, exactly.
--
-- The order on notations comes in as atoms, with the equations that
-- define it as the hypothesis (`Notations`). The fragment proves
-- transfinite induction along the notations below each ω_k (`Gentzen`).
-- In the notations themselves, where the equations are true, the
-- ordinals below ω_k are laid in order along that part of the order, and
-- all the ordinals below ε₀ along the whole of it. And the fragment
-- proves transfinite induction along no order of the same kind along
-- which all the ordinals below ε₀ can be laid in order (`UpperBound`,
-- `Truth`); in particular not along the whole order of the notations.
module Base.Ordinals.Exact where

open import Data.Bool using (Bool; true; false; _∧_; _∨_)
open import Data.Bool.Properties using (∨-zeroʳ) renaming (_≟_ to _≟ᵇ_)
open import Data.Empty using (⊥)
open import Data.Integer using (ℤ; +_; -[1+_])
open import Data.List using (List; []; _∷_; length)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no; does; ¬_)

open import Shared.Ordinals.Cantor as Cantor using (O; Cnf; 𝟎; ω^_+_; _<ᶜ_; zero<; head<; tail<; Normal; ω^_+_[_]; exp; _<_; lt; cnf; normal)
open import Shared.Ordinals.Cantor as Cantor using (𝟘; ω^⟨_⟩)
open import Shared.ProofTheory.Closing as Closing using (Trees)
open import Shared.Kernel.Equality as Equality using (_≟ᵗʳᵉᵉ_)
open import Shared.Reflection.FirstOrder as FirstOrder using (first-order)
open import Shared.ProofTheory.Gentzen as Gentzen using (lower-bound)
open import Shared.ProofTheory.Notations as Notations
open import Base.Programs.Passed as Passed using (is; does-so; both-true)
open import Shared.Kernel.Step as Step using (Proof; check; _⊦_)
import Shared.Semantics.Semantics as Semantics
open import Shared.Kernel.Syntax as Syntax using (Tree; atom; _∙_; Tm; Fm; Var; Pred; Evaluates; SameType; SameMember; sub; Nil; Imp)
open import Shared.ProofTheory.Truth as Truth using (ruled; module Model)
open import Base.Ordinals.UpperBound as UpperBound using (TI; _⟨_,_⟩)

-- The order on the notations, as programs on trees.

infix 4 _==_

_==_ : Tree → Tree → Bool
s == t = does (s ≟ᵗʳᵉᵉ t)

-- x is p, with exponents put after it.
continues : Tree → Tree → Bool
continues p (atom s) = atom s == p
continues p (l ∙ r) = (l ∙ r == p) ∨ continues p l

mutual
  -- x is below y.
  below : Tree → Tree → Bool
  below x (atom _) = false
  below x (b ∙ a) = below x b ∨ ((x == b) ∨ beyond b a x)

  -- x continues b with an exponent below a.
  beyond : Tree → Tree → Tree → Bool
  beyond b a (atom _) = false
  beyond b a (l ∙ r) = ((l == b) ∧ below r a) ∨ beyond b a l

-- a may come after b.
fits : Tree → Tree → Bool
fits (atom _) a = true
fits (b ∙ a′) a = (a == a′) ∨ below a a′

notation : Tree → Bool
notation (atom s) = atom s == Nil
notation (b ∙ a) = notation b ∧ (notation a ∧ fits b a)

-- The model: the three atoms of the order read so, and nothing else
-- holding.
Typeᴹ : ℤ → Tree → Tree → Set
Typeᴹ (+ 0) x y = below x y ≡ true
Typeᴹ (+ 1) x y = notation x ≡ true
Typeᴹ (+ 2) x y = continues x y ≡ true
Typeᴹ _ _ _ = ⊥

open Semantics (λ _ _ _ _ → ⊥) Typeᴹ (λ _ _ _ _ → ⊥) using (⟦_⟧; ⟦_⟧ᵗ; holds; embed-sem)

-- The atoms of the order: of the three predicates, of two arguments.
order-atom : Pred → ℕ → Bool
order-atom p 2 = of-order p
  where
    of-order : Pred → Bool
    of-order (SameType (+ 0)) = true
    of-order (SameType (+ 1)) = true
    of-order (SameType (+ 2)) = true
    of-order _ = false
order-atom _ _ = false

decide : ∀ p vs → order-atom p (length vs) ≡ true → Dec (holds p vs)
decide p [] ()
decide p (_ ∷ []) ()
decide p (_ ∷ _ ∷ _ ∷ _) ()
decide Evaluates (_ ∷ _ ∷ []) ()
decide (SameMember _) (_ ∷ _ ∷ []) ()
decide (SameType (+ 0)) (x ∷ y ∷ []) _ = below x y ≟ᵇ true
decide (SameType (+ 1)) (x ∷ y ∷ []) _ = notation x ≟ᵇ true
decide (SameType (+ 2)) (x ∷ y ∷ []) _ = continues x y ≟ᵇ true
decide (SameType (+ suc (suc (suc _)))) (_ ∷ _ ∷ []) ()
decide (SameType -[1+ _ ]) (_ ∷ _ ∷ []) ()

module Std = Model (λ _ _ _ _ → ⊥) Typeᴹ (λ _ _ _ _ → ⊥) order-atom decide

-- The equations are true of them.

private
  either : ∀ a {b} → a ∨ b ≡ true → a ≡ true ⊎ b ≡ true
  either true _ = inj₁ refl
  either false e = inj₂ e

  first : ∀ {a} b → a ≡ true → a ∨ b ≡ true
  first b refl = refl

  second : ∀ a {b} → b ≡ true → a ∨ b ≡ true
  second a refl = ∨-zeroʳ a

  same : ∀ s t → (s == t) ≡ true → s ≡ t
  same s t = is (s ≟ᵗʳᵉᵉ t)

  self : ∀ s → (s == s) ≡ true
  self s = does-so (s ≟ᵗʳᵉᵉ s) refl

  halves : ∀ a {b} → a ∧ b ≡ true → (a ≡ true) × (b ≡ true)
  halves a = both-true a

  pair-injective : ∀ {l r l′ r′ : Tree} → l ∙ r ≡ l′ ∙ r′ → (l ≡ l′) × (r ≡ r′)
  pair-injective refl = refl , refl

continues-self : ∀ p → continues p p ≡ true
continues-self (atom s) = self (atom s)
continues-self (l ∙ r) = first (continues (l ∙ r) l) (self (l ∙ r))

continues-step : ∀ p l r → continues p l ≡ true → continues p (l ∙ r) ≡ true
continues-step p l r h = second (l ∙ r == p) h

continues-atom : ∀ p y → continues p y ≡ true → y ≡ p ⊎ Σ[ l ∈ Tree ] Σ[ r ∈ Tree ] y ≡ l ∙ r
continues-atom p (atom s) h = inj₁ (same (atom s) p h)
continues-atom p (l ∙ r) h = inj₂ (l , r , refl)

continues-pair : ∀ p l r → continues p (l ∙ r) ≡ true → l ∙ r ≡ p ⊎ continues p l ≡ true
continues-pair p l r h with either (l ∙ r == p) h
... | inj₁ e = inj₁ (same (l ∙ r) p e)
... | inj₂ c = inj₂ c

below-atom : ∀ x y → below x y ≡ true → Σ[ b ∈ Tree ] Σ[ a ∈ Tree ] y ≡ b ∙ a
below-atom x (b ∙ a) _ = b , a , refl

below-left : ∀ x b a → below x b ≡ true → below x (b ∙ a) ≡ true
below-left x b a h = first ((x == b) ∨ beyond b a x) h

below-here : ∀ b a → below b (b ∙ a) ≡ true
below-here b a = second (below b b) (first (beyond b a b) (self b))

beyond-sound : ∀ b a x → beyond b a x ≡ true → Σ[ c ∈ Tree ] below c a ≡ true × continues (b ∙ c) x ≡ true
beyond-sound b a (l ∙ r) h with either ((l == b) ∧ below r a) h
... | inj₁ e with halves (l == b) e
...   | eb , ra with same l b eb
...     | refl = r , ra , first (continues (l ∙ r) l) (self (l ∙ r))
beyond-sound b a (l ∙ r) h | inj₂ e with beyond-sound b a l e
... | c , ca , k = c , ca , continues-step (b ∙ c) l r k

beyond-complete : ∀ b a c x → below c a ≡ true → continues (b ∙ c) x ≡ true → beyond b a x ≡ true
beyond-complete b a c (l ∙ r) ca h with continues-pair (b ∙ c) l r h
... | inj₁ e with pair-injective e
...   | refl , refl rewrite self l = first (beyond l a l) ca
beyond-complete b a c (l ∙ r) ca h | inj₂ k = second ((l == b) ∧ below r a) (beyond-complete b a c l ca k)

below-pair :
  ∀ x b a → below x (b ∙ a) ≡ true
  → below x b ≡ true ⊎ (x ≡ b ⊎ Σ[ c ∈ Tree ] below c a ≡ true × continues (b ∙ c) x ≡ true)
below-pair x b a h with either (below x b) h
... | inj₁ l = inj₁ l
... | inj₂ h′ with either (x == b) h′
...   | inj₁ e = inj₂ (inj₁ (same x b e))
...   | inj₂ e = inj₂ (inj₂ (beyond-sound b a x e))

below-right : ∀ x b a c → below c a ≡ true → continues (b ∙ c) x ≡ true → below x (b ∙ a) ≡ true
below-right x b a c ca k = second (below x b) (second (x == b) (beyond-complete b a c x ca k))

notation-atom : ∀ y → notation y ≡ true → y ≡ Nil ⊎ Σ[ b ∈ Tree ] Σ[ a ∈ Tree ] y ≡ b ∙ a
notation-atom (atom s) h = inj₁ (same (atom s) Nil h)
notation-atom (b ∙ a) h = inj₂ (b , a , refl)

notation-left : ∀ b a → notation (b ∙ a) ≡ true → notation b ≡ true
notation-left b a h with halves (notation b) h
... | nb , _ = nb

notation-right : ∀ b a → notation (b ∙ a) ≡ true → notation a ≡ true
notation-right b a h with halves (notation b) h
... | _ , r with halves (notation a) r
...   | na , _ = na

notation-bound :
  ∀ b a → notation (b ∙ a) ≡ true
  → b ≡ Nil ⊎ Σ[ b′ ∈ Tree ] Σ[ a′ ∈ Tree ] b ≡ b′ ∙ a′ × (a ≡ a′ ⊎ below a a′ ≡ true)
notation-bound b a h with halves (notation b) h
... | nb , r with halves (notation a) r
...   | _ , f with b
...     | atom s = inj₁ (same (atom s) Nil nb)
...     | b′ ∙ a′ with either (a == a′) f
...       | inj₁ e = inj₂ (b′ , a′ , refl , inj₁ (same a a′ e))
...       | inj₂ l = inj₂ (b′ , a′ , refl , inj₂ l)

notation-one : ∀ a → notation a ≡ true → notation (Nil ∙ a) ≡ true
notation-one a h rewrite h = refl

notation-more :
  ∀ b′ a′ a → notation (b′ ∙ a′) ≡ true → notation a ≡ true → (a ≡ a′ ⊎ below a a′ ≡ true)
  → notation ((b′ ∙ a′) ∙ a) ≡ true
notation-more b′ a′ a n na f rewrite n | na with f
... | inj₁ refl = first (below a a) (self a)
... | inj₂ l = second (a == a′) l

-- Each equation, as `Semantics` reads it, of every choice of trees.
hyp-true : ∀ η → ⟦ Hyp ⟧ η
hyp-true η =
  (λ y → notation-atom y)
  , refl
  , (λ b a → notation-left b a)
  , (λ b a → notation-right b a)
  , (λ b a → notation-bound b a)
  , (λ a → notation-one a)
  , (λ b′ a′ a → notation-more b′ a′ a)
  , (λ x y → below-atom x y)
  , (λ x b a → below-pair x b a)
  , (λ x b a → below-left x b a)
  , (λ b a → below-here b a)
  , (λ x b a c → below-right x b a c)
  , (λ p y → continues-atom p y)
  , (λ p l r → continues-pair p l r)
  , (λ p → continues-self p)
  , (λ p l r → continues-step p l r)

-- The ordinals below ε₀ among the notations: the exponents of a Cantor
-- normal form, each made a notation, put one after the other.

mutual
  notation-of : Cnf → Tree
  notation-of c = after Nil c

  -- p, with the exponents of c put after it.
  after : Tree → Cnf → Tree
  after p 𝟎 = p
  after p (ω^ a + b) = after (p ∙ notation-of a) b

private
  below-after : ∀ x Q b → below x Q ≡ true → below x (after Q b) ≡ true
  below-after x Q 𝟎 h = h
  below-after x Q (ω^ a + b) h = below-after x (Q ∙ notation-of a) b (below-left x Q (notation-of a) h)

  continues-after : ∀ P R b → continues P R ≡ true → continues P (after R b) ≡ true
  continues-after P R 𝟎 h = h
  continues-after P R (ω^ a + b) h =
    continues-after P (R ∙ notation-of a) b (continues-step P R (notation-of a) h)

  after-below : ∀ P {c d} → c <ᶜ d → below (after P c) (after P d) ≡ true
  after-below P (zero< {a = a} {b = b}) = below-after P (P ∙ notation-of a) b (below-here P (notation-of a))
  after-below P (head< {a = a} {c = c} {b = b} {d = d} p) =
    below-after (after (P ∙ notation-of a) b) (P ∙ notation-of c) d
      (below-right _ P (notation-of c) (notation-of a) (after-below Nil p)
        (continues-after (P ∙ notation-of a) (P ∙ notation-of a) b (continues-self (P ∙ notation-of a))))
  after-below P (tail< {a = a} q) = after-below (P ∙ notation-of a) q

-- In order.
ordered : ∀ {c d} → c <ᶜ d → below (notation-of c) (notation-of d) ≡ true
ordered = after-below Nil

private
  Fits : Tree → Cnf → Set
  Fits P 𝟎 = ⊤
  Fits P (ω^ a + _) = fits P (notation-of a) ≡ true

  fits-nil : ∀ c → Fits Nil c
  fits-nil 𝟎 = tt
  fits-nil (ω^ _ + _) = refl

  fits-after : ∀ P a b → (exp b <ᶜ a ⊎ exp b ≡ a) → Fits (P ∙ notation-of a) b
  fits-after P a 𝟎 _ = tt
  fits-after P a (ω^ a₂ + b₂) (inj₁ p) = second (notation-of a₂ == notation-of a) (ordered p)
  fits-after P a (ω^ a₂ + b₂) (inj₂ refl) =
    first (below (notation-of a) (notation-of a)) (self (notation-of a))

-- And notations, from those in normal form.
mutual
  is-notation : ∀ {c} → Normal c → notation (notation-of c) ≡ true
  is-notation {c} n = after-notation Nil refl n (fits-nil c)

  after-notation : ∀ P {c} → notation P ≡ true → Normal c → Fits P c → notation (after P c) ≡ true
  after-notation P h 𝟎 _ = h
  after-notation P h (ω^_+_[_] {a = a} {b = b} na nb le) f =
    after-notation (P ∙ notation-of a) step nb (fits-after P a b le)
    where
      step : notation (P ∙ notation-of a) ≡ true
      step rewrite h | is-notation na | f = refl

-- ω_k, among the ordinals and among the trees.

ω-tower : ℕ → O
ω-tower zero = 𝟘
ω-tower (suc k) = ω^⟨ ω-tower k ⟩

ωᵀ : ℕ → Tree
ωᵀ zero = Nil
ωᵀ (suc k) = Nil ∙ ωᵀ k

tower-of : ∀ k → notation-of (cnf (ω-tower k)) ≡ ωᵀ k
tower-of zero = refl
tower-of (suc k) = cong (Nil ∙_) (tower-of k)

private
  tower-sem : ∀ {a} (σ : Var a → Tm 0) η k → ⟦ sub σ (ωᵗ k) ⟧ᵗ η ≡ ωᵀ k
  tower-sem σ η zero = refl
  tower-sem σ η (suc k) = cong (Nil ∙_) (tower-sem σ η k)

-- The notation of an ordinal.
ν : O → Tree
ν β = notation-of (cnf β)

-- The ordinals below ε₀ are laid in order along the order of the
-- notations, and those below ω_k along its part below ω_k.

laid : ∀ η {β γ} → β < γ → ⟦ Notation-order ⟨ ν β , ν γ ⟩ ⟧ η
laid η {β} {γ} (lt p) rewrite embed-sem (ν β) η | embed-sem (ν γ) η =
  is-notation (normal β) , is-notation (normal γ) , ordered p

laid-below : ∀ k η {β γ} → β < γ → γ < ω-tower k → ⟦ Below k ⟨ ν β , ν γ ⟩ ⟧ η
laid-below k η {β} {γ} (lt p) (lt q) rewrite embed-sem (ν β) η | embed-sem (ν γ) η =
  is-notation (normal β) , is-notation (normal γ) , ordered p
    , subst (λ v → below (ν γ) v ≡ true) (sym (tower-sem _ η k))
        (subst (λ v → below (ν γ) v ≡ true) (tower-of k) (ordered q))

-- The fragment proves transfinite induction along the notations below
-- each ω_k.
provable :
  ∀ k p₀ → Σ[ π ∈ Proof ] first-order π ≡ true × check π ≡ just ([] ⊦ Imp Hyp (TI (Below k) p₀))
provable = lower-bound

-- For any atom p₀ of one argument, it proves it along no order that a
-- formula over the atoms of the order defines, with no quantifier in
-- what an implication assumes, along which all the ordinals below ε₀ can
-- be laid in order, the formula read as true in the notations.
unprovable :
  ∀ Prec p₀ → ruled order-atom Prec ≡ true
  → ∀ π → first-order π ≡ true → check π ≡ just ([] ⊦ Imp Hyp (TI Prec p₀))
  → ∀ (η : Trees) (f : O → Tree) → ¬ (∀ {β γ} → β < γ → ⟦ Prec ⟨ f β , f γ ⟩ ⟧ (Std.env η))
unprovable Prec p₀ rp π used accepted η =
  Std.not-along-ε₀-true Hyp Prec p₀ refl π used accepted refl rp η (hyp-true (Std.env η))

-- So not along the whole order of the notations.
not-the-whole :
  ∀ p₀ π → first-order π ≡ true → ¬ (check π ≡ just ([] ⊦ Imp Hyp (TI Notation-order p₀)))
not-the-whole p₀ π used accepted =
  unprovable Notation-order p₀ refl π used accepted (λ _ → Nil) ν (laid _)

-- All together: the ordinal of the fragment, so measured, is ε₀.
exact :
  (∀ k p₀ → Σ[ π ∈ Proof ] first-order π ≡ true × check π ≡ just ([] ⊦ Imp Hyp (TI (Below k) p₀)))
  × (∀ k η {β γ} → β < γ → γ < ω-tower k → ⟦ Below k ⟨ ν β , ν γ ⟩ ⟧ η)
  × (∀ Prec p₀ → ruled order-atom Prec ≡ true
     → ∀ π → first-order π ≡ true → check π ≡ just ([] ⊦ Imp Hyp (TI Prec p₀))
     → ∀ η (f : O → Tree) → ¬ (∀ {β γ} → β < γ → ⟦ Prec ⟨ f β , f γ ⟩ ⟧ (Std.env η)))
exact = provable , laid-below , unprovable
