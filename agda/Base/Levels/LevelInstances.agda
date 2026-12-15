{-# OPTIONS --safe #-}

open import Shared.ProofTheory.Closing as Closing using (Trees)

-- Derivations of the calculus with stages for the kernel, built along a
-- formula of `Tait` whose variables are given trees one by one.
--
-- A formula read at stages is refuted, or proved, by following it down
-- to false or true equations, at a height that is its depth and so does
-- not depend on the stages; and one reading of it is taken to another,
-- with only its negative atoms at another stage, by a formula beside its
-- negation wherever it has none, and a derivation given where it has one.
module Base.Levels.LevelInstances (η : Trees) where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.List using (List; []; _∷_; length)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat as ℕ using (ℕ; s≤s) renaming (suc to 1+)
import Data.Nat.Properties as ℕₚ
open import Data.Product using (_×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)

open import Base.Levels.LevelFormulas as LevelFormulas
open import Base.Levels.LevelKernel η
import Shared.Kernel.Syntax as S
open S using (Tree)
import Shared.ProofTheory.Tait as T
open T using (Term; Sub; sub; lift; _▸; ⇑)
open import Shared.Ordinals.Veblen as Veblen using (O; _<_; _≤_; le; ≤-<; <-≤; <⇒≤; ≤-refl; ≤-trans; <-irrefl)
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic
  using (𝟘; 𝟙; ω; _⊕_; ω^⟨_⟩; ω^-mono; ω^-closed; <⊕𝟙; 𝟘≤; ≤⊕; ⊕≤; ⊕-monoʳ; 𝟘<φ)
open import Shared.ProofTheory.VeblenElimination using (⊕-assoc)

private
  variable
    a b c m : ℕ

-- Substitution composed.

private
  sub-sub : (σ : Sub a b) (τ : Sub b c) (t : Term a) → sub τ (sub σ t) ≡ sub (λ i → sub τ (σ i)) t
  sub-sub σ τ (T.atom s) = refl
  sub-sub σ τ (l T.∙ r) = cong₂ T._∙_ (sub-sub σ τ l) (sub-sub σ τ r)
  sub-sub σ τ (T.var i) = refl

  subs-sub : (σ : Sub a b) (τ : Sub b c) (ts : List (Term a)) → T.subs τ (T.subs σ ts) ≡ T.subs (λ i → sub τ (σ i)) ts
  subs-sub σ τ [] = refl
  subs-sub σ τ (t ∷ ts) = cong₂ _∷_ (sub-sub σ τ t) (subs-sub σ τ ts)

  subs-cong : ∀ {σ τ : Sub a b} → (∀ i → σ i ≡ τ i) → (ts : List (Term a)) → T.subs σ ts ≡ T.subs τ ts
  subs-cong e [] = refl
  subs-cong e (t ∷ ts) = cong₂ _∷_ (Closing.sub-cong e t) (subs-cong e ts)

  ⇑-cong : ∀ {σ τ : Sub a b} → (∀ i → σ i ≡ τ i) → ∀ i → ⇑ σ i ≡ ⇑ τ i
  ⇑-cong e zero = refl
  ⇑-cong e (suc i) = cong T.wk (e i)

  substᶠ-cong : ∀ {σ τ : Sub a b} → (∀ i → σ i ≡ τ i) → (A : T.Form a) → T.substᶠ σ A ≡ T.substᶠ τ A
  substᶠ-cong e (T.eq s t) = cong₂ T.eq (Closing.sub-cong e s) (Closing.sub-cong e t)
  substᶠ-cong e (T.ne s t) = cong₂ T.ne (Closing.sub-cong e s) (Closing.sub-cong e t)
  substᶠ-cong e (T.pos p ts) = cong (T.pos p) (subs-cong e ts)
  substᶠ-cong e (T.neg p ts) = cong (T.neg p) (subs-cong e ts)
  substᶠ-cong e (T.and A B) = cong₂ T.and (substᶠ-cong e A) (substᶠ-cong e B)
  substᶠ-cong e (T.or A B) = cong₂ T.or (substᶠ-cong e A) (substᶠ-cong e B)
  substᶠ-cong e (T.all A) = cong T.all (substᶠ-cong (⇑-cong e) A)
  substᶠ-cong e (T.ex A) = cong T.ex (substᶠ-cong (⇑-cong e) A)

  ⇑-∘ : (σ : Sub a b) (τ : Sub b c) → ∀ i → sub (⇑ τ) (⇑ σ i) ≡ ⇑ (λ j → sub τ (σ j)) i
  ⇑-∘ σ τ zero = refl
  ⇑-∘ σ τ (suc i) = trans (sub-sub _ (⇑ τ) (σ i)) (sym (sub-sub τ _ (σ i)))

  substᶠ-∘ : (σ : Sub a b) (τ : Sub b c) (A : T.Form a) → T.substᶠ τ (T.substᶠ σ A) ≡ T.substᶠ (λ i → sub τ (σ i)) A
  substᶠ-∘ σ τ (T.eq s t) = cong₂ T.eq (sub-sub σ τ s) (sub-sub σ τ t)
  substᶠ-∘ σ τ (T.ne s t) = cong₂ T.ne (sub-sub σ τ s) (sub-sub σ τ t)
  substᶠ-∘ σ τ (T.pos p ts) = cong (T.pos p) (subs-sub σ τ ts)
  substᶠ-∘ σ τ (T.neg p ts) = cong (T.neg p) (subs-sub σ τ ts)
  substᶠ-∘ σ τ (T.and A B) = cong₂ T.and (substᶠ-∘ σ τ A) (substᶠ-∘ σ τ B)
  substᶠ-∘ σ τ (T.or A B) = cong₂ T.or (substᶠ-∘ σ τ A) (substᶠ-∘ σ τ B)
  substᶠ-∘ σ τ (T.all A) = cong T.all (trans (substᶠ-∘ (⇑ σ) (⇑ τ) A) (substᶠ-cong (⇑-∘ σ τ) A))
  substᶠ-∘ σ τ (T.ex A) = cong T.ex (trans (substᶠ-∘ (⇑ σ) (⇑ τ) A) (substᶠ-cong (⇑-∘ σ τ) A))

-- Trees for the variables, the one bound nearest first.

Env : ℕ → Set
Env m = Fin m → Tree

ε : Env 0
ε ()

infixl 5 _,,_

_,,_ : Env m → Tree → Env (1+ m)
(ρ ,, t) zero = t
(ρ ,, t) (suc i) = ρ i

close : Env m → Sub m 0
close ρ i = lift (ρ i)

inst : Env m → T.Form m → T.Form 0
inst ρ A = T.substᶠ (close ρ) A

inst-sub : ∀ (σ : Sub m 0) (ρ : Env m) → (∀ i → σ i ≡ close ρ i) → ∀ A → T.substᶠ σ A ≡ inst ρ A
inst-sub σ ρ e A = substᶠ-cong e A

-- An instance of a quantified formula is the formula at one more tree.
staged-inst :
  ∀ β γ (ρ : Env m) t (A : T.Form (1+ m))
  → staged β γ (T.substᶠ (⇑ (close ρ)) A) [ t ]ˢ ≡ staged β γ (inst (ρ ,, t) A)
staged-inst β γ ρ t A =
  trans (staged-sub β γ (t ▸) _) (cong (staged β γ) (trans (substᶠ-∘ (⇑ (close ρ)) (t ▸) A) (substᶠ-cong at A)))
  where
    at : ∀ i → sub (t ▸) (⇑ (close ρ) i) ≡ close (ρ ,, t) i
    at zero = refl
    at (suc i) = Closing.ground (Closing.wk-lift (ρ i)) (t ▸)

-- The instances of the closure axioms at two and at three trees.

inst-two : ∀ s t (A : T.Form 2) → T.substᶠ (t ▸) (T.substᶠ (⇑ (s ▸)) A) ≡ inst (ε ,, s ,, t) A
inst-two s t A = trans (substᶠ-∘ (⇑ (s ▸)) (t ▸) A) (substᶠ-cong at A)
  where
    at : ∀ i → sub (t ▸) (⇑ (s ▸) i) ≡ close (ε ,, s ,, t) i
    at zero = refl
    at (suc zero) = Closing.ground (Closing.wk-lift s) (t ▸)

inst-three :
  ∀ s t u (A : T.Form 3)
  → T.substᶠ (u ▸) (T.substᶠ (⇑ (t ▸)) (T.substᶠ (⇑ (⇑ (s ▸))) A)) ≡ inst (ε ,, s ,, t ,, u) A
inst-three s t u A =
  trans (cong (T.substᶠ (u ▸)) (substᶠ-∘ (⇑ (⇑ (s ▸))) (⇑ (t ▸)) A))
    (trans (substᶠ-∘ _ (u ▸) A) (substᶠ-cong at A))
  where
    at : ∀ i → sub (u ▸) (sub (⇑ (t ▸)) (⇑ (⇑ (s ▸)) i)) ≡ close (ε ,, s ,, t ,, u) i
    at zero = refl
    at (suc zero) = Closing.ground (Closing.wk-lift t) (u ▸)
    at (suc (suc zero)) =
      Closing.ground (Closing.ground (trans (cong T.wk (Closing.wk-lift s)) (Closing.wk-lift s)) (⇑ (t ▸))) (u ▸)

srank-inst : ∀ β γ (ρ : Env m) (A : T.Form m) → srank (staged β γ (inst ρ A)) ≡ srank (staged β γ A)
srank-inst β γ ρ A = trans (cong srank (sym (staged-sub β γ (close ρ) A))) (srank-sub (close ρ) (staged β γ A))

-- A formula with no negative atom of level 0 reads the same at every
-- stage for those.

private
  untyped : Maybe Kind → Bool
  untyped (just _) = false
  untyped nothing = true

  untyped-nothing : ∀ {x} → untyped x ≡ true → x ≡ nothing
  untyped-nothing {nothing} refl = refl

noneg : T.Form m → Bool
noneg (T.neg q ts) = untyped (typed q (length ts))
noneg (T.and A B) = noneg A ∧ noneg B
noneg (T.or A B) = noneg A ∧ noneg B
noneg (T.all A) = noneg A
noneg (T.ex A) = noneg A
noneg _ = true

private
  both-true : ∀ x {y} → x ∧ y ≡ true → (x ≡ true) × (y ≡ true)
  both-true true e = refl , e

  noneg-staged : (A : T.Form m) → noneg A ≡ true → ∀ β β′ γ → staged β γ A ≡ staged β′ γ A
  noneg-staged (T.eq s t) _ β β′ γ = refl
  noneg-staged (T.ne s t) _ β β′ γ = refl
  noneg-staged (T.pos q ts) _ β β′ γ = refl
  noneg-staged (T.neg q ts) e β β′ γ =
    trans (staged-neg-base {β = β} {γ} (untyped-nothing e)) (sym (staged-neg-base {β = β′} {γ} (untyped-nothing e)))
  noneg-staged (T.and A B) e β β′ γ with both-true (noneg A) e
  ... | ea , eb = cong₂ and (noneg-staged A ea β β′ γ) (noneg-staged B eb β β′ γ)
  noneg-staged (T.or A B) e β β′ γ with both-true (noneg A) e
  ... | ea , eb = cong₂ or (noneg-staged A ea β β′ γ) (noneg-staged B eb β β′ γ)
  noneg-staged (T.all A) e β β′ γ = cong all (noneg-staged A e β β′ γ)
  noneg-staged (T.ex A) e β β′ γ = cong ex (noneg-staged A e β β′ γ)

noneg-inst :
  (A : T.Form m) → noneg A ≡ true → ∀ β β′ γ (ρ : Env m) → staged β γ (inst ρ A) ≡ staged β′ γ (inst ρ A)
noneg-inst A e β β′ γ ρ =
  trans (sym (staged-sub β γ (close ρ) A))
    (trans (cong (substˢ (close ρ)) (noneg-staged A e β β′ γ)) (staged-sub β′ γ (close ρ) A))

-- Finite heights.

depth : T.Form m → ℕ
depth (T.and A B) = 1+ (depth A ℕ.⊔ depth B)
depth (T.or A B) = 1+ (depth A ℕ.⊔ depth B)
depth (T.all A) = 1+ (depth A)
depth (T.ex A) = 1+ (depth A)
depth _ = 0

fin : ℕ → O
fin 0 = 𝟘
fin (1+ k) = fin k ⊕ 𝟙

private
  fin-≤ : ∀ {j k} → j ℕ.≤ k → fin j ≤ fin k
  fin-≤ {k = 0} ℕ.z≤n = ≤-refl
  fin-≤ {j} {1+ k} le′ with ℕₚ.m≤n⇒m<n∨m≡n le′
  ... | inj₂ refl = ≤-refl
  ... | inj₁ (s≤s lt′) = ≤-trans (fin-≤ lt′) (≤⊕ (fin k) 𝟙)

fin-< : ∀ {j k} → j ℕ.< k → fin j < fin k
fin-< {j} {1+ k} (s≤s le′) = ≤-< (fin-≤ le′) (<⊕𝟙 (fin k))

fin<ω : ∀ k → fin k < ω
fin<ω 0 = 𝟘<φ {𝟘} {𝟙}
fin<ω (1+ k) = ω^-closed {γ = 𝟙} (fin<ω k) (ω^-mono (𝟘<φ {𝟘} {𝟘}))

private
  left< : ∀ j k → fin j < fin (1+ (j ℕ.⊔ k))
  left< j k = fin-< (s≤s (ℕₚ.m≤m⊔n j k))

  right< : ∀ j k → fin k < fin (1+ (j ℕ.⊔ k))
  right< j k = fin-< (s≤s (ℕₚ.m≤n⊔m j k))

  next< : ∀ k → fin k < fin (1+ k)
  next< k = <⊕𝟙 (fin k)

-- Refutations and proofs, followed down to equations, and to atoms at
-- stage 0 that are not decided, which have no pair to fold them from.

module Following (β γ : O) where

  data Ref : ∀ {m} → T.Form m → Env m → Set where
    ref-eq : ∀ {m s t} {ρ : Env m} → sub (close ρ) s ≢ sub (close ρ) t → Ref (T.eq s t) ρ
    ref-ne : ∀ {m s t} {ρ : Env m} → sub (close ρ) s ≡ sub (close ρ) t → Ref (T.ne s t) ρ
    ref-zero :
      ∀ {m q us k} {ρ : Env m} → typed q (length (T.subs (close ρ) us)) ≡ just k → Complex k (T.subs (close ρ) us)
      → γ ≤ 𝟘 → Ref (T.pos q us) ρ
    ref-and-l : ∀ {m A B} {ρ : Env m} → Ref A ρ → Ref (T.and A B) ρ
    ref-and-r : ∀ {m A B} {ρ : Env m} → Ref B ρ → Ref (T.and A B) ρ
    ref-or : ∀ {m A B} {ρ : Env m} → Ref A ρ → Ref B ρ → Ref (T.or A B) ρ
    ref-ex : ∀ {m A} {ρ : Env m} → (∀ t → Ref A (ρ ,, t)) → Ref (T.ex A) ρ
    ref-all : ∀ {m A} {ρ : Env m} t → Ref A (ρ ,, t) → Ref (T.all A) ρ

  data Pos : ∀ {m} → T.Form m → Env m → Set where
    pos-eq : ∀ {m s t} {ρ : Env m} → sub (close ρ) s ≡ sub (close ρ) t → Pos (T.eq s t) ρ
    pos-and : ∀ {m A B} {ρ : Env m} → Pos A ρ → Pos B ρ → Pos (T.and A B) ρ
    pos-or-l : ∀ {m A B} {ρ : Env m} → Pos A ρ → Pos (T.or A B) ρ
    pos-or-r : ∀ {m A B} {ρ : Env m} → Pos B ρ → Pos (T.or A B) ρ
    pos-ex : ∀ {m A} {ρ : Env m} t → Pos A (ρ ,, t) → Pos (T.ex A) ρ
    pos-all : ∀ {m A} {ρ : Env m} → (∀ t → Pos A (ρ ,, t)) → Pos (T.all A) ρ

  private
    no-pair : ∀ {k} → γ ≤ 𝟘 → Pair k γ → ⊥
    no-pair z P = <-irrefl (≤-< 𝟘≤ (<-≤ (under P) z))

    ~inst : ∀ {m} (ρ : Env m) t (A : T.Form (1+ m))
      → ~ (staged β γ (T.substᶠ (⇑ (close ρ)) A) [ t ]ˢ) ≡ ~ staged β γ (inst (ρ ,, t) A)
    ~inst ρ t A = cong ~_ (staged-inst β γ ρ t A)

  refute : ∀ {m A} {ρ : Env m} {Γ κ} → Ref A ρ → ⊢[ fin (depth A) , κ ] ~ staged β γ (inst ρ A) ∷ Γ
  refute (ref-eq d) = apart′ d (here refl)
  refute {ρ = ρ} {Γ} {κ} (ref-ne {s = s} e) = subst (λ v → ⊢[ 𝟘 , κ ] eq (sub (close ρ) s) v ∷ Γ) e (same′ (here refl))
  refute {A = T.pos q us} {ρ} {Γ} {κ} (ref-zero {k = k} e c z) =
    subst (λ X → ⊢[ 𝟘 , κ ] ~ X ∷ Γ) (sym (staged-pos-stage {β = β} {γ = γ} e))
      (unfold′ c (here refl) (λ _ → 𝟘) (λ P → ⊥-elim (no-pair z P)) λ P → ⊥-elim (no-pair z P))
  refute {A = T.and A B} (ref-and-l r) = left′ (here refl) (left< (depth A) (depth B)) (refute r)
  refute {A = T.and A B} (ref-and-r r) = right′ (here refl) (right< (depth A) (depth B)) (refute r)
  refute {A = T.or A B} (ref-or r r′) =
    both′ (here refl) (left< (depth A) (depth B)) (refute r) (right< (depth A) (depth B)) (refute r′)
  refute {A = T.ex A} {ρ} {Γ} {κ} (ref-ex r) =
    every′ (here refl) (λ _ → fin (depth A)) (λ _ → next< (depth A)) λ t →
      subst (λ X → ⊢[ fin (depth A) , κ ] X ∷ _ ∷ Γ)
        (trans (sym (~inst ρ t A)) (sym (~-subˢ (t ▸) (staged β γ (T.substᶠ (⇑ (close ρ)) A))))) (refute (r t))
  refute {A = T.all A} {ρ} {Γ} {κ} (ref-all t r) =
    some′ (here refl) t (next< (depth A))
      (subst (λ X → ⊢[ fin (depth A) , κ ] X ∷ _ ∷ Γ)
        (trans (sym (~inst ρ t A)) (sym (~-subˢ (t ▸) (staged β γ (T.substᶠ (⇑ (close ρ)) A))))) (refute r))

  prove : ∀ {m A} {ρ : Env m} {Γ κ} → Pos A ρ → ⊢[ fin (depth A) , κ ] staged β γ (inst ρ A) ∷ Γ
  prove {ρ = ρ} {Γ} {κ} (pos-eq {s = s} {t} e) =
    subst (λ u → ⊢[ 𝟘 , κ ] eq (sub (close ρ) s) u ∷ Γ) e (same′ (here refl))
  prove {A = T.and A B} (pos-and p q) =
    both′ (here refl) (left< (depth A) (depth B)) (prove p) (right< (depth A) (depth B)) (prove q)
  prove {A = T.or A B} (pos-or-l p) = left′ (here refl) (left< (depth A) (depth B)) (prove p)
  prove {A = T.or A B} (pos-or-r p) = right′ (here refl) (right< (depth A) (depth B)) (prove p)
  prove {A = T.ex A} {ρ} {Γ} {κ} (pos-ex t p) =
    some′ (here refl) t (next< (depth A))
      (subst (λ X → ⊢[ fin (depth A) , κ ] X ∷ _ ∷ Γ) (sym (staged-inst β γ ρ t A)) (prove p))
  prove {A = T.all A} {ρ} {Γ} {κ} (pos-all p) =
    every′ (here refl) (λ _ → fin (depth A)) (λ _ → next< (depth A)) λ t →
      subst (λ X → ⊢[ fin (depth A) , κ ] X ∷ _ ∷ Γ) (sym (staged-inst β γ ρ t A)) (prove (p t))

-- One reading taken to another, with the negative atoms at n and at n′
-- and the positive ones at p, beside Γ₀: where the formula has no negative
-- atom the two are the same, where it is refuted at n it is left, and
-- elsewhere a derivation of height ω is given.

module Raise (n n′ p : O) (Γ₀ : Seq) (κ : O) where

  open Following n p using (Ref; refute)

  data Up : ∀ {m} → T.Form m → Env m → Set where
    same : ∀ {m A} {ρ : Env m} → noneg A ≡ true → Up A ρ
    false : ∀ {m A} {ρ : Env m} → Ref A ρ → Up A ρ
    leaf : ∀ {m A} {ρ : Env m} → ⊢[ ω , κ ] ~ staged n p (inst ρ A) ∷ staged n′ p (inst ρ A) ∷ Γ₀ → Up A ρ
    ands : ∀ {m A B} {ρ : Env m} → Up A ρ → Up B ρ → Up (T.and A B) ρ
    ors : ∀ {m A B} {ρ : Env m} → Up A ρ → Up B ρ → Up (T.or A B) ρ
    alls : ∀ {m A} {ρ : Env m} → (∀ t → Up A (ρ ,, t)) → Up (T.all A) ρ
    exs : ∀ {m A} {ρ : Env m} → (∀ t → Up A (ρ ,, t)) → Up (T.ex A) ρ

  R : T.Form m → O
  R A = srank (staged n p A)

  hgt : T.Form m → O
  hgt A = ω ⊕ ω^⟨ R A ⟩

  -- Below ω^ω^θ when the stages are below θ.
  hgt-below : ∀ {m θ} (A : T.Form m) → n < θ → p < θ → hgt A ≤ ω^⟨ ω^⟨ θ ⟩ ⟩
  hgt-below {θ = θ} A nθ pθ =
    <⇒≤ (ω^-closed {γ = ω^⟨ θ ⟩} (ω^-mono (ω^-mono (≤-< 𝟘≤ nθ))) (ω^-mono (staged-below {β = n} {γ = p} {δ = θ} A nθ pθ)))

  private
    step : ∀ {x y} → x < y → (ω ⊕ ω^⟨ x ⟩) ⊕ 𝟙 < ω ⊕ ω^⟨ y ⟩
    step {x} {y} l =
      ≤-< (le (inj₂ (⊕-assoc ω ω^⟨ x ⟩ 𝟙)))
        (⊕-monoʳ ω (ω^-closed {γ = y} (ω^-mono l) (ω^-mono (≤-< 𝟘≤ l))))

    keep₂ : ∀ {A B C D : SForm 0} → A ∷ B ∷ Γ₀ ⊆ A ∷ B ∷ C ∷ D ∷ Γ₀
    keep₂ (here e) = here e
    keep₂ (there (here e)) = there (here e)
    keep₂ (there (there m′)) = there (there (there (there m′)))

    swap₂ : ∀ {A B C D : SForm 0} → A ∷ B ∷ Γ₀ ⊆ B ∷ A ∷ C ∷ D ∷ Γ₀
    swap₂ (here e) = there (here e)
    swap₂ (there (here e)) = here e
    swap₂ (there (there m′)) = there (there (there (there m′)))

  up : ∀ {m A} {ρ : Env m} → Up A ρ → ⊢[ hgt A , κ ] ~ staged n p (inst ρ A) ∷ staged n′ p (inst ρ A) ∷ Γ₀
  up {A = A} {ρ} (same e) =
    weaken (⊕≤ ω ω^⟨ R A ⟩) ≤-refl
      (subst₂ (λ r X → ⊢[ ω^⟨ r ⟩ , κ ] ~ staged n p (inst ρ A) ∷ X ∷ Γ₀) (srank-inst n p ρ A) (noneg-inst A e n n′ p ρ)
        (identity (staged n p (inst ρ A))))
  up {A = A} (false r) = weaken (≤-trans (<⇒≤ (fin<ω (depth A))) (≤⊕ ω ω^⟨ R A ⟩)) ≤-refl (refute r)
  up {A = A} (leaf d) = weaken (≤⊕ ω ω^⟨ R A ⟩) ≤-refl d
  up {A = T.and A B} (ands u v) =
    both′ (there (here refl))
      (step (part-left (staged n p A) (staged n p B))) (left′ (there (here refl)) (<⊕𝟙 _) (wk keep₂ (up u)))
      (step (part-right (staged n p A) (staged n p B))) (right′ (there (here refl)) (<⊕𝟙 _) (wk keep₂ (up v)))
  up {A = T.or A B} (ors u v) =
    both′ (here refl)
      (step (part-left (staged n p A) (staged n p B))) (left′ (there (there (here refl))) (<⊕𝟙 _) (wk swap₂ (up u)))
      (step (part-right (staged n p A) (staged n p B))) (right′ (there (there (here refl))) (<⊕𝟙 _) (wk swap₂ (up v)))
  up {A = T.all A} {ρ} (alls u) =
    every′ (there (here refl)) (λ _ → hgt A ⊕ 𝟙) (λ _ → step (<⊕𝟙 (R A))) λ t →
      some′ (there (here refl)) t (<⊕𝟙 _)
        (subst₂ (λ X Y → ⊢[ hgt A , κ ] X ∷ Y ∷ _ ∷ _ ∷ Γ₀)
          (trans (cong ~_ (sym (staged-inst n p ρ t A))) (sym (~-subˢ (t ▸) (staged n p (T.substᶠ (⇑ (close ρ)) A)))))
          (sym (staged-inst n′ p ρ t A))
          (wk keep₂ (up (u t))))
  up {A = T.ex A} {ρ} (exs u) =
    every′ (here refl) (λ _ → hgt A ⊕ 𝟙) (λ _ → step (<⊕𝟙 (R A))) λ t →
      some′ (there (there (here refl))) t (<⊕𝟙 _)
        (subst₂ (λ X Y → ⊢[ hgt A , κ ] Y ∷ X ∷ _ ∷ _ ∷ Γ₀)
          (trans (cong ~_ (sym (staged-inst n p ρ t A))) (sym (~-subˢ (t ▸) (staged n p (T.substᶠ (⇑ (close ρ)) A)))))
          (sym (staged-inst n′ p ρ t A))
          (wk swap₂ (up (u t))))
