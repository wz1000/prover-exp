{-# OPTIONS --safe #-}

open import Data.Empty using (⊥)
open import Data.List using (List)
open import Data.Sum using (_⊎_)
open import Relation.Nullary using (Dec; ¬_)

open import Base.Levels.LevelFormulas as LevelFormulas using (Atom; Kind; stage)
import Shared.ProofTheory.Tait as T
open T using (Term)

-- Derivations of the calculus with stages made from others: the rules by
-- name, a formula beside its negation, and stages moved.
--
-- An atom at a stage that is not complex is decided, a fact or a fiction,
-- whatever its stage. A formula and its negation have a derivation with no
-- cut, of a height that grows with the rank: a complex atom by unfolding
-- its negation and folding it again for the same pair of stages. A
-- derivation stays one, of the same height, when the stages of its
-- positive atoms are raised and those of its negative ones lowered: to
-- fold at a greater stage asks for nothing more, and to unfold at a
-- smaller one for less.
module Base.Levels.LevelLemmas
  (Fact Fiction : Atom → List (Term 0) → Set)
  (never-both : ∀ {x ts} → Fact x ts → Fiction x ts → ⊥)
  (Complex : Kind → List (Term 0) → Set)
  (complex? : ∀ k ts → Dec (Complex k ts))
  (not-fact : ∀ {k γ ts} → Complex k ts → Fact (stage k γ) ts → ⊥)
  (not-fiction : ∀ {k γ ts} → Complex k ts → Fiction (stage k γ) ts → ⊥)
  (clause : Kind → List (Term 0) → T.Form 0)
  (fact-or-fiction : ∀ {k γ ts} → ¬ Complex k ts → Fact (stage k γ) ts ⊎ Fiction (stage k γ) ts)
  (fact-stable : ∀ {k γ γ′ ts} → Fact (stage k γ) ts → Fact (stage k γ′) ts)
  (fiction-stable : ∀ {k γ γ′ ts} → Fiction (stage k γ) ts → Fiction (stage k γ′) ts)
  where

open import Data.Bool using (Bool; true; false)
open import Data.List using ([]; _∷_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; subst)
open import Relation.Nullary using (yes; no)

open import Base.Levels.LevelFormulas as LevelFormulas hiding (Atom; Kind; stage)
open T using (_≟ᵀ_; _▸; Sub; ⇑)
open import Shared.Kernel.Syntax as Syntax using (Tree; Pred)
open import Shared.Ordinals.Veblen as Veblen using (O; _<_; _≤_; ≤-refl; <-≤; ≤-<; ≤-trans; wf)
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic using (𝟘; 𝟙; _⊕_; ω^⟨_⟩; ω^-mono; ω^-closed; <⊕𝟙; 𝟘≤)
open import Base.Levels.LevelStages Fact Fiction never-both Complex complex? not-fact not-fiction clause public

private
  variable
    n : ℕ
    Γ Δ : Seq
    A A′ B B′ : SForm n
    α α₀ α₁ ρ : O
    s t : Term 0

-- The rules, by name.

both′ : and A B ∈ Γ → α₀ < α → ⊢[ α₀ , ρ ] A ∷ Γ → α₁ < α → ⊢[ α₁ , ρ ] B ∷ Γ → ⊢[ α , ρ ] Γ
both′ {α₀ = α₀} {α₁ = α₁} m p d q e =
  rule (by (both _ _) m (λ ())) (λ { true → α₀ ; false → α₁ }) (λ { true → p ; false → q })
    (λ { true → d ; false → e })

left′ : or A B ∈ Γ → α₀ < α → ⊢[ α₀ , ρ ] A ∷ Γ → ⊢[ α , ρ ] Γ
left′ {α₀ = α₀} m p d = rule (by (left _ _) m (λ ())) (λ _ → α₀) (λ _ → p) (λ _ → d)

right′ : or A B ∈ Γ → α₀ < α → ⊢[ α₀ , ρ ] B ∷ Γ → ⊢[ α , ρ ] Γ
right′ {α₀ = α₀} m p d = rule (by (right _ _) m (λ ())) (λ _ → α₀) (λ _ → p) (λ _ → d)

every′ :
  ∀ {A} → all A ∈ Γ → (h : Tree → O) → (∀ t → h t < α) → (∀ t → ⊢[ h t , ρ ] A [ t ]ˢ ∷ Γ) → ⊢[ α , ρ ] Γ
every′ m h hs ds = rule (by (every _) m (λ ())) h hs ds

some′ : ∀ {A} → ex A ∈ Γ → ∀ t → α₀ < α → ⊢[ α₀ , ρ ] A [ t ]ˢ ∷ Γ → ⊢[ α , ρ ] Γ
some′ {α₀ = α₀} m t p d = rule (by (some _ t) m (λ ())) (λ _ → α₀) (λ _ → p) (λ _ → d)

fold′ :
  ∀ {k γ ts} (c : Complex k ts) (P : Pair k γ) → pos (stage k γ) ts ∈ Γ → α₀ < α
  → ⊢[ α₀ , ρ ] unfolds-to k ts (lower P) (upper P) ∷ Γ → ⊢[ α , ρ ] Γ
fold′ {α₀ = α₀} c P m p d = rule (by (fold _ _ _ c P) m (λ ())) (λ _ → α₀) (λ _ → p) (λ _ → d)

unfold′ :
  ∀ {k γ ts} → Complex k ts → neg (stage k γ) ts ∈ Γ → (h : Pair k γ → O) → (∀ P → h P < α)
  → (∀ P → ⊢[ h P , ρ ] ~ unfolds-to k ts (lower P) (upper P) ∷ Γ) → ⊢[ α , ρ ] Γ
unfold′ c m h hs ds = rule (by (unfold _ _ _ c) m (λ ())) h hs ds

same′ : eq s s ∈ Γ → ⊢[ α , ρ ] Γ
same′ m = rule (by (same _) m (λ ())) (λ ()) (λ ()) (λ ())

apart′ : s ≢ t → ne s t ∈ Γ → ⊢[ α , ρ ] Γ
apart′ d m = rule (by (apart _ _ d) m (λ ())) (λ ()) (λ ()) (λ ())

fact′ : ∀ {x ts} → Fact x ts → pos x ts ∈ Γ → ⊢[ α , ρ ] Γ
fact′ f m = rule (by (fact _ _ f) m (λ ())) (λ ()) (λ ()) (λ ())

fiction′ : ∀ {x ts} → Fiction x ts → neg x ts ∈ Γ → ⊢[ α , ρ ] Γ
fiction′ f m = rule (by (fiction _ _ f) m (λ ())) (λ ()) (λ ()) (λ ())

clash′ : ∀ {p ts} → pos (base p) ts ∈ Γ → neg (base p) ts ∈ Γ → ⊢[ α , ρ ] Γ
clash′ m m′ = rule (by (clash _ _) m λ { (here refl) → m′ }) (λ ()) (λ ()) (λ ())

private
  swap : ∀ {C D} → C ∷ D ∷ Γ ⊆ D ∷ C ∷ Γ
  swap (here e) = there (here e)
  swap (there (here e)) = here e
  swap (there (there m)) = there (there m)

  -- A step up in height, below the next power.
  up : ∀ {σ σ′} → σ < σ′ → ω^⟨ σ ⟩ ⊕ 𝟙 < ω^⟨ σ′ ⟩
  up {σ′ = σ′} p = ω^-closed {γ = σ′} (ω^-mono p) (ω^-mono (≤-< 𝟘≤ p))

-- A formula beside its negation.
identity : ∀ (F : SForm 0) {Γ ρ} → ⊢[ ω^⟨ srank F ⟩ , ρ ] ~ F ∷ F ∷ Γ
identity F = go F (wf (srank F))
  where
    go : ∀ (F : SForm 0) {Γ ρ} → Acc _<_ (srank F) → ⊢[ ω^⟨ srank F ⟩ , ρ ] ~ F ∷ F ∷ Γ

    atom-id :
      ∀ {k γ ts Γ ρ} → Acc _<_ (ω^⟨ γ ⟩)
      → ⊢[ ω^⟨ ω^⟨ γ ⟩ ⟩ , ρ ] neg (stage k γ) ts ∷ pos (stage k γ) ts ∷ Γ
    atom-id {k} {γ} {ts} (acc rs) with complex? k ts
    ... | no nc with fact-or-fiction {γ = γ} nc
    ...   | inj₁ f = fact′ f (there (here refl))
    ...   | inj₂ f = fiction′ f (here refl)
    atom-id {k} {γ} {ts} (acc rs) | yes c =
      unfold′ c (here refl) (λ P → ω^⟨ srank (U P) ⟩ ⊕ 𝟙) (λ P → up (unfolds-to-below k ts P)) λ P →
        fold′ c P (there (there (here refl))) (<⊕𝟙 _) (wk swap (go (U P) (rs (unfolds-to-below k ts P))))
      where
        U : Pair k γ → SForm 0
        U P = unfolds-to k ts (lower P) (upper P)

    go (eq s t) _ with s ≟ᵀ t
    ... | yes refl = same′ (there (here refl))
    ... | no d = apart′ d (here refl)
    go (ne s t) _ with s ≟ᵀ t
    ... | yes refl = same′ (here refl)
    ... | no d = apart′ d (there (here refl))
    go (pos (base p) ts) _ = clash′ (there (here refl)) (here refl)
    go (neg (base p) ts) _ = clash′ (here refl) (there (here refl))
    go (pos (stage k γ) ts) a = atom-id a
    go (neg (stage k γ) ts) a = wk swap (atom-id a)
    go (and A B) (acc rs) =
      both′ (there (here refl))
        (up (part-left A B)) (left′ (there (here refl)) (<⊕𝟙 _) (go A (rs (part-left A B))))
        (up (part-right A B)) (right′ (there (here refl)) (<⊕𝟙 _) (go B (rs (part-right A B))))
    go (or A B) (acc rs) =
      both′ (here refl)
        (up (part-left A B)) (left′ (there (there (here refl))) (<⊕𝟙 _) (wk swap (go A (rs (part-left A B)))))
        (up (part-right A B)) (right′ (there (there (here refl))) (<⊕𝟙 _) (wk swap (go B (rs (part-right A B)))))
    go (all A) {Γ} {ρ} (acc rs) =
      every′ (there (here refl)) (λ t → ω^⟨ srank (A [ t ]ˢ) ⟩ ⊕ 𝟙) (λ t → up (part-instance A t)) λ t →
        some′ (there (here refl)) t (<⊕𝟙 _)
          (subst (λ D → ⊢[ ω^⟨ srank (A [ t ]ˢ) ⟩ , ρ ] D ∷ A [ t ]ˢ ∷ ex (~ A) ∷ all A ∷ Γ)
            (sym (~-subˢ (t ▸) A)) (go (A [ t ]ˢ) (rs (part-instance A t))))
    go (ex A) {Γ} {ρ} (acc rs) =
      every′ (here refl) (λ t → ω^⟨ srank (A [ t ]ˢ) ⟩ ⊕ 𝟙) (λ t → up (part-instance A t)) λ t →
        some′ (there (there (here refl))) t (<⊕𝟙 _)
          (subst (λ D → ⊢[ ω^⟨ srank (A [ t ]ˢ) ⟩ , ρ ] A [ t ]ˢ ∷ D ∷ all (~ A) ∷ ex A ∷ Γ)
            (sym (~-subˢ (t ▸) A)) (wk swap (go (A [ t ]ˢ) (rs (part-instance A t)))))

-- One formula with its positive stages no greater and its negative ones no
-- smaller than another's, of the same shape.

infix 4 _≼_

data _≼_ {n} : SForm n → SForm n → Set where
  eq≼ : ∀ {s t} → eq s t ≼ eq s t
  ne≼ : ∀ {s t} → ne s t ≼ ne s t
  base⁺≼ : ∀ {p ts} → pos (base p) ts ≼ pos (base p) ts
  base⁻≼ : ∀ {p ts} → neg (base p) ts ≼ neg (base p) ts
  stage⁺≼ : ∀ {k γ γ′ ts} → γ ≤ γ′ → pos (stage k γ) ts ≼ pos (stage k γ′) ts
  stage⁻≼ : ∀ {k β β′ ts} → β′ ≤ β → neg (stage k β) ts ≼ neg (stage k β′) ts
  and≼ : A ≼ A′ → B ≼ B′ → and A B ≼ and A′ B′
  or≼ : A ≼ A′ → B ≼ B′ → or A B ≼ or A′ B′
  all≼ : ∀ {A A′ : SForm (suc n)} → A ≼ A′ → all A ≼ all A′
  ex≼ : ∀ {A A′ : SForm (suc n)} → A ≼ A′ → ex A ≼ ex A′

≼-refl : (A : SForm n) → A ≼ A
≼-refl (eq s t) = eq≼
≼-refl (ne s t) = ne≼
≼-refl (pos (base p) ts) = base⁺≼
≼-refl (pos (stage k γ) ts) = stage⁺≼ ≤-refl
≼-refl (neg (base p) ts) = base⁻≼
≼-refl (neg (stage k γ) ts) = stage⁻≼ ≤-refl
≼-refl (and A B) = and≼ (≼-refl A) (≼-refl B)
≼-refl (or A B) = or≼ (≼-refl A) (≼-refl B)
≼-refl (all A) = all≼ (≼-refl A)
≼-refl (ex A) = ex≼ (≼-refl A)

≼-sub : ∀ {a b} (σ : Sub a b) {A A′ : SForm a} → A ≼ A′ → substˢ σ A ≼ substˢ σ A′
≼-sub σ eq≼ = eq≼
≼-sub σ ne≼ = ne≼
≼-sub σ base⁺≼ = base⁺≼
≼-sub σ base⁻≼ = base⁻≼
≼-sub σ (stage⁺≼ p) = stage⁺≼ p
≼-sub σ (stage⁻≼ p) = stage⁻≼ p
≼-sub σ (and≼ a b) = and≼ (≼-sub σ a) (≼-sub σ b)
≼-sub σ (or≼ a b) = or≼ (≼-sub σ a) (≼-sub σ b)
≼-sub σ (all≼ a) = all≼ (≼-sub (⇑ σ) a)
≼-sub σ (ex≼ a) = ex≼ (≼-sub (⇑ σ) a)

≼-~ : A ≼ A′ → ~ A′ ≼ ~ A
≼-~ eq≼ = ne≼
≼-~ ne≼ = eq≼
≼-~ base⁺≼ = base⁻≼
≼-~ base⁻≼ = base⁺≼
≼-~ (stage⁺≼ p) = stage⁻≼ p
≼-~ (stage⁻≼ p) = stage⁺≼ p
≼-~ (and≼ a b) = or≼ (≼-~ a) (≼-~ b)
≼-~ (or≼ a b) = and≼ (≼-~ a) (≼-~ b)
≼-~ (all≼ a) = ex≼ (≼-~ a)
≼-~ (ex≼ a) = all≼ (≼-~ a)

-- A formula read with its negative atoms at a smaller stage and its
-- positive ones at a greater.
staged-≼ : ∀ {β β′ γ γ′} → β′ ≤ β → γ ≤ γ′ → (A : T.Form n) → staged β γ A ≼ staged β′ γ′ A
staged-≼ b c (T.eq s t) = eq≼
staged-≼ b c (T.ne s t) = ne≼
staged-≼ b c (T.pos p ts) with typed p (length ts)
... | just k = stage⁺≼ c
... | nothing = base⁺≼
staged-≼ b c (T.neg p ts) with typed p (length ts)
... | just k = stage⁻≼ b
... | nothing = base⁻≼
staged-≼ b c (T.and A B) = and≼ (staged-≼ b c A) (staged-≼ b c B)
staged-≼ b c (T.or A B) = or≼ (staged-≼ b c A) (staged-≼ b c B)
staged-≼ b c (T.all A) = all≼ (staged-≼ b c A)
staged-≼ b c (T.ex A) = ex≼ (staged-≼ b c A)

-- Each formula of one sequent below one of another.

infix 4 _≼*_

_≼*_ : Seq → Seq → Set
Γ ≼* Δ = ∀ {A} → A ∈ Γ → Σ[ A′ ∈ SForm 0 ] A′ ∈ Δ × A ≼ A′

≼*-⊆ : Γ ⊆ Δ → Γ ≼* Δ
≼*-⊆ s {A} m = A , s m , ≼-refl A

≼*-∷ : ∀ {C C′} → C ≼ C′ → Γ ≼* Δ → C ∷ Γ ≼* C′ ∷ Δ
≼*-∷ {C′ = C′} c f (here refl) = C′ , here refl , c
≼*-∷ c f (there m) with f m
... | A′ , m′ , a = A′ , there m′ , a

private
  -- An inference applied to a formula, applied to one above it.
  record Moved (i : Inference) (A′ : SForm 0) : Set where
    field
      i′ : Inference
      principal′ : principal i′ ≡ A′
      side′ : side i′ ≡ side i
      back : Premises i′ → Premises i
      added≼ : ∀ j → added i (back j) ≼ added i′ j

  open Moved

  move : ∀ i {A′} → principal i ≼ A′ → Moved i A′
  move (same s) eq≼ = record { i′ = same s ; principal′ = refl ; side′ = refl ; back = λ () ; added≼ = λ () }
  move (apart s t d) ne≼ =
    record { i′ = apart s t d ; principal′ = refl ; side′ = refl ; back = λ () ; added≼ = λ () }
  move (clash p ts) base⁺≼ =
    record { i′ = clash p ts ; principal′ = refl ; side′ = refl ; back = λ () ; added≼ = λ () }
  move (fact _ ts f) base⁺≼ =
    record { i′ = fact _ ts f ; principal′ = refl ; side′ = refl ; back = λ () ; added≼ = λ () }
  move (fact (stage k γ) ts f) (stage⁺≼ {γ′ = γ′} p) =
    record { i′ = fact (stage k γ′) ts (fact-stable f) ; principal′ = refl ; side′ = refl ; back = λ () ; added≼ = λ () }
  move (fiction _ ts f) base⁻≼ =
    record { i′ = fiction _ ts f ; principal′ = refl ; side′ = refl ; back = λ () ; added≼ = λ () }
  move (fiction (stage k γ) ts f) (stage⁻≼ {β′ = β′} p) =
    record
      { i′ = fiction (stage k β′) ts (fiction-stable f) ; principal′ = refl ; side′ = refl ; back = λ ()
      ; added≼ = λ () }
  move (both A B) (and≼ {A′ = A′} {B′ = B′} a b) =
    record
      { i′ = both A′ B′ ; principal′ = refl ; side′ = refl ; back = λ j → j
      ; added≼ = λ { true → a ; false → b } }
  move (left A B) (or≼ {A′ = A′} {B′ = B′} a b) =
    record { i′ = left A′ B′ ; principal′ = refl ; side′ = refl ; back = λ j → j ; added≼ = λ _ → a }
  move (right A B) (or≼ {A′ = A′} {B′ = B′} a b) =
    record { i′ = right A′ B′ ; principal′ = refl ; side′ = refl ; back = λ j → j ; added≼ = λ _ → b }
  move (every A) (all≼ {A′ = A′} a) =
    record { i′ = every A′ ; principal′ = refl ; side′ = refl ; back = λ j → j ; added≼ = λ t → ≼-sub (t ▸) a }
  move (some A t) (ex≼ {A′ = A′} a) =
    record { i′ = some A′ t ; principal′ = refl ; side′ = refl ; back = λ j → j ; added≼ = λ _ → ≼-sub (t ▸) a }
  move (fold k γ ts c P) (stage⁺≼ {γ′ = γ′} p) =
    record
      { i′ = fold k γ′ ts c (pair (lower P) (upper P) (ordered P) (<-≤ (under P) p))
      ; principal′ = refl ; side′ = refl ; back = λ j → j ; added≼ = λ _ → ≼-refl _ }
  move (unfold k γ ts c) (stage⁻≼ {β′ = β′} p) =
    record
      { i′ = unfold k β′ ts c ; principal′ = refl ; side′ = refl
      ; back = λ P → pair (lower P) (upper P) (ordered P) (<-≤ (under P) p) ; added≼ = λ _ → ≼-refl _ }

  sides : ∀ i → side i ⊆ Γ → Γ ≼* Δ → side i ⊆ Δ
  sides (clash p ts) a f (here refl) with f (a (here refl))
  ... | _ , m′ , base⁻≼ = m′
  sides (clash p ts) a f (there ())

-- Stages moved up where they are positive and down where they are
-- negative: the same derivation.
restage : Γ ≼* Δ → ⊢[ α , ρ ] Γ → ⊢[ α , ρ ] Δ
restage f (rule (by i m a) h hs ds) with f m
... | A′ , m′ , le =
  rule (by (i′ mv) (subst (_∈ _) (sym (principal′ mv)) m′) (subst (_⊆ _) (sym (side′ mv)) (sides i a f)))
    (λ j → h (back mv j)) (λ j → hs (back mv j)) λ j → restage (≼*-∷ (added≼ mv j) f) (ds (back mv j))
  where
    mv = move i le
restage f (cut (cutting C o) q a₀ a₁ d₀ d₁) =
  cut (cutting C o) q a₀ a₁ (restage (≼*-∷ (≼-refl C) f) d₀) (restage (≼*-∷ (≼-refl (~ C)) f) d₁)

-- A formula read at two pairs of stages, the second below the first.
identity′ :
  ∀ {β β′ γ γ′} (A : T.Form 0) {Γ ρ} → β′ ≤ β → γ ≤ γ′
  → ⊢[ ω^⟨ srank (staged β γ A) ⟩ , ρ ] ~ staged β γ A ∷ staged β′ γ′ A ∷ Γ
identity′ A b c =
  restage (≼*-∷ (≼-refl _) (≼*-∷ (staged-≼ b c A) (≼*-⊆ (λ m → m)))) (identity _)
