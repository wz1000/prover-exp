{-# OPTIONS --safe #-}

open import Shared.ProofTheory.Closing as Closing using (Trees)
open import Data.List using (_∷_)
open import Base.Levels.LevelFormulas as LevelFormulas using (staged; srank; ~_; stage; type; member)
import Base.Levels.LevelKernel as LevelKernel
open import Shared.Ordinals.Veblen as Veblen using (O)
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic using (ω^⟨_⟩)

-- The derivations of `LevelEmbedding`, with no cut, read at stages.
--
-- A derivation of height α of a sequent, beside instances of the closure
-- axioms, is read at the pair of stages β and β + ω^α, for every β: its
-- negative atoms of level 0 at β and its positive ones at β + ω^α. The
-- closure axioms and their instances are left out. The rules of the logic
-- go over as they are, the stages raised. An instance of a closure axiom
-- that folds an atom is a fold followed by a cut: its premise read at β
-- gives the clause at δ₁ = β + ω^α₀, read again at δ₁ + g it gives it at
-- δ₂, and the atom is folded at δ₂ + 1, where the other premise reads it
-- as an assumption. One that unfolds an atom is a cut against its
-- negation unfolding-it at γ₁ = β + ω^α₀: for every pair below γ₁ the other
-- premise, read at γ₁, assumes the clause with what it assumes at a stage
-- above, and the raising hypothesis takes it there from the pair. Atoms of
-- members of Nat are decided: their clauses are then true or false, which
-- is given here.
module Base.Levels.LevelTranslation (η : Trees) where

open import Base.Levels.LevelNumerals η using (numeral-true; numeral-false)
open import Base.Levels.LevelRaising η using (RaisingAt; raising-soft; former)
open import Base.Levels.LevelInstances η using (Env; _,,_; ε; inst; inst-two; inst-three; depth; fin; fin<ω)
import Base.Levels.LevelInstances η as LevelInstances
open import Base.Levels.LevelFamilies using (Soft; Hardened; hardened; soft-or-hard; Binder; pi; isect; sigma; set; Base; base-nat; base-tree)
import Base.Levels.LevelFamilies as LevelFamilies
open import Data.String using (String)

open import Data.Bool using (true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.List using (List; []; map; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-map⁻)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
import Data.Nat as ℕ
open import Data.Integer using (+_; -[1+_])
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no; ¬_)

import Shared.Ordinals.Cantor as C
open import Shared.ProofTheory.Closing as Closing using (form; ↑; ⟪_⟫; close; nil)
open import Base.Levels.LevelEmbedding as LevelEmbedding
  using (by-outside; outside; clauses₂; clauses₃; typed₂; membered₃; Z₂; Z₃; Tˡ; Mˡ; closure; soft₂; soft₃)
open import Base.Levels.LevelFormulas as LevelFormulas hiding (staged; srank; ~_; stage; type; member; Atom)
open LevelFormulas using (Atom)
open import Base.Levels.LevelKernel η
import Shared.Kernel.Syntax as S
open S using (Tree; Pred; Imp; All)
import Shared.ProofTheory.Tait as T
open T using (Term; _▸; ⇑; substᶠ; lift; sub)
open import Shared.Ordinals.Veblen as Veblen using (_<_; _≤_; le; lt; ≤-refl; <-≤; ≤-<; ≤-trans; <⇒≤; <-trans; 𝟎)
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic using (𝟘; 𝟙; _⊕_; _⊕ᵛ_; ω^-mono; ω^-closed; <⊕𝟙; 𝟘≤; ≤⊕; ⊕-monoʳ; 𝟘<φ; φᵛ; ⊕-𝟎)
open import Shared.Ordinals.VeblenCantor as VeblenCantor using (fromCantor; fromCantor-<; fromCantor-below)
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic using (ε₀; ω^-fixed; φ-closed)
open import Shared.ProofTheory.VeblenElimination as VeblenElimination using (⊕-assoc)

private
  variable
    β γ δ : O

-- The closure axioms, their instances, and the formulas between.

private
  κ₂ = ↑ (↑ ⟪ η ⟫)
  κ₃ = ↑ (↑ (↑ ⟪ η ⟫))

bodyᵀ⁺ bodyᵀ⁻ bodyᵀ⁻ʳ : T.Form 2
bodyᵀ⁺ = T.~ form κ₂ (Imp clauses₂ typed₂)
bodyᵀ⁻ = T.~ form κ₂ (Imp soft₂ (Imp typed₂ clauses₂))
bodyᵀ⁻ʳ = T.~ form κ₂ (Imp typed₂ clauses₂)

bodyᴹ⁺ bodyᴹ⁻ bodyᴹ⁻ʳ : T.Form 3
bodyᴹ⁺ = T.~ form κ₃ (Imp clauses₃ membered₃)
bodyᴹ⁻ = T.~ form κ₃ (Imp soft₃ (Imp membered₃ clauses₃))
bodyᴹ⁻ʳ = T.~ form κ₃ (Imp membered₃ clauses₃)

-- The premise that the first argument is soft, written out.
soft-case : ∀ {m} → Term (ℕ.suc (ℕ.suc m)) → String → T.Form (ℕ.suc (ℕ.suc m))
soft-case x s =
  T.or (T.ne x (former s (T.var (suc zero)) (T.var zero)))
    (T.or (T.eq (T.var (suc zero)) (T.atom "Nat")) (T.eq (T.var (suc zero)) (T.atom "Tree")))

softly : ∀ {m} → Term (ℕ.suc (ℕ.suc m)) → T.Form m
softly x =
  T.all (T.all (T.and (soft-case x "Pi") (T.and (soft-case x "Isect") (T.and (soft-case x "Sigma") (soft-case x "Set")))))

soft₂-written : form κ₂ soft₂ ≡ softly (T.var (suc (suc (suc zero))))
soft₂-written = refl

soft₃-written : form κ₃ soft₃ ≡ softly (T.var (suc (suc (suc (suc zero)))))
soft₃-written = refl

data Axf : T.Form 0 → Set where
  t⁺₀ : Axf (T.ex (T.ex bodyᵀ⁺))
  t⁺₁ : ∀ s → Axf (T.ex (substᶠ (⇑ (s ▸)) bodyᵀ⁺))
  t⁺₂ : ∀ s t → Axf (Z₂ s t bodyᵀ⁺)
  t⁻₀ : Axf (T.ex (T.ex bodyᵀ⁻))
  t⁻₁ : ∀ s → Axf (T.ex (substᶠ (⇑ (s ▸)) bodyᵀ⁻))
  t⁻₂ : ∀ s t → Axf (Z₂ s t bodyᵀ⁻)
  t⁻₃ : ∀ s t → Soft s → Axf (Z₂ s t bodyᵀ⁻ʳ)
  m⁺₀ : Axf (T.ex (T.ex (T.ex bodyᴹ⁺)))
  m⁺₁ : ∀ s → Axf (T.ex (T.ex (substᶠ (⇑ (⇑ (s ▸))) bodyᴹ⁺)))
  m⁺₂ : ∀ s t → Axf (T.ex (substᶠ (⇑ (t ▸)) (substᶠ (⇑ (⇑ (s ▸))) bodyᴹ⁺)))
  m⁺₃ : ∀ s t u → Axf (Z₃ s t u bodyᴹ⁺)
  m⁻₀ : Axf (T.ex (T.ex (T.ex bodyᴹ⁻)))
  m⁻₁ : ∀ s → Axf (T.ex (T.ex (substᶠ (⇑ (⇑ (s ▸))) bodyᴹ⁻)))
  m⁻₂ : ∀ s t → Axf (T.ex (substᶠ (⇑ (t ▸)) (substᶠ (⇑ (⇑ (s ▸))) bodyᴹ⁻)))
  m⁻₃ : ∀ s t u → Axf (Z₃ s t u bodyᴹ⁻)
  m⁻₄ : ∀ s t u → Soft s → Axf (Z₃ s t u bodyᴹ⁻ʳ)

-- The negated closure axioms are among them.
closure-axf : ∀ {h} → h ∈ closure → Axf (T.~ close η h)
closure-axf (here refl) = t⁺₀
closure-axf (there (here refl)) = t⁻₀
closure-axf (there (there (here refl))) = m⁺₀
closure-axf (there (there (there (here refl)))) = m⁻₀

-- Each formula of a sequent either among those read, or one of them.
Split : T.Seq → List (T.Form 0) → Set
Split Γ Δ = ∀ {A} → A ∈ Γ → A ∈ Δ ⊎ Axf A

private
  read : ∀ {Γ Δ A} → Split Γ Δ → Split (A ∷ Γ) (A ∷ Δ)
  read sp (here e) = inj₁ (here e)
  read sp (there m) with sp m
  ... | inj₁ m′ = inj₁ (there m′)
  ... | inj₂ a = inj₂ a

  left-out : ∀ {Γ Δ A} → Axf A → Split Γ Δ → Split (A ∷ Γ) Δ
  left-out a sp (here refl) = inj₂ a
  left-out a sp (there m) = sp m

-- Stages: a derivation of height a, read from β, is read up to τ a β; and
-- the heights of what it is read as.

s : C.O → O
s a = ω^⟨ fromCantor a ⟩

τ : C.O → O → O
τ a β = β ⊕ s a

Hgt : O → O
Hgt γ = ω^⟨ ω^⟨ γ ⟩ ⟩

-- From 0, below ε₀.

ω^-below-ε₀ : β < ε₀ → ω^⟨ β ⟩ < ε₀
ω^-below-ε₀ p = <-≤ (ω^-mono p) (le (inj₂ (ω^-fixed {𝟙} {𝟘} (𝟘<φ {𝟘} {𝟘}))))

τ-below-ε₀ : ∀ a → τ a 𝟘 < ε₀
τ-below-ε₀ a = φ-closed {α = 𝟙} {β = 𝟘} (𝟘<φ {𝟙} {𝟘}) (ω^-below-ε₀ (fromCantor-below a))

Hgt-below-ε₀ : β < ε₀ → Hgt β < ε₀
Hgt-below-ε₀ p = ω^-below-ε₀ (ω^-below-ε₀ p)

private
  ω^-≤ : β ≤ γ → ω^⟨ β ⟩ ≤ ω^⟨ γ ⟩
  ω^-≤ (le (inj₁ p)) = <⇒≤ (ω^-mono (lt p))
  ω^-≤ (le (inj₂ e)) = le (inj₂ (cong (φᵛ 𝟎) e))

  hgt< : β < γ → Hgt β < Hgt γ
  hgt< p = ω^-mono (ω^-mono p)

  -- Some steps up, below the next height.
  hgt+ : β < γ → Hgt β ⊕ 𝟙 ⊕ 𝟙 ⊕ 𝟙 ⊕ 𝟙 < Hgt γ
  hgt+ {γ = γ} p =
    ω^-closed {γ = ω^⟨ γ ⟩}
      (ω^-closed {γ = ω^⟨ γ ⟩} (ω^-closed {γ = ω^⟨ γ ⟩} (ω^-closed {γ = ω^⟨ γ ⟩} (hgt< p) one) one) one) one
    where
      one : 𝟙 < Hgt γ
      one = ω^-mono (≤-< 𝟘≤ (𝟘<φ {𝟘} {γ}))

  below : ∀ {a₀ a} → a₀ C.< a → s a₀ < s a
  below p = ω^-mono (fromCantor-< p)

  one-below : ∀ {a₀ a} → a₀ C.< a → 𝟙 < s a
  one-below p = ω^-mono (≤-< 𝟘≤ (fromCantor-< p))

  gap-below : ∀ {a₀ a} k → a₀ C.< a → gap k < s a
  gap-below type p = one-below p
  gap-below member p = ≤-< 𝟘≤ (one-below p)

  β<τ : ∀ a β → β < τ a β
  β<τ a β = ≤-< (le (inj₂ (sym (⊕-𝟎 (O.term β))))) (⊕-monoʳ β (𝟘<φ {𝟘} {fromCantor a}))

  -- β with something below ω^a added.
  record Within (β : O) (a : C.O) (γ : O) : Set where
    field
      rest : O
      small : rest < s a
      sum : O.term γ ≡ O.term (β ⊕ rest)

  open Within

  w₀ : ∀ {β a x} → x < s a → Within β a (β ⊕ x)
  w₀ {x = x} p = record { rest = x ; small = p ; sum = refl }

  w⁺ : ∀ {β a γ y} → Within β a γ → y < s a → Within β a (γ ⊕ y)
  w⁺ {β} {a} {γ} {y} w p = record
    { rest = rest w ⊕ y
    ; small = ω^-closed {γ = fromCantor a} (small w) p
    ; sum = trans (cong (_⊕ᵛ O.term y) (sum w)) (⊕-assoc β (rest w) y)
    }

  w< : ∀ {β a γ} → Within β a γ → γ < τ a β
  w< {β} w = ≤-< (le (inj₂ (sum w))) (⊕-monoʳ β (small w))

  w≥ : ∀ {β a γ} → Within β a γ → β ≤ γ
  w≥ {β} w = ≤-trans (≤⊕ β (rest w)) (le (inj₂ (sym (sum w))))

-- Sequents read at stages, moved.

private
  map-≼ :
    ∀ {β β′ γ γ′} → β′ ≤ β → γ ≤ γ′ → ∀ Δ {Θ} → map (staged β′ γ′) Δ ⊆ Θ → map (staged β γ) Δ ≼* Θ
  map-≼ b c Δ sub m with ∈-map⁻ (staged _ _) m
  ... | B , mB , refl = staged _ _ B , sub (∈-map⁺ (staged _ _) mB) , staged-≼ b c B

  head-≼ :
    ∀ {A A′ Γ Θ} → A ≼ A′ → A′ ∈ Θ → Γ ≼* Θ → A ∷ Γ ≼* Θ
  head-≼ {A′ = A′} a m f (here refl) = A′ , m , a
  head-≼ a m f (there n) = f n

  rank-up : ∀ {α ρ ρ′ Γ} → ρ ≤ ρ′ → ⊢[ α , ρ ] Γ → ⊢[ α , ρ′ ] Γ
  rank-up q d = weaken ≤-refl q d

  height-up : ∀ {α α′ ρ Γ} → α ≤ α′ → ⊢[ α , ρ ] Γ → ⊢[ α′ , ρ ] Γ
  height-up p d = weaken p ≤-refl d

-- What a derivation of height a becomes at β.

Read : C.O → O → List (T.Form 0) → Set
Read a β Δ = ⊢[ Hgt (τ a β) , ω^⟨ τ a β ⟩ ] map (staged β (τ a β)) Δ

private
  -- A derivation read at a pair inside another, moved to it.
  inside :
    ∀ {β β′ τ′ top Δ Θ} → β ≤ β′ → τ′ ≤ top → map (staged β top) Δ ⊆ Θ
    → ⊢[ Hgt τ′ , ω^⟨ τ′ ⟩ ] map (staged β′ τ′) Δ → ⊢[ Hgt τ′ , ω^⟨ top ⟩ ] Θ
  inside {Δ = Δ} b c sub d = rank-up (ω^-≤ c) (restage (map-≼ b c Δ sub) d)

  -- The same, for a formula read in front.
  inside₁ :
    ∀ {β β′ τ′ top A A′ Δ Θ} → A ≼ A′ → A′ ∈ Θ → β ≤ β′ → τ′ ≤ top → map (staged β top) Δ ⊆ Θ
    → ⊢[ Hgt τ′ , ω^⟨ τ′ ⟩ ] A ∷ map (staged β′ τ′) Δ → ⊢[ Hgt τ′ , ω^⟨ top ⟩ ] Θ
  inside₁ {Δ = Δ} a m b c sub d = rank-up (ω^-≤ c) (restage (head-≼ a m (map-≼ b c Δ sub)) d)

  ≡-≼ : ∀ {A B : SForm 0} → A ≡ B → A ≼ B
  ≡-≼ {A} refl = ≼-refl A

  -- An atom of level 0 is not decided by the calculus of `LevelEmbedding`.
  typed-open : ∀ p n {k} → typed p n ≡ just k → outside p n ≡ false
  typed-open S.Evaluates n ()
  typed-open (S.SameType (+ ℕ.zero)) 2 refl = refl
  typed-open (S.SameType (+ ℕ.zero)) 0 ()
  typed-open (S.SameType (+ ℕ.zero)) 1 ()
  typed-open (S.SameType (+ ℕ.zero)) (ℕ.suc (ℕ.suc (ℕ.suc n))) ()
  typed-open (S.SameType (+ ℕ.suc _)) n ()
  typed-open (S.SameType -[1+ _ ]) n ()
  typed-open (S.SameMember (+ ℕ.zero)) 3 refl = refl
  typed-open (S.SameMember (+ ℕ.zero)) 0 ()
  typed-open (S.SameMember (+ ℕ.zero)) 1 ()
  typed-open (S.SameMember (+ ℕ.zero)) 2 ()
  typed-open (S.SameMember (+ ℕ.zero)) (ℕ.suc (ℕ.suc (ℕ.suc (ℕ.suc n)))) ()
  typed-open (S.SameMember (+ ℕ.suc _)) n ()
  typed-open (S.SameMember -[1+ _ ]) n ()

  open-fact : ∀ {p ts k} → typed p (length ts) ≡ just k → T.Fact by-outside p ts → ⊥
  open-fact {p} {ts} e (o , _) with trans (sym o) (typed-open p (length ts) e)
  ... | ()

  open-fiction : ∀ {p ts k} → typed p (length ts) ≡ just k → T.Fiction by-outside p ts → ⊥
  open-fiction {p} {ts} e (o , _) with trans (sym o) (typed-open p (length ts) e)
  ... | ()

-- An instance of a closure axiom folding an atom: a fold and a cut.

private
  fold-use :
    ∀ {a a₀ a₁ Δ} k ts (A B : T.Form 0) → a₀ C.< a → a₁ C.< a
    → A ≡ clause k ts → (∀ β γ → staged β γ B ≡ neg (stage k β) ts)
    → (∀ β → Read a₀ β (A ∷ Δ)) → (∀ β → Read a₁ β (B ∷ Δ)) → ∀ β → Read a β Δ
  fold-use {a} {a₀} {a₁} {Δ} k ts A B p₀ p₁ eA eB dA dB β with complex? k ts
  ... | yes c =
    cut′ (pos (stage k γ₁) ts) (ω^-mono (w< wγ₁))
      (<-trans (<⊕𝟙 _) (<-trans (<⊕𝟙 _) (hgt+ (w< w₂)))) (hgt< (w< w₃)) folded refuted
    where
      δ₁ = τ a₀ β
      β′ = δ₁ ⊕ gap k
      δ₂ = τ a₀ β′
      γ₁ = δ₂ ⊕ 𝟙
      τ₃ = τ a₁ γ₁
      K = clause k ts
      Θ = map (staged β (τ a β)) Δ

      w₁ : Within β a δ₁
      w₁ = w₀ (below p₀)
      wβ′ : Within β a β′
      wβ′ = w⁺ w₁ (gap-below k p₀)
      w₂ : Within β a δ₂
      w₂ = w⁺ wβ′ (below p₀)
      wγ₁ : Within β a γ₁
      wγ₁ = w⁺ w₂ (one-below p₀)
      w₃ : Within β a τ₃
      w₃ = w⁺ wγ₁ (below p₁)

      D₁ : ⊢[ Hgt δ₁ , ω^⟨ δ₁ ⟩ ] staged β δ₁ K ∷ map (staged β δ₁) Δ
      D₁ = subst (λ X → ⊢[ Hgt δ₁ , ω^⟨ δ₁ ⟩ ] staged β δ₁ X ∷ map (staged β δ₁) Δ) eA (dA β)

      D₂ : ⊢[ Hgt δ₂ , ω^⟨ δ₂ ⟩ ] staged β′ δ₂ K ∷ map (staged β′ δ₂) Δ
      D₂ = subst (λ X → ⊢[ Hgt δ₂ , ω^⟨ δ₂ ⟩ ] staged β′ δ₂ X ∷ map (staged β′ δ₂) Δ) eA (dA β′)

      δ₁<δ₂ : δ₁ < δ₂
      δ₁<δ₂ = ≤-< (≤⊕ δ₁ (gap k)) (β<τ a₀ β′)

      both-ok : ⊢[ Hgt δ₂ ⊕ 𝟙 , ω^⟨ τ a β ⟩ ] unfolds-to k ts δ₁ δ₂ ∷ pos (stage k γ₁) ts ∷ Θ
      both-ok =
        both′ (here refl)
          (<-trans (hgt< δ₁<δ₂) (<⊕𝟙 _))
          (inside₁ (staged-≼ 𝟘≤ ≤-refl K) (here refl) ≤-refl (<⇒≤ (w< w₁)) (λ m → there (there (there m))) D₁)
          (<⊕𝟙 _)
          (inside₁ (≼-refl _) (here refl) (w≥ wβ′) (<⇒≤ (w< w₂)) (λ m → there (there (there m))) D₂)

      folded : ⊢[ Hgt δ₂ ⊕ 𝟙 ⊕ 𝟙 , ω^⟨ τ a β ⟩ ] pos (stage k γ₁) ts ∷ Θ
      folded = fold′ c (pair δ₁ δ₂ (≤⊕ β′ (s a₀)) (<⊕𝟙 δ₂)) (here refl) (<⊕𝟙 _) both-ok

      refuted : ⊢[ Hgt τ₃ , ω^⟨ τ a β ⟩ ] neg (stage k γ₁) ts ∷ Θ
      refuted = inside₁ (≡-≼ (eB γ₁ τ₃)) (here refl) (w≥ wγ₁) (<⇒≤ (w< w₃)) there (dB γ₁)
  ... | no nc with fact-or-fiction {γ = 𝟘} nc
  ...   | inj₁ f =
    height-up (<⇒≤ (hgt< (β<τ-mono p₁)))
      (inside ≤-refl (<⇒≤ (β<τ-mono p₁)) (λ m → m)
        (drop (false-neg (fact-stable {γ′ = β} f)) (λ m → m)
          (subst (λ X → ⊢[ Hgt (τ a₁ β) , ω^⟨ τ a₁ β ⟩ ] X ∷ map (staged β (τ a₁ β)) Δ) (eB β (τ a₁ β)) (dB β))))
    where
      β<τ-mono : ∀ {a′} → a′ C.< a → τ a′ β < τ a β
      β<τ-mono p = ⊕-monoʳ β (below p)
  ...   | inj₂ f =
    cut′ (staged β τ₀ K) (staged-below K (β<τ a β) τ₀<τ)
      (hgt< τ₀<τ) (hgt< (w< (w⁺ {a = a} (w₀ {β = β} {a = a} (below p₀)) (one-below p₀))))
      (inside₁ (≼-refl _) (here refl) ≤-refl (<⇒≤ τ₀<τ) there D)
      (restage (head-≼ (≼-refl _) (here refl) (map-≼ ≤-refl (<⇒≤ τ₀<τ) Δ there))
        (numeral-false f {β} {τ₀} {τ₀ ⊕ 𝟙} (<-trans (β<τ a₀ β) (<⊕𝟙 τ₀)) (<⊕𝟙 τ₀) {Γ = map (staged β τ₀) Δ}))
    where
      τ₀ = τ a₀ β
      K = clause k ts
      τ₀<τ = ⊕-monoʳ β (below p₀)
      D : ⊢[ Hgt τ₀ , ω^⟨ τ₀ ⟩ ] staged β τ₀ K ∷ map (staged β τ₀) Δ
      D = subst (λ X → ⊢[ Hgt τ₀ , ω^⟨ τ₀ ⟩ ] staged β τ₀ X ∷ map (staged β τ₀) Δ) eA (dA β)

-- An instance of a closure axiom unfolding an atom: a cut against its
-- negation unfolded, the raising hypothesis at each pair.

  unfold-use :
    ∀ {a a₀ a₁ Δ} k ts → RaisingAt k ts → (A B : T.Form 0) → a₀ C.< a → a₁ C.< a
    → (∀ β γ → staged β γ A ≡ pos (stage k γ) ts) → B ≡ T.~ clause k ts
    → (∀ β → Read a₀ β (A ∷ Δ)) → (∀ β → Read a₁ β (B ∷ Δ)) → ∀ β → Read a β Δ
  unfold-use {a} {a₀} {a₁} {Δ} k ts raising A B p₀ p₁ eA eB dA dB β with complex? k ts
  ... | yes c =
    cut′ (pos (stage k γ₁) ts) (ω^-mono (w< wγ₁)) (hgt< (w< wγ₁)) (hgt+ (w< w₂)) D unfolding-it
    where
      γ₁ = τ a₀ β
      τ₂ = τ a₁ γ₁
      K = clause k ts
      Θ = map (staged β (τ a β)) Δ
      Λ = map (staged γ₁ τ₂) Δ

      wγ₁ : Within β a γ₁
      wγ₁ = w₀ (below p₀)
      w₂ : Within β a τ₂
      w₂ = w⁺ wγ₁ (below p₁)

      D : ⊢[ Hgt γ₁ , ω^⟨ τ a β ⟩ ] pos (stage k γ₁) ts ∷ Θ
      D = inside₁ (≡-≼ (eA β γ₁)) (here refl) ≤-refl (<⇒≤ (w< wγ₁)) there (dA β)

      E : ⊢[ Hgt τ₂ , ω^⟨ τ₂ ⟩ ] ~ staged τ₂ γ₁ K ∷ Λ
      E = subst (λ X → ⊢[ Hgt τ₂ , ω^⟨ τ₂ ⟩ ] X ∷ Λ)
            (trans (cong (staged γ₁ τ₂) eB) (sym (staged-~ τ₂ γ₁ K))) (dB γ₁)

      γ₁<τ₂ : γ₁ < τ₂
      γ₁<τ₂ = β<τ a₁ γ₁

      cut-rank : srank (staged τ₂ γ₁ K) < ω^⟨ τ a β ⟩
      cut-rank = staged-below K (w< w₂) (w< wγ₁)

      -- At each pair below γ₁.
      at-pair :
        ∀ (P : Pair k γ₁) → ⊢[ Hgt τ₂ ⊕ 𝟙 ⊕ 𝟙 ⊕ 𝟙 , ω^⟨ τ a β ⟩ ]
          ~ unfolds-to k ts (lower P) (upper P) ∷ neg (stage k γ₁) ts ∷ Θ
      at-pair P =
        left′ (here refl) (<⊕𝟙 _)
          (right′ (there (here refl)) (<⊕𝟙 _)
            (restage
              (λ { (here refl) → _ , there (here refl) , ≼-refl _
                 ; (there (here refl)) → _ , here refl , ≼-refl _
                 ; (there (there m)) → map-≼ (w≥ wγ₁) (<⇒≤ (w< w₂)) Δ (λ n → there (there (there (there n)))) m })
              cut-off))
        where
          δ₁ = lower P
          δ₂ = upper P
          K₁ = ~ staged 𝟘 δ₁ K
          K₂ = ~ staged (δ₁ ⊕ gap k) δ₂ K

          R : ⊢[ Hgt γ₁ , ω^⟨ γ₁ ⟩ ] K₁ ∷ K₂ ∷ staged τ₂ δ₂ K ∷ []
          R = raising δ₁ δ₂ τ₂ γ₁ (ordered P) (<⇒≤ (<-trans (under P) γ₁<τ₂)) (under P)

          R′ : ⊢[ Hgt γ₁ , ω^⟨ τ a β ⟩ ] staged τ₂ γ₁ K ∷ K₁ ∷ K₂ ∷ Λ
          R′ = rank-up (ω^-≤ (<⇒≤ (w< wγ₁)))
            (restage
              (λ { (here refl) → _ , there (here refl) , ≼-refl _
                 ; (there (here refl)) → _ , there (there (here refl)) , ≼-refl _
                 ; (there (there (here refl))) → _ , here refl , staged-≼ ≤-refl (<⇒≤ (under P)) K })
              R)

          E′ : ⊢[ Hgt τ₂ , ω^⟨ τ a β ⟩ ] ~ staged τ₂ γ₁ K ∷ K₁ ∷ K₂ ∷ Λ
          E′ = rank-up (ω^-≤ (<⇒≤ (w< w₂)))
            (wk (λ { (here e) → here e ; (there m) → there (there (there m)) }) E)

          cut-off : ⊢[ Hgt τ₂ ⊕ 𝟙 , ω^⟨ τ a β ⟩ ] K₁ ∷ K₂ ∷ Λ
          cut-off = cut′ (staged τ₂ γ₁ K) cut-rank (<-trans (hgt< γ₁<τ₂) (<⊕𝟙 _)) (<⊕𝟙 _) R′ E′

      unfolding-it : ⊢[ Hgt τ₂ ⊕ 𝟙 ⊕ 𝟙 ⊕ 𝟙 ⊕ 𝟙 , ω^⟨ τ a β ⟩ ] neg (stage k γ₁) ts ∷ Θ
      unfolding-it = unfold′ c (here refl) (λ _ → Hgt τ₂ ⊕ 𝟙 ⊕ 𝟙 ⊕ 𝟙) (λ _ → <⊕𝟙 _) at-pair
  ... | no nc with fact-or-fiction {γ = 𝟘} nc
  ...   | inj₁ f =
    cut′ (staged τ₁ β K) (staged-below K τ₁<τ (β<τ a β))
      (hgt< (w< (w⁺ {a = a} (w₀ {β = β} {a = a} (below p₁)) (one-below p₁)))) (hgt< τ₁<τ)
      (restage (head-≼ (≼-refl _) (here refl) (map-≼ ≤-refl (<⇒≤ τ₁<τ) Δ there))
        (numeral-true f {τ₁} {β} {τ₁ ⊕ 𝟙} (<⊕𝟙 τ₁) (<-trans (β<τ a₁ β) (<⊕𝟙 τ₁)) {Γ = map (staged β τ₁) Δ}))
      (inside₁ (≼-refl _) (here refl) ≤-refl (<⇒≤ τ₁<τ) there E)
    where
      τ₁ = τ a₁ β
      K = clause k ts
      τ₁<τ = ⊕-monoʳ β (below p₁)
      E : ⊢[ Hgt τ₁ , ω^⟨ τ₁ ⟩ ] ~ staged τ₁ β K ∷ map (staged β τ₁) Δ
      E = subst (λ X → ⊢[ Hgt τ₁ , ω^⟨ τ₁ ⟩ ] X ∷ map (staged β τ₁) Δ)
            (trans (cong (staged β τ₁) eB) (sym (staged-~ τ₁ β K))) (dB β)
  ...   | inj₂ f =
    height-up (<⇒≤ (hgt< τ₀<τ))
      (inside ≤-refl (<⇒≤ τ₀<τ) (λ m → m)
        (drop (false-pos (fiction-stable {γ′ = τ₀} f)) (λ m → m)
          (subst (λ X → ⊢[ Hgt τ₀ , ω^⟨ τ₀ ⟩ ] X ∷ map (staged β τ₀) Δ) (eA β τ₀) (dA β))))
    where
      τ₀ = τ a₀ β
      τ₀<τ = ⊕-monoʳ β (below p₀)

-- An instance of an unfolding axiom at a first argument that is not
-- soft: the premise that it is is false, and is cut against its
-- refutation, which has no atom of level 0.

private
  open LevelInstances.Following using (Ref; ref-all; ref-or; ref-ne; ref-eq; ref-and-l; ref-and-r)

  cut-false :
    ∀ {a a₀ Δ m} (A : T.Form 0) (X : T.Form m) (ρ : Env m) → A ≡ inst ρ X
    → (∀ β′ γ′ → Ref β′ γ′ X ρ) → a₀ C.< a → (∀ β → Read a₀ β (A ∷ Δ)) → ∀ β → Read a β Δ
  cut-false {a} {a₀} {Δ} A X ρ e r p dA β =
    cut′ (staged β τ₀ A) (staged-below A (β<τ a β) τ₀<τ) (hgt< τ₀<τ) short
      (inside₁ (≼-refl _) (here refl) ≤-refl (<⇒≤ τ₀<τ) there (dA β))
      (subst (λ X′ → ⊢[ fin (depth X) , ω^⟨ τ a β ⟩ ] ~ staged β τ₀ X′ ∷ map (staged β (τ a β)) Δ) (sym e)
        (LevelInstances.Following.refute β τ₀ {A = X} {ρ = ρ} (r β τ₀)))
    where
      τ₀ = τ a₀ β
      τ₀<τ = ⊕-monoʳ β (below p)

      short : fin (depth X) < Hgt (τ a β)
      short = <-≤ (fin<ω (depth X)) (ω^-≤ (ω^-≤ (𝟘≤ {τ a β})))

  -- That premise refuted at a family over another domain.
  wrong :
    ∀ {β′ γ′ m} (ρ : Env m) (x : Term (ℕ.suc (ℕ.suc m))) {s₀ D} F → ¬ Base D
    → sub (LevelInstances.close (ρ ,, D ,, F)) x ≡ lift (LevelFamilies.former′ s₀ D F)
    → Ref β′ γ′ (soft-case x s₀) (ρ ,, D ,, F)
  wrong ρ x {D = D} F nbd e =
    ref-or (ref-ne e)
      (ref-or (ref-eq λ n → nbd (subst Base (sym (T.lift-injective {u = D} {v = S.atom "Nat"} n)) base-nat))
        (ref-eq λ n → nbd (subst Base (sym (T.lift-injective {u = D} {v = S.atom "Tree"} n)) base-tree)))

  unsoft :
    ∀ {β′ γ′ m} (ρ : Env m) (x : Term (ℕ.suc (ℕ.suc m))) {s}
    → (∀ D F → sub (LevelInstances.close (ρ ,, D ,, F)) x ≡ lift s) → Hardened s → Ref β′ γ′ (softly x) ρ
  unsoft ρ x at (hardened {d = D} F pi nbd) = ref-all D (ref-all F (ref-and-l (wrong ρ x F nbd (at D F))))
  unsoft ρ x at (hardened {d = D} F isect nbd) =
    ref-all D (ref-all F (ref-and-r (ref-and-l (wrong ρ x F nbd (at D F)))))
  unsoft ρ x at (hardened {d = D} F sigma nbd) =
    ref-all D (ref-all F (ref-and-r (ref-and-r (ref-and-l (wrong ρ x F nbd (at D F))))))
  unsoft ρ x at (hardened {d = D} F set nbd) =
    ref-all D (ref-all F (ref-and-r (ref-and-r (ref-and-r (wrong ρ x F nbd (at D F))))))

-- The translation.

translate : ∀ {a Γ Δ} → by-outside T.⊢[ a ∣ 0 ] Γ → Split Γ Δ → ∀ β → Read a β Δ

-- An instance of a closure axiom made: the derivation above, read as it is.
passed :
  ∀ {a a₀ Γ Δ A} → Axf A → a₀ C.< a → by-outside T.⊢[ a₀ ∣ 0 ] A ∷ Γ → Split Γ Δ → ∀ β → Read a β Δ

-- An instance of an unfolding axiom whose first argument is soft, read on;
-- one whose first argument is not, refuted by its premise.
type-soft :
  ∀ {a a₀ a₁ Γ Δ} s t → Soft s ⊎ Hardened s → a₀ C.< a → a₁ C.< a
  → by-outside T.⊢[ a₀ ∣ 0 ] Z₂ s t (T.~ T.~ form κ₂ soft₂) ∷ Γ → by-outside T.⊢[ a₁ ∣ 0 ] Z₂ s t bodyᵀ⁻ʳ ∷ Γ
  → Split Γ Δ → ∀ β → Read a β Δ

member-soft :
  ∀ {a a₀ a₁ Γ Δ} s t u → Soft s ⊎ Hardened s → a₀ C.< a → a₁ C.< a
  → by-outside T.⊢[ a₀ ∣ 0 ] Z₃ s t u (T.~ T.~ form κ₃ soft₃) ∷ Γ → by-outside T.⊢[ a₁ ∣ 0 ] Z₃ s t u bodyᴹ⁻ʳ ∷ Γ
  → Split Γ Δ → ∀ β → Read a β Δ

translate (T.same m) sp β with sp m
... | inj₁ m′ = same′ (∈-map⁺ (staged β _) m′)
... | inj₂ ()
translate (T.apart d m) sp β with sp m
... | inj₁ m′ = apart′ d (∈-map⁺ (staged β _) m′)
... | inj₂ ()
translate {a} (T.clash {p = p} {ts = ts} m m′) sp β with sp m | sp m′
... | inj₁ n | inj₁ n′ =
  height-up (<⇒≤ (ω^-mono (staged-below (T.pos p ts) (β<τ a β) (β<τ a β))))
    (wk (λ { (here refl) → ∈-map⁺ (staged β (τ a β)) n′ ; (there (here refl)) → ∈-map⁺ (staged β (τ a β)) n })
      (identity′ {β = β} {β′ = β} {γ = β} {γ′ = τ a β} (T.pos p ts) {Γ = []} ≤-refl (<⇒≤ (β<τ a β))))
... | inj₂ () | _
... | inj₁ _ | inj₂ ()
translate {a} {Δ = Δ} (T.fact {p = p} {ts = ts} m f) sp β with sp m
... | inj₂ ()
... | inj₁ m′ with typed p (length ts) in e
...   | just k = ⊥-elim (open-fact e f)
...   | nothing =
  fact′ f (subst (_∈ map (staged β (τ a β)) Δ) (staged-pos-base {β = β} {γ = τ a β} e) (∈-map⁺ (staged β (τ a β)) m′))
translate {a} {Δ = Δ} (T.fiction {p = p} {ts = ts} m f) sp β with sp m
... | inj₂ ()
... | inj₁ m′ with typed p (length ts) in e
...   | just k = ⊥-elim (open-fiction e f)
...   | nothing =
  fiction′ f
    (subst (_∈ map (staged β (τ a β)) Δ) (staged-neg-base {β = β} {γ = τ a β} e) (∈-map⁺ (staged β (τ a β)) m′))
translate {a} {Δ = Δ} (T.both {A = A} {B = B} {β = a₀} {γ = a₁} m p d p′ e) sp β with sp m
... | inj₁ m′ =
  both′ (∈-map⁺ (staged β (τ a β)) m′)
    (hgt< (⊕-monoʳ β (below p)))
    (inside₁ (staged-≼ ≤-refl (<⇒≤ (⊕-monoʳ β (below p))) _) (here refl) ≤-refl (<⇒≤ (⊕-monoʳ β (below p))) there
      (translate d (read sp) β))
    (hgt< (⊕-monoʳ β (below p′)))
    (inside₁ (staged-≼ ≤-refl (<⇒≤ (⊕-monoʳ β (below p′))) _) (here refl) ≤-refl (<⇒≤ (⊕-monoʳ β (below p′))) there
      (translate e (read sp) β))
... | inj₂ (t⁺₂ s t) =
  fold-use type (T.sub (t ▸) (T.wk (lift s)) ∷ lift t ∷ []) A B p p′
    (trans (cong (Z₂ s t) (T.~~ Clauses₂)) (clause-type s t)) (λ _ _ → refl)
    (λ β′ → translate d (read sp) β′) (λ β′ → translate e (read sp) β′) β
... | inj₂ (t⁻₂ s t) = type-soft s t (soft-or-hard s) p p′ d e sp β
... | inj₂ (t⁻₃ s t sft) =
  unfold-use type (T.sub (t ▸) (T.wk (lift s)) ∷ lift t ∷ [])
    (subst (RaisingAt type) (cong (_∷ lift t ∷ []) (sym (Closing.ground (Closing.wk-lift s) (t ▸))))
      (raising-soft type s (lift t ∷ []) sft))
    A B p p′ (λ _ _ → refl)
    (trans (cong (substᶠ (t ▸)) (T.~-sub (⇑ (s ▸)) Clauses₂))
      (trans (T.~-sub (t ▸) (substᶠ (⇑ (s ▸)) Clauses₂)) (cong T.~_ (clause-type s t))))
    (λ β′ → translate d (read sp) β′) (λ β′ → translate e (read sp) β′) β
... | inj₂ (m⁺₃ s t u) =
  fold-use member
    (T.sub (u ▸) (T.sub (⇑ (t ▸)) (T.wk (T.wk (lift s)))) ∷ T.sub (u ▸) (T.wk (lift t)) ∷ lift u ∷ []) A B p p′
    (trans (cong (Z₃ s t u) (T.~~ Clauses₃)) (clause-member s t u)) (λ _ _ → refl)
    (λ β′ → translate d (read sp) β′) (λ β′ → translate e (read sp) β′) β
... | inj₂ (m⁻₃ s t u) = member-soft s t u (soft-or-hard s) p p′ d e sp β
... | inj₂ (m⁻₄ s t u sft) =
  unfold-use member
    (T.sub (u ▸) (T.sub (⇑ (t ▸)) (T.wk (T.wk (lift s)))) ∷ T.sub (u ▸) (T.wk (lift t)) ∷ lift u ∷ [])
    (subst (RaisingAt member) (cong (_∷ (T.sub (u ▸) (T.wk (lift t)) ∷ lift u ∷ [])) (sym head))
      (raising-soft member s (T.sub (u ▸) (T.wk (lift t)) ∷ lift u ∷ []) sft))
    A B p p′
    (λ _ _ → refl)
    (trans (cong (λ X → substᶠ (u ▸) (substᶠ (⇑ (t ▸)) X)) (T.~-sub (⇑ (⇑ (s ▸))) Clauses₃))
      (trans (cong (substᶠ (u ▸)) (T.~-sub (⇑ (t ▸)) (substᶠ (⇑ (⇑ (s ▸))) Clauses₃)))
        (trans (T.~-sub (u ▸) (substᶠ (⇑ (t ▸)) (substᶠ (⇑ (⇑ (s ▸))) Clauses₃)))
          (cong T.~_ (clause-member s t u)))))
    (λ β′ → translate d (read sp) β′) (λ β′ → translate e (read sp) β′) β
  where
    head : T.sub (u ▸) (T.sub (⇑ (t ▸)) (T.wk (T.wk (lift s)))) ≡ lift s
    head = Closing.ground (Closing.ground (trans (cong T.wk (Closing.wk-lift s)) (Closing.wk-lift s)) (⇑ (t ▸))) (u ▸)
translate {a} (T.left {A = A} {B = B} {β = a₀} m p d) sp β with sp m
... | inj₁ m′ =
  left′ (∈-map⁺ (staged β (τ a β)) m′) (hgt< (⊕-monoʳ β (below p)))
    (inside₁ (staged-≼ ≤-refl (<⇒≤ (⊕-monoʳ β (below p))) _) (here refl) ≤-refl (<⇒≤ (⊕-monoʳ β (below p))) there
      (translate d (read sp) β))
... | inj₂ ()
translate {a} (T.right {A = A} {B = B} {β = a₀} m p d) sp β with sp m
... | inj₁ m′ =
  right′ (∈-map⁺ (staged β (τ a β)) m′) (hgt< (⊕-monoʳ β (below p)))
    (inside₁ (staged-≼ ≤-refl (<⇒≤ (⊕-monoʳ β (below p))) _) (here refl) ≤-refl (<⇒≤ (⊕-monoʳ β (below p))) there
      (translate d (read sp) β))
... | inj₂ ()
translate {a} (T.every {A = A} m h hs d) sp β with sp m
... | inj₁ m′ =
  every′ (∈-map⁺ (staged β (τ a β)) m′) (λ t → Hgt (τ (h t) β)) (λ t → hgt< (⊕-monoʳ β (below (hs t)))) λ t →
    inside₁ (staged-≼ ≤-refl (<⇒≤ (⊕-monoʳ β (below (hs t)))) (A T.[ t ]))
      (here (sym (staged-sub β (τ a β) (t ▸) A))) ≤-refl (<⇒≤ (⊕-monoʳ β (below (hs t)))) there
      (translate (d t) (read sp) β)
... | inj₂ ()
translate {a} (T.some {A = A} m t p d) sp β with sp m
... | inj₁ m′ =
  some′ (∈-map⁺ (staged β (τ a β)) m′) t (hgt< (⊕-monoʳ β (below p)))
    (inside₁ (staged-≼ ≤-refl (<⇒≤ (⊕-monoʳ β (below p))) (A T.[ t ]))
      (here (sym (staged-sub β (τ a β) (t ▸) A))) ≤-refl (<⇒≤ (⊕-monoʳ β (below p))) there
      (translate d (read sp) β))
... | inj₂ t⁺₀ = passed (t⁺₁ t) p d sp β
... | inj₂ (t⁺₁ s) = passed (t⁺₂ s t) p d sp β
... | inj₂ t⁻₀ = passed (t⁻₁ t) p d sp β
... | inj₂ (t⁻₁ s) = passed (t⁻₂ s t) p d sp β
... | inj₂ m⁺₀ = passed (m⁺₁ t) p d sp β
... | inj₂ (m⁺₁ s) = passed (m⁺₂ s t) p d sp β
... | inj₂ (m⁺₂ s u) = passed (m⁺₃ s u t) p d sp β
... | inj₂ m⁻₀ = passed (m⁻₁ t) p d sp β
... | inj₂ (m⁻₁ s) = passed (m⁻₂ s t) p d sp β
... | inj₂ (m⁻₂ s u) = passed (m⁻₃ s u t) p d sp β
translate (T.cut C () _ _ _ _) sp β

passed {a} {a₀} x p d sp β =
  height-up (<⇒≤ (hgt< (⊕-monoʳ β (below p))))
    (inside ≤-refl (<⇒≤ (⊕-monoʳ β (below p))) (λ m → m) (translate d (left-out x sp) β))

type-soft s t (inj₁ sft) p p′ d e sp β = passed (t⁻₃ s t sft) p′ e sp β
type-soft s t (inj₂ hrd) p p′ d e sp β =
  cut-false (Z₂ s t (T.~ T.~ form κ₂ soft₂)) (softly (T.var (suc (suc (suc zero))))) (ε ,, s ,, t)
    (trans (cong (Z₂ s t) (T.~~ (form κ₂ soft₂)))
      (trans (inst-two s t (form κ₂ soft₂)) (cong (inst (ε ,, s ,, t)) soft₂-written)))
    (λ _ _ → unsoft (ε ,, s ,, t) _ (λ _ _ → refl) hrd) p (λ β′ → translate d (read sp) β′) β

member-soft s t u (inj₁ sft) p p′ d e sp β = passed (m⁻₄ s t u sft) p′ e sp β
member-soft s t u (inj₂ hrd) p p′ d e sp β =
  cut-false (Z₃ s t u (T.~ T.~ form κ₃ soft₃)) (softly (T.var (suc (suc (suc (suc zero)))))) (ε ,, s ,, t ,, u)
    (trans (cong (Z₃ s t u) (T.~~ (form κ₃ soft₃)))
      (trans (inst-three s t u (form κ₃ soft₃)) (cong (inst (ε ,, s ,, t ,, u)) soft₃-written)))
    (λ _ _ → unsoft (ε ,, s ,, t ,, u) _ (λ _ _ → refl) hrd) p (λ β′ → translate d (read sp) β′) β

