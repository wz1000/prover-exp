{-# OPTIONS --safe #-}

-- The first-order proofs as infinitary derivations.
--
-- A proof made with every rule but those of a predicate and of running a
-- program proves a sequent. With a tree put for each name, the formula
-- it proves and the negations of its hypotheses are a sequent of closed
-- formulas, and that sequent has an infinitary derivation, whatever atoms
-- the calculus decides. Each rule of
-- the logic is a few rules of the calculus, with a cut where it
-- eliminates a formula; generalising and eliminating an existential
-- become the ω-rule, and so does induction, whose instance at a tree is
-- proved by cuts at a height that grows with the depth of the tree. The
-- height and the bound on the cuts depend on the proof only, not on the
-- trees, and the height is below ω².
module Shared.ProofTheory.Embedding where

open import Data.Bool using (true; _∧_; _∨_)
open import Data.Bool.ListAction using (any)
open import Data.Fin.Patterns using (0F; 1F)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using ([]; _∷_) renaming (All to Every)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; zero; suc; _⊔_; s≤s; z≤n) renaming (_<_ to _<ⁿ_; _≤_ to _≤ⁿ_)
import Data.Nat.Properties as ℕₚ
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (yes; no; does)

open import Shared.Ordinals.Cantor as Cantor
  using (O; _<_; _≤_; 𝟘; 𝟙; ω; ω²; _⊕_; fin; ≤-<; ≤-trans; ≤⊕; ⊕≤; ⊕-monoʳ; <⊕𝟙; ω^-sum)
  using (fin<ω; fin-mono; 𝟙<ω; ω<ω²; <-trans)
open import Shared.ProofTheory.Closing as Closing
open import Shared.Kernel.Equality as Equality using (_≟ᶠ_)
open import Shared.Reflection.FirstOrder as FirstOrder using (allowed; Holds; step-holds; first-order)
open import Shared.Kernel.Names as Names
open import Base.Programs.Passed as Passed
open import Shared.Kernel.Rules as Rules using (delete; forPairs; Clashes; atoms; atomPair; pairAtom)
open import Shared.Kernel.Step as Step
import Shared.Kernel.Syntax as S
open S using (Tree; Tm; Fm; bound; free; instantiate; notPair)
open S.Tree
open S.Tm
open S.Fm
open import Shared.ProofTheory.Tait as Tait

private
  variable
    A B : Form 0
    Γ Δ : Seq
    α β : O
    ρ : ℕ

-- The hypotheses of a sequent, negated.
negs : Trees → List (Fm 0) → Seq
negs η [] = []
negs η (h ∷ g) = ~ close η h ∷ negs η g

negs-++ˡ : ∀ η g {d} → negs η g ⊆ negs η (g ++ d)
negs-++ˡ η (h ∷ g) (here e) = here e
negs-++ˡ η (h ∷ g) (there m) = there (negs-++ˡ η g m)

negs-++ʳ : ∀ η g {d} → negs η d ⊆ negs η (g ++ d)
negs-++ʳ η [] m = m
negs-++ʳ η (h ∷ g) m = there (negs-++ʳ η g m)

negs-delete : ∀ η p g → negs η g ⊆ ~ close η p ∷ negs η (delete p g)
negs-delete η p (h ∷ g) m with h ≟ᶠ p | m
... | yes refl | here e = here e
... | yes refl | there m′ = negs-delete η p g m′
... | no _ | here e = there (here e)
... | no _ | there m′ with negs-delete η p g m′
...   | here e = here e
...   | there m″ = there (there m″)

negs-fresh : ∀ η {x} v g → Every (S.Fresh x) g → negs (η [ x ≔ v ]) g ≡ negs η g
negs-fresh η v [] [] = refl
negs-fresh η v (h ∷ g) (f ∷ fs) = cong₂ _∷_ (cong ~_ (fresh-close η v h f)) (negs-fresh η v g fs)

module _ (T : Atoms) where

  -- What a proof proves, for every choice of trees, at a height below ω²
  -- with cuts below a rank, both the same for every choice.
  Embeds : Sequent → Set
  Embeds (g ⊦ p) = Σ[ h ∈ O ] h < ω² × Σ[ ρ ∈ ℕ ] (∀ η → T ⊢[ h ∣ ρ ] close η p ∷ negs η g)

  private
    small : α < ω² → β < ω² → α ⊕ β < ω²
    small = ω^-sum

    small-fin : ∀ k → fin k < ω²
    small-fin k = <-trans (fin<ω k) ω<ω²

    small-𝟙 : 𝟙 < ω²
    small-𝟙 = <-trans 𝟙<ω ω<ω²

    firstˢ : ∀ α β → α < α ⊕ β ⊕ 𝟙
    firstˢ α β = ≤-< (≤⊕ α β) (<⊕𝟙 (α ⊕ β))

    secondˢ : ∀ α β → β < α ⊕ β ⊕ 𝟙
    secondˢ α β = ≤-< (⊕≤ α β) (<⊕𝟙 (α ⊕ β))

    front : Γ ⊆ Δ → A ∷ Γ ⊆ A ∷ B ∷ Δ
    front s (here e) = here e
    front s (there m) = there (there (s m))

    inˡ : ∀ a b {c} → c ≤ⁿ a → c ≤ⁿ a ⊔ b
    inˡ a b p = ℕₚ.≤-trans p (ℕₚ.m≤m⊔n a b)

    inʳ : ∀ a b {c} → c ≤ⁿ b → c ≤ⁿ a ⊔ b
    inʳ a b p = ℕₚ.≤-trans p (ℕₚ.m≤n⊔m a b)

    cut-rank : ∀ η p ρ → rank (close η p) <ⁿ ρ ⊔ suc (depth p)
    cut-rank η p ρ =
      subst (λ k → suc k ≤ⁿ ρ ⊔ suc (depth p)) (sym (rank-form ⟪ η ⟫ p)) (ℕₚ.m≤n⊔m ρ (suc (depth p)))

    apart-of : ∀ η {s t} → Clashes s t → termᵗ ⟪ η ⟫ s ≢ termᵗ ⟪ η ⟫ t
    apart-of η (atoms d) refl = d refl
    apart-of η atomPair ()
    apart-of η pairAtom ()

  -- Induction: the instance at an atom by a cut on its not being a pair,
  -- at a pair by cuts on the instances at its halves; then the ω-rule.
  module Induction
    (η : Trees) (motive : Fm 1) {g d : List (Fm 0)} {h₁ h₂ : O} {ρ : ℕ}
    (rank-motive : suc (depth motive) ≤ⁿ ρ) (rank-notPair : 4 ≤ⁿ ρ)
    (atoms-case : T ⊢[ h₁ ∣ ρ ] close η (All (Imp notPair motive)) ∷ negs η g)
    (pairs-case : T ⊢[ h₂ ∣ ρ ] close η (forPairs motive) ∷ negs η d)
    where

    private
      M N : Form 1
      M = form (↑ ⟪ η ⟫) motive
      N = form (↑ ⟪ η ⟫) notPair

      Λ : Seq
      Λ = negs η (g ++ d)

      H : O
      H = h₁ ⊕ h₂

      rank-M : ∀ u → rank (M [ u ]) <ⁿ ρ
      rank-M u = subst (_<ⁿ ρ) (sym (trans (rank-sub (u ▸) M) (rank-form _ motive))) rank-motive

      rank-N : ∀ u → rank (N [ u ]) <ⁿ ρ
      rank-N u = subst (_<ⁿ ρ) (sym (rank-sub (u ▸) N)) rank-notPair

      steps : Tree → ℕ
      steps (atom _) = 4
      steps (l ∙ r) = suc (suc (steps l ⊔ steps r))

      under-H : ∀ j → α ≤ H → α < H ⊕ fin (suc j)
      under-H j p = ≤-< (≤-trans p (≤⊕ H (fin j))) (⊕-monoʳ H (fin-mono (ℕₚ.n<1+n j)))

      under-fin : ∀ j → fin j < H ⊕ fin (suc j)
      under-fin j = ≤-< (⊕≤ H (fin j)) (⊕-monoʳ H (fin-mono (ℕₚ.n<1+n j)))

      not-a-pair : ∀ s → T ⊢[ fin 3 ∣ ρ ] N [ atom s ] ∷ Γ
      not-a-pair s =
        every (here refl) (λ _ → fin 2) (λ _ → fin-mono (ℕₚ.n<1+n 2)) λ l →
          every (here refl) (λ _ → fin 1) (λ _ → fin-mono (ℕₚ.n<1+n 1)) λ r →
            left (here refl) (fin-mono (ℕₚ.n<1+n 0)) (apart (λ ()) (here refl))

      Z : Tree → Tree → Form 2 → Form 0
      Z l r A = substᶠ (r ▸) (substᶠ (⇑ (l ▸)) A)

      Z-~ : ∀ l r A → Z l r (~ A) ≡ ~ Z l r A
      Z-~ l r A = trans (cong (substᶠ (r ▸)) (~-sub (⇑ (l ▸)) A)) (~-sub (r ▸) _)

      X : Tm 2 → Form 2
      X t = form (↑ (↑ ⟪ η ⟫)) (S.instantiateWith t motive)

      # : _ → Tm 2
      # i = var (bound i)

      of-left : ∀ l r → Z l r (X (# 1F)) ≡ M [ l ]
      of-left l r = pair-inst η motive l r (# 1F) l (ground (wk-lift l) (r ▸))

      of-right : ∀ l r → Z l r (X (# 0F)) ≡ M [ r ]
      of-right l r = pair-inst η motive l r (# 0F) r refl

      of-pair : ∀ l r → Z l r (X (# 1F ∙ # 0F)) ≡ M [ l ∙ r ]
      of-pair l r =
        pair-inst η motive l r (# 1F ∙ # 0F) (l ∙ r) (cong₂ _∙_ (ground (wk-lift l) (r ▸)) refl)

      -- The step from the halves to the pair.
      pair-step : ∀ l r → T ⊢[ h₂ ∣ ρ ] ~ M [ r ] ∷ M [ l ∙ r ] ∷ ~ M [ l ] ∷ negs η d
      pair-step l r =
        subst (λ C → T ⊢[ h₂ ∣ ρ ] ~ M [ r ] ∷ M [ l ∙ r ] ∷ C ∷ negs η d)
          (trans (Z-~ l r _) (cong ~_ (of-left l r)))
          (subst (λ B → T ⊢[ h₂ ∣ ρ ] ~ M [ r ] ∷ B ∷ Z l r (~ X (# 1F)) ∷ negs η d) (of-pair l r)
            (subst (λ A → T ⊢[ h₂ ∣ ρ ] A ∷ Z l r (X (# 1F ∙ # 0F)) ∷ Z l r (~ X (# 1F)) ∷ negs η d)
              (trans (Z-~ l r _) (cong ~_ (of-right l r)))
              (or-inv swap (or-inv (λ m → m) (all-inv (λ m → m) (all-inv (λ m → m) pairs-case l) r)))))

    along : ∀ v → T ⊢[ H ⊕ fin (steps v) ∣ ρ ] M [ v ] ∷ Λ
    along (atom s) =
      cut (N [ atom s ]) (rank-N (atom s)) (under-fin 3) (not-a-pair s) (under-H 3 (≤⊕ h₁ h₂))
        (weaken (keep (keep (negs-++ˡ η g)))
          (subst (λ C → T ⊢[ h₁ ∣ ρ ] C ∷ M [ atom s ] ∷ negs η g) (~-sub (atom s ▸) N)
            (or-inv (λ m → m) (all-inv (λ m → m) atoms-case (atom s)))))
    along (l ∙ r) =
      cut (M [ r ]) (rank-M r)
        (⊕-monoʳ H (fin-mono (s≤s (ℕₚ.m≤n⇒m≤1+n (ℕₚ.m≤n⊔m (steps l) (steps r))))))
        (weaken (λ { (here e) → here e ; (there m) → there (there m) }) (along r))
        (⊕-monoʳ H (fin-mono (ℕₚ.n<1+n (suc (steps l ⊔ steps r)))))
        (cut (M [ l ]) (rank-M l)
          (⊕-monoʳ H (fin-mono (s≤s (ℕₚ.m≤m⊔n (steps l) (steps r)))))
          (weaken (λ { (here e) → here e ; (there m) → there (there (there m)) }) (along l))
          (under-H (steps l ⊔ steps r) (⊕≤ h₁ h₂))
          (weaken
            (λ { (here e) → there (here e)
               ; (there (here e)) → there (there (here e))
               ; (there (there (here e))) → here e
               ; (there (there (there m))) → there (there (there (negs-++ʳ η g m))) })
            (pair-step l r)))

    induction : T ⊢[ H ⊕ ω ∣ ρ ] close η (All motive) ∷ Λ
    induction =
      every (here refl) (λ v → H ⊕ fin (steps v)) (λ v → ⊕-monoʳ H (fin<ω (steps v))) λ v →
        weaken (λ { (here e) → here e ; (there m) → there (there m) }) (along v)

  step-embeds : ∀ r {s} → allowed (forget r) ≡ true → Premises Embeds r → step r ≡ just s → Embeds s
  step-embeds (Assume p) _ _ refl =
    fin (double (depth p)) , small-fin _ , 0 , λ η →
      excluded (depth p) (close η p) (ℕₚ.≤-reflexive (rank-form ⟪ η ⟫ p)) (here refl) (there (here refl))
  step-embeds (ImpI p (g ⊦ q)) _ (h , sh , ρ , d) refl =
    h ⊕ 𝟙 ⊕ 𝟙 , small (small sh small-𝟙) small-𝟙 , ρ , λ η →
      right (here refl) (<⊕𝟙 (h ⊕ 𝟙)) (left (there (here refl)) (<⊕𝟙 h) (weaken (into η) (d η)))
    where
      into : ∀ η → close η q ∷ negs η g ⊆
        ~ close η p ∷ close η q ∷ or (~ close η p) (close η q) ∷ negs η (delete p g)
      into η (here e) = there (here e)
      into η (there m) with negs-delete η p g m
      ... | here e = here e
      ... | there m′ = there (there (there m′))
  step-embeds (ImpE (g ⊦ Imp p′ q) (d ⊦ p)) _ ((h₁ , s₁ , ρ₁ , d₁) , (h₂ , s₂ , ρ₂ , d₂)) ok
    with then-just (does (p ≟ᶠ p′)) ok
  ... | agree , refl with is (p ≟ᶠ p′) agree
  ... | refl =
    h₁ ⊕ h₂ ⊕ 𝟙 , small (small s₁ s₂) small-𝟙 , R ⊔ c , λ η →
      cut (close η p) (cut-rank η p R)
        (secondˢ h₁ h₂) (weaken (two η) (widen (inˡ R c (inʳ ρ₁ ρ₂ ℕₚ.≤-refl)) (d₂ η)))
        (firstˢ h₁ h₂) (weaken (keep (keep (negs-++ˡ η g)))
          (widen (inˡ R c (inˡ ρ₁ ρ₂ ℕₚ.≤-refl)) (or-inv (λ m → m) (d₁ η))))
    where
      R = ρ₁ ⊔ ρ₂
      c = suc (depth p)

      two : ∀ η → close η p ∷ negs η d ⊆ close η p ∷ close η q ∷ negs η (g ++ d)
      two η (here e) = here e
      two η (there m) = there (there (negs-++ʳ η g m))
  step-embeds (AndI (g ⊦ p) (d ⊦ q)) _ ((h₁ , s₁ , ρ₁ , d₁) , (h₂ , s₂ , ρ₂ , d₂)) refl =
    h₁ ⊕ h₂ ⊕ 𝟙 , small (small s₁ s₂) small-𝟙 , ρ₁ ⊔ ρ₂ , λ η →
      both (here refl)
        (firstˢ h₁ h₂) (weaken (front (negs-++ˡ η g)) (widen (ℕₚ.m≤m⊔n ρ₁ ρ₂) (d₁ η)))
        (secondˢ h₁ h₂) (weaken (front (negs-++ʳ η g)) (widen (ℕₚ.m≤n⊔m ρ₁ ρ₂) (d₂ η)))
  step-embeds (AndE1 (g ⊦ And p _)) _ (h , sh , ρ , d) refl = h , sh , ρ , λ η → and-inv₁ (λ m → m) (d η)
  step-embeds (AndE2 (g ⊦ And _ q)) _ (h , sh , ρ , d) refl = h , sh , ρ , λ η → and-inv₂ (λ m → m) (d η)
  step-embeds (OrI1 (g ⊦ p) q) _ (h , sh , ρ , d) refl =
    h ⊕ 𝟙 , small sh small-𝟙 , ρ , λ η → left (here refl) (<⊕𝟙 h) (weaken (front (λ m → m)) (d η))
  step-embeds (OrI2 p (g ⊦ q)) _ (h , sh , ρ , d) refl =
    h ⊕ 𝟙 , small sh small-𝟙 , ρ , λ η → right (here refl) (<⊕𝟙 h) (weaken (front (λ m → m)) (d η))
  step-embeds
    (OrE (g ⊦ Or p q) (d₁ ⊦ r₁) (d₂ ⊦ r₂)) _
    ((h₀ , s₀ , ρ₀ , e₀) , (h₁ , s₁ , ρ₁ , e₁) , (h₂ , s₂ , ρ₂ , e₂)) ok
    with then-just (does (r₁ ≟ᶠ r₂)) ok
  ... | agree , refl with is (r₁ ≟ᶠ r₂) agree
  ... | refl =
    h₀ ⊕ H ⊕ 𝟙 , small (small s₀ (small (small s₁ s₂) small-𝟙)) small-𝟙 , R ⊔ c , λ η →
      cut (close η (Or p q)) (cut-rank η (Or p q) R)
        (firstˢ h₀ H) (weaken (front (negs-++ˡ η g)) (widen (inˡ R c (inˡ ρ₀ _ ℕₚ.≤-refl)) (e₀ η)))
        (secondˢ h₀ H)
          (both (here refl)
            (firstˢ h₁ h₂) (weaken (side₁ η) (widen (inˡ R c (inʳ ρ₀ _ (inˡ ρ₁ ρ₂ ℕₚ.≤-refl))) (e₁ η)))
            (secondˢ h₁ h₂) (weaken (side₂ η) (widen (inˡ R c (inʳ ρ₀ _ (inʳ ρ₁ ρ₂ ℕₚ.≤-refl))) (e₂ η))))
    where
      H = h₁ ⊕ h₂ ⊕ 𝟙
      R = ρ₀ ⊔ (ρ₁ ⊔ ρ₂)
      c = suc (depth (Or p q))

      Λ : Trees → Seq
      Λ η = negs η (g ++ delete p d₁ ++ delete q d₂)

      side₁ : ∀ η → close η r₁ ∷ negs η d₁ ⊆
        ~ close η p ∷ and (~ close η p) (~ close η q) ∷ close η r₁ ∷ Λ η
      side₁ η (here e) = there (there (here e))
      side₁ η (there m) with negs-delete η p d₁ m
      ... | here e = here e
      ... | there m′ = there (there (there (negs-++ʳ η g (negs-++ˡ η (delete p d₁) m′))))

      side₂ : ∀ η → close η r₁ ∷ negs η d₂ ⊆
        ~ close η q ∷ and (~ close η p) (~ close η q) ∷ close η r₁ ∷ Λ η
      side₂ η (here e) = there (there (here e))
      side₂ η (there m) with negs-delete η q d₂ m
      ... | here e = here e
      ... | there m′ = there (there (there (negs-++ʳ η g (negs-++ʳ η (delete p d₁) m′))))
  step-embeds (BotE p (g ⊦ Bot)) _ (h , sh , ρ , d) refl =
    h , sh , ρ , λ η → weaken (λ m → there m) (drop ne (λ m → m) (d η))
  step-embeds (AllI x (g ⊦ p)) _ (h , sh , ρ , d) ok with else-just (any (mentions x) g) ok
  ... | none , refl =
    h ⊕ 𝟙 , small sh small-𝟙 , ρ , λ η →
      every (here refl) (λ _ → h) (λ _ → <⊕𝟙 h) λ v →
        weaken (front (λ m → m))
          (subst₂ (λ C Θ → T ⊢[ h ∣ ρ ] C ∷ Θ) (sym (close-abstract η x p v))
            (negs-fresh η v g (all-fresh x g none)) (d (η [ x ≔ v ])))
  step-embeds (AllE t (g ⊦ All q)) _ (h , sh , ρ , d) refl =
    h , sh , ρ , λ η →
      subst (λ C → T ⊢[ h ∣ ρ ] C ∷ negs η g) (sym (close-inst η t q)) (all-inv (λ m → m) (d η) (val η t))
  step-embeds (ExI q t (g ⊦ p)) _ (h , sh , ρ , d) ok with then-just (does (p ≟ᶠ instantiate t q)) ok
  ... | agree , refl with is (p ≟ᶠ instantiate t q) agree
  ... | refl =
    h ⊕ 𝟙 , small sh small-𝟙 , ρ , λ η →
      some (here refl) (val η t) (<⊕𝟙 h)
        (weaken (front (λ m → m)) (subst (λ C → T ⊢[ h ∣ ρ ] C ∷ negs η g) (close-inst η t q) (d η)))
  step-embeds (ExE x (g ⊦ Ex q) (d ⊦ r)) _ ((h₀ , s₀ , ρ₀ , e₀) , (h₁ , s₁ , ρ₁ , e₁)) ok
    with else-just (mentions x q ∨ mentions x r ∨ any (mentions x) (delete (instantiate (var (free x)) q) d)) ok
  ... | none , refl with both-false (mentions x q) none
  ... | noneᵠ , others with both-false (mentions x r) others
  ... | noneʳ , noneᵈ =
    h₀ ⊕ (h₁ ⊕ 𝟙) ⊕ 𝟙 , small (small s₀ (small s₁ small-𝟙)) small-𝟙 , R ⊔ c , λ η →
      cut (close η (Ex q)) (cut-rank η (Ex q) R)
        (firstˢ h₀ (h₁ ⊕ 𝟙)) (weaken (front (negs-++ˡ η g)) (widen (inˡ R c (inˡ ρ₀ ρ₁ ℕₚ.≤-refl)) (e₀ η)))
        (secondˢ h₀ (h₁ ⊕ 𝟙))
          (every (here refl) (λ _ → h₁) (λ _ → <⊕𝟙 h₁) λ v →
            weaken (into η v) (widen (inˡ R c (inʳ ρ₀ ρ₁ ℕₚ.≤-refl)) (e₁ (η [ x ≔ v ]))))
    where
      R = ρ₀ ⊔ ρ₁
      c = suc (depth (Ex q))
      rest = delete (instantiate (var (free x)) q) d

      body : Trees → Form 1
      body η = form (↑ ⟪ η ⟫) q

      instance′ : ∀ η v → ~ close (η [ x ≔ v ]) (instantiate (var (free x)) q) ≡ (~ body η) [ v ]
      instance′ η v =
        trans
          (cong ~_ (trans (close-inst (η [ x ≔ v ]) (var (free x)) q)
            (cong₂ _[_] (fresh-body η v q (fresh x q noneᵠ)) (update-same η x v))))
          (sym (~-sub (v ▸) (body η)))

      into : ∀ η v → close (η [ x ≔ v ]) r ∷ negs (η [ x ≔ v ]) d ⊆
        (~ body η) [ v ] ∷ all (~ body η) ∷ close η r ∷ negs η (g ++ rest)
      into η v (here e) = there (there (here (trans e (fresh-close η v r (fresh x r noneʳ)))))
      into η v (there m) with negs-delete (η [ x ≔ v ]) (instantiate (var (free x)) q) d m
      ... | here e = here (trans e (instance′ η v))
      ... | there m′ =
        there (there (there (negs-++ʳ η g
          (subst (_ ∈_) (negs-fresh η v rest (all-fresh x _ noneᵈ)) m′))))
  step-embeds (Refl t) _ _ refl = 𝟘 , small-fin 0 , 0 , λ η → same (here refl)
  step-embeds (Subst motive (g ⊦ Equal s t) (d ⊦ p)) _ ((h₁ , s₁ , ρ₁ , d₁) , (h₂ , s₂ , ρ₂ , d₂)) ok
    with then-just (does (p ≟ᶠ instantiate s motive)) ok
  ... | agree , refl with is (p ≟ᶠ instantiate s motive) agree
  ... | refl = h₁ ⊕ h₂ , small s₁ s₂ , ρ₁ ⊔ ρ₂ , by-cases
    where
      moved :
        ∀ η → termᵗ ⟪ η ⟫ s ≡ termᵗ ⟪ η ⟫ t → close η (instantiate s motive) ≡ close η (instantiate t motive)
      moved η e =
        trans (close-inst η s motive)
          (trans (cong (λ v → form (↑ ⟪ η ⟫) motive [ v ])
                    (lift-injective (trans (sym (term-val s)) (trans e (term-val t)))))
            (sym (close-inst η t motive)))

      by-cases : ∀ η → T ⊢[ h₁ ⊕ h₂ ∣ ρ₁ ⊔ ρ₂ ] close η (instantiate t motive) ∷ negs η (g ++ d)
      by-cases η with termᵗ ⟪ η ⟫ s ≟ᵀ termᵗ ⟪ η ⟫ t
      ... | yes e =
        raise (⊕≤ h₁ h₂) (widen (ℕₚ.m≤n⊔m ρ₁ ρ₂) (weaken (keep (negs-++ʳ η g))
          (subst (λ C → T ⊢[ h₂ ∣ ρ₂ ] C ∷ negs η d) (moved η e) (d₂ η))))
      ... | no n =
        raise (≤⊕ h₁ h₂) (widen (ℕₚ.m≤m⊔n ρ₁ ρ₂)
          (weaken (λ m → there (negs-++ˡ η g m)) (drop (eq n) (λ m → m) (d₁ η))))
  step-embeds (PairInj1 (g ⊦ Equal (a ∙ b) (c ∙ e))) _ (h , sh , ρ , d) refl = h , sh , ρ , by-cases
    where
      by-cases : ∀ η → T ⊢[ h ∣ ρ ] eq (termᵗ ⟪ η ⟫ a) (termᵗ ⟪ η ⟫ c) ∷ negs η g
      by-cases η with termᵗ ⟪ η ⟫ a ≟ᵀ termᵗ ⟪ η ⟫ c
      ... | yes e′ = same (here (cong (eq _) e′))
      ... | no n = weaken (λ m → there m) (drop (eq λ e′ → n (∙-injectiveˡ e′)) (λ m → m) (d η))
  step-embeds (PairInj2 (g ⊦ Equal (a ∙ b) (c ∙ e))) _ (h , sh , ρ , d) refl = h , sh , ρ , by-cases
    where
      by-cases : ∀ η → T ⊢[ h ∣ ρ ] eq (termᵗ ⟪ η ⟫ b) (termᵗ ⟪ η ⟫ e) ∷ negs η g
      by-cases η with termᵗ ⟪ η ⟫ b ≟ᵀ termᵗ ⟪ η ⟫ e
      ... | yes e′ = same (here (cong (eq _) e′))
      ... | no n = weaken (λ m → there m) (drop (eq λ e′ → n (∙-injectiveʳ e′)) (λ m → m) (d η))
  step-embeds (Clash (g ⊦ Equal s t)) _ (h , sh , ρ , d) ok with then-just (clashing s t) ok
  ... | differ , refl =
    h , sh , ρ , λ η → weaken (λ m → there m) (drop (eq (apart-of η (clashes s t differ))) (λ m → m) (d η))
  step-embeds (EqDec s t) _ _ refl = fin 2 , small-fin 2 , 0 , by-cases
    where
      by-cases : ∀ η → T ⊢[ fin 2 ∣ 0 ] close η (Or (Equal s t) (Imp (Equal s t) Bot)) ∷ []
      by-cases η with termᵗ ⟪ η ⟫ s ≟ᵀ termᵗ ⟪ η ⟫ t
      ... | yes e = left (here refl) (fin-mono {0} {2} (s≤s z≤n)) (same (here (cong (eq _) e)))
      ... | no n =
        right (here refl) (fin-mono (ℕₚ.n<1+n 1))
          (left (here refl) (fin-mono (ℕₚ.n<1+n 0)) (apart n (here refl)))
  step-embeds (Induct motive (g ⊦ atomCase) (d ⊦ pairCase)) _ ((h₁ , s₁ , ρ₁ , d₁) , (h₂ , s₂ , ρ₂ , d₂)) ok
    with then-just (does (atomCase ≟ᶠ All (Imp notPair motive)) ∧ does (pairCase ≟ᶠ forPairs motive)) ok
  ... | agree , refl with both-true (does (atomCase ≟ᶠ All (Imp notPair motive))) agree
  ... | agreeᵃ , agreeᵖ
    with is (atomCase ≟ᶠ All (Imp notPair motive)) agreeᵃ | is (pairCase ≟ᶠ forPairs motive) agreeᵖ
  ... | refl | refl =
    h₁ ⊕ h₂ ⊕ ω , small (small s₁ s₂) ω<ω² , R ⊔ 4 , λ η →
      Induction.induction η motive
        (inˡ R 4 (inʳ (ρ₁ ⊔ ρ₂) c ℕₚ.≤-refl)) (inʳ R 4 ℕₚ.≤-refl)
        (widen (inˡ R 4 (inˡ (ρ₁ ⊔ ρ₂) c (inˡ ρ₁ ρ₂ ℕₚ.≤-refl))) (d₁ η))
        (widen (inˡ R 4 (inˡ (ρ₁ ⊔ ρ₂) c (inʳ ρ₁ ρ₂ ℕₚ.≤-refl))) (d₂ η))
    where
      c = suc (depth motive)
      R = (ρ₁ ⊔ ρ₂) ⊔ c
  step-embeds (Cited _ _) _ e refl = e

module _ {T : Atoms} where

  open Using allowed (Embeds T) (step-embeds T) using (uses; within; checked)
  open Using allowed Holds step-holds using () renaming (within to within′)

  -- Those are the proofs `first-order` picks out.
  mutual
    agree : ∀ π → first-order π ≡ uses π
    agree (proof r) = cong (allowed (forget r) ∧_) (agree-within r)

    agree-within : ∀ r → within′ r ≡ within r
    agree-within (Assume p) = refl
    agree-within (ImpI p a) = agree a
    agree-within (ImpE a b) = cong₂ _∧_ (agree a) (agree b)
    agree-within (AndI a b) = cong₂ _∧_ (agree a) (agree b)
    agree-within (AndE1 a) = agree a
    agree-within (AndE2 a) = agree a
    agree-within (OrI1 a q) = agree a
    agree-within (OrI2 p a) = agree a
    agree-within (OrE a b c) = cong₂ _∧_ (agree a) (cong₂ _∧_ (agree b) (agree c))
    agree-within (BotE p a) = agree a
    agree-within (AllI x a) = agree a
    agree-within (AllE t a) = agree a
    agree-within (ExI q t a) = agree a
    agree-within (ExE x a b) = cong₂ _∧_ (agree a) (agree b)
    agree-within (Refl t) = refl
    agree-within (Subst motive a b) = cong₂ _∧_ (agree a) (agree b)
    agree-within (PairInj1 a) = agree a
    agree-within (PairInj2 a) = agree a
    agree-within (Clash a) = agree a
    agree-within (EqDec s t) = refl
    agree-within (Induct motive a b) = cong₂ _∧_ (agree a) (agree b)
    agree-within (Fold predicate args a) = agree a
    agree-within (Unfold a) = agree a
    agree-within (EvalRun budget env code) = refl
    agree-within (Cited name a) = agree a

  -- What such a proof proves has, for every choice of trees, an
  -- infinitary derivation, at a height below ω² and with cuts below a
  -- rank, both depending on the proof alone.
  embedding :
    ∀ π {g p} → first-order π ≡ true → check π ≡ just (g ⊦ p)
    → Σ[ h ∈ O ] h < ω² × Σ[ ρ ∈ ℕ ] (∀ η → T ⊢[ h ∣ ρ ] close η p ∷ negs η g)
  embedding π used accepted = checked π (trans (sym (agree π)) used) accepted
