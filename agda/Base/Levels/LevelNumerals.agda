{-# OPTIONS --safe #-}

open import Shared.ProofTheory.Closing as Closing using (Trees)

-- The clause of an atom of a member of Nat, read at any stages: true
-- when the two are the same numeral, false when not. Every disjunct but
-- those of zero and successor asks for a type other than Nat, and is
-- false by its first equation.
module Base.Levels.LevelNumerals (η : Trees) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
import Data.Nat
open import Relation.Nullary using (yes; no; ¬_)

open import Shared.ProofTheory.Closing as Closing using (ground; wk-lift)
open import Base.Levels.LevelFormulas as LevelFormulas
open import Base.Levels.LevelKernel η
open import Base.Levels.LevelBounded Fact Fiction never-both Complex complex? not-fact not-fiction clause
  using (Reading; Refutes; unequal; equal; atom⁺; atom⁻; andˡ; andʳ; or-both; all-at; ex-every)
import Shared.Kernel.Syntax as S
open S using (Tree)
import Shared.ProofTheory.Tait as T
open T using (Term; lift; _▸; ⇑; sub; _≟ᵀ_; lift-injective)
open import Shared.ProofTheory.Truth as Truth using (unlift; unlift-lift)
open import Shared.Ordinals.Veblen as Veblen using (O; _<_; ≤-<; <⇒≤; ≤-refl)
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic using (𝟘; 𝟙; _⊕_; ω^⟨_⟩; ω^-mono; ω^-closed; 𝟘≤)

-- The decided atoms, read as they are decided.
told : Reading
told = record { pos-false = Fiction ; neg-false = Fact }

private
  up : ∀ {σ σ′} → σ < σ′ → ω^⟨ σ ⟩ ⊕ 𝟙 < ω^⟨ σ′ ⟩
  up {σ′ = σ′} p = ω^-closed {γ = σ′} (ω^-mono p) (ω^-mono (≤-< 𝟘≤ p))

-- What is refuted in that reading has its negation derived.
derivable : ∀ {B Γ ρ} → Refutes told B → ⊢[ ω^⟨ srank B ⟩ , ρ ] ~ B ∷ Γ
derivable (unequal d) = apart′ d (here refl)
derivable equal = same′ (here refl)
derivable (atom⁺ f) = fiction′ f (here refl)
derivable (atom⁻ f) = fact′ f (here refl)
derivable {and A B} (andˡ r) = left′ (here refl) (ω^-mono (part-left A B)) (derivable r)
derivable {and A B} (andʳ r) = right′ (here refl) (ω^-mono (part-right A B)) (derivable r)
derivable {or A B} (or-both r r′) =
  both′ (here refl) (ω^-mono (part-left A B)) (derivable r) (ω^-mono (part-right A B)) (derivable r′)
derivable {all A} {Γ} {ρ} (all-at t r) =
  some′ (here refl) t (ω^-mono (part-instance A t))
    (subst (λ D → ⊢[ ω^⟨ srank (A [ t ]ˢ) ⟩ , ρ ] D ∷ ex (~ A) ∷ Γ) (sym (~-subˢ (t ▸) A)) (derivable r))
derivable {ex A} {Γ} {ρ} (ex-every f) =
  every′ (here refl) (λ t → ω^⟨ srank (A [ t ]ˢ) ⟩) (λ t → ω^-mono (part-instance A t)) λ t →
    subst (λ D → ⊢[ ω^⟨ srank (A [ t ]ˢ) ⟩ , ρ ] D ∷ all (~ A) ∷ Γ) (sym (~-subˢ (t ▸) A)) (derivable (f t))

-- The same numeral, of trees.

data Num : Tree → Tree → Set where
  zero : Num (S.atom "Z") (S.atom "Z")
  succ : ∀ {x y} → Num x y → Num (S.atom "S" S.∙ x) (S.atom "S" S.∙ y)

private
  lift-unlift : (t : Term 0) → lift (unlift t) ≡ t
  lift-unlift (T.atom s) = refl
  lift-unlift (l T.∙ r) = cong₂ T._∙_ (lift-unlift l) (lift-unlift r)

  to-num : ∀ {a b} → Numeral a b → Num (unlift a) (unlift b)
  to-num zero = zero
  to-num (succ n) = succ (to-num n)

  from-num : ∀ {x y} → Num x y → Numeral (lift x) (lift y)
  from-num zero = zero
  from-num (succ n) = succ (from-num n)

  N : Term 0
  N = T.atom "Nat"

  wk-wk-lift : ∀ {m} (u : Tree) → T.wk {Data.Nat.suc m} (T.wk {m} (lift u)) ≡ lift u
  wk-wk-lift u = trans (cong T.wk (wk-lift u)) (wk-lift u)

  -- The two instances of the successor's variables, closed.
  closed₁ :
    ∀ (x a′ b′ : Tree) → sub {1} {0} (b′ ▸) (sub {2} {1} (⇑ (a′ ▸)) (T.wk {1} (T.wk {0} (lift x)))) ≡ lift x
  closed₁ x a′ b′ = ground (ground (wk-wk-lift x) (⇑ (a′ ▸))) (b′ ▸)

  closed₂ : ∀ (a′ b′ : Tree) → sub {1} {0} (b′ ▸) (T.wk {0} (lift a′)) ≡ lift a′
  closed₂ a′ b′ = ground (wk-lift a′) (b′ ▸)

-- The clause at Nat and two trees.
Clause : Tree → Tree → T.Form 0
Clause x y = clause member (N ∷ lift x ∷ lift y ∷ [])

refuted : ∀ n p x y → ¬ Num x y → Refutes told (staged n p (Clause x y))
refuted n p x y nn =
  or-both zero-case
    (or-both (ex-every λ a′ → ex-every λ b′ → succ-case a′ b′)
    (or-both (ex-every λ _ → andˡ (unequal λ ()))
    (or-both (ex-every λ _ → ex-every λ _ → ex-every λ _ → ex-every λ _ → andˡ (unequal λ ()))
    (or-both (ex-every λ _ → ex-every λ _ → ex-every λ _ → ex-every λ _ → andˡ (unequal λ ()))
    (or-both
      (ex-every λ _ → ex-every λ _ → ex-every λ _ → ex-every λ _ → ex-every λ _ → ex-every λ _ →
        ex-every λ _ → andˡ (unequal λ ()))
    (or-both
      (ex-every λ _ → ex-every λ _ → ex-every λ _ → ex-every λ _ → ex-every λ _ → ex-every λ _ →
        andˡ (unequal λ ()))
      (ex-every λ _ → ex-every λ _ → ex-every λ _ → andˡ (unequal λ ()))))))))
  where
    zero-case : Refutes told (and (eq N N) (and (eq (lift x) (T.atom "Z")) (eq (lift y) (T.atom "Z"))))
    zero-case with lift x ≟ᵀ T.atom "Z" | lift y ≟ᵀ T.atom "Z"
    ... | no d | _ = andʳ (andˡ (unequal d))
    ... | yes px | no d = andʳ (andʳ (unequal d))
    ... | yes px | yes py with lift-injective {u = x} {v = S.atom "Z"} px | lift-injective {u = y} {v = S.atom "Z"} py
    ...   | refl | refl = ⊥-elim (nn zero)

    succ-case :
      ∀ a′ b′ → Refutes told
        (and (eq N N)
          (and (eq (sub (b′ ▸) (sub (⇑ (a′ ▸)) (T.wk (T.wk (lift x))))) (T.atom "S" T.∙ sub (b′ ▸) (T.wk (lift a′))))
            (and (eq (sub (b′ ▸) (sub (⇑ (a′ ▸)) (T.wk (T.wk (lift y))))) (T.atom "S" T.∙ lift b′))
              (pos (stage member p) (N ∷ sub (b′ ▸) (T.wk (lift a′)) ∷ lift b′ ∷ [])))))
    succ-case a′ b′ with lift x ≟ᵀ lift (S.atom "S" S.∙ a′)
    ... | no d =
      andʳ (andˡ (unequal λ e → d (trans (sym (closed₁ x a′ b′)) (trans e (cong (T.atom "S" T.∙_) (closed₂ a′ b′))))))
    ... | yes px with lift y ≟ᵀ lift (S.atom "S" S.∙ b′)
    ...   | no d = andʳ (andʳ (andˡ (unequal λ e → d (trans (sym (closed₁ y a′ b′)) e))))
    ...   | yes py with lift-injective {u = x} px | lift-injective {u = y} py
    ...     | refl | refl =
      andʳ (andʳ (andʳ (atom⁺ (nat , λ num →
        nn (succ (subst₂ Num (unlift-lift a′) (unlift-lift b′)
          (to-num (subst (λ v → Numeral v (lift b′)) (closed₂ a′ b′) num))))))))

held : ∀ n p x y → Num x y → Refutes told (~ staged n p (Clause x y))
held n p _ _ zero = andˡ (or-both equal (or-both equal equal))
held n p _ _ (succ {a′} {b′} num) =
  andʳ (andˡ (all-at a′ (all-at b′
    (or-both equal
      (or-both (subst (λ v → Refutes told (ne (T.atom "S" T.∙ v) (T.atom "S" T.∙ sub (b′ ▸) (T.wk (lift a′)))))
                 (sym (trans (closed₁ a′ a′ b′) (sym (closed₂ a′ b′)))) equal)
      (or-both (subst (λ v → Refutes told (ne (T.atom "S" T.∙ v) (T.atom "S" T.∙ lift b′)))
                 (sym (closed₁ b′ a′ b′)) equal)
        (atom⁻ (nat , subst (λ v → Numeral v (lift b′)) (sym (closed₂ a′ b′)) (from-num num)))))))))

-- So for the atoms decided, at any trees.

private
  -- At trees, below a stage above both.
  true-at :
    ∀ x y → Num x y → ∀ {n p δ} → n < δ → p < δ → ∀ {Γ ρ}
    → ⊢[ ω^⟨ ω^⟨ δ ⟩ ⟩ , ρ ] staged n p (Clause x y) ∷ Γ
  true-at x y num {n} {p} {δ} q r {Γ} {ρ} =
    subst (λ D → ⊢[ ω^⟨ ω^⟨ δ ⟩ ⟩ , ρ ] D ∷ Γ) (~~ K)
      (weaken {α = ω^⟨ srank (~ K) ⟩} {α′ = ω^⟨ ω^⟨ δ ⟩ ⟩} {ρ = ρ} {ρ′ = ρ} {s = ~ ~ K ∷ Γ}
        (<⇒≤ (ω^-mono {α = srank (~ K)} {β = ω^⟨ δ ⟩} below)) ≤-refl
        (derivable {B = ~ K} {Γ = Γ} {ρ = ρ} (held n p x y num)))
    where
      K = staged n p (Clause x y)

      below : srank (~ K) < ω^⟨ δ ⟩
      below = subst (_< ω^⟨ δ ⟩) (sym (srank-~ K)) (staged-below {β = n} {γ = p} {δ = δ} (Clause x y) q r)

  false-at :
    ∀ x y → ¬ Num x y → ∀ {n p δ} → n < δ → p < δ → ∀ {Γ ρ}
    → ⊢[ ω^⟨ ω^⟨ δ ⟩ ⟩ , ρ ] ~ staged n p (Clause x y) ∷ Γ
  false-at x y nn {n} {p} {δ} q r {Γ} {ρ} =
    weaken {α = ω^⟨ srank K ⟩} {α′ = ω^⟨ ω^⟨ δ ⟩ ⟩} {ρ = ρ} {ρ′ = ρ} {s = ~ K ∷ Γ}
      (<⇒≤ (ω^-mono {α = srank K} {β = ω^⟨ δ ⟩} (staged-below {β = n} {γ = p} {δ = δ} (Clause x y) q r)))
      ≤-refl (derivable {B = K} {Γ = Γ} {ρ = ρ} (refuted n p x y nn))
    where
      K = staged n p (Clause x y)

numeral-true :
  ∀ {k γ ts} → Fact (stage k γ) ts → ∀ {n p δ} → n < δ → p < δ → ∀ {Γ ρ}
  → ⊢[ ω^⟨ ω^⟨ δ ⟩ ⟩ , ρ ] staged n p (clause k ts) ∷ Γ
numeral-true {member} {ts = _ ∷ a ∷ b ∷ []} (nat , num) {n} {p} {δ} q r {Γ} {ρ} =
  subst (λ ts → ⊢[ ω^⟨ ω^⟨ δ ⟩ ⟩ , ρ ] staged n p (clause member ts) ∷ Γ)
    (cong₂ (λ u v → N ∷ u ∷ v ∷ []) (lift-unlift a) (lift-unlift b))
    (true-at (unlift a) (unlift b) (to-num num) q r)

numeral-false :
  ∀ {k γ ts} → Fiction (stage k γ) ts → ∀ {n p δ} → n < δ → p < δ → ∀ {Γ ρ}
  → ⊢[ ω^⟨ ω^⟨ δ ⟩ ⟩ , ρ ] ~ staged n p (clause k ts) ∷ Γ
numeral-false {member} {ts = _ ∷ a ∷ b ∷ []} (nat , no-num) {n} {p} {δ} q r {Γ} {ρ} =
  subst (λ ts → ⊢[ ω^⟨ ω^⟨ δ ⟩ ⟩ , ρ ] ~ staged n p (clause member ts) ∷ Γ)
    (cong₂ (λ u v → N ∷ u ∷ v ∷ []) (lift-unlift a) (lift-unlift b))
    (false-at (unlift a) (unlift b)
      (λ num → no-num (subst₂ Numeral (lift-unlift a) (lift-unlift b) (from-num num))) q r)
