{-# OPTIONS --safe #-}

-- PX programs that compare codes and give slots at every ordinal 0 < α < Γ₀
-- in its Veblen presentation (EpsilonVeblen). A Veblen term is held as a PX
-- value, 𝟎 as Nil and φ(a, b) + c as the triple of a, b and c. The order of
-- terms is decided by a program that applies itself to itself, following the
-- definition of Ordinals/Veblen: φ(a, b) + c is below φ(a′, b′) + d when
-- φ(a, b) is below φ(a′, b′), or when a = a′, b = b′ and c is below d; and
-- φ(a, b) is below φ(a′, b′) when φ(a, b) is below b′, or b′ is φ(a, b), or
-- a is below a′ and b below φ(a′, b′), or a = a′ and b is below b′. Each call
-- is on two terms whose sizes add to less, so an induction on that sum proves
-- that the program gives on every input the decision of Ordinals/Veblen. A
-- program decides normality the same way, and one decodes a code to its term.
-- With these, the programs of EpsilonExponentsPX compare the ranks of every
-- power block, and along the stack the programs are those of EpsilonPX. So at
-- every level below Γ₀ the classes of Classes are related as at ω for PX
-- programs, with no hypothesis.
module Shared.Difference.Levels.EpsilonVeblenPX where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin; zero; suc; toℕ)
open import Data.List using (List; []; _∷_)
open import Data.Nat as ℕ using (ℕ; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-refl; ≤-trans; m≤m+n)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (Dec; yes; no; does; isYes)
open import Relation.Nullary.Decidable using (toWitness)
open +-*-Solver using (solve; _:+_; _:=_; con)

open import Shared.Kernel.Syntax hiding (subst)
open import Shared.Ordinals.Veblen as V using
  (T; 𝟎; φ⟨_,_⟩+_; φ⟨_,_⟩; _<ᵛ_; _≤ᵛ_; _<ᵛ?_; ⟨_,_⟩≺⟨_,_⟩; Normal; φ⟨_,_⟩+_[_,_]; Unfixed; lead;
   normal?; zero<; head<; tail<; arg<; arg≡; fst<; snd<)
open import Shared.Difference.Omega.Programs using (diagonal)
open import Shared.Difference.Omega.PX.Run
open import Shared.Difference.Omega.PX.Codes using (Small; small?)
open import Shared.Difference.Omega.PX.Stages using (unpairer; unpairs; evener; truth)
open import Shared.Difference.Omega.PX.Numbering using (numbering)
open import Shared.Difference.Omega.Classes numbering using (Space)
open import Shared.Difference.Omega.Levels using (Classical)
open import Shared.Difference.Levels.Classes numbering using () renaming (module At to Level)
open import Shared.Difference.Levels.PXSwitching using (Computed; module Classes)
open import Shared.Difference.Levels.CantorPX using
  (falseP; falseG; zeroP; zeroG; idP; colourP; colourG; finalCode; colourCode; cmpCode; slotsCode)
open import Shared.Difference.Levels.EpsilonTerms using (reflects; false≢true)
open import Shared.Difference.Levels.EpsilonExponents using (Exponents)
open import Shared.Difference.Levels.EpsilonVeblen
import Shared.Difference.Levels.EpsilonExponentsPX as EP
module G = EP veblen
open G using (orᵇ; andᵇ; orᴾ; andᴾ; eqᴾ; orᵉ; andᵉ; eqᵉ)

-- Terms as PX values.
termV : T → Tree
termV 𝟎 = Nil
termV (φ⟨ a , b ⟩+ c) = termV a ∙ termV b ∙ termV c

private
  leftOf rightOf : Tree → Tree
  leftOf (x ∙ _) = x
  leftOf t = t
  rightOf (_ ∙ y) = y
  rightOf t = t

termV-injective : ∀ {x y} → termV x ≡ termV y → x ≡ y
termV-injective {𝟎} {𝟎} _ = refl
termV-injective {𝟎} {φ⟨ _ , _ ⟩+ _} ()
termV-injective {φ⟨ _ , _ ⟩+ _} {𝟎} ()
termV-injective {φ⟨ a , b ⟩+ c} {φ⟨ a′ , b′ ⟩+ d} eq with termV-injective (cong leftOf eq)
... | refl with termV-injective (cong (λ t → leftOf (rightOf t)) eq)
...   | refl = cong (φ⟨ a , b ⟩+_) (termV-injective (cong (λ t → rightOf (rightOf t)) eq))

termV-small : ∀ t → Small (termV t)
termV-small 𝟎 = _
termV-small (φ⟨ a , b ⟩+ c) = termV-small a , termV-small b , termV-small c

-- The order of terms as Boolean functions, in the shape of Ordinals/Veblen.
eqᵇ : T → T → Bool
eqᵇ x y = does (x V.≟ y)

ltᵇ : T → T → Bool
precᵇ : T → T → T → T → Bool
philtᵇ : T → T → T → Bool
ltphiᵇ : T → T → T → Bool

ltᵇ _ 𝟎 = false
ltᵇ 𝟎 (φ⟨ _ , _ ⟩+ _) = true
ltᵇ (φ⟨ a , b ⟩+ c) (φ⟨ a′ , b′ ⟩+ d) = orᵇ (precᵇ a b a′ b′) (andᵇ (eqᵇ a a′) (andᵇ (eqᵇ b b′) (ltᵇ c d)))

precᵇ a b a′ b′ =
  orᵇ (philtᵇ a b b′) (orᵇ (eqᵇ b′ φ⟨ a , b ⟩) (orᵇ (andᵇ (ltᵇ a a′) (ltphiᵇ b a′ b′)) (andᵇ (eqᵇ a a′) (ltᵇ b b′))))

philtᵇ a b 𝟎 = false
philtᵇ a b (φ⟨ a′ , b′ ⟩+ d) = orᵇ (precᵇ a b a′ b′) (andᵇ (eqᵇ a a′) (andᵇ (eqᵇ b b′) (ltᵇ 𝟎 d)))

ltphiᵇ 𝟎 a b = true
ltphiᵇ (φ⟨ a₀ , b₀ ⟩+ c₀) a b = precᵇ a₀ b₀ a b

private
  eqRefl : ∀ x → eqᵇ x x ≡ true
  eqRefl x with x V.≟ x
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)

lt-to : ∀ x y → ltᵇ x y ≡ true → x <ᵛ y
prec-to : ∀ a b a′ b′ → precᵇ a b a′ b′ ≡ true → ⟨ a , b ⟩≺⟨ a′ , b′ ⟩
philt-to : ∀ a b y → philtᵇ a b y ≡ true → φ⟨ a , b ⟩ <ᵛ y
ltphi-to : ∀ x a b → ltphiᵇ x a b ≡ true → x <ᵛ φ⟨ a , b ⟩
last-to : ∀ a b a′ b′ → andᵇ (eqᵇ a a′) (ltᵇ b b′) ≡ true → ⟨ a , b ⟩≺⟨ a′ , b′ ⟩

lt-to x 𝟎 ()
lt-to 𝟎 (φ⟨ _ , _ ⟩+ _) _ = zero<
lt-to (φ⟨ a , b ⟩+ c) (φ⟨ a′ , b′ ⟩+ d) h with precᵇ a b a′ b′ in ep
... | true = head< (prec-to a b a′ b′ ep)
... | false with a V.≟ a′ | b V.≟ b′
...   | yes refl | yes refl = tail< (lt-to c d h)
...   | yes refl | no _ = ⊥-elim (false≢true h)
...   | no _ | _ = ⊥-elim (false≢true h)

prec-to a b a′ b′ h with philtᵇ a b b′ in e₁
... | true = arg< (philt-to a b b′ e₁)
... | false with b′ V.≟ φ⟨ a , b ⟩
...   | yes refl = arg≡
...   | no _ with ltᵇ a a′ in e₂ | ltphiᵇ b a′ b′ in e₃
...     | true | true = fst< (lt-to a a′ e₂) (ltphi-to b a′ b′ e₃)
...     | true | false = last-to a b a′ b′ h
...     | false | _ = last-to a b a′ b′ h

last-to a b a′ b′ h with a V.≟ a′
... | yes refl = snd< (lt-to b b′ h)
... | no _ = ⊥-elim (false≢true h)

philt-to a b 𝟎 ()
philt-to a b (φ⟨ a′ , b′ ⟩+ d) h with precᵇ a b a′ b′ in ep
... | true = head< (prec-to a b a′ b′ ep)
... | false with a V.≟ a′ | b V.≟ b′
...   | yes refl | yes refl = tail< (lt-to 𝟎 d h)
...   | yes refl | no _ = ⊥-elim (false≢true h)
...   | no _ | _ = ⊥-elim (false≢true h)

ltphi-to 𝟎 a b _ = zero<
ltphi-to (φ⟨ a₀ , b₀ ⟩+ c₀) a b h = head< (prec-to a₀ b₀ a b h)

private
  orL : ∀ {x y} → x ≡ true → orᵇ x y ≡ true
  orL refl = refl

  orR : ∀ x {y} → y ≡ true → orᵇ x y ≡ true
  orR true _ = refl
  orR false h = h

  andT : ∀ {x y} → x ≡ true → y ≡ true → andᵇ x y ≡ true
  andT refl h = h

  tailFrom : ∀ a b c d → ltᵇ c d ≡ true → ltᵇ (φ⟨ a , b ⟩+ c) (φ⟨ a , b ⟩+ d) ≡ true
  tailFrom a b c d h = orR (precᵇ a b a b) (andT (eqRefl a) (andT (eqRefl b) h))

  argEq : ∀ a b a′ → precᵇ a b a′ φ⟨ a , b ⟩ ≡ true
  argEq a b a′ = orR (philtᵇ a b φ⟨ a , b ⟩) (orL (eqRefl φ⟨ a , b ⟩))

  fstFrom : ∀ a b a′ b′ → ltᵇ a a′ ≡ true → ltphiᵇ b a′ b′ ≡ true → precᵇ a b a′ b′ ≡ true
  fstFrom a b a′ b′ h₁ h₂ = orR (philtᵇ a b b′) (orR (eqᵇ b′ φ⟨ a , b ⟩) (orL (andT h₁ h₂)))

  sndFrom : ∀ a b b′ → ltᵇ b b′ ≡ true → precᵇ a b a b′ ≡ true
  sndFrom a b b′ h = orR (philtᵇ a b b′) (orR (eqᵇ b′ φ⟨ a , b ⟩)
    (orR (andᵇ (ltᵇ a a) (ltphiᵇ b a b′)) (andT (eqRefl a) h)))

  headFrom : ∀ a b a′ b′ c d → precᵇ a b a′ b′ ≡ true → ltᵇ (φ⟨ a , b ⟩+ c) (φ⟨ a′ , b′ ⟩+ d) ≡ true
  headFrom a b a′ b′ c d h = orL h

  philtHead : ∀ a b a′ b′ d → precᵇ a b a′ b′ ≡ true → philtᵇ a b (φ⟨ a′ , b′ ⟩+ d) ≡ true
  philtHead a b a′ b′ d h = orL h

  philtTail : ∀ a b d → ltᵇ 𝟎 d ≡ true → philtᵇ a b (φ⟨ a , b ⟩+ d) ≡ true
  philtTail a b d h = orR (precᵇ a b a b) (andT (eqRefl a) (andT (eqRefl b) h))

  argFrom : ∀ a b a′ b′ → philtᵇ a b b′ ≡ true → precᵇ a b a′ b′ ≡ true
  argFrom a b a′ b′ h = orL h

lt-from : ∀ {x y} → x <ᵛ y → ltᵇ x y ≡ true
prec-from : ∀ {a b a′ b′} → ⟨ a , b ⟩≺⟨ a′ , b′ ⟩ → precᵇ a b a′ b′ ≡ true
philt-from : ∀ {a b y} → φ⟨ a , b ⟩ <ᵛ y → philtᵇ a b y ≡ true
ltphi-from : ∀ {x a b} → x <ᵛ φ⟨ a , b ⟩ → ltphiᵇ x a b ≡ true

lt-from zero< = refl
lt-from {φ⟨ a , b ⟩+ c} {φ⟨ a′ , b′ ⟩+ d} (head< p) = headFrom a b a′ b′ c d (prec-from p)
lt-from {φ⟨ a , b ⟩+ c} {φ⟨ _ , _ ⟩+ d} (tail< p) = tailFrom a b c d (lt-from p)

prec-from {a} {b} {a′} {b′} (arg< p) = argFrom a b a′ b′ (philt-from p)
prec-from {a} {b} {a′} arg≡ = argEq a b a′
prec-from {a} {b} {a′} {b′} (fst< p q) = fstFrom a b a′ b′ (lt-from p) (ltphi-from q)
prec-from {a} {b} {_} {b′} (snd< p) = sndFrom a b b′ (lt-from p)

philt-from {a} {b} {φ⟨ a′ , b′ ⟩+ d} (head< p) = philtHead a b a′ b′ d (prec-from p)
philt-from {a} {b} {φ⟨ _ , _ ⟩+ d} (tail< p) = philtTail a b d (lt-from p)

ltphi-from zero< = refl
ltphi-from (head< p) = prec-from p

ltᵇ-does : ∀ x y → ltᵇ x y ≡ does (x <ᵛ? y)
ltᵇ-does x y = reflects (ltᵇ x y) (x <ᵛ? y) (lt-to x y) lt-from

philt-lt : ∀ a b y → philtᵇ a b y ≡ ltᵇ φ⟨ a , b ⟩ y
philt-lt a b 𝟎 = refl
philt-lt a b (φ⟨ _ , _ ⟩+ _) = refl

ltphi-lt : ∀ x a b → ltphiᵇ x a b ≡ ltᵇ x φ⟨ a , b ⟩
ltphi-lt 𝟎 a b = refl
ltphi-lt (φ⟨ a₀ , b₀ ⟩+ c₀) a b = sym (orFalse (precᵇ a₀ b₀ a b) (eqᵇ a₀ a) (eqᵇ b₀ b))
  where
    orFalse : ∀ p e e′ → orᵇ p (andᵇ e (andᵇ e′ false)) ≡ p
    orFalse true _ _ = refl
    orFalse false true true = refl
    orFalse false true false = refl
    orFalse false false _ = refl

-- The order of terms as a program.
opaque
  precP : Tree
  precP = program
    (split (V "arg") "lt" "r₁"
      (split (V "r₁") "a" "r₂"
        (split (V "r₂") "b" "r₃"
          (split (V "r₃") "a′" "b′"
            (orᴾ (LT (V "a" ⊗ (V "b" ⊗ K Nil)) (V "b′"))
              (orᴾ (eqᴾ (V "b′") (V "a" ⊗ (V "b" ⊗ K Nil)))
                (orᴾ (andᴾ (LT (V "a") (V "a′")) (LT (V "b") (V "a′" ⊗ (V "b′" ⊗ K Nil))))
                  (andᴾ (eqᴾ (V "a") (V "a′")) (LT (V "b") (V "b′"))))))
            (K Nil))
          (K Nil))
        (K Nil))
      (K Nil))
    where
      LT : Px → Px → Px
      LT x y = V "lt" ⋆ (V "lt" ⊗ (x ⊗ y))

opaque
  ltP : Tree
  ltP = program
    (split (V "arg") "self" "xy"
      (split (V "xy") "x" "y"
        (split (V "y") "a′" "r′"
          (split (V "r′") "b′" "d"
            (split (V "x") "a" "r"
              (split (V "r") "b" "c"
                (orᴾ (K precP ⋆ (V "self" ⊗ (V "a" ⊗ (V "b" ⊗ (V "a′" ⊗ V "b′")))))
                  (andᴾ (eqᴾ (V "a") (V "a′"))
                    (andᴾ (eqᴾ (V "b") (V "b′")) (V "self" ⋆ (V "self" ⊗ (V "c" ⊗ V "d"))))))
                (K Nil))
              (K (atom "True")))
            (K Nil))
          (K (atom "False")))
        (K Nil))
      (K Nil))

opaque
  unfolding precP

  precCore : ∀ a b a′ b′ (q₁ q₂ q₃ q₄ : Bool) →
    Gives ltP (ltP ∙ termV φ⟨ a , b ⟩ ∙ termV b′) (truth q₁) →
    Gives ltP (ltP ∙ termV a ∙ termV a′) (truth q₂) →
    Gives ltP (ltP ∙ termV b ∙ termV φ⟨ a′ , b′ ⟩) (truth q₃) →
    Gives ltP (ltP ∙ termV b ∙ termV b′) (truth q₄) →
    Gives precP (ltP ∙ termV a ∙ termV b ∙ termV a′ ∙ termV b′)
      (truth (orᵇ q₁ (orᵇ (eqᵇ b′ φ⟨ a , b ⟩) (orᵇ (andᵇ q₂ q₃) (andᵇ (eqᵇ a a′) q₄)))))
  precCore a b a′ b′ q₁ q₂ q₃ q₄ g₁ g₂ g₃ g₄ = gives $ step refl $ step refl $ step refl $ step refl $
    orᵉ q₁ (invoke refl refl g₁)
      (orᵉ _ (eqᵉ termV termV-injective V._≟_ b′ φ⟨ a , b ⟩ (computed refl) (computed refl))
        (orᵉ _ (andᵉ q₂ (invoke refl refl g₂) (invoke refl refl g₃))
          (andᵉ _ (eqᵉ termV termV-injective V._≟_ a a′ (computed refl) (computed refl)) (invoke refl refl g₄))))

size : T → ℕ
size 𝟎 = 0
size (φ⟨ a , b ⟩+ c) = ℕ.suc (size a ℕ.+ size b ℕ.+ size c)

private
  below : ∀ {n} k e S → S ≡ ℕ.suc (k ℕ.+ e) → S ≤ n → k < n
  below k e S eq le = ≤-trans (subst (ℕ.suc k ≤_) (sym eq) (s≤s (m≤m+n k e))) le

  sum : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  sum A B C A′ B′ D = ℕ.suc (A ℕ.+ B ℕ.+ C) ℕ.+ ℕ.suc (A′ ℕ.+ B′ ℕ.+ D)

  e₁ : ∀ A B C A′ B′ D → sum A B C A′ B′ D ≡ ℕ.suc ((ℕ.suc (A ℕ.+ B ℕ.+ 0) ℕ.+ B′) ℕ.+ (C ℕ.+ A′ ℕ.+ D))
  e₁ = solve 6 (λ A B C A′ B′ D →
    (con 1 :+ (A :+ B :+ C)) :+ (con 1 :+ (A′ :+ B′ :+ D)) :=
    con 1 :+ (((con 1 :+ (A :+ B :+ con 0)) :+ B′) :+ (C :+ A′ :+ D))) refl

  e₂ : ∀ A B C A′ B′ D → sum A B C A′ B′ D ≡ ℕ.suc ((A ℕ.+ A′) ℕ.+ ℕ.suc (B ℕ.+ C ℕ.+ B′ ℕ.+ D))
  e₂ = solve 6 (λ A B C A′ B′ D →
    (con 1 :+ (A :+ B :+ C)) :+ (con 1 :+ (A′ :+ B′ :+ D)) :=
    con 1 :+ ((A :+ A′) :+ (con 1 :+ (B :+ C :+ B′ :+ D)))) refl

  e₃ : ∀ A B C A′ B′ D → sum A B C A′ B′ D ≡ ℕ.suc ((B ℕ.+ ℕ.suc (A′ ℕ.+ B′ ℕ.+ 0)) ℕ.+ (A ℕ.+ C ℕ.+ D))
  e₃ = solve 6 (λ A B C A′ B′ D →
    (con 1 :+ (A :+ B :+ C)) :+ (con 1 :+ (A′ :+ B′ :+ D)) :=
    con 1 :+ ((B :+ (con 1 :+ (A′ :+ B′ :+ con 0))) :+ (A :+ C :+ D))) refl

  e₄ : ∀ A B C A′ B′ D → sum A B C A′ B′ D ≡ ℕ.suc ((B ℕ.+ B′) ℕ.+ ℕ.suc (A ℕ.+ C ℕ.+ A′ ℕ.+ D))
  e₄ = solve 6 (λ A B C A′ B′ D →
    (con 1 :+ (A :+ B :+ C)) :+ (con 1 :+ (A′ :+ B′ :+ D)) :=
    con 1 :+ ((B :+ B′) :+ (con 1 :+ (A :+ C :+ A′ :+ D)))) refl

  e₅ : ∀ A B C A′ B′ D → sum A B C A′ B′ D ≡ ℕ.suc ((C ℕ.+ D) ℕ.+ ℕ.suc (A ℕ.+ B ℕ.+ A′ ℕ.+ B′))
  e₅ = solve 6 (λ A B C A′ B′ D →
    (con 1 :+ (A :+ B :+ C)) :+ (con 1 :+ (A′ :+ B′ :+ D)) :=
    con 1 :+ ((C :+ D) :+ (con 1 :+ (A :+ B :+ A′ :+ B′)))) refl

opaque
  unfolding ltP

  -- By induction on a bound of the sum of the sizes of the two terms.
  ltG : ∀ n x y → size x ℕ.+ size y < n → Gives ltP (ltP ∙ termV x ∙ termV y) (truth (ltᵇ x y))
  ltG (ℕ.suc n) x 𝟎 _ = gives (computed refl)
  ltG (ℕ.suc n) 𝟎 (φ⟨ _ , _ ⟩+ _) _ = gives (computed refl)
  ltG (ℕ.suc n) (φ⟨ a , b ⟩+ c) (φ⟨ a′ , b′ ⟩+ d) (s≤s le) =
    gives $ step refl $ step refl $ step refl $ step refl $ step refl $ step refl $
      orᵉ _ (invoke refl refl (precCore a b a′ b′ (philtᵇ a b b′) (ltᵇ a a′) (ltphiᵇ b a′ b′) (ltᵇ b b′) g₁ g₂ g₃ g₄))
        (andᵉ _ (eqᵉ termV termV-injective V._≟_ a a′ (computed refl) (computed refl))
          (andᵉ _ (eqᵉ termV termV-injective V._≟_ b b′ (computed refl) (computed refl))
            (invoke refl refl (ltG n c d (below (size c ℕ.+ size d) _ _ (e₅ sa sb sc sa′ sb′ sd) le)))))
    where
      sa sb sc sa′ sb′ sd : ℕ
      sa = size a
      sb = size b
      sc = size c
      sa′ = size a′
      sb′ = size b′
      sd = size d

      g₁ : Gives ltP (ltP ∙ termV φ⟨ a , b ⟩ ∙ termV b′) (truth (philtᵇ a b b′))
      g₁ = subst (λ q → Gives ltP (ltP ∙ termV φ⟨ a , b ⟩ ∙ termV b′) (truth q)) (sym (philt-lt a b b′))
        (ltG n φ⟨ a , b ⟩ b′ (below (size φ⟨ a , b ⟩ ℕ.+ size b′) _ _ (e₁ sa sb sc sa′ sb′ sd) le))

      g₂ : Gives ltP (ltP ∙ termV a ∙ termV a′) (truth (ltᵇ a a′))
      g₂ = ltG n a a′ (below (size a ℕ.+ size a′) _ _ (e₂ sa sb sc sa′ sb′ sd) le)

      g₃ : Gives ltP (ltP ∙ termV b ∙ termV φ⟨ a′ , b′ ⟩) (truth (ltphiᵇ b a′ b′))
      g₃ = subst (λ q → Gives ltP (ltP ∙ termV b ∙ termV φ⟨ a′ , b′ ⟩) (truth q)) (sym (ltphi-lt b a′ b′))
        (ltG n b φ⟨ a′ , b′ ⟩ (below (size b ℕ.+ size φ⟨ a′ , b′ ⟩) _ _ (e₃ sa sb sc sa′ sb′ sd) le))

      g₄ : Gives ltP (ltP ∙ termV b ∙ termV b′) (truth (ltᵇ b b′))
      g₄ = ltG n b b′ (below (size b ℕ.+ size b′) _ _ (e₄ sa sb sc sa′ sb′ sd) le)

ltGives : ∀ x y → Gives ltP (ltP ∙ termV x ∙ termV y) (truth (ltᵇ x y))
ltGives x y = ltG (ℕ.suc (size x ℕ.+ size y)) x y ≤-refl

-- Normality as Boolean functions, in the shape of Ordinals/Veblen.
leqᵇ : T → T → Bool
leqᵇ x y = orᵇ (ltᵇ x y) (eqᵇ x y)

unfixedᵇ : T → T → Bool
unfixedᵇ a 𝟎 = true
unfixedᵇ a (φ⟨ a₁ , b₁ ⟩+ 𝟎) = leqᵇ a₁ a
unfixedᵇ a (φ⟨ _ , _ ⟩+ φ⟨ _ , _ ⟩+ _) = true

normalᵇ : T → Bool
normalᵇ 𝟎 = true
normalᵇ (φ⟨ a , b ⟩+ c) =
  andᵇ (normalᵇ a) (andᵇ (normalᵇ b) (andᵇ (normalᵇ c) (andᵇ (unfixedᵇ a b) (leqᵇ (lead c) φ⟨ a , b ⟩))))

leq-to : ∀ x y → leqᵇ x y ≡ true → x ≤ᵛ y
leq-to x y h with ltᵇ x y in e
... | true = inj₁ (lt-to x y e)
... | false with x V.≟ y
...   | yes eq = inj₂ eq
...   | no _ = ⊥-elim (false≢true h)

leq-from : ∀ {x y} → x ≤ᵛ y → leqᵇ x y ≡ true
leq-from (inj₁ p) = orL (lt-from p)
leq-from {x} (inj₂ refl) = orR (ltᵇ x x) (eqRefl x)

unfixed-to : ∀ a b → unfixedᵇ a b ≡ true → Unfixed a b
unfixed-to a 𝟎 _ = V.zero
unfixed-to a (φ⟨ a₁ , b₁ ⟩+ 𝟎) h = V.low (leq-to a₁ a h)
unfixed-to a (φ⟨ _ , _ ⟩+ φ⟨ _ , _ ⟩+ _) _ = V.sum

unfixed-from : ∀ {a b} → Unfixed a b → unfixedᵇ a b ≡ true
unfixed-from V.zero = refl
unfixed-from V.sum = refl
unfixed-from (V.low p) = leq-from p

normal-to : ∀ t → normalᵇ t ≡ true → Normal t
normal-to 𝟎 _ = 𝟎
normal-to (φ⟨ a , b ⟩+ c) h with normalᵇ a in e₁ | normalᵇ b in e₂ | normalᵇ c in e₃ | unfixedᵇ a b in e₄
... | true | true | true | true =
  φ⟨ normal-to a e₁ , normal-to b e₂ ⟩+ normal-to c e₃ [ unfixed-to a b e₄ , leq-to (lead c) φ⟨ a , b ⟩ h ]
... | false | _ | _ | _ = ⊥-elim (false≢true h)
... | true | false | _ | _ = ⊥-elim (false≢true h)
... | true | true | false | _ = ⊥-elim (false≢true h)
... | true | true | true | false = ⊥-elim (false≢true h)

normal-from : ∀ {t} → Normal t → normalᵇ t ≡ true
normal-from 𝟎 = refl
normal-from (φ⟨ na , nb ⟩+ nc [ u , l ]) =
  andT (normal-from na) (andT (normal-from nb) (andT (normal-from nc) (andT (unfixed-from u) (leq-from l))))

normalᵇ-does : ∀ t → normalᵇ t ≡ does (normal? t)
normalᵇ-does t = reflects (normalᵇ t) (normal? t) (normal-to t) normal-from

-- Normality as programs.
opaque
  leqP : Tree
  leqP = program
    (split (V "arg") "x" "y" (orᴾ (K ltP ⋆ (K ltP ⊗ (V "x" ⊗ V "y"))) (eqᴾ (V "x") (V "y"))) (K Nil))

  leqs : ∀ x y → Gives leqP (termV x ∙ termV y) (truth (leqᵇ x y))
  leqs x y = gives $ step refl $
    orᵉ _ (invoke refl refl (ltGives x y)) (eqᵉ termV termV-injective V._≟_ x y (computed refl) (computed refl))

opaque
  unfP : Tree
  unfP = program
    (split (V "arg") "a" "b"
      (split (V "b") "a₁" "r"
        (split (V "r") "b₁" "c₁"
          (split (V "c₁") "_" "_" (K (atom "True")) (K leqP ⋆ (V "a₁" ⊗ V "a")))
          (K Nil))
        (K (atom "True")))
      (K Nil))

  unfs : ∀ a b → Gives unfP (termV a ∙ termV b) (truth (unfixedᵇ a b))
  unfs a 𝟎 = gives (computed refl)
  unfs a (φ⟨ a₁ , b₁ ⟩+ 𝟎) = gives $ step refl $ step refl $ step refl $
    atomᵉ (computed refl) (invoke refl refl (leqs a₁ a))
  unfs a (φ⟨ _ , _ ⟩+ φ⟨ _ , _ ⟩+ _) = gives (computed refl)

opaque
  leadP : Tree
  leadP = program
    (split (V "arg") "c" "p"
      (split (V "c") "a₂" "r"
        (split (V "r") "b₂" "_" (K leqP ⋆ ((V "a₂" ⊗ (V "b₂" ⊗ K Nil)) ⊗ V "p")) (K Nil))
        (K leqP ⋆ (K Nil ⊗ V "p")))
      (K Nil))

  leads : ∀ c p → Gives leadP (termV c ∙ termV p) (truth (leqᵇ (lead c) p))
  leads 𝟎 p = gives $ step refl $ atomᵉ (computed refl) (invoke refl refl (leqs 𝟎 p))
  leads (φ⟨ a₂ , b₂ ⟩+ c₂) p = gives $ step refl $ step refl $ step refl $ invoke refl refl (leqs φ⟨ a₂ , b₂ ⟩ p)

opaque
  normP : Tree
  normP = program
    (split (V "arg") "self" "t"
      (split (V "t") "a" "r"
        (split (V "r") "b" "c"
          (andᴾ (S (V "a")) (andᴾ (S (V "b")) (andᴾ (S (V "c"))
            (andᴾ (K unfP ⋆ (V "a" ⊗ V "b")) (K leadP ⋆ (V "c" ⊗ (V "a" ⊗ (V "b" ⊗ K Nil))))))))
          (K Nil))
        (K (atom "True")))
      (K Nil))
    where
      S : Px → Px
      S x = V "self" ⋆ (V "self" ⊗ x)

  normals : ∀ t → Gives normP (normP ∙ termV t) (truth (normalᵇ t))
  normals 𝟎 = gives (computed refl)
  normals (φ⟨ a , b ⟩+ c) = gives $ step refl $ step refl $ step refl $
    andᵉ _ (invoke refl refl (normals a)) (andᵉ _ (invoke refl refl (normals b))
      (andᵉ _ (invoke refl refl (normals c))
        (andᵉ _ (invoke refl refl (unfs a b)) (invoke refl refl (leads c φ⟨ a , b ⟩)))))

-- The term of a code, with fuel.
opaque
  decV : Tree
  decV = program
    (split (V "arg") "self" "fc"
      (split (V "fc") "f" "c"
        (split (V "f") "_" "g"
          (split (V "c") "_" "c′"
            (bind "u" (K unpairer ⋆ (K unpairer ⊗ V "c′"))
              (split (V "u") "i" "j"
                (bind "w" (K unpairer ⋆ (K unpairer ⊗ V "j"))
                  (split (V "w") "j₁" "j₂" (D (V "i") ⊗ (D (V "j₁") ⊗ D (V "j₂"))) (K Nil)))
                (K Nil)))
            (K Nil))
          (K Nil))
        (K Nil))
      (K Nil))
    where
      D : Px → Px
      D x = V "self" ⋆ (V "self" ⊗ (V "g" ⊗ x))

  decVs : ∀ f c → Gives decV (decV ∙ numeral f ∙ numeral c) (termV (decT f c))
  decVs ℕ.zero c = gives (computed refl)
  decVs (ℕ.suc f) ℕ.zero = gives (computed refl)
  decVs (ℕ.suc f) (ℕ.suc c) = gives $ step refl $ step refl $ step refl $ step refl $
    letᵉ (invoke refl refl (unpairs c)) $ step refl $ letᵉ (invoke refl refl (unpairs j)) $ step refl $
      pairᵉ (invoke refl refl (decVs f (proj₁ (diagonal c))))
        (pairᵉ (invoke refl refl (decVs f (proj₁ (diagonal j)))) (invoke refl refl (decVs f (proj₂ (diagonal j)))))
    where
      j : ℕ
      j = proj₂ (diagonal c)

-- Normal terms as PX values, decoded and compared by programs.
repX : X → Tree
repX x = termV (proj₁ x)

private
  decodeFirst : ∀ c → proj₁ (Exponents.decode veblen c) ≡ (if normalᵇ (decT (ℕ.suc c) c) then decT (ℕ.suc c) c else 𝟎)
  decodeFirst c rewrite normalᵇ-does (decT (ℕ.suc c) c) with normal? (decT (ℕ.suc c) c)
  ... | yes _ = refl
  ... | no _ = refl

opaque
  decoderXP : Tree
  decoderXP = program
    (bind "t" (K decV ⋆ (K decV ⊗ ((K (atom "S") ⊗ V "arg") ⊗ V "arg")))
      (same (K normP ⋆ (K normP ⊗ V "t")) (K (atom "True")) (V "t") (K Nil)))

  decCore : ∀ c t (nt : Bool) → Gives decV (decV ∙ numeral (ℕ.suc c) ∙ numeral c) (termV t) →
    Gives normP (normP ∙ termV t) (truth nt) → Gives decoderXP (numeral c) (termV (if nt then t else 𝟎))
  decCore c t true gd gn = gives $ letᵉ (invoke refl refl gd) $ sameᵉ (invoke refl refl gn) quoteᵉ (computed refl)
  decCore c t false gd gn = gives $ letᵉ (invoke refl refl gd) $ otherᵉ (invoke refl refl gn) quoteᵉ (λ ()) quoteᵉ

decodesX : ∀ c → Gives decoderXP (numeral c) (repX (Exponents.decode veblen c))
decodesX c = subst (λ s → Gives decoderXP (numeral c) (termV s)) (sym (decodeFirst c))
  (decCore c t (normalᵇ t) (decVs (ℕ.suc c) c) (normals t))
  where t = decT (ℕ.suc c) c

private
  isYesDoes : ∀ {P : Set} (d : Dec P) → does d ≡ isYes d
  isYesDoes (yes _) = refl
  isYesDoes (no _) = refl

opaque
  lessXP : Tree
  lessXP = program (K ltP ⋆ (K ltP ⊗ V "arg"))

  lessesX : ∀ x y → Gives lessXP (repX x ∙ repX y) (truth (does (Exponents._≺?_ veblen x y)))
  lessesX x y = subst (λ q → Gives lessXP (repX x ∙ repX y) (truth q))
    (trans (ltᵇ-does (proj₁ x) (proj₁ y)) (isYesDoes (proj₁ x <ᵛ? proj₁ y)))
    (gives (invoke refl refl (ltGives (proj₁ x) (proj₁ y))))

private
  opaque
    unfolding decoderXP lessXP decV normP unfP leadP leqP ltP precP unpairer

    small-decoderXP : Small decoderXP
    small-decoderXP = toWitness {a? = small? decoderXP} _

    small-lessXP : Small lessXP
    small-lessXP = toWitness {a? = small? lessXP} _

coded : G.Coded
coded = record
  { rep = repX
  ; rep-injective = λ eq → xEq (termV-injective eq)
  ; rep-small = λ x → termV-small (proj₁ x)
  ; decoderX = decoderXP
  ; lessX = lessXP
  ; decoderX-small = small-decoderXP
  ; lessX-small = small-lessXP
  ; decodesX = decodesX
  ; lessesX = lessesX
  }

module P = G.Programs coded

-- Along the stack, a singleton compares as nothing below itself.
cmpBlockP : X → Tree
cmpBlockP (𝟎 , _) = falseP
cmpBlockP (φ⟨ a , b ⟩+ c , w) = P.blockP (φ⟨ a , b ⟩+ c , w)

cmpBlockG : ∀ e {L} c d → Gives (cmpBlockP e) (numeral c ∙ numeral d)
  (truth (does (_≺?_ {e ∷ L} (inj₂ (blockOf e c)) (inj₂ (blockOf e d)))))
cmpBlockG (𝟎 , _) c d = falseG _
cmpBlockG (φ⟨ a , b ⟩+ c′ , w) c d = P.blockG (φ⟨ a , b ⟩+ c′ , w) c d

cmpP : ∀ {L} → Stack L → Tree
cmpP (bottom e) = cmpBlockP e
cmpP (over e s) = Clo (cmpBlockP e ∙ cmpP s ∙ Nil) cmpCode

opaque
  unfolding cmpCode

  coreCmp : ∀ e {e′ L} (s : Stack (e′ ∷ L)) c d i n j m →
    Gives unpairer (unpairer ∙ numeral c) (numeral i ∙ numeral n) →
    Gives unpairer (unpairer ∙ numeral d) (numeral j ∙ numeral m) →
    Gives (cmpBlockP e) (numeral n ∙ numeral m)
      (truth (does (_≺?_ {e ∷ e′ ∷ L} (inj₂ (blockOf e n)) (inj₂ (blockOf e m))))) →
    Gives (cmpP s) (numeral n ∙ numeral m) (truth (does (rankOf s n ≺? rankOf s m))) →
    Gives (cmpP (over e s)) (numeral c ∙ numeral d) (truth (does (choice e s (i , n) ≺? choice e s (j , m))))
  coreCmp e s c d ℕ.zero n ℕ.zero m uc ud gTop gLow =
    gives $ step refl $ letᵉ (invoke refl refl uc) $ letᵉ (invoke refl refl ud) $
      step refl $ step refl $ atomᵉ (computed refl) $ atomᵉ (computed refl) $ invoke refl refl gTop
  coreCmp e s c d ℕ.zero n (ℕ.suc j) m uc ud gTop gLow =
    gives $ step refl $ letᵉ (invoke refl refl uc) $ letᵉ (invoke refl refl ud) $
      step refl $ step refl $ atomᵉ (computed refl) $ step refl quoteᵉ
  coreCmp e s c d (ℕ.suc i) n ℕ.zero m uc ud gTop gLow =
    gives $ step refl $ letᵉ (invoke refl refl uc) $ letᵉ (invoke refl refl ud) $
      step refl $ step refl $ step refl $ atomᵉ (computed refl) quoteᵉ
  coreCmp e s c d (ℕ.suc i) n (ℕ.suc j) m uc ud gTop gLow =
    gives $ step refl $ letᵉ (invoke refl refl uc) $ letᵉ (invoke refl refl ud) $
      step refl $ step refl $ step refl $ step refl $ invoke refl refl gLow

cmpG : ∀ {L} (st : Stack L) c d →
  Gives (cmpP st) (numeral c ∙ numeral d) (truth (does (rankOf st c ≺? rankOf st d)))
cmpG (bottom e) c d = cmpBlockG e {[]} c d
cmpG (over e {e′} {L} s) c d =
  coreCmp e s c d i n j m (unpairs c) (unpairs d) (cmpBlockG e {e′ ∷ L} n m) (cmpG s n m)
  where
    i = proj₁ (diagonal c)
    n = proj₂ (diagonal c)
    j = proj₁ (diagonal d)
    m = proj₂ (diagonal d)

-- Slots: 0 for a singleton, the parity of the finite part in a power block.
topSlotP : X → Tree
topSlotP (𝟎 , _) = zeroP
topSlotP (φ⟨ _ , _ ⟩+ _ , _) = colourP 1

private
  widened : ∀ {m} b → toℕ (widen {m} b) ≡ toℕ b
  widened zero = refl
  widened (suc zero) = refl

topSlotG : ∀ e {L} c → Gives (topSlotP e) (numeral c) (numeral (toℕ (slot {e ∷ L} (inj₂ (blockOf e c)))))
topSlotG (𝟎 , _) c = zeroG _
topSlotG (φ⟨ _ , _ ⟩+ _ , _) c = subst (λ x → Gives (colourP 1) (numeral c) (numeral x)) (sym (widened _)) (colourG 1 c)

slotP : ∀ {L} → Stack L → Tree
slotP (bottom e) = topSlotP e
slotP (over e s) = Clo (topSlotP e ∙ slotP s ∙ Nil) slotsCode

opaque
  unfolding slotsCode

  coreSlot : ∀ e {e′ L} (s : Stack (e′ ∷ L)) c i n →
    Gives unpairer (unpairer ∙ numeral c) (numeral i ∙ numeral n) →
    Gives (topSlotP e) (numeral n) (numeral (toℕ (slot {e ∷ e′ ∷ L} (inj₂ (blockOf e n))))) →
    Gives (slotP s) (numeral n) (numeral (toℕ (slot (rankOf s n)))) →
    Gives (slotP (over e s)) (numeral c) (numeral (toℕ (slot (choice e s (i , n)))))
  coreSlot e s c ℕ.zero n uc gTop gLow =
    gives $ letᵉ (invoke refl refl uc) $ step refl $ atomᵉ (computed refl) (invoke refl refl gTop)
  coreSlot e s c (ℕ.suc i) n uc gTop gLow =
    gives $ letᵉ (invoke refl refl uc) $ step refl $ step refl $
      pairᵉ quoteᵉ (pairᵉ quoteᵉ (invoke refl refl gLow))

slotG : ∀ {L} (st : Stack L) c → Gives (slotP st) (numeral c) (numeral (toℕ (slot (rankOf st c))))
slotG (bottom e) c = topSlotG e {[]} c
slotG (over e {e′} {L} s) c =
  coreSlot e s c (proj₁ (diagonal c)) (proj₂ (diagonal c)) (unpairs c) (topSlotG e {e′ ∷ L} _)
    (slotG s (proj₂ (diagonal c)))

-- Every atom of the programs is in the stock.
private
  opaque
    unfolding falseP zeroP idP cmpCode finalCode colourCode slotsCode unpairer evener

    small-cmpBlockP : ∀ e → Small (cmpBlockP e)
    small-cmpBlockP (𝟎 , _) = toWitness {a? = small? falseP} _
    small-cmpBlockP (φ⟨ a , b ⟩+ c , w) = P.small-blockP (φ⟨ a , b ⟩+ c , w)

    small-cmpP : ∀ {L} (st : Stack L) → Small (cmpP st)
    small-cmpP (bottom e) = small-cmpBlockP e
    small-cmpP (over e s) = _ , (small-cmpBlockP e , small-cmpP s , _) , toWitness {a? = small? cmpCode} _ , _

    small-topSlotP : ∀ e → Small (topSlotP e)
    small-topSlotP (𝟎 , _) = toWitness {a? = small? zeroP} _
    small-topSlotP (φ⟨ _ , _ ⟩+ _ , _) = toWitness {a? = small? (colourP 1)} _

    small-slotP : ∀ {L} (st : Stack L) → Small (slotP st)
    small-slotP (bottom e) = small-topSlotP e
    small-slotP (over e s) = _ , (small-topSlotP e , small-slotP s , _) , toWitness {a? = small? slotsCode} _ , _

-- Every 0 < α < Γ₀ in its Veblen presentation is computed by PX programs.
presented : ∀ {a b c} (n : Normal (φ⟨ a , b ⟩+ c)) → Computed (presentation n) slot
presented n = record
  { point = rankOf (stack n)
  ; decodes = λ _ → refl
  ; lt = cmpP (stack n)
  ; sl = slotP (stack n)
  ; small-lt = small-cmpP (stack n)
  ; small-sl = small-slotP (stack n)
  ; ordered = cmpG (stack n)
  ; slotted = slotG (stack n)
  }

-- The classes of Classes at every 0 < α < Γ₀, for PX programs.
module At {a b c} (n : Normal (φ⟨ a , b ⟩+ c)) = Classes (presentation n) (normal n) (presented n)

-- With excluded middle only to read the two-case form: the Markov class is
-- contained in the K class, the family computed from the test code alone, and
-- the K class in the class of index tests given by procedures.
module _ {a b c} (n : Normal (φ⟨ a , b ⟩+ c)) (S : Space) where
  open Level.Over (presentation n) S using (Markov; Procedure) renaming (K to Kᶜ)

  belowΓ₀ : Classical → ∀ A → (Markov A → Kᶜ A) × (Kᶜ A → Procedure A)
  belowΓ₀ = At.classes n S
