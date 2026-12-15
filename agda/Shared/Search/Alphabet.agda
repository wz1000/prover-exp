{-# OPTIONS --safe #-}

-- How much of a literal change of alphabet is already forced by Clash?
module Shared.Search.Alphabet where

open import Agda.Builtin.String.Properties using (primStringFromListInjective)
open import Data.Bool using (true; false; not)
open import Data.Char using (Char; toℕ)
import Data.Char.Properties as Char
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin)
import Data.Fin as Fin
open import Data.Fin.Properties using (<⇒notInjective; toℕ-injective)
open import Data.List using ([]; _∷_; List; length; replicate)
open import Data.List.Properties using (length-replicate)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; suc)
open import Data.Nat.Properties using (n<1+n; suc-injective)
open import Data.Product using (∃; _,_; proj₁; proj₂)
open import Data.String using (String; fromList; toList)
open import Data.String.Properties using (_≟_; toList-injective)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (yes; no; ¬_; does; Dec)

open import Shared.Kernel.Names using (slot)
open import Shared.Kernel.Syntax using (Tm; Var; atom; _∙_; var; free; Equal; Bot)
open import Shared.Kernel.Rules using (Clashes; atoms; atomPair; pairAtom)
open import Shared.Kernel.Step using (proof; Clash; Assume; check; _⊦_; clashing; clashes)
open import Shared.Difference.Omega.Programs using (diagonal; reached)

data Value (A : Set) : Set where
  leaf : A → Value A
  pair : Value A → Value A → Value A

private
  variable
    A : Set

-- Only two-step proofs from a single equation are needed.
refutes : Tm 0 → Tm 0 → Set
refutes s t = check (proof (Clash (proof (Assume (Equal s t))))) ≡ just ((Equal s t ∷ []) ⊦ Bot)

private
  rejected : ∀ s t → clashing s t ≡ true → refutes s t
  rejected s t eq rewrite eq = refl

  unequal : ∀ {P : Set} → (d : Dec P) → ¬ P → not (does d) ≡ true
  unequal (yes p) no-p = ⊥-elim (no-p p)
  unequal (no _) _ = refl

refutes-atoms : ∀ {x y} → x ≢ y → refutes (atom x) (atom y)
refutes-atoms {x} {y} ne = rejected (atom x) (atom y) (unequal (x ≟ y) ne)

conflict : ∀ s t → refutes s t → Clashes s t
conflict s t with clashing s t in eq
... | true = λ _ → clashes s t eq
... | false = λ ()

read : (String → Value A) → (Var 0 → Value A) → Tm 0 → Value A
read f ρ (atom a) = f a
read f ρ (l ∙ r) = pair (read f ρ l) (read f ρ r)
read f ρ (var x) = ρ x

Preserves : (String → Value A) → Set
Preserves f = ∀ s t → refutes s t → ∀ ρ → read f ρ s ≢ read f ρ t

variable-pair : Tm 0
variable-pair = var (free (slot 0)) ∙ var (free (slot 1))

must-be-a-leaf : ∀ {f : String → Value A} → Preserves f → ∀ a → ∃ λ x → f a ≡ leaf x
must-be-a-leaf {f = f} ok a with f a in shape
... | leaf x = x , refl
... | pair l r = ⊥-elim (ok (atom a) variable-pair refl ρ shape)
  where
    ρ : Var 0 → _
    ρ (free (slot 0)) = l
    ρ _ = r

Injective : (String → A) → Set
Injective f = ∀ {s t} → f s ≡ f t → s ≡ t

forced : ∀ {f : String → Value A} → Preserves f → ∃ λ (g : String → A) → Injective g
forced {A} {f} ok = g , inj
  where
    g : String → A
    g a = proj₁ (must-be-a-leaf ok a)

    inj : Injective g
    inj {s} {t} eq with s ≟ t
    ... | yes same = same
    ... | no ne = ⊥-elim (ok (atom s) (atom t) (refutes-atoms ne) (λ _ → f s)
      (trans (proj₂ (must-be-a-leaf ok s)) (trans (cong leaf eq) (sym (proj₂ (must-be-a-leaf ok t))))))

sufficient : ∀ (g : String → A) → Injective g → Preserves (λ s → leaf (g s))
sufficient g inj s t rejected ρ with conflict s t rejected
... | atoms ne = λ { eq → ne (inj (strip eq)) }
  where
    strip : ∀ {B} {x y : B} → leaf x ≡ leaf y → x ≡ y
    strip refl = refl
... | atomPair = λ ()
... | pairAtom = λ ()

-- Including the single-leaf case.
no-finite-alphabet : ∀ n (f : String → Value (Fin n)) → ¬ Preserves f
no-finite-alphabet n f ok with forced ok
... | g , inj = <⇒notInjective {f = λ i → g (name i)} (n<1+n n) λ {i j} eq →
  toℕ-injective (trans (sym (len i))
    (trans (cong length (primStringFromListInjective (letters i) (letters j) (inj eq))) (len j)))
  where
    letters : Fin (suc n) → List Char
    letters i = replicate (Fin.toℕ i) 'a'

    len : ∀ i → length (letters i) ≡ Fin.toℕ i
    len i = length-replicate _ {x = 'a'}

    name : Fin (suc n) → String
    name i = fromList (letters i)

-- One witness for the sufficiency of natural names. No order on names is needed.
private
  index : List Char → ℕ
  index [] = 0
  index (c ∷ cs) = suc (proj₁ (reached (toℕ c) (index cs)))

  unique : ∀ cs ds → index cs ≡ index ds → cs ≡ ds
  unique [] [] _ = refl
  unique (c ∷ cs) (d ∷ ds) eq =
    let same = trans (sym (proj₂ (reached (toℕ c) (index cs))))
                 (trans (cong diagonal (suc-injective eq)) (proj₂ (reached (toℕ d) (index ds))))
    in cong₂ _∷_ (Char.toℕ-injective c d (cong proj₁ same)) (unique cs ds (cong proj₂ same))

natural-alphabet : Preserves (λ s → leaf (index (toList s)))
natural-alphabet = sufficient _ λ {s t} eq → toList-injective s t (unique (toList s) (toList t) eq)
