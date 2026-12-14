{-# OPTIONS --safe #-}

module Conditional.Continuity.Continuity where

open import Axiom.ExcludedMiddle using (ExcludedMiddle)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (zero; suc)
open import Data.Integer using (ℤ; +_)
open import Data.List using ([]; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Nat using (ℕ; zero; suc; _<_; _⊔_; z≤n; s≤s)
open import Data.Nat.Properties using (_≟_; ≤∧≢⇒<; ≤-trans; m≤m⊔n; m≤n⊔m)
open import Data.Sum using (inj₂)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec; ¬_; yes; no)

open import Base.Consistency.Consistency as Consistency using (sound; Valid; wherever)
open import Shared.Evaluation.Decision as Decision using (evaluates?)
open import Shared.Kernel.Definition as Definition using (below)
open import Shared.Evaluation.Evaluation as Evaluation using (Evalᵣ; app; quote′; lam; var-here; var-there)
open import Shared.Semantics.Model as Model using (Memberᴹ; ⟦_⟧)
open import Shared.Kernel.Rules as Rules using (_⊢_)
open import Shared.Kernel.Syntax as Syntax
open import Shared.Semantics.Types as Types using (module OfLevel; _·_⇓_; Natural; zero; succ; pi; both)

private
  module L = OfLevel 0
  variable
    n : ℕ

pattern Arrow a b = TPi a (Clo (b ∙ Nil) (CVar (Succ Zero)))
pattern Baire = Arrow TNat TNat
pattern Endo = Arrow Baire Baire

_∈₀_ : Tree → Tree → Set
x ∈₀ A = Memberᴹ (+ 0) A x x

private
  nat : ∀ i → Natural (numeral i) (numeral i)
  nat zero = zero
  nat (suc i) = succ (nat i)

  readNat : ∀ {x y} → Natural x y → Σ[ i ∈ ℕ ] (x ≡ numeral i) × (y ≡ numeral i)
  readNat zero = 0 , refl , refl
  readNat (succ e) with readNat e
  ... | i , refl , refl = suc i , refl , refl

canonical-numbers : ∀ ℓ {x y} → Memberᴹ ℓ TNat x y → Σ[ i ∈ ℕ ] (x ≡ numeral i) × (y ≡ numeral i)
canonical-numbers ℓ (p , e) = readNat (K.uv p K.nat e)
  where module K = OfLevel (below ℓ)

numeral-member : ∀ (ℓ : ℤ) i → Memberᴹ ℓ TNat (numeral i) (numeral i)
numeral-member ℓ i = K.nat , nat i
  where module K = OfLevel (below ℓ)

private
  number : ∀ {x} → x ∈₀ TNat → Σ[ i ∈ ℕ ] x ≡ numeral i
  number e with canonical-numbers (+ 0) e
  ... | i , same , _ = i , same

module Sequences (ℓ : ℤ) where
  private
    module K = OfLevel (below ℓ)

    baire : K.Ty Baire Baire
    baire = K.binder pi K.nat λ x y e →
      both (numeral 1 , app quote′ quote′ (var-there var-here))
           (numeral 1 , app quote′ quote′ (var-there var-here)) K.nat

  total : ∀ {f} → Memberᴹ ℓ Baire f f → ∀ i → Σ[ v ∈ ℕ ] f · numeral i ⇓ numeral v
  total (p , e) i with K.uv p baire e (numeral i) (numeral i) (nat i)
  ... | u , v , call , _ , eq with readNat eq
  ...   | k , refl , refl = k , call

private
  body : Tree
  body = CApp (CVar Zero) (CVar Zero)

  self : Tree
  self = CLam (CQuote Nil) body

  loop : ∀ {k v} → Evalᵣ k (Clo Nil body ∙ Nil) body v → ⊥
  loop (app var-here var-here next) = loop next

omega : Tree
omega = CApp self self

omega-diverges : ∀ {k r v} → ¬ Evalᵣ k r omega v
omega-diverges (app (lam quote′) (lam quote′) next) = loop next

omega-as-data : omega ∈₀ TTree
omega-as-data = L.tree , refl

omega-is-not-a-sequence : ¬ (omega ∈₀ Baire)
omega-is-not-a-sequence e with Sequences.total (+ 0) e 0
... | _ , _ , app () _ _

private
  v₀ : Tm (suc n)
  v₀ = var (bound zero)
  v₁ : Tm (suc (suc n))
  v₁ = var (bound (suc zero))
  v₂ : Tm (suc (suc (suc n)))
  v₂ = var (bound (suc (suc zero)))
  v₃ : Tm (suc (suc (suc (suc n))))
  v₃ = var (bound (suc (suc (suc zero))))
  v₄ : Tm (suc (suc (suc (suc (suc n)))))
  v₄ = var (bound (suc (suc (suc (suc zero)))))

  member : Tm n → Tm n → Fm n
  member x a = EqMember (+ 0) a x x

  witness : Fm 2
  witness = Ex (And (member v₀ TNat) (Eval v₀ Nil v₂ v₁))

  wk² : Tm n → Tm (suc (suc n))
  wk² x = weaken (weaken x)

  returns : Tm n → Tm n → Tm n → Tm n → Fm n
  returns h f j a =
    Ex (Eval v₀ Nil (CApp (CApp (CQuote (weaken h)) (CQuote (weaken f))) (CQuote (weaken j))) (weaken a))

  prefix : Tm n → Tm n → Tm n → Fm n
  prefix g f b =
    All (All (Imp (member v₁ TNat)
      (Imp (Ex (Eval Zero (weaken (wk² b)) (CVar v₂) v₀))
        (Imp (applies (wk² g) v₁ v₀) (applies (wk² f) v₁ v₀)))))

  fixes : Tm n → Tm n → Tm n → Tm n → Tm n → Fm n
  fixes h f j a b = And (member b TNat)
    (All (Imp (member v₀ Baire) (Imp (prefix v₀ (weaken f) (weaken b))
      (returns (weaken h) v₀ (weaken j) (weaken a)))))

  target : Fm 3
  target = Imp (member v₂ Endo) (Imp (member v₁ Baire) (Imp (member v₀ TNat)
    (Ex (Ex (And (returns v₄ v₃ v₂ v₁) (fixes v₄ v₃ v₂ v₁ v₀))))))

markov-for-evaluation : Fm 0
markov-for-evaluation = All (All (Imp (Imp (Imp witness Bot) Bot) witness))

continuity-with-markov : Fm 0
continuity-with-markov = Imp markov-for-evaluation (All (All (All target)))

Markov : Set₁
Markov = (P : ℕ → Set) → (∀ i → Dec (P i)) → ¬ ¬ (Σ[ i ∈ ℕ ] P i) → Σ[ i ∈ ℕ ] P i

classical-markov : ExcludedMiddle 0ℓ → Markov
classical-markov em P decide possible with em {Σ[ i ∈ ℕ ] P i}
... | yes result = result
... | no never = ⊥-elim (possible never)

private
  atNil : Var 0 → Tree
  atNil (free x) = Nil

  eval-markov : Markov → ⟦ markov-for-evaluation ⟧ atNil
  eval-markov markov c v possible with markov (λ i → Evalᵣ (numeral i) Nil c v)
      (λ i → evaluates? (numeral i) Nil c v) (λ never → possible (refute never))
    where
      refute : ¬ (Σ[ i ∈ ℕ ] Evalᵣ (numeral i) Nil c v)
             → ¬ (Σ[ k ∈ Tree ] (k ∈₀ TNat) × Evalᵣ k Nil c v)
      refute never (k , kn , e) with number kn
      ... | i , refl = never (i , e)
  ... | i , e = numeral i , (L.nat , nat i) , e

sound-with-markov : Markov → ∀ {g p} → (markov-for-evaluation ∷ g) ⊢ p → Valid g p
sound-with-markov markov proof .wherever η hs =
  sound proof .wherever η (eval-markov markov ∷ hs)

consistent-with-markov : Markov → ¬ ((markov-for-evaluation ∷ []) ⊢ Bot)
consistent-with-markov markov proof = sound-with-markov markov proof .wherever atNil []

pattern Empty = TId TTree (atom "A") (atom "B")

vacuous : ∀ t → t ∈₀ (Arrow Empty TNat)
vacuous t = ty , λ { x y (_ , _ , ()) }
  where
    ty : L.Ty (Arrow Empty TNat) (Arrow Empty TNat)
    ty = L.binder pi (L.ident L.tree (inj₂ refl) (inj₂ refl)) λ { x y (_ , _ , ()) }

Agrees : Tree → Tree → ℕ → Set
Agrees g f b = ∀ i → i < b → ∀ v → g · numeral i ⇓ v → f · numeral i ⇓ v

At : Tree → Tree → ℕ → Tree → Set
At h f j a = Σ[ k ∈ Tree ] Evalᵣ k Nil (CApp (CApp (CQuote h) (CQuote f)) (CQuote (numeral j))) a

Fixes : Tree → Tree → ℕ → ℕ → Set
Fixes h f j b = Σ[ a ∈ Tree ] At h f j a × (∀ g → g ∈₀ Baire → Agrees g f b → At h g j a)

private
  before : ∀ {i b x} → Evalᵣ Zero (numeral b) (CVar (numeral i)) x → i < b
  before {zero} {suc b} var-here = s≤s z≤n
  before {suc i} {suc b} (var-there e) = s≤s (before {i} {b} e)

  prefix-proof : ∀ {g f b} → Agrees g f b →
    ∀ i v → i ∈₀ TNat → (Σ[ x ∈ Tree ] Evalᵣ Zero (numeral b) (CVar i) x) → g · i ⇓ v → f · i ⇓ v
  prefix-proof {b = b} agree i v ni (x , place) call with number ni
  ... | k , refl = agree k (before {k} {b} place) v call

coordinates : [] ⊢ continuity-with-markov → Markov → ∀ h f →
              h ∈₀ Endo → f ∈₀ Baire → ∀ j → Σ[ b ∈ ℕ ] Fixes h f j b
coordinates proof markov h f typed totalF j with
    sound proof .wherever atNil [] (eval-markov markov) h f (numeral j) typed totalF (L.nat , nat j)
... | a , limit , atF , isNat , works with number isNat
...   | b , refl = b , a , atF , λ g totalG agree → works g totalG (prefix-proof agree)

prefixes : [] ⊢ continuity-with-markov → Markov → ∀ h f →
           h ∈₀ Endo → f ∈₀ Baire → ∀ k → Σ[ b ∈ ℕ ] (∀ j → j < k → Fixes h f j b)
prefixes proof markov h f typed totalF zero = 0 , λ j ()
prefixes proof markov h f typed totalF (suc k) with
    prefixes proof markov h f typed totalF k | coordinates proof markov h f typed totalF k
... | l , earlier | r , a , run , last = l ⊔ r , step
  where
    step : ∀ j → j < suc k → Fixes h f j (l ⊔ r)
    step j (s≤s le) with j ≟ k
    ... | yes refl = a , run , λ g tg agree → last g tg (λ i lt → agree i (≤-trans lt (m≤n⊔m l r)))
    ... | no ne with earlier j (≤∧≢⇒< le ne)
    ...   | v , original , atJ =
      v , original , λ g tg agree → atJ g tg (λ i lt → agree i (≤-trans lt (m≤m⊔n l r)))
