{-# OPTIONS --safe #-}

-- Every ordinal 0 < α < Γ₀ as a presentation with a normal form. The Veblen
-- normal forms of Ordinals/Veblen are an order of exponents for
-- EpsilonExponents. In Veblen normal form α is a sum of terms φ(a, b), and in
-- Cantor normal form the sum of the ω^e with e = b when a = 0 and e = φ(a, b)
-- otherwise, an ε-number; these exponents do not increase, and α is
-- presented as in Epsilon by the stack of them, the last summand on top.
module Shared.Difference.Levels.EpsilonVeblen where

open import Shared.Ordinals.Veblen as V using
  (T; 𝟎; φ⟨_,_⟩+_; φ⟨_,_⟩; _<ᵛ_; _≤ᵛ_; _<ᵛ?_; Normal; φ⟨_,_⟩+_[_,_]; Unfixed; lead; normal?;
   zero<; head<; tail<; arg<; arg≡; fst<; snd<)
open import Shared.Difference.Levels.EpsilonExponents using (Exponents; module Over)
open import Shared.Difference.Levels.Powers using (Kind; one; power; pairCode; paired)
open import Shared.Difference.Levels.Presentation using (Presentation)
open import Shared.Difference.Levels.CnfBlock using (diagBound)
open import Shared.Difference.Omega.Programs using (diagonal)
import Shared.Difference.Levels.Form as Form
import Shared.Difference.Levels.TreeSwitching as TS
import Shared.Difference.Levels.PXSwitching as PS
open import Data.Bool.Properties using (T-irrelevant)
open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.Nat as ℕ using (ℕ; zero; suc; s≤s)
open import Data.Nat.Properties using (≤-<-trans; ≤-trans; m≤m+n; m≤n+m; ≤-refl)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (True; toWitness; fromWitness)
open import Relation.Nullary.Decidable.Core using (T?)

-- The terms in normal form.
X : Set
X = Σ T λ t → True (normal? t)

xEq : ∀ {x y : X} → proj₁ x ≡ proj₁ y → x ≡ y
xEq {t , v} {.t , w} refl = cong (t ,_) (T-irrelevant v w)

-- Codes of terms, decoded with the code as fuel.
encT : T → ℕ
encT 𝟎 = 0
encT (φ⟨ a , b ⟩+ c) = suc (pairCode (encT a) (pairCode (encT b) (encT c)))

decT : ℕ → ℕ → T
decT zero _ = 𝟎
decT (suc f) zero = 𝟎
decT (suc f) (suc c) =
  φ⟨ decT f (proj₁ (diagonal c)) , decT f (proj₁ (diagonal (proj₂ (diagonal c)))) ⟩+
    decT f (proj₂ (diagonal (proj₂ (diagonal c))))

private
  pairedFirst : ∀ a b → a ℕ.≤ pairCode a b
  pairedFirst a b = subst (λ q → proj₁ q ℕ.≤ pairCode a b) (paired a b)
    (≤-trans (m≤m+n _ _) (diagBound (pairCode a b)))

  pairedSecond : ∀ a b → b ℕ.≤ pairCode a b
  pairedSecond a b = subst (λ q → proj₂ q ℕ.≤ pairCode a b) (paired a b)
    (≤-trans (m≤n+m _ (proj₁ (diagonal (pairCode a b)))) (diagBound (pairCode a b)))

decT-encT : ∀ t f → encT t ℕ.< f → decT f (encT t) ≡ t
decT-encT 𝟎 (suc f) _ = refl
decT-encT (φ⟨ a , b ⟩+ c) (suc f) (s≤s lt) = node (pairedSecond (encT a) (pairCode (encT b) (encT c)))
  where
    node : pairCode (encT b) (encT c) ℕ.≤ pairCode (encT a) (pairCode (encT b) (encT c)) →
      decT (suc f) (encT (φ⟨ a , b ⟩+ c)) ≡ φ⟨ a , b ⟩+ c
    node r≤
      rewrite paired (encT a) (pairCode (encT b) (encT c)) | paired (encT b) (encT c)
            | decT-encT a f (≤-<-trans (pairedFirst (encT a) (pairCode (encT b) (encT c))) lt)
            | decT-encT b f (≤-<-trans (≤-trans (pairedFirst (encT b) (encT c)) r≤) lt)
            | decT-encT c f (≤-<-trans (≤-trans (pairedSecond (encT b) (encT c)) r≤) lt) = refl

-- Normal terms as an order of exponents.
private
  _≺_ : X → X → Set
  x ≺ y = True (proj₁ x <ᵛ? proj₁ y)

  belowNothing : ∀ {t} → ¬ t <ᵛ 𝟎
  belowNothing ()

  compareX : ∀ x y → x ≺ y ⊎ x ≡ y ⊎ y ≺ x
  compareX (s , v) (t , w) with V.compare (toWitness v) (toWitness w)
  ... | V.less p = inj₁ (fromWitness p)
  ... | V.same refl = inj₂ (inj₁ (xEq refl))
  ... | V.more p = inj₂ (inj₂ (fromWitness p))

  accessibleX : ∀ x → Acc _≺_ x
  accessibleX (t , w) = up w (V.wf V.⟨ t ∣ toWitness w ⟩)
    where
      up : ∀ {t} (w : True (normal? t)) → Acc V._<_ V.⟨ t ∣ toWitness w ⟩ → Acc _≺_ (t , w)
      up w (acc r) = acc λ { {u , w′} p → up w′ (r (V.lt (toWitness p))) }

  checkT : T → X
  checkT t with normal? t
  ... | yes n = t , fromWitness n
  ... | no _ = 𝟎 , tt

  checkFirst : ∀ t → Normal t → proj₁ (checkT t) ≡ t
  checkFirst t n with normal? t
  ... | yes _ = refl
  ... | no ¬n = ⊥-elim (¬n n)

  decodeX : ℕ → X
  decodeX c = checkT (decT (suc c) c)

  decodedX : ∀ x → decodeX (encT (proj₁ x)) ≡ x
  decodedX (t , w) =
    xEq (trans (cong (λ s → proj₁ (checkT s)) (decT-encT t (suc (encT t)) ≤-refl)) (checkFirst t (toWitness w)))

veblen : Exponents
veblen = record
  { X = X
  ; _≺_ = _≺_
  ; _≺?_ = λ x y → T? _
  ; unique = T-irrelevant
  ; irreflexive = λ {x} p → V.<ᵛ-irrefl (proj₁ x) (toWitness p)
  ; transitive = λ p q → fromWitness (V.<ᵛ-trans (toWitness p) (toWitness q))
  ; compare = compareX
  ; accessible = accessibleX
  ; nought = 𝟎 , tt
  ; least = λ x p → belowNothing (toWitness p)
  ; encode = λ x → encT (proj₁ x)
  ; decode = decodeX
  ; decoded = decodedX
  }

module Ex = Over veblen

kindOf : X → Kind
kindOf (𝟎 , _) = one
kindOf (φ⟨ a , b ⟩+ c , w) = power (Ex.Block.block (φ⟨ a , b ⟩+ c , w))

open import Shared.Difference.Levels.Stacks kindOf public

-- The exponents from the top: each at most the next.
Sorted : List X → Set
Sorted [] = ⊤
Sorted (e ∷ []) = ⊤
Sorted (e ∷ e′ ∷ L) = e Ex.≼ e′ × Sorted (e′ ∷ L)

fine : ∀ {L} → Sorted L → Fine L
fine {[]} _ = tt
fine {e ∷ []} _ = tt
fine {e ∷ e′ ∷ L} (le , sorted) = up e e′ le , fine sorted
  where
    up : ∀ e e′ → e Ex.≼ e′ → Powered (kindOf e) → Powered (kindOf e′)
    up (φ⟨ _ , _ ⟩+ _ , _) (φ⟨ _ , _ ⟩+ _ , _) _ _ = tt
    up (φ⟨ a , b ⟩+ c , _) (𝟎 , _) (inj₁ p) _ = ⊥-elim (belowNothing (toWitness {a? = φ⟨ a , b ⟩+ c <ᵛ? 𝟎} p))
    up (φ⟨ _ , _ ⟩+ _ , _) (𝟎 , _) (inj₂ ()) _
    up (𝟎 , _) _ _ ()

-- The exponent of a term φ(a, b): b when a = 0, the term itself otherwise.
expOf : ∀ {a b} → Normal a → Normal b → Unfixed a b → X
expOf {b = b} 𝟎 nb u = b , fromWitness nb
expOf {a} {b} na@(φ⟨ _ , _ ⟩+ _ [ _ , _ ]) nb u = φ⟨ a , b ⟩ , fromWitness (φ⟨ na , nb ⟩+ 𝟎 [ u , inj₁ zero< ])

leadExp : ∀ {c} → Normal c → X
leadExp 𝟎 = 𝟎 , tt
leadExp (φ⟨ na , nb ⟩+ _ [ u , _ ]) = expOf na nb u

private
  zeroZero : ∀ {b₂ b v w} → φ⟨ 𝟎 , b₂ ⟩ ≤ᵛ φ⟨ 𝟎 , b ⟩ → Ex._≼_ (b₂ , v) (b , w)
  zeroZero (inj₂ refl) = inj₂ (xEq refl)
  zeroZero (inj₁ (head< (arg< q))) = inj₁ (fromWitness (V.<ᵛ-trans (V.<φ-snd _) q))
  zeroZero (inj₁ (head< arg≡)) = inj₁ (fromWitness (V.<φ-snd _))
  zeroZero (inj₁ (head< (fst< () _)))
  zeroZero (inj₁ (head< (snd< q))) = inj₁ (fromWitness q)
  zeroZero (inj₁ (tail< ()))

  upZero : ∀ {a₁ b₁ c₁ b₂ b v w} → φ⟨ φ⟨ a₁ , b₁ ⟩+ c₁ , b₂ ⟩ ≤ᵛ φ⟨ 𝟎 , b ⟩ →
    Ex._≼_ (φ⟨ φ⟨ a₁ , b₁ ⟩+ c₁ , b₂ ⟩ , v) (b , w)
  upZero (inj₂ ())
  upZero (inj₁ (head< (arg< q))) = inj₁ (fromWitness q)
  upZero (inj₁ (head< arg≡)) = inj₂ (xEq refl)
  upZero (inj₁ (head< (fst< () _)))

  both : ∀ {s t v w} → s ≤ᵛ t → Ex._≼_ (s , v) (t , w)
  both (inj₁ p) = inj₁ (fromWitness p)
  both (inj₂ refl) = inj₂ (xEq refl)

-- Summands that do not increase have exponents that do not increase.
expMono : ∀ {c a b} (nc : Normal c) (na : Normal a) (nb : Normal b) (u : Unfixed a b) →
  lead c ≤ᵛ φ⟨ a , b ⟩ → leadExp nc Ex.≼ expOf na nb u
expMono 𝟎 na nb u _ = Ex.noughtFirst _
expMono (φ⟨ 𝟎 , _ ⟩+ _ [ _ , _ ]) 𝟎 nb u l = zeroZero l
expMono (φ⟨ 𝟎 , _ ⟩+ _ [ _ , _ ]) (φ⟨ _ , _ ⟩+ _ [ _ , _ ]) nb u l =
  inj₁ (fromWitness (V.<ᵛ-≤ᵛ (V.<φ-snd _) l))
expMono (φ⟨ φ⟨ _ , _ ⟩+ _ [ _ , _ ] , _ ⟩+ _ [ _ , _ ]) 𝟎 nb u l = upZero l
expMono (φ⟨ φ⟨ _ , _ ⟩+ _ [ _ , _ ] , _ ⟩+ _ [ _ , _ ]) (φ⟨ _ , _ ⟩+ _ [ _ , _ ]) nb u l = both l

-- The exponents of a normal form pushed onto a stack, the last summand on top.
pushed : ∀ {c} → Normal c → X → List X → List X
pushed 𝟎 h L = h ∷ L
pushed (φ⟨ na , nb ⟩+ nc [ u , _ ]) h L = pushed nc (expOf na nb u) (h ∷ L)

stackOf : ∀ {c} (n : Normal c) h L → Stack (h ∷ L) → Stack (pushed n h L)
stackOf 𝟎 h L s = s
stackOf (φ⟨ na , nb ⟩+ nc [ u , _ ]) h L s = stackOf nc (expOf na nb u) (h ∷ L) (over (expOf na nb u) s)

sortedOf : ∀ {c} (n : Normal c) h L → Sorted (h ∷ L) → leadExp n Ex.≼ h → Sorted (pushed n h L)
sortedOf 𝟎 h L s _ = s
sortedOf (φ⟨ na , nb ⟩+ nc [ u , l ]) h L s le = sortedOf nc (expOf na nb u) (h ∷ L) (le , s) (expMono nc na nb u l)

exponents : ∀ {a b c} → Normal (φ⟨ a , b ⟩+ c) → List X
exponents (φ⟨ na , nb ⟩+ nc [ u , _ ]) = pushed nc (expOf na nb u) []

stack : ∀ {a b c} (n : Normal (φ⟨ a , b ⟩+ c)) → Stack (exponents n)
stack (φ⟨ na , nb ⟩+ nc [ u , _ ]) = stackOf nc (expOf na nb u) [] (bottom (expOf na nb u))

sorted : ∀ {a b c} (n : Normal (φ⟨ a , b ⟩+ c)) → Sorted (exponents n)
sorted (φ⟨ na , nb ⟩+ nc [ u , l ]) = sortedOf nc (expOf na nb u) [] tt (expMono nc na nb u l)

-- The ordinal of a nonzero Veblen normal form as a presentation, with its normal form.
presentation : ∀ {a b c} → Normal (φ⟨ a , b ⟩+ c) → Presentation
presentation n = stacked (stack n) (fine (sorted n))

normal : ∀ {a b c} (n : Normal (φ⟨ a , b ⟩+ c)) → Form.Normal (presentation n)
normal n = normalForm (stack n) (fine (sorted n))

-- Given programs comparing codes and giving slots, the classes are related as at ω.
module WithTrees {a b c} (n : Normal (φ⟨ a , b ⟩+ c)) (C : TS.Computed (presentation n) slot) =
  TS.Classes (presentation n) (normal n) C

module WithPX {a b c} (n : Normal (φ⟨ a , b ⟩+ c)) (C : PS.Computed (presentation n) slot) =
  PS.Classes (presentation n) (normal n) C
