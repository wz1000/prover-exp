{-# OPTIONS --safe #-}

-- The orders of the language's ordinal theorems, laid along the ordinals
-- their comments name.
--
-- An order given by programs (m, l) is laid along the ordinals below β
-- (OrderedAs) when the trees m accepts are read one to one onto the
-- ordinals below β, with l the order of what they are read as: then it is
-- a well-order of order type β. So laid are the notations of ordinals.px
-- along ε₀; the numbers (isNumber, numberBelow) along ω, and those below k
-- along k; the terms of phi.px over these along φ(ε₀, 0), φ(ω, 0) and
-- φ(k, 0); and the towers of towers.px (phiTowerOf) of every height n,
-- over the notations below ε₀ along γₙ and over the numbers along δₙ,
-- where γ₀ = ε₀ (GammaZero), δ₀ = ω, and each next one is φ of the one
-- before and 0.
module Shared.Denotation.DenoteTowers where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc; s≤s) renaming (_<_ to _<ⁿ_)
open import Data.Nat.Properties using (<-cmp; ≤∧≢⇒<; n<1+n; m<n⇒m<1+n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Induction.WellFounded using (Acc; acc; WellFounded)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)

import Shared.Ordinals.Cantor as C
open import Shared.Denotation.DenoteCantor as DenoteCantor using (precedes; isOrdinal; cantor; tree; cantor-tree; tree-cantor)
open import Shared.Denotation.DenoteCantor as DenoteCantor using (precedes-sound; precedes-complete; ordinal-normal; normal-ordinal)
open import Shared.Denotation.DenoteLists as DenoteLists
open import Shared.Denotation.DenoteVeblen as DenoteVeblen using (module Programs; Reading; Exactly; terms; exactly)
open import Shared.Ordinals.GammaZero as GammaZero using (γ)
open import Shared.Kernel.Syntax as Syntax using (Tree; atom; _∙_; Zero; numeral)
open import Shared.Ordinals.Veblen as Veblen
  using ( T; 𝟎; φ⟨_,_⟩+_; φ⟨_,_⟩; _<ᵛ_; zero<; head<; tail<; arg<; fst<; snd<; _≤ᵛ_; heads; ≺-trans
        ; <ᵛ-irrefl; <ᵛ-asym; Normal; φ⟨_,_⟩+_[_,_]; lead; O; ⟨_∣_⟩; term; _<_; lt; _≈_; wf)
import Shared.Ordinals.Veblen as V
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic using (φ; 𝟘; ω; ε₀)
open import Shared.Ordinals.VeblenCantor as VeblenCantor
  using (fromCnf; fromCnf-mono; fromCnf-reflect; fromCnf-injective; fromCnf-normal; fromCnf-below; fromCnf-onto)

-- Laid along the ordinals below β.

record Member (m : Tree → Bool) : Set where
  constructor member
  field
    written : Tree
    accepted : m written ≡ true

open Member public

record OrderedAs (m : Tree → Bool) (l : Tree → Tree → Bool) (β : O) : Set where
  field
    ⟦_⟧ : Member m → O
    below : ∀ s → ⟦ s ⟧ < β
    keeps : ∀ {s t} → l (written s) (written t) ≡ true → ⟦ s ⟧ < ⟦ t ⟧
    reflects : ∀ {s t} → ⟦ s ⟧ < ⟦ t ⟧ → l (written s) (written t) ≡ true
    one-to-one : ∀ {s t} → ⟦ s ⟧ ≈ ⟦ t ⟧ → written s ≡ written t
    onto : ∀ α → α < β → Σ (Member m) λ s → ⟦ s ⟧ ≈ α

ordered : ∀ {m l} (r : Reading m l) {β} → Exactly r (term β) → OrderedAs m l β
ordered {m} {l} r {β} e = record
  { ⟦_⟧ = ⟦_⟧
  ; below = λ s → lt (bounded (accepted s))
  ; keeps = λ {s} {t} p → lt (keeps (accepted s) (accepted t) p)
  ; reflects = λ {s} {t} (lt p) → reflects (accepted s) (accepted t) p
  ; one-to-one = λ {s} {t} q → injective (accepted s) (accepted t) q
  ; onto = λ α (lt p) → reached α (onto (O.normal α) p)
  }
  where
    open Reading r
    open Exactly e
    ⟦_⟧ : Member m → O
    ⟦ s ⟧ = ⟨ read (written s) ∣ normal (accepted s) ⟩
    reached : ∀ α → Σ Tree (λ a → m a ≡ true × read a ≡ term α) → Σ (Member m) λ s → ⟦ s ⟧ ≈ α
    reached α (a , ma , q) = member a ma , q

module _ {m l β} (o : OrderedAs m l β) where
  open OrderedAs o

  -- Such an order is well-founded, and linear.

  wellFounded : WellFounded (λ s t → l (written s) (written t) ≡ true)
  wellFounded s = down s (wf ⟦ s ⟧)
    where
      down : ∀ s → Acc _<_ ⟦ s ⟧ → Acc (λ s t → l (written s) (written t) ≡ true) s
      down s (acc r) = acc λ {t} p → down t (r (keeps p))

  linear : ∀ s t → l (written s) (written t) ≡ true ⊎ (written s ≡ written t ⊎ l (written t) (written s) ≡ true)
  linear s t with V.trichotomous ⟦ s ⟧ ⟦ t ⟧
  ... | tri< p _ _ = inj₁ (reflects p)
  ... | tri≈ _ q _ = inj₂ (inj₁ (one-to-one q))
  ... | tri> _ _ p = inj₂ (inj₂ (reflects p))

-- The notations below ε₀, read through their Cantor normal forms.

epsilon : Reading isOrdinal precedes
epsilon = record
  { read = λ a → fromCnf (cantor a)
  ; normal = λ {a} e → fromCnf-normal (ordinal-normal a e)
  ; injective = λ {a} {b} ea eb q →
      trans (sym (tree-cantor a ea)) (trans (cong tree (fromCnf-injective q)) (tree-cantor b eb))
  ; keeps = λ {a} {b} _ _ e → fromCnf-mono (precedes-sound a b e)
  ; reflects = λ {a} {b} ea eb p →
      subst₂ (λ x y → precedes x y ≡ true) (tree-cantor a ea) (tree-cantor b eb)
        (precedes-complete (fromCnf-reflect p))
  }

epsilon-exactly : Exactly epsilon (term ε₀)
epsilon-exactly = record
  { bounded = λ {a} _ → fromCnf-below (cantor a)
  ; onto = λ n p → reached (fromCnf-onto n p)
  }
  where
    reached : ∀ {y} → Σ C.Cnf (λ a → C.Normal a × fromCnf a ≡ y) →
              Σ Tree λ a → isOrdinal a ≡ true × fromCnf (cantor a) ≡ y
    reached (a , n , q) = tree a , normal-ordinal n , trans (cong fromCnf (cantor-tree a)) q

-- The numbers.

-- self/formula.px
--
-- def rec isNumber = fun n -> case n of { 0 -> True ; S :: k -> isNumber k ; _ -> False }
isNumber : Tree → Bool
isNumber (atom s) = atom s == Zero
isNumber (s ∙ k) = if s == atom "S" then isNumber k else false

-- theories/Shared/Ordinals/sums.px
--
-- def rec numberBelow = fun a b ->
--   case b of { S :: k -> (if a == k then True else numberBelow a k) ; _ -> False }
numberBelow : Tree → Tree → Bool
numberBelow a (atom _) = false
numberBelow a (s ∙ k) = if s == atom "S" then (if a == k then true else numberBelow a k) else false

-- theories/Shared/Ordinals/phiinduction.px
--
-- notation numbersBelow(k) := Clo [k] code[g, k](both (isNumber g) (numberBelow g k))
numbersBelow : Tree → Tree → Bool
numbersBelow k g = both (isNumber g) (numberBelow g k)

finᵛ : ℕ → T
finᵛ zero = 𝟎
finᵛ (suc n) = φ⟨ 𝟎 , 𝟎 ⟩+ finᵛ n

count : Tree → ℕ
count (atom _) = zero
count (_ ∙ k) = suc (count k)

ωᵛ : T
ωᵛ = φ⟨ 𝟎 , φ⟨ 𝟎 , 𝟎 ⟩ ⟩

numeral-count : ∀ t → isNumber t ≡ true → t ≡ numeral (count t)
numeral-count (atom s) e = same {atom s} {Zero} e
numeral-count (s ∙ k) e with decide (s == atom "S")
... | inj₁ q = cong₂ _∙_ (same {s} {atom "S"} q) (numeral-count k (if-true q e))
... | inj₂ q with () ← if-false q e

count-numeral : ∀ n → count (numeral n) ≡ n
count-numeral zero = refl
count-numeral (suc n) = cong suc (count-numeral n)

numeral-number : ∀ n → isNumber (numeral n) ≡ true
numeral-number zero = self Zero
numeral-number (suc n) = numeral-number n

below-numeral : ∀ i j → numberBelow (numeral i) (numeral j) ≡ true → i <ⁿ j
below-numeral i zero ()
below-numeral i (suc j) e with decide (numeral i == numeral j)
... | inj₁ q = subst (_<ⁿ suc j) (sym (numeral-injective (same q))) (n<1+n j)
  where
    numeral-injective : numeral i ≡ numeral j → i ≡ j
    numeral-injective q = trans (sym (count-numeral i)) (trans (cong count q) (count-numeral j))
... | inj₂ q = m<n⇒m<1+n (below-numeral i j (if-false q e))

numeral-below : ∀ {i j} → i <ⁿ j → numberBelow (numeral i) (numeral j) ≡ true
numeral-below {i} {suc j} (s≤s i≤j) with decide (numeral i == numeral j)
... | inj₁ q = by-then q refl
... | inj₂ q = by-else q (numeral-below (≤∧≢⇒< i≤j differs))
  where
    differs : i ≢ j
    differs refl = true≢false (trans (sym (self (numeral i))) q)

finᵛ-normal : ∀ n → Normal (finᵛ n)
finᵛ-normal zero = V.𝟎
finᵛ-normal (suc n) = φ⟨ V.𝟎 , V.𝟎 ⟩+ finᵛ-normal n [ V.zero , lead-one n ]
  where
    lead-one : ∀ n → lead (finᵛ n) ≤ᵛ φ⟨ 𝟎 , 𝟎 ⟩
    lead-one zero = inj₁ zero<
    lead-one (suc n) = inj₂ refl

finᵛ-mono : ∀ {i j} → i <ⁿ j → finᵛ i <ᵛ finᵛ j
finᵛ-mono {zero} {suc j} _ = zero<
finᵛ-mono {suc i} {suc j} (s≤s p) = tail< (finᵛ-mono p)

finᵛ-reflect : ∀ {i j} → finᵛ i <ᵛ finᵛ j → i <ⁿ j
finᵛ-reflect {i} {j} p with <-cmp i j
... | tri< q _ _ = q
... | tri≈ _ refl _ = ⊥-elim (<ᵛ-irrefl _ p)
... | tri> _ _ q = ⊥-elim (<ᵛ-asym p (finᵛ-mono q))

finᵛ-injective : ∀ {i j} → finᵛ i ≡ finᵛ j → i ≡ j
finᵛ-injective {zero} {zero} _ = refl
finᵛ-injective {suc i} {suc j} q = cong suc (finᵛ-injective (cong rest q))
  where
    rest : T → T
    rest 𝟎 = 𝟎
    rest (φ⟨ _ , _ ⟩+ c) = c

finᵛ<ω : ∀ n → finᵛ n <ᵛ ωᵛ
finᵛ<ω zero = zero<
finᵛ<ω (suc n) = head< (snd< zero<)

below-one : ∀ {b} → b <ᵛ φ⟨ 𝟎 , 𝟎 ⟩ → b ≡ 𝟎
below-one zero< = refl
below-one (head< (arg< ()))
below-one (head< (fst< () _))
below-one (head< (snd< ()))
below-one (tail< ())

one-below : ∀ {a b c} → φ⟨ a , b ⟩+ c <ᵛ ωᵛ → (a ≡ 𝟎) × (b ≡ 𝟎)
one-below (head< (arg< p)) with below-one p
... | ()
one-below (head< V.arg≡) = refl , refl
one-below (head< (fst< () _))
one-below (head< (snd< p)) = refl , below-one p
one-below (tail< ())

rest-ω : ∀ c → lead c ≤ᵛ φ⟨ 𝟎 , 𝟎 ⟩ → c <ᵛ ωᵛ
rest-ω 𝟎 _ = zero<
rest-ω (φ⟨ _ , _ ⟩+ _) (inj₁ p) = head< (≺-trans (heads p) (snd< zero<))
rest-ω (φ⟨ _ , _ ⟩+ _) (inj₂ refl) = head< (snd< zero<)

fin-onto : ∀ {y} → Normal y → y <ᵛ ωᵛ → Σ ℕ λ n → finᵛ n ≡ y
fin-onto V.𝟎 _ = zero , refl
fin-onto (φ⟨ _ , _ ⟩+ nc [ _ , le ]) p with one-below p
... | refl , refl with fin-onto nc (rest-ω _ le)
...   | n , refl = suc n , refl

numbers : Reading isNumber numberBelow
numbers = record
  { read = λ a → finᵛ (count a)
  ; normal = λ {a} _ → finᵛ-normal (count a)
  ; injective = λ {a} {b} ea eb q →
      trans (numeral-count a ea) (trans (cong numeral (finᵛ-injective q)) (sym (numeral-count b eb)))
  ; keeps = λ {a} {b} ea eb e →
      finᵛ-mono (below-numeral (count a) (count b)
        (subst₂ (λ x y → numberBelow x y ≡ true) (numeral-count a ea) (numeral-count b eb) e))
  ; reflects = λ {a} {b} ea eb p →
      subst₂ (λ x y → numberBelow x y ≡ true) (sym (numeral-count a ea)) (sym (numeral-count b eb))
        (numeral-below (finᵛ-reflect p))
  }

numbers-exactly : Exactly numbers ωᵛ
numbers-exactly = record
  { bounded = λ {a} _ → finᵛ<ω (count a)
  ; onto = λ n p → reached (fin-onto n p)
  }
  where
    reached : ∀ {y} → Σ ℕ (λ n → finᵛ n ≡ y) → Σ Tree λ a → isNumber a ≡ true × finᵛ (count a) ≡ y
    reached (n , q) = numeral n , numeral-number n , trans (cong finᵛ (count-numeral n)) q

-- The numbers below k.

numbers-below : ∀ k → Reading (numbersBelow (numeral k)) numberBelow
numbers-below k = record
  { read = read
  ; normal = λ e → normal (number e)
  ; injective = λ ea eb → injective (number ea) (number eb)
  ; keeps = λ ea eb → keeps (number ea) (number eb)
  ; reflects = λ ea eb → reflects (number ea) (number eb)
  }
  where
    open Reading numbers
    number : ∀ {a} → numbersBelow (numeral k) a ≡ true → isNumber a ≡ true
    number {a} e = proj₁ (both-true (isNumber a) e)

numbers-below-exactly : ∀ k → Exactly (numbers-below k) (finᵛ k)
numbers-below-exactly k = record
  { bounded = λ {a} e → bounded a e
  ; onto = λ n p → reached (fin-onto n (V.<ᵛ-trans p (finᵛ<ω k))) p
  }
  where
    bounded : ∀ a → numbersBelow (numeral k) a ≡ true → finᵛ (count a) <ᵛ finᵛ k
    bounded a e with both-true (isNumber a) e
    ... | ea , eb = finᵛ-mono (below-numeral (count a) k
                      (subst (λ x → numberBelow x (numeral k) ≡ true) (numeral-count a ea) eb))
    reached : ∀ {y} → Σ ℕ (λ n → finᵛ n ≡ y) → y <ᵛ finᵛ k →
              Σ Tree λ a → numbersBelow (numeral k) a ≡ true × finᵛ (count a) ≡ y
    reached (n , refl) p =
      numeral n , both-intro (numeral-number n) (numeral-below (finᵛ-reflect p)) ,
      cong finᵛ (count-numeral n)

-- The towers.

-- theories/Shared/Ordinals/towers.px
--
-- def rec phiTowerOf = fun o n ->
--   case n of
--     { S :: k ->
--         (case phiTowerOf o k of
--           { [m, l] -> [listsOfIn (phiMemberIn m l) (phiOrdIn m l), lexOfIn (phiOrdIn m l)]
--           ; _ -> o
--           })
--     ; _ -> o
--     }
--
-- An order [m, l] is a pair of functions here, and the height, a list of n
-- atoms S, the number n.
Order : Set
Order = (Tree → Bool) × (Tree → Tree → Bool)

phiTowerOf : Order → ℕ → Order
phiTowerOf o zero = o
phiTowerOf o (suc k) = Programs.phiTerms m l , Programs.phiTermOrder m l
  where
    m = proj₁ (phiTowerOf o k)
    l = proj₂ (phiTowerOf o k)

Tower : Order → ℕ → O → Set
Tower o n β = OrderedAs (proj₁ (phiTowerOf o n)) (proj₂ (phiTowerOf o n)) β

tower-reading : ∀ {m l} → Reading m l → ∀ n →
                Reading (proj₁ (phiTowerOf (m , l) n)) (proj₂ (phiTowerOf (m , l) n))
tower-reading r zero = r
tower-reading r (suc n) = terms (tower-reading r n)

-- The ordinals named.

δ : ℕ → O
δ zero = ω
δ (suc n) = φ (δ n) 𝟘

finite : ℕ → O
finite k = ⟨ finᵛ k ∣ finᵛ-normal k ⟩

-- The notations below ε₀, along ε₀ (ordinals.px).
epsilon-zero : OrderedAs isOrdinal precedes ε₀
epsilon-zero = ordered epsilon epsilon-exactly

-- The terms over them, along φ(ε₀, 0): the order of
-- transfinite_induction_up_to_phi_epsilon_zero_zero (phihigh.px).
phi-epsilon-zero-zero :
  OrderedAs (Programs.phiTerms isOrdinal precedes) (Programs.phiTermOrder isOrdinal precedes) (φ ε₀ 𝟘)
phi-epsilon-zero-zero = ordered (terms epsilon) (exactly epsilon-exactly)

-- The tower of every height n over them, along γₙ (towers.px).
epsilon-tower : ∀ n → Tower (isOrdinal , precedes) n (γ n)
epsilon-tower n = ordered (tower-reading epsilon n) (up n)
  where
    up : ∀ n → Exactly (tower-reading epsilon n) (term (γ n))
    up zero = epsilon-exactly
    up (suc n) = exactly (up n)

-- The numbers, along ω.
omega : OrderedAs isNumber numberBelow ω
omega = ordered numbers numbers-exactly

-- The terms over them, along φ(ω, 0): the order of
-- transfinite_induction_up_to_phi_omega_zero (phiinduction.px).
phi-omega-zero :
  OrderedAs (Programs.phiTerms isNumber numberBelow) (Programs.phiTermOrder isNumber numberBelow) (φ ω 𝟘)
phi-omega-zero = ordered (terms numbers) (exactly numbers-exactly)

-- The tower of every height n over them, along δₙ (towers.px).
omega-tower : ∀ n → Tower (isNumber , numberBelow) n (δ n)
omega-tower n = ordered (tower-reading numbers n) (up n)
  where
    up : ∀ n → Exactly (tower-reading numbers n) (term (δ n))
    up zero = numbers-exactly
    up (suc n) = exactly (up n)

-- The numbers below k, along k, and the terms over them along φ(k, 0):
-- the orders of transfinite_induction_up_to_phi_of_every_number
-- (phiinduction.px).
below-k : ∀ k → OrderedAs (numbersBelow (numeral k)) numberBelow (finite k)
below-k k = ordered (numbers-below k) (numbers-below-exactly k)

phi-k-zero : ∀ k →
  OrderedAs (Programs.phiTerms (numbersBelow (numeral k)) numberBelow)
            (Programs.phiTermOrder (numbersBelow (numeral k)) numberBelow)
            (φ (finite k) 𝟘)
phi-k-zero k = ordered (terms (numbers-below k)) (exactly (numbers-below-exactly k))
