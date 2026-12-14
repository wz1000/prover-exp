{-# OPTIONS --safe #-}

-- The sum of theories/Shared/Ordinals/sums.px along the ladder, read as the ordinals
-- below ε_ω.
--
-- sumIn and sumBelow are transcribed over a program that gives each
-- number an order, and epsilonLadder (ladder.px) as such a program on the
-- trees. A member n :: t of the sum of the rungs is read as the sum of the
-- rungs before the n-th, ε_(n-1) (0 for n = 0), plus t read in the n-th
-- rung. That reads the sum one to one onto the ordinals below ε_ω, the
-- order being kept and reflected (`epsilon-omega`): the order of
-- transfinite_induction_up_to_epsilon_omega.
module Shared.Denotation.DenoteSums where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc; s≤s) renaming (_<_ to _<ⁿ_)
open import Data.Nat.Properties using (n<1+n; <-cmp; m≤n⇒m<n∨m≡n)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (yes; no)

open import Shared.Denotation.DenoteCantor as DenoteCantor using (isOrdinal; precedes)
open import Shared.Denotation.DenoteEpsilon as DenoteEpsilon using (nextEpsilon; epsilonLadder; εᵛ; ε; ladder-reading; εᵛ-normal)
open import Shared.Denotation.DenoteLists as DenoteLists
open import Shared.Denotation.DenoteTowers as DenoteTowers
  using (Order; OrderedAs; ordered; isNumber; numberBelow; count; finᵛ-mono; finᵛ<ω; fin-onto; below-one
        ; numeral-count; count-numeral; numeral-number; below-numeral; numeral-below; ωᵛ)
open import Shared.Denotation.DenoteVeblen as DenoteVeblen using (Reading; Exactly)
open import Shared.Kernel.Syntax as Syntax using (Tree; atom; _∙_; numeral)
open import Shared.Ordinals.Veblen as Veblen
  using ( T; 𝟎; φ⟨_,_⟩+_; φ⟨_,_⟩; _<ᵛ_; zero<; head<; tail<; arg<; fst<; snd<; _≤ᵛ_; _<ᵛ?_
        ; heads; ≺-trans; <ᵛ-trans; <ᵛ-≤ᵛ; <ᵛ-irrefl; <ᵛ-asym; Normal; φ⟨_,_⟩+_[_,_]; O; term)
import Shared.Ordinals.Veblen as V
open import Shared.Ordinals.VeblenArithmetic as VeblenArithmetic using (_⊕ᵛ_; ⊕-mono; ≤⊕ᵛ; ⊕-normal; ⊕-below; φ; 𝟙; ω)
open import Shared.ProofTheory.VeblenElimination as VeblenElimination using (minus; ⊕-cancel)

-- theories/Shared/Ordinals/sums.px
--
-- def sumIn = fun orders x ->
--   case x of
--     { n :: t -> (case orders n of { [m, l] -> both (isNumber n) (m t) ; _ -> False })
--     ; _ -> False
--     }
--
-- An order [m, l] is a pair of functions here, which orders n always is.
sumIn : (Tree → Order) → Tree → Bool
sumIn orders (atom _) = false
sumIn orders (n ∙ t) = both (isNumber n) (proj₁ (orders n) t)

-- def sumBelow = fun orders x y ->
--   case x of
--     { a :: s ->
--         (case y of
--           { b :: t ->
--               (if numberBelow a b
--                 then True
--                 else (if a == b then (case orders a of { [m, l] -> l s t ; _ -> False }) else False))
--           ; _ -> False
--           })
--     ; _ -> False
--     }
sumBelow : (Tree → Order) → Tree → Tree → Bool
sumBelow orders (atom _) y = false
sumBelow orders (a ∙ s) (atom _) = false
sumBelow orders (a ∙ s) (b ∙ t) =
  if numberBelow a b then true else (if a == b then proj₂ (orders a) s t else false)

-- theories/Shared/Ordinals/ladder.px, on the trees.
--
-- def rec epsilonLadder = fun n ->
--   case n of { S :: k -> nextEpsilon (epsilonLadder k) ; _ -> [isOrdinal, precedes] }
epsilonLadderOf : Tree → Order
epsilonLadderOf (atom _) = isOrdinal , precedes
epsilonLadderOf (s ∙ k) = if s == atom "S" then nextEpsilon (epsilonLadderOf k) else (isOrdinal , precedes)

ladder-numeral : ∀ n → epsilonLadderOf (numeral n) ≡ epsilonLadder n
ladder-numeral zero = refl
ladder-numeral (suc n) = cong nextEpsilon (ladder-numeral n)

-- ε_ω = φ(1, ω).
εωᵛ : T
εωᵛ = φ⟨ φ⟨ 𝟎 , 𝟎 ⟩ , ωᵛ ⟩

εω : O
εω = φ 𝟙 ω

private
  rung : ∀ k → Reading (proj₁ (epsilonLadder k)) (proj₂ (epsilonLadder k))
  rung k = proj₁ (ladder-reading k)

  rung-exactly : ∀ k → Exactly (rung k) (εᵛ k)
  rung-exactly k = proj₂ (ladder-reading k)

  read : ℕ → Tree → T
  read k = Reading.read (rung k)

  -- The rung of a number n is the count of it.
  rung-of : ∀ {n} → isNumber n ≡ true → epsilonLadderOf n ≡ epsilonLadder (count n)
  rung-of {n} e = trans (cong epsilonLadderOf (numeral-count n e)) (ladder-numeral (count n))

  offset : ℕ → T
  offset zero = 𝟎
  offset (suc n) = εᵛ n

  offset-normal : ∀ k → Normal (offset k)
  offset-normal zero = V.𝟎
  offset-normal (suc k) = εᵛ-normal k

  εᵛ-step : ∀ k → εᵛ k <ᵛ εᵛ (suc k)
  εᵛ-step k = head< (snd< (finᵛ-mono (n<1+n k)))

  εᵛ-mono : ∀ {i j} → i <ⁿ j → εᵛ i <ᵛ εᵛ j
  εᵛ-mono p = head< (snd< (finᵛ-mono p))

  -- A block: the rung k after the rungs before it.
  block : ∀ k {x} → x <ᵛ εᵛ k → offset k ⊕ᵛ x <ᵛ εᵛ k
  block zero p = p
  block (suc k) p = ⊕-below (εᵛ-step k) p

  offset-≤ : ∀ {i j} → i <ⁿ j → εᵛ i ≤ᵛ offset j
  offset-≤ {i} {suc j} (s≤s p) with m≤n⇒m<n∨m≡n p
  ... | inj₁ q = inj₁ (εᵛ-mono q)
  ... | inj₂ refl = inj₂ refl

  blocks : ∀ {i j x y} → i <ⁿ j → x <ᵛ εᵛ i → offset i ⊕ᵛ x <ᵛ offset j ⊕ᵛ y
  blocks {i} {j} {y = y} p q = <ᵛ-≤ᵛ (block i q) (V.≤ᵛ-trans (offset-≤ p) (≤⊕ᵛ (offset j) y))

  ⊕-injective : ∀ {c y z} → Normal y → Normal z → c ⊕ᵛ y ≡ c ⊕ᵛ z → y ≡ z
  ⊕-injective {c} {y} {z} ny nz e with V.compare ny nz
  ... | V.same q = q
  ... | V.less q = ⊥-elim (<ᵛ-irrefl _ (subst (c ⊕ᵛ y <ᵛ_) (sym e) (⊕-mono c q)))
  ... | V.more q = ⊥-elim (<ᵛ-irrefl _ (subst (c ⊕ᵛ z <ᵛ_) e (⊕-mono c q)))

-- The reading of the sum.

⟦_⟧ : Tree → T
⟦ atom _ ⟧ = 𝟎
⟦ n ∙ t ⟧ = offset (count n) ⊕ᵛ read (count n) t

record Summand (x : Tree) : Set where
  constructor summand
  field accepted : sumIn epsilonLadderOf x ≡ true

private
  parts : ∀ {n t} → Summand (n ∙ t) → (isNumber n ≡ true) × (proj₁ (epsilonLadder (count n)) t ≡ true)
  parts {n} {t} (summand e) with both-true (isNumber n) e
  ... | en , et = en , subst (λ o → proj₁ o t ≡ true) (rung-of {n} en) et

  inside : ∀ {n t} (x : Summand (n ∙ t)) → read (count n) t <ᵛ εᵛ (count n)
  inside x = Exactly.bounded (rung-exactly _) (proj₂ (parts x))

  number-same : ∀ {a b} → isNumber a ≡ true → isNumber b ≡ true → count a ≡ count b → a ≡ b
  number-same {a} {b} ea eb e = trans (numeral-count a ea) (trans (cong numeral e) (sym (numeral-count b eb)))

  numbers-below : ∀ {a b} → isNumber a ≡ true → isNumber b ≡ true → numberBelow a b ≡ true → count a <ⁿ count b
  numbers-below {a} {b} ea eb e =
    below-numeral (count a) (count b)
      (subst₂ (λ x y → numberBelow x y ≡ true) (numeral-count a ea) (numeral-count b eb) e)

  below-numbers : ∀ {a b} → isNumber a ≡ true → isNumber b ≡ true → count a <ⁿ count b → numberBelow a b ≡ true
  below-numbers {a} {b} ea eb p =
    subst₂ (λ x y → numberBelow x y ≡ true) (sym (numeral-count a ea)) (sym (numeral-count b eb))
      (numeral-below p)

sound : ∀ {x y} → Summand x → Summand y → sumBelow epsilonLadderOf x y ≡ true → ⟦ x ⟧ <ᵛ ⟦ y ⟧
sound {atom _} (summand ())
sound {_ ∙ _} {atom _} _ (summand ())
sound {a ∙ s} {b ∙ t} sx sy e with parts sx | parts sy | decide (numberBelow a b)
... | ea , _ | eb , _ | inj₁ p = blocks {y = read (count b) t} (numbers-below {a} {b} ea eb p) (inside sx)
... | ea , es | eb , et | inj₂ p with decide (a == b)
...   | inj₂ q with () ← if-false q (if-false p e)
...   | inj₁ q with same {a} {b} q
...     | refl =
  ⊕-mono (offset (count a))
    (Reading.keeps (rung (count a)) es et
      (subst (λ o → proj₂ o s t ≡ true) (rung-of {a} ea) (if-true q (if-false p e))))

complete : ∀ {x y} → Summand x → Summand y → ⟦ x ⟧ <ᵛ ⟦ y ⟧ → sumBelow epsilonLadderOf x y ≡ true
complete {atom _} (summand ())
complete {_ ∙ _} {atom _} _ (summand ())
complete {a ∙ s} {b ∙ t} sx sy p with parts sx | parts sy | <-cmp (count a) (count b)
... | ea , _ | eb , _ | tri< q _ _ = by-then (below-numbers ea eb q) refl
... | ea , _ | eb , _ | tri> _ _ q = ⊥-elim (<ᵛ-asym p (blocks q (inside sy)))
... | ea , es | eb , et | tri≈ _ q _ with number-same ea eb q
...   | refl with decide (numberBelow a a)
...     | inj₁ r = by-then r refl
...     | inj₂ r =
  by-else r (by-then (self a)
    (subst (λ o → proj₂ o s t ≡ true) (sym (rung-of {a} ea))
      (Reading.reflects (rung (count a)) es et
        (⊕-cancel (offset (count a)) (Reading.normal (rung (count a)) es) (Reading.normal (rung (count a)) et) p))))

normal : ∀ {x} → Summand x → Normal ⟦ x ⟧
normal {atom _} (summand ())
normal {n ∙ t} sx = ⊕-normal (offset-normal (count n)) (Reading.normal (rung (count n)) (proj₂ (parts sx)))

injective : ∀ {x y} → Summand x → Summand y → ⟦ x ⟧ ≡ ⟦ y ⟧ → x ≡ y
injective {atom _} (summand ())
injective {_ ∙ _} {atom _} _ (summand ())
injective {a ∙ s} {b ∙ t} sx sy e with parts sx | parts sy | <-cmp (count a) (count b)
... | _ | _ | tri< q _ _ = ⊥-elim (<ᵛ-irrefl _ (subst (_<ᵛ ⟦ b ∙ t ⟧) e (blocks q (inside sx))))
... | _ | _ | tri> _ _ q = ⊥-elim (<ᵛ-irrefl _ (subst (_<ᵛ ⟦ a ∙ s ⟧) (sym e) (blocks q (inside sy))))
... | ea , es | eb , et | tri≈ _ q _ with number-same ea eb q
...   | refl =
  cong (a ∙_) (Reading.injective (rung (count a)) es et
    (⊕-injective {c = offset (count a)} (Reading.normal (rung (count a)) es) (Reading.normal (rung (count a)) et) e))

-- Onto the ordinals below ε_ω.

private
  below-some : ∀ {y} → Normal y → y <ᵛ εωᵛ → Σ ℕ λ n → y <ᵛ εᵛ n
  below-some V.𝟎 _ = zero , zero<
  below-some (φ⟨ na , nb ⟩+ _ [ _ , _ ]) p with heads p
  ... | arg< q = zero , head< (≺-trans (heads q) ω≺ε₀)
    where
      ω≺ε₀ = fst< zero< (head< (fst< zero< zero<))
  ... | V.arg≡ = zero , head< (fst< zero< (head< (fst< zero< zero<)))
  ... | fst< q q′ with below-some nb q′
  ...   | n , r = n , head< (fst< q r)
  below-some (φ⟨ na , nb ⟩+ _ [ _ , _ ]) p | snd< q with fin-onto nb q
  ...   | k , refl = suc k , head< (snd< (finᵛ-mono (n<1+n k)))

  find : ∀ {y} → Normal y → ∀ n → y <ᵛ offset n → Σ ℕ λ k → offset k ≤ᵛ y × y <ᵛ εᵛ k
  find ny zero ()
  find ny (suc j) p with _ <ᵛ? offset j
  ... | yes q = find ny j q
  ... | no q = j , V.not< ny (offset-normal j) q , p

onto : ∀ {y} → Normal y → y <ᵛ εωᵛ → Σ Tree λ x → Summand x × ⟦ x ⟧ ≡ y
onto ny p with below-some ny p
... | n , y<εn with find ny (suc n) y<εn
...   | k , k≤y , y<εk with minus (offset-normal k) ny k≤y
...     | t , nt , t≤y , y≡ with Exactly.onto (rung-exactly k) nt (V.≤ᵛ-<ᵛ t≤y y<εk)
...       | s , ms , rs =
  numeral k ∙ s ,
  summand (both-intro (numeral-number k) (subst (λ o → proj₁ o s ≡ true) (sym (ladder-numeral k)) ms)) ,
  trans (cong (λ j → offset j ⊕ᵛ read j s) (count-numeral k)) (trans (cong (offset k ⊕ᵛ_) rs) (sym y≡))

bounded : ∀ {x} → Summand x → ⟦ x ⟧ <ᵛ εωᵛ
bounded {atom _} (summand ())
bounded {n ∙ t} sx = <ᵛ-trans (block (count n) (inside sx)) (head< (snd< (finᵛ<ω (count n))))

-- The sum of the rungs, along ε_ω.

sum-reading : Reading (sumIn epsilonLadderOf) (sumBelow epsilonLadderOf)
sum-reading = record
  { read = ⟦_⟧
  ; normal = λ {x} e → normal (summand {x} e)
  ; injective = λ {x} {y} ex ey → injective (summand {x} ex) (summand {y} ey)
  ; keeps = λ {x} {y} ex ey → sound (summand {x} ex) (summand {y} ey)
  ; reflects = λ {x} {y} ex ey → complete (summand {x} ex) (summand {y} ey)
  }

epsilon-omega : OrderedAs (sumIn epsilonLadderOf) (sumBelow epsilonLadderOf) εω
epsilon-omega = ordered sum-reading record
  { bounded = λ {x} e → bounded (summand {x} e)
  ; onto = λ n p → reached (onto n p)
  }
  where
    reached : ∀ {y} → Σ Tree (λ x → Summand x × ⟦ x ⟧ ≡ y) →
              Σ Tree λ x → sumIn epsilonLadderOf x ≡ true × ⟦ x ⟧ ≡ y
    reached (x , summand e , q) = x , e , q
