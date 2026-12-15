{-# OPTIONS --safe #-}

-- The same PX programs measured by the bits in a prefix encoding.
module Shared.Difference.Omega.PX.BitLength where

open import Data.Bool using (T)
open import Data.Fin as F using (Fin; remQuot; combine; inject≤)
open import Data.Fin.Properties using (combine-remQuot; inject≤-injective)
open import Data.List using (List; []; _∷_; length; lookup)
open import Data.Nat using (ℕ; zero; suc; _≤_; z≤n; s≤s; _+_; _^_)
open import Data.Nat.Properties using (m≤m+n; m≤n+m; +-monoʳ-≤; +-assoc; +-identityʳ; ≤-trans; ≤-refl)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.String using (String)
open import Data.String.Properties using (_≟_)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Nullary.Decidable using (toWitness)

open import Shared.Kernel.Syntax using (Tree; _∙_; atom; Nil; numeral)
open import Shared.Difference.Omega.PX.Run hiding (same)
open import Shared.Difference.Omega.PX.Codes using (Code; Small; small?; small-irrelevant; alphabet; member; len; size)
open import Shared.Difference.Omega.PX.Transfer using
  (Machine; px; Acceptable; BoundedTranslation; computed-scale; offset)
open import Shared.Difference.Omega.PX.AlphabetCost using (binary-length)
open import Shared.Difference.Omega.PX.Classes using (module Intersections)
open import Shared.Difference.Omega.PX.Coverage using (Meets)
open import Shared.Difference.Omega.PX.Numbering using (numbering)
open import Shared.Difference.Omega.Classes numbering using (Space)

private
  Bits = List (Fin 2)

  index : ∀ s xs → T (member s xs) → ∃ λ i → lookup xs i ≡ s
  index s (x ∷ xs) p with s ≟ x
  ... | yes eq = F.zero , sym eq
  ... | no _ = let i , found = index s xs p in F.suc i , found

  tag : ∀ s → T (member s alphabet) → Fin 16
  tag s p = inject≤ (proj₁ (index s alphabet p)) (m≤m+n 14 2)

  same-tag : ∀ s t p q → tag s p ≡ tag t q → s ≡ t
  same-tag s t p q eq =
    let i , a = index s alphabet p
        j , b = index t alphabet q
        fit = m≤m+n 14 2
    in trans (sym a) (trans (cong (lookup alphabet) (inject≤-injective fit fit i j eq)) b)

  digits : ∀ n → Fin (2 ^ n) → Bits → Bits
  digits zero _ bs = bs
  digits (suc n) i bs =
    let a , b = remQuot {2} (2 ^ n) i
    in a ∷ digits n b bs

  digit-count : ∀ n i bs → length (digits n i bs) ≡ n + length bs
  digit-count zero i bs = refl
  digit-count (suc n) i bs = cong suc (digit-count n (proj₂ (remQuot {2} (2 ^ n) i)) bs)

  tail : ∀ {a b : Fin 2} {u v} → a ∷ u ≡ b ∷ v → u ≡ v
  tail refl = refl

  read-digits : ∀ n i j xs ys → digits n i xs ≡ digits n j ys → i ≡ j × xs ≡ ys
  read-digits zero F.zero F.zero xs ys eq = refl , eq
  read-digits (suc n) i j xs ys eq =
    let a , b = remQuot {2} (2 ^ n) i
        c , d = remQuot {2} (2 ^ n) j
        same , rest = read-digits n b d xs ys (tail eq)
    in trans (sym (combine-remQuot {2} (2 ^ n) i))
         (trans (cong₂ combine (hd eq) same) (combine-remQuot {2} (2 ^ n) j)) , rest
    where
      hd : ∀ {a b : Fin 2} {u v} → a ∷ u ≡ b ∷ v → a ≡ b
      hd refl = refl

  emit : ∀ t → Small t → Bits → Bits
  emit (atom a) p bs = F.zero ∷ digits 4 (tag a p) bs
  emit (l ∙ r) (p , q) bs = F.suc F.zero ∷ emit l p (emit r q bs)

  read-tree : ∀ t u p q xs ys → emit t p xs ≡ emit u q ys → t ≡ u × xs ≡ ys
  read-tree (atom a) (atom b) p q xs ys eq =
    let tags , rest = read-digits 4 (tag a p) (tag b q) xs ys (tail eq)
    in cong atom (same-tag a b p q tags) , rest
  read-tree (atom a) (l ∙ r) p (q , s) xs ys ()
  read-tree (l ∙ r) (atom b) (p , q) s xs ys ()
  read-tree (l ∙ r) (a ∙ b) (p , q) (s , t) xs ys eq =
    let first , suffix = read-tree l a p s (emit r q xs) (emit b t ys) (tail eq)
        second , rest = read-tree r b q t xs ys suffix
    in cong₂ _∙_ first second , rest

serialize : Code → Bits
serialize (t , p) = emit t p []

injective : ∀ c d → serialize c ≡ serialize d → c ≡ d
injective (t , p) (u , q) eq with proj₁ (read-tree t u p q [] [] eq)
... | refl = cong (t ,_) (small-irrelevant t p q)

-- Six bits per pair, plus five.
cost : ℕ → ℕ
cost zero = 5
cost (suc n) = 6 + cost n

private
  pair-cost : ∀ m n → cost (suc (m + n)) ≡ suc (cost m + cost n)
  pair-cost zero n = refl
  pair-cost (suc m) n = cong (6 +_) (pair-cost m n)

  emitted : ∀ t p bs → length (emit t p bs) ≡ cost (size t) + length bs
  emitted (atom a) p bs = cong suc (digit-count 4 (tag a p) bs)
  emitted (l ∙ r) (p , q) bs
    rewrite emitted l p (emit r q bs) | emitted r q bs =
      trans (cong suc (sym (+-assoc (cost (size l)) (cost (size r)) (length bs))))
        (cong (_+ length bs) (sym (pair-cost (size l) (size r))))

exact : ∀ c → length (serialize c) ≡ cost (len c)
exact (t , p) = trans (emitted t p []) (+-identityʳ _)

bit-machine : Machine
bit-machine = record px { length = λ c → length (serialize c) ; deterministic = unique }

no-additive : ¬ Acceptable bit-machine
no-additive = binary-length bit-machine serialize injective (λ _ → ≤-refl)

private
  fits : ∀ n → n ≤ cost n
  fits zero = z≤n
  fits (suc n) = s≤s (≤-trans (fits n) (m≤n+m _ 5))

  grows : ∀ {m n} → m ≤ n → cost m ≤ cost n
  grows {n = zero} z≤n = ≤-refl
  grows {n = suc n} z≤n = ≤-trans (grows {n = n} z≤n) (m≤n+m _ 6)
  grows (s≤s le) = +-monoʳ-≤ 6 (grows le)

  worker : Tree
  worker = program
    (split (V "arg") "self" "n"
      (split (V "n") "_" "m"
        (K (atom "S") ⊗ K (atom "S") ⊗ K (atom "S") ⊗
         K (atom "S") ⊗ K (atom "S") ⊗ K (atom "S") ⊗
         (V "self" ⋆ (V "self" ⊗ V "m")))
        (K (numeral 5)))
      (K Nil))

  works : ∀ k → Gives worker (worker ∙ numeral k) (numeral (cost k))
  works zero = gives (computed refl)
  works (suc k) = gives $ step refl $ step refl $
    pairᵉ quoteᵉ $ pairᵉ quoteᵉ $ pairᵉ quoteᵉ $
    pairᵉ quoteᵉ $ pairᵉ quoteᵉ $ pairᵉ quoteᵉ $ invoke refl refl (works k)

  measure : Tree
  measure = program (K worker ⋆ (K worker ⊗ V "arg"))

  measures : ∀ k → Gives measure (numeral k) (numeral (cost k))
  measures k = gives (invoke refl refl (works k))

  identity : Code
  identity = program (V "arg") , toWitness {a? = small? (program (V "arg"))} _

  keep : ∀ c k → length (serialize c) ≤ k → len c ≤ k
  keep c k le rewrite exact c = ≤-trans (fits (len c)) le

  convert : ∀ c k → len c ≤ k → length (serialize c) ≤ cost k
  convert c k le rewrite exact c = grows le

bounded : BoundedTranslation bit-machine
bounded = record
  { into = λ c → c
  ; out = λ c → c
  ; into-runs = λ _ _ _ → (λ x → x) , (λ x → x)
  ; out-runs = λ _ _ _ → (λ x → x) , (λ x → x)
  ; into-scale = offset 0
  ; out-scale = computed-scale cost (measure , toWitness {a? = small? measure} _) measures
  ; into-length = keep
  ; out-length = convert
  ; into-program = identity
  ; into-computed = λ _ → gives (computed refl)
  ; out-program = identity
  ; out-computed = λ _ → gives (computed refl)
  }

module BinaryClasses (S : Space) (m : Code) (intersects : ∀ x → Meets (proj₁ m) (Space.E S x)) =
  Intersections.BoundedMachines S m intersects bit-machine bounded
