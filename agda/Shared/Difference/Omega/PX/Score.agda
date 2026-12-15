{-# OPTIONS --safe #-}

-- The score of a choice of records in the forward translation, on a table
-- of finite ranks, is 2·Σ(r_ij + 1) + b with b = 1 exactly when some row has
-- odd ranks only; a PX program computes it from the table.
module Shared.Difference.Omega.PX.Score where

open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (any?; fromℕ<-cong)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (just)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_)
open import Data.Nat.DivMod using (_mod_)
open import Data.Nat.Properties using (+-identityʳ; *-comm)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (Dec; yes; no)

open import Shared.Kernel.Syntax hiding (subst)
open import Shared.Difference.Finite using (axis) renaming (_⊗_ to _⊠_)
open import Shared.Difference.Score using (module Power)
open import Shared.Difference.Omega.Tables using (module Table)
open import Shared.Difference.Omega.PX.Run
open import Shared.Difference.Omega.PX.Stages using (even; evener; evens; truth)
open import Shared.Difference.Omega.PX.Backward using (adder; adds)
open import Shared.Difference.Omega.PX.Grid using (row; table)

sum : ∀ {n} → (Fin n → ℕ) → ℕ
sum {zero} f = 0
sum {suc n} f = f zero + sum (λ i → f (suc i))

every some : ∀ {n} → (Fin n → Bool) → Bool
every {zero} f = true
every {suc n} f = f zero ∧ every (λ i → f (suc i))
some {zero} f = false
some {suc n} f = f zero ∨ some (λ i → f (suc i))

odd : ℕ → Bool
odd r = not (even r)

-- Σ (r_ij + 1), and whether some row has odd ranks only.
total : ∀ {m n} → (Fin m → Fin n → ℕ × ℕ) → ℕ
total G = sum (λ i → sum (λ j → suc (proj₁ (G i j))))

oddRow : ∀ {m n} → (Fin m → Fin n → ℕ × ℕ) → Bool
oddRow G = some (λ i → every (λ j → odd (proj₁ (G i j))))

bit : Bool → ℕ
bit true = 1
bit false = 0

score : ∀ {m n} → (Fin m → Fin n → ℕ × ℕ) → ℕ
score G = bit (oddRow G) + (total G + total G)

sum-cong : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≡ g i) → sum f ≡ sum g
sum-cong {zero} eq = refl
sum-cong {suc n} eq = cong₂ _+_ (eq zero) (sum-cong (λ i → eq (suc i)))

every-true : ∀ {n} (f : Fin n → Bool) → (∀ i → f i ≡ true) → every f ≡ true
every-true {zero} f all = refl
every-true {suc n} f all rewrite all zero = every-true (λ i → f (suc i)) (λ i → all (suc i))

every-from : ∀ {n} (f : Fin n → Bool) → every f ≡ true → ∀ i → f i ≡ true
every-from {suc n} f eq i with f zero in first
every-from {suc n} f eq zero | true = first
every-from {suc n} f eq (suc i) | true = every-from (λ j → f (suc j)) eq i

some-true : ∀ {n} (f : Fin n → Bool) i → f i ≡ true → some f ≡ true
some-true {suc n} f zero eq rewrite eq = refl
some-true {suc n} f (suc i) eq with f zero
... | true = refl
... | false = some-true (λ j → f (suc j)) i eq

some-from : ∀ {n} (f : Fin n → Bool) → some f ≡ true → ∃ λ i → f i ≡ true
some-from {suc n} f eq with f zero in first
... | true = zero , first
... | false with some-from (λ j → f (suc j)) eq
...   | i , found = suc i , found

private
  parity : ∀ r → r mod 2 ≡ (if even r then zero else suc zero)
  parity zero = refl
  parity (suc zero) = refl
  parity (suc (suc k)) = trans (fromℕ<-cong _ _ refl _ _) (parity k)

  odd-mod : ∀ r → odd r ≡ true → r mod 2 ≡ suc zero
  odd-mod r eq with even r | parity r
  ... | false | p = p

  mod-odd : ∀ r → r mod 2 ≡ suc zero → odd r ≡ true
  mod-odd r eq with even r | parity r
  ... | true | p with trans (sym p) eq
  ...   | ()
  mod-odd r eq | false | p = refl

  nothing-in : (l : List ⊥) → l ≡ []
  nothing-in [] = refl
  nothing-in (() ∷ _)

  twice : ∀ s → s * 2 ≡ s + s
  twice s = trans (*-comm s 2) (cong (s +_) (+-identityʳ s))

  module _ {E : Set} {_≺_ : E → E → Set} {_≟_ : (e f : E) → Dec (e ≡ f)} where
    open Power E _≺_ _≟_ using (Rank) renaming (sum to Σ)

    on-axis : ∀ m (h : Fin m → Rank) → proj₂ (Σ (axis m) h) ≡ sum (λ i → proj₂ (h i))
    on-axis zero h = refl
    on-axis (suc m) h = cong (proj₂ (h zero) +_) (on-axis m (λ i → h (suc i)))

    on-cells : ∀ m (h : (Fin 1 × Fin m × Fin m) × Fin 1 → Rank) →
      proj₂ (Σ ((axis 1 ⊠ axis m ⊠ axis m) ⊠ axis 1) h) ≡
      sum (λ i → sum (λ j → proj₂ (h ((zero , i , j) , zero)) + 0)) + 0
    on-cells m h = cong (_+ 0) (trans (on-axis m (λ i → Σ (axis m) (λ j → row′ i j)))
      (sum-cong {m} (λ i → on-axis m (λ j → row′ i j))))
      where
        row′ : Fin m → Fin m → Rank
        row′ i j = Σ (axis 1) (λ z → h ((zero , i , j) , z))

-- The score of the forward translation, read on a table of finite ranks.
module Scored (n : ℕ) where
  open Table n using (module B; module V; Values; finite)

  values : (Fin n → Fin n → ℕ × ℕ) → Values
  values G ((_ , i , j) , _) = finite (proj₁ (G i j))

  private
    totals : ∀ G → sum (λ i → sum (λ j → suc (proj₁ (G i j)) + 0)) + 0 ≡ total G
    totals G = trans (+-identityʳ _)
      (sum-cong {n} (λ i → sum-cong {n} (λ j → +-identityʳ (suc (proj₁ (G i j))))))

    bit-of : ∀ G → toℕ (V.Table.result (λ c → B.entry (values G c))) ≡ bit (oddRow G)
    bit-of G with any? (V.Table.win? (λ c → B.entry (values G c)))
    ... | yes (zero , i , wins) = sym (cong bit
      (some-true (λ i → every (λ j → odd (proj₁ (G i j)))) i
        (every-true (λ j → odd (proj₁ (G i j)))
          λ j → mod-odd (proj₁ (G i j)) (just-injective (proj₂ (wins j))))))
    ... | no none with oddRow G in found
    ...   | false = refl
    ...   | true with some-from (λ i → every (λ j → odd (proj₁ (G i j)))) found
    ...     | i , all = ⊥-elim (none (zero , i , λ j →
      zero , cong just (odd-mod (proj₁ (G i j)) (every-from (λ j → odd (proj₁ (G i j))) all j))))

  scored : ∀ G → B.score (values G) ≡ ([] , score G)
  scored G = cong₂ _,_ (nothing-in _)
    (trans (cong₂ _+_ (bit-of G)
      (cong (_* 2) (trans (on-cells n (λ c → B.charge (values G c))) (totals G))))
      (cong (bit (oddRow G) +_) (twice (total G))))

opaque
  rowSummer : Tree
  rowSummer = program
    (split (V "arg") "self" "row"
      (split (V "row") "e" "rest"
        (split (V "e") "r" "_"
          (K (atom "S") ⊗ (K adder ⋆ (K adder ⊗ (V "r" ⊗ (V "self" ⋆ (V "self" ⊗ V "rest"))))))
          (K Nil))
        (K Zero))
      (K Nil))

  rowSums : ∀ {n} (f : Fin n → ℕ × ℕ) →
    Gives rowSummer (rowSummer ∙ row f) (numeral (sum (λ j → suc (proj₁ (f j)))))
  rowSums {zero} f = gives (computed refl)
  rowSums {suc n} f = gives $ step refl $ step refl $ step refl $ pairᵉ quoteᵉ $
    callᵉ quoteᵉ (pairᵉ quoteᵉ (pairᵉ (computed refl) (invoke refl refl (rowSums (λ j → f (suc j))))))
      (adds _ _)

opaque
  tableSummer : Tree
  tableSummer = program
    (split (V "arg") "self" "rows"
      (split (V "rows") "row" "rest"
        (K adder ⋆ (K adder ⊗
          ((K rowSummer ⋆ (K rowSummer ⊗ V "row")) ⊗ (V "self" ⋆ (V "self" ⊗ V "rest")))))
        (K Zero))
      (K Nil))

  tableSums : ∀ {m n} (G : Fin m → Fin n → ℕ × ℕ) →
    Gives tableSummer (tableSummer ∙ table G) (numeral (total G))
  tableSums {zero} G = gives (computed refl)
  tableSums {suc m} G = gives $ step refl $ step refl $
    callᵉ quoteᵉ (pairᵉ quoteᵉ (pairᵉ (invoke refl refl (rowSums (G zero)))
      (invoke refl refl (tableSums (λ i → G (suc i)))))) (adds _ _)

opaque
  rowOdder : Tree
  rowOdder = program
    (split (V "arg") "self" "row"
      (split (V "row") "e" "rest"
        (split (V "e") "r" "_"
          (same (K evener ⋆ (K evener ⊗ V "r")) (K (atom "True"))
            (K (atom "False"))
            (V "self" ⋆ (V "self" ⊗ V "rest")))
          (K Nil))
        (K (atom "True")))
      (K Nil))

  rowOdds : ∀ {n} (f : Fin n → ℕ × ℕ) →
    Gives rowOdder (rowOdder ∙ row f) (truth (every (λ j → odd (proj₁ (f j)))))
  rowOdds {zero} f = gives (computed refl)
  rowOdds {suc n} f with even (proj₁ (f zero)) | evens (proj₁ (f zero))
  ... | true | e = gives $ step refl $ step refl $ step refl $ sameᵉ (invoke refl refl e) quoteᵉ quoteᵉ
  ... | false | e = gives $ step refl $ step refl $ step refl $
    otherᵉ (invoke refl refl e) quoteᵉ (λ ()) (invoke refl refl (rowOdds (λ j → f (suc j))))

opaque
  tableOdder : Tree
  tableOdder = program
    (split (V "arg") "self" "rows"
      (split (V "rows") "row" "rest"
        (same (K rowOdder ⋆ (K rowOdder ⊗ V "row")) (K (atom "True"))
          (K (atom "True"))
          (V "self" ⋆ (V "self" ⊗ V "rest")))
        (K (atom "False")))
      (K Nil))

  tableOdds : ∀ {m n} (G : Fin m → Fin n → ℕ × ℕ) → Gives tableOdder (tableOdder ∙ table G) (truth (oddRow G))
  tableOdds {zero} G = gives (computed refl)
  tableOdds {suc m} G with every (λ j → odd (proj₁ (G zero j))) | rowOdds (G zero)
  ... | true | o = gives $ step refl $ step refl $ sameᵉ (invoke refl refl o) quoteᵉ quoteᵉ
  ... | false | o = gives $ step refl $ step refl $
    otherᵉ (invoke refl refl o) quoteᵉ (λ ()) (invoke refl refl (tableOdds (λ i → G (suc i))))

-- The score, from the table.
opaque
  scorer : Tree
  scorer = program
    (bind "s" (K tableSummer ⋆ (K tableSummer ⊗ V "arg"))
      (bind "d" (K adder ⋆ (K adder ⊗ (V "s" ⊗ V "s")))
        (same (K tableOdder ⋆ (K tableOdder ⊗ V "arg")) (K (atom "True"))
          (K (atom "S") ⊗ V "d")
          (V "d"))))

  scores : ∀ {m n} (G : Fin m → Fin n → ℕ × ℕ) → Gives scorer (table G) (numeral (score G))
  scores G with oddRow G | tableOdds G
  ... | true | o = gives $ letᵉ (invoke refl refl (tableSums G)) $ letᵉ (invoke refl refl (adds _ _)) $
    sameᵉ (invoke refl refl o) quoteᵉ (computed refl)
  ... | false | o = gives $ letᵉ (invoke refl refl (tableSums G)) $ letᵉ (invoke refl refl (adds _ _)) $
    otherᵉ (invoke refl refl o) quoteᵉ (λ ()) (computed refl)
