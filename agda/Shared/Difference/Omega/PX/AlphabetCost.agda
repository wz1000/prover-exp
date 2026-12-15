{-# OPTIONS --safe #-}

-- A pair can carry more than a bit, even over four fixed tags.
module Shared.Difference.Omega.PX.AlphabetCost where

open import Data.Empty using (⊥-elim)
open import Data.Fin as F using (Fin; combine; remQuot)
open import Data.Fin.Properties using (<⇒notInjective; combine-remQuot; combine-injectiveˡ; combine-injectiveʳ)
open import Data.List using (List; []; _∷_) renaming (length to bits)
open import Data.Nat using (ℕ; zero; suc; _+_; _^_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using
  (≤-trans; ≤-refl; n<1+n; +-monoʳ-≤; +-identityʳ; +-comm; +-assoc; ^-distribʳ-*; ^-distribˡ-+-*)
open import Data.Product using (∃; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)

open import Shared.Kernel.Syntax using (Tree; atom; _∙_; Nil; Zero; Clo; CQuote)
open import Shared.Difference.Omega.PX.Codes using (Code; size; len)
open import Shared.Difference.Omega.PX.Run using (gives; quoteᵉ)
open import Shared.Difference.Omega.PX.Transfer using (Machine; Acceptable)

-- A bound on the number of distinct programs of length at most k.
Fits : Machine → ℕ → ℕ → Set
Fits M k m = ∃ λ (index : ∀ p → length p ≤ k → Fin m) →
  ∀ p q small short → index p small ≡ index q short → p ≡ q
  where open Machine M

private
  digit : Fin 4 → Code
  digit F.zero = Nil , _
  digit (F.suc F.zero) = Zero , _
  digit (F.suc (F.suc F.zero)) = atom "S" , _
  digit (F.suc (F.suc (F.suc F.zero))) = atom "Var" , _

  read : Tree → Fin 4
  read Nil = F.zero
  read Zero = F.suc F.zero
  read (atom "S") = F.suc (F.suc F.zero)
  read _ = F.suc (F.suc (F.suc F.zero))

  read-digit : ∀ i → read (proj₁ (digit i)) ≡ i
  read-digit F.zero = refl
  read-digit (F.suc F.zero) = refl
  read-digit (F.suc (F.suc F.zero)) = refl
  read-digit (F.suc (F.suc (F.suc F.zero))) = refl

  free : ∀ i → len (digit i) ≡ 0
  free F.zero = refl
  free (F.suc F.zero) = refl
  free (F.suc (F.suc F.zero)) = refl
  free (F.suc (F.suc (F.suc F.zero))) = refl

  word : ∀ n → Fin (4 ^ n) → Code
  word zero _ = Nil , _
  word (suc n) i =
    let a , b = remQuot {4} (4 ^ n) i
        x , sx = digit a
        y , sy = word n b
    in (x ∙ y) , sx , sy

  length-word : ∀ n i → len (word n i) ≡ n
  length-word zero i = refl
  length-word (suc n) i =
    let a , b = remQuot {4} (4 ^ n) i
    in cong suc (cong₂ _+_ (free a) (length-word n b))

  unique : ∀ n i j → proj₁ (word n i) ≡ proj₁ (word n j) → i ≡ j
  unique zero F.zero F.zero _ = refl
  unique (suc n) i j eq =
    let a , b = remQuot {4} (4 ^ n) i
        c , d = remQuot {4} (4 ^ n) j
        first = trans (sym (read-digit a)) (trans (cong read (left eq)) (read-digit c))
        rest = unique n b d (right eq)
    in trans (sym (combine-remQuot {4} (4 ^ n) i))
         (trans (cong₂ combine first rest) (combine-remQuot {4} (4 ^ n) j))
    where
      left : ∀ {a b c d : Tree} → (a ∙ b) ≡ (c ∙ d) → a ≡ c
      left refl = refl
      right : ∀ {a b c d : Tree} → (a ∙ b) ≡ (c ∙ d) → b ≡ d
      right refl = refl

  -- One extra answer beyond the four-letter words.
  answer : ∀ n → Fin (suc (4 ^ n)) → Code
  answer n F.zero = Zero , _
  answer n (F.suc i) = word n i

  different : ∀ n i j → proj₁ (answer n i) ≡ proj₁ (answer n j) → i ≡ j
  different n F.zero F.zero _ = refl
  different zero F.zero (F.suc j) ()
  different (suc n) F.zero (F.suc j) ()
  different zero (F.suc i) F.zero ()
  different (suc n) (F.suc i) F.zero ()
  different n (F.suc i) (F.suc j) eq = cong F.suc (unique n i j eq)

  short : ∀ n i → len (answer n i) ≤ n
  short n F.zero = z≤n
  short n (F.suc i) rewrite length-word n i = ≤-refl

  constant : Code → Code
  constant (x , sx) = Clo Nil (CQuote x) , _ , _ , (_ , sx , _) , _

  cost : ∀ w → len (constant w) ≡ 5 + len w
  cost (x , sx) rewrite +-identityʳ (size x) | +-identityʳ (suc (suc (size x))) = refl

module _ (M : Machine) (acc : Acceptable M) where
  open Machine M
  open Acceptable acc

  too-many : ∀ n → ¬ Fits M (c-out + (5 + n)) (4 ^ n)
  too-many n (index , inj) = <⇒notInjective {f = number} (n<1+n _) λ {i j} eq →
    different n i j (deterministic (run i) (subst (λ p → Runs p Nil (proj₁ (answer n j)))
      (sym (inj _ _ (bound i) (bound j) eq)) (run j)))
    where
      f = λ i → constant (answer n i)
      bound : ∀ i → length (out (f i)) ≤ c-out + (5 + n)
      bound i = ≤-trans (out-length (f i)) (+-monoʳ-≤ c-out small)
        where
          small : len (f i) ≤ 5 + n
          small rewrite cost (answer n i) = +-monoʳ-≤ 5 (short n i)
      number = λ i → index (out (f i)) (bound i)
      run : ∀ i → Runs (out (f i)) Nil (proj₁ (answer n i))
      run i = proj₁ (out-runs (f i) Nil _) (gives quoteᵉ)

-- At most 2^(k+1) indices suffice for all binary strings of length ≤ k.
no-additive-binary-transfer : ∀ M → (∀ k → Fits M k (2 ^ suc k)) → ¬ Acceptable M
no-additive-binary-transfer M fits acc =
  too-many M acc n (subst (Fits M k) same (fits k))
  where
    c = Acceptable.c-out acc
    n = 6 + c
    k = c + (5 + n)
    twice : suc k ≡ n + n
    twice = cong suc (trans (sym (+-assoc c 5 n)) (cong (_+ n) (+-comm c 5)))
    same : 2 ^ suc k ≡ 4 ^ n
    same = trans (cong (2 ^_) twice) (trans (^-distribˡ-+-* 2 n n) (sym (^-distribʳ-* n 2 2)))

private
  Bits = List (Fin 2)

  zeros : ∀ n → Fin (2 ^ n)
  zeros zero = F.zero
  zeros (suc n) = combine (F.zero {1}) (zeros n)

  -- Append a one and pad to k + 1 bits.
  pad : ∀ k (xs : Bits) → bits xs ≤ k → Fin (2 ^ suc k)
  pad k [] _ = combine {2} (F.suc F.zero) (zeros k)
  pad (suc k) (x ∷ xs) (s≤s p) = combine x (pad k xs p)

  end : Fin 2
  end = F.suc F.zero

  marked : ∀ k xs p → pad k xs p ≢ zeros (suc k)
  marked k [] p eq with combine-injectiveˡ end (zeros k) F.zero (zeros k) eq
  ... | ()
  marked (suc k) (x ∷ xs) (s≤s p) eq =
    marked k xs p (combine-injectiveʳ x (pad k xs p) F.zero (zeros (suc k)) eq)

  recover : ∀ k xs ys p q → pad k xs p ≡ pad k ys q → xs ≡ ys
  recover k [] [] p q _ = refl
  recover (suc k) [] (y ∷ ys) p (s≤s q) eq =
    ⊥-elim (marked k ys q (combine-injectiveʳ y (pad k ys q) end (zeros (suc k)) (sym eq)))
  recover (suc k) (x ∷ xs) [] (s≤s p) q eq =
    ⊥-elim (marked k xs p (combine-injectiveʳ x (pad k xs p) end (zeros (suc k)) eq))
  recover (suc k) (x ∷ xs) (y ∷ ys) (s≤s p) (s≤s q) eq =
    let a = pad k xs p
        b = pad k ys q
    in cong₂ _∷_ (combine-injectiveˡ x a y b eq) (recover k xs ys p q (combine-injectiveʳ x a y b eq))

binary-length : ∀ M (code : Machine.Program M → List (Fin 2)) →
  (∀ p q → code p ≡ code q → p ≡ q) → (∀ p → bits (code p) ≤ Machine.length M p) →
  ¬ Acceptable M
binary-length M code inj cost≤ = no-additive-binary-transfer M λ k →
  (λ p small → pad k (code p) (≤-trans (cost≤ p) small)) ,
  λ p q small short eq → inj p q (recover k (code p) (code q) _ _ eq)
