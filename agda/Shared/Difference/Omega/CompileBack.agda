{-# OPTIONS --safe #-}

module Shared.Difference.Omega.CompileBack where

open import Shared.Difference.Omega.Programs
open import Shared.Difference.Omega.Machine
open import Shared.Difference.Omega.Correctness using (Names; Correct; Bounded)
open import Shared.Difference.Omega.Enumerate
open import Shared.Difference.Omega.Reverse
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-suc; +-identityʳ)
open import Data.Product using (∃; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂)
open import Relation.Nullary using (yes; no)

Reaches : ℕ → ℕ → Set
Reaches i j = ∃ λ s → diagonal s ≡ (i , j)

along : ∀ i j → Reaches (i + j) 0 → Reaches i j
along i zero hit rewrite +-identityʳ i = hit
along i (suc j) hit rewrite +-suc i j with along (suc i) j hit
... | s , eq = suc s , step
  where
    step : diagonal (suc s) ≡ (i , suc j)
    step rewrite eq = refl

origin : ∀ i → Reaches i 0
origin zero = 0 , refl
origin (suc i) with along 0 i (origin i)
... | s , eq = suc s , step
  where
    step : diagonal (suc s) ≡ (suc i , 0)
    step rewrite eq = refl

event : Tree → Maybe Event
event ø = nothing
event (q · F) = just (nat q , items F)

opens : Tree → ℕ → Stream
opens g k t = event (run g (num k · num (nat t)))

-- A specialization emits one optional rank per stage on index e.
specialize : Tree → Tree → Tree
specialize g e = branch ok (pair (const ø) (pair ask ask))
  where
    stages = diagonalPair ∘ snd
    ask = g ∘ pair (const (num (size e))) (fst ∘ stages)
    past = collect e ∘ pair fst (snd ∘ stages)
    ok = subset (const (write (just 0))) (const ø) ∘ pair (snd ∘ ask) past

agree : ∀ x xs →
  read (select (read (ifSubset (right x · xs) (write (just 0)) ø)) ø x x) ≡
  check (event x) (items xs)
agree ø xs = refl
agree (q · F) xs with included (items F) (items xs)
... | yes _ = refl
... | no _ = refl

trial : Tree → Tree → ℕ → ℕ → Maybe ℕ
trial g e i j = check (event (run g (num (size e) · num i))) (history e j)

run-at : ∀ g e s i j → diagonal s ≡ (i , j) → report (specialize g e) e s ≡ trial g e i j
run-at g e s i j eq = trans (cong evaluate coordinates) agreement
  where
    query = λ z → run g (num (size e) · left z)
    copied = λ z → run (collect e) (e · right z)
    evaluate = λ z → read (select (read (ifSubset (right (query z) · copied z)
      (write (just 0)) ø)) ø (query z) (query z))
    coordinates : unpair (num s) ≡ (num i · num j)
    coordinates rewrite decode s | eq = refl
    agreement : evaluate (num i · num j) ≡ trial g e i j
    agreement = trans (agree (query (num i · num j)) (copied (num i · num j)))
      (cong (check (event (query (num i · num j)))) (collected e e j))

sound : ∀ g e q → Test (specialize g e) e q → Hit (opens g) e q
sound g e q (s , hit) =
  let i , j = diagonal s in
  (num i · num j) , trans (cong₂ (trial g e) (decode i) (decode j))
    (trans (sym (run-at g e s i j refl)) hit)

complete : ∀ g e q → Hit (opens g) e q → Test (specialize g e) e q
complete g e q (t , hit) =
  let i = nat (left t)
      j = nat (right t)
      s , eq = along i j (origin (i + j))
  in s , trans (run-at g e s i j eq) hit

compiled : ∀ g E t → (∀ k → Bounded k E → Correct (Covers (opens g k) E) t) →
  ∀ e → Names e E → Correct (Test (specialize g e) e) t
compiled g E t ok e name =
  let least , none = reverse (opens g) E t ok e name in
  (λ r hit minimal → least r (sound g e r hit) (λ q found → minimal q (complete g e q found))) ,
  (λ miss → none (λ q found → miss q (complete g e q found)))
