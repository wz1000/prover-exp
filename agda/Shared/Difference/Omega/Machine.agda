{-# OPTIONS --safe #-}

module Shared.Difference.Omega.Machine where

open import Shared.Difference.Omega.Programs
open import Shared.Difference.Omega.Numbering using (module Stages)
open import Data.Fin using (Fin)
open import Data.Nat.DivMod using (_mod_)
open import Data.List using (List)
open import Data.Maybe using (Maybe; nothing; just)
open import Data.Nat using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

batch : Tree → ℕ → List Tree
batch e s = items (run e (e · num s))

report : Tree → Tree → ℕ → Maybe ℕ
report p e s = read (run p (e · num s))

open Stages batch report public

-- The step argument is ((e , previous stage) , accumulator).
tracker : Tree → Tree
tracker p = loop (const ø) (minRank snd (p ∘ fst))

tracked : ∀ p e k → read (run (tracker p) (e · num k)) ≡ best p e k
tracked p e k rewrite decode k = go k
  where
    scan = iterate (run (const ø)) (run (minRank snd (p ∘ fst))) e

    go : ∀ j → read (scan j) ≡ best p e j
    go zero = refl
    go (suc j) rewrite read-write (better (read (scan j)) (report p e j)) | go j = refl

collect : Tree → Tree
collect e = loop (const ø) (join (e ∘ fst) snd) ∘ pair (const e) snd

collected : ∀ e x k → items (run (collect e) (x · num k)) ≡ history e k
collected e x k rewrite decode k = go k
  where
    gather = iterate (run (const ø)) (run (join (e ∘ fst) snd)) e

    go : ∀ j → items (gather j) ≡ history e j
    go zero = refl
    go (suc j) rewrite items-append (run e (e · num j)) (gather j) | go j = refl

copy : Tree → Tree → Tree → Tree → Tree
copy p a i j = branch (tracker p) (pair (collect a) (pair (collect i) (collect j)))

switch : ∀ p a i j s → let e = copy p a i j in
  batch e s ≡ history (select (best p e s) a i j) s
switch p a i j s rewrite tracked p (copy p a i j) s =
  byRank (best p e s)
  where
    e = copy p a i j
    byRank : ∀ r → items (select r (run (collect a) (e · num s))
      (run (collect i) (e · num s)) (run (collect j) (e · num s))) ≡ history (select r a i j) s
    byRank nothing = collected a e s
    byRank (just q) with q mod 2
    ... | Fin.zero = collected i e s
    ... | Fin.suc _ = collected j e s
