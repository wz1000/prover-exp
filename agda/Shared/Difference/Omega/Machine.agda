{-# OPTIONS --safe #-}

module Shared.Difference.Omega.Machine where

open import Shared.Difference.Omega.Programs
open import Data.Fin using (Fin)
open import Data.Nat.DivMod using (_mod_)
open import Data.List using (List; []; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.Maybe using (Maybe; nothing; just)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤′_; ≤′-step; ≤′-refl)
open import Data.Nat.Properties using (≤⇒≤′)
open import Data.Product using (∃; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

batch : Tree → ℕ → List Tree
batch e s = items (run e (e · num s))

history : Tree → ℕ → List Tree
history e zero = []
history e (suc s) = batch e s ++ history e s

Out : Tree → ℕ → Tree → Set
Out e s x = x ∈ history e s

W : Tree → Tree → Set
W e x = ∃ λ s → Out e s x

grows : ∀ e {s t x} → s ≤ t → Out e s x → Out e t x
grows e {s} {t} {x} le seen = go (≤⇒≤′ le)
  where
    go : ∀ {k} → s ≤′ k → Out e k x
    go ≤′-refl = seen
    go (≤′-step p) = ∈-++⁺ʳ _ (go p)

appears : ∀ e x → W e x → ∃ λ s → x ∈ batch e s
appears e x (s , seen) = go s seen
  where
    go : ∀ k → Out e k x → ∃ λ j → x ∈ batch e j
    go (suc k) found with ∈-++⁻ (batch e k) found
    ... | inj₁ now = k , now
    ... | inj₂ earlier = go k earlier

report : Tree → Tree → ℕ → Maybe ℕ
report p e s = read (run p (e · num s))

Test : Tree → Tree → ℕ → Set
Test p e q = ∃ λ s → report p e s ≡ just q

best : Tree → Tree → ℕ → Maybe ℕ
best p e zero = nothing
best p e (suc k) = better (best p e k) (report p e k)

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
