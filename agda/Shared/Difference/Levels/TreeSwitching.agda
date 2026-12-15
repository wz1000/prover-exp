{-# OPTIONS --safe #-}

-- The decoded switching procedure as one tree program, for every
-- presentation whose decoding is total and whose order and slots are computed
-- by tree programs on codes. At stage s the program keeps, with the
-- comparison program, the least code its test has reported for its own code
-- by stage s, computes the slot of that code, and returns the history to
-- stage s of the source at that slot.
module Shared.Difference.Levels.TreeSwitching where

open import Shared.Difference.Omega.Programs renaming (decode to natnum)
open import Shared.Difference.Omega.Machine hiding (tracked; switch; copy)
open import Shared.Difference.Omega.Trees using (numbering)
open import Shared.Difference.Omega.Classes numbering using (Space)
open import Shared.Difference.Levels.Presentation using (Presentation)
import Shared.Difference.Levels.Form as Form
open import Shared.Difference.Levels.Classes numbering using (module At)
import Shared.Difference.Levels.Decoded as Decoded
import Shared.Difference.Levels.Tracking as Tracking
open import Data.Fin using (Fin; zero; suc; toℕ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.Maybe using (Maybe; just; nothing; map)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.DivMod using (_mod_)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (Dec; yes; no)

bit : ∀ {A : Set} → Dec A → ℕ
bit (yes _) = 1
bit (no _) = 0

-- A presentation whose decoding is total and whose order and slots are
-- computed by tree programs on the codes, a code being read as the length of
-- the right spine of a tree.
record Computed (P : Presentation) {m : ℕ} (slot : Presentation.Rank P → Fin m) : Set where
  open Presentation P
  field
    rank : ℕ → Rank
    decodes : ∀ c → decode c ≡ just (rank c)
    lt sl : Tree
    compares : ∀ x y → read (run lt (x · y)) ≡ just (bit (rank (nat x) <? rank (nat y)))
    slots : ∀ x → nat (run sl x) ≡ toℕ (slot (rank (nat x)))

same : ∀ {A : Set} c (a b : A) → select (just c) a b b ≡ b
same c a b with c mod 2
... | zero = refl
... | suc zero = refl

-- The sources as a list, and the one at a position.
listing : ∀ {k} → (Fin k → Tree) → Tree
listing {zero} f = const ø
listing {suc k} f = pair (f zero) (listing (λ i → f (suc i)))

dropper : Tree
dropper = loop ø (snd ∘ snd)

rights : ℕ → Tree → Tree
rights zero t = t
rights (suc n) t = right (rights n t)

dropped : ∀ t u → run dropper (t · u) ≡ rights (nat u) t
dropped t u = go (nat u)
  where
    go : ∀ n → iterate (run ø) (run (snd ∘ snd)) t n ≡ rights n t
    go zero = refl
    go (suc n) = cong right (go n)

private
  shifted : ∀ n a b → rights (suc n) (a · b) ≡ rights n b
  shifted zero a b = refl
  shifted (suc n) a b = cong right (shifted n a b)

picking : ∀ {k} (f : Fin k → Tree) (i : Fin k) x → left (rights (toℕ i) (run (listing f) x)) ≡ run (f i) x
picking f zero x = refl
picking f (suc i) x =
  trans (cong left (shifted (toℕ i) (run (f zero) x) (run (listing (λ j → f (suc j))) x)))
    (picking (λ j → f (suc j)) i x)

module By (P : Presentation) {m : ℕ} {slot : Presentation.Rank P → Fin m} (C : Computed P slot) where
  open Presentation P
  open Computed C
  open Tracking numbering P using (slotOf)
  module D = Decoded numbering P

  betterBy : Maybe ℕ → Maybe ℕ → Maybe ℕ
  betterBy old nothing = old
  betterBy nothing (just c) = just c
  betterBy (just o) (just c) with rank c <? rank o
  ... | yes _ = just c
  ... | no _ = just o

  bestBy : Tree → Tree → ℕ → Maybe ℕ
  bestBy p e zero = nothing
  bestBy p e (suc k) = betterBy (bestBy p e k) (report p e k)

  -- One stage of the tracker on ((e , k) , least so far).
  renew choice joining stepper : Tree → Tree
  renew p = pair (fst ∘ (p ∘ fst)) (const ø)
  choice p = branch (lt ∘ pair (fst ∘ (p ∘ fst)) (fst ∘ snd)) (pair snd (pair snd (renew p)))
  joining p = branch snd (pair (renew p) (pair (choice p) (choice p)))
  stepper p = branch (p ∘ fst) (pair snd (pair (joining p) (joining p)))

  trackerBy : Tree → Tree
  trackerBy p = loop (const ø) (stepper p)

  private
    compared : ∀ x a b → read (select (read (run lt (x · a))) (a · b) (a · b) (x · ø)) ≡
      betterBy (just (nat a)) (just (nat x))
    compared x a b rewrite compares x a with rank (nat x) <? rank (nat a)
    ... | yes _ = refl
    ... | no _ = refl

  stepped : ∀ p u acc → read (run (stepper p) (u · acc)) ≡ betterBy (read acc) (read (run p u))
  stepped p u acc with run p u | acc
  ... | ø | _ = refl
  ... | x · y | ø = cong read (same (nat x) ø _)
  ... | x · y | a · b =
    trans (cong read (same (nat x) (a · b) _))
      (trans (cong read (same (nat a) (x · ø) _)) (compared x a b))

  trackedBy : ∀ p e k → read (run (trackerBy p) (e · num k)) ≡ bestBy p e k
  trackedBy p e k rewrite natnum k = go k
    where
      go : ∀ j → read (iterate (run (const ø)) (run (stepper p)) e j) ≡ bestBy p e j
      go zero = refl
      go (suc j) = trans (stepped p (e · num j) (iterate (run (const ø)) (run (stepper p)) e j))
        (cong (λ b → betterBy b (report p e j)) (go j))

  -- The position of the source: 0 for no code, one more than its slot otherwise.
  indexer : Tree → Tree
  indexer p = branch (trackerBy p)
    (pair (const ø) (pair (pair (const ø) (sl ∘ (fst ∘ trackerBy p))) (pair (const ø) (sl ∘ (fst ∘ trackerBy p)))))

  indexed : ∀ p x → nat (run (indexer p) x) ≡ toℕ (slotOf slot (map rank (read (run (trackerBy p) x))))
  indexed p x with run (trackerBy p) x
  ... | ø = refl
  ... | a · b = trans (cong nat (same (nat a) ø _)) (cong suc (slots a))

  fixBy : Tree → (Fin (suc m) → Tree) → Tree
  fixBy p τ = fst ∘ (dropper ∘ pair (listing (λ i → collect (τ i))) (indexer p))

  switched : ∀ p τ s → let e = fixBy p τ in
    batch e s ≡ history (τ (slotOf slot (map rank (bestBy p e s)))) s
  switched p τ s =
    trans (cong items (trans (cong left (dropped (run (listing (λ i → collect (τ i))) x) (run (indexer p) x)))
      (trans (cong (λ n → left (rights n (run (listing (λ i → collect (τ i))) x)))
        (trans (indexed p x) (cong (λ b → toℕ (slotOf slot (map rank b))) (trackedBy p e s))))
        (picking (λ i → collect (τ i)) j x))))
      (collected (τ j) e s)
    where
      e = fixBy p τ
      x = e · num s
      j = slotOf slot (map rank (bestBy p e s))

  -- The least code read as a rank is the least decoded rank.
  private
    read-rank : ∀ r → At.reading P r ≡ map rank r
    read-rank nothing = refl
    read-rank (just c) = decodes c

    mapped : ∀ o n → map rank (betterBy o n) ≡ D.better (map rank o) (map rank n)
    mapped o nothing = refl
    mapped nothing (just c) = refl
    mapped (just o) (just c) with rank c <? rank o
    ... | yes _ = refl
    ... | no _ = refl

  agrees : ∀ p e s → map rank (bestBy p e s) ≡ D.least p e s
  agrees p e zero = refl
  agrees p e (suc s) = trans (mapped (bestBy p e s) (report p e s))
    (cong₂ D.better (agrees p e s) (sym (read-rank (report p e s))))

  fixed : ∀ p τ x → let e = fixBy p τ in
    (W e x → ∃ λ s → x ∈ history (τ (slotOf slot (D.least p e s))) s) ×
    ((∃ λ s → x ∈ history (τ (slotOf slot (D.least p e s))) s) → W e x)
  fixed p τ x = to , from
    where
      e = fixBy p τ
      chosen : ∀ s → batch e s ≡ history (τ (slotOf slot (D.least p e s))) s
      chosen s = trans (switched p τ s) (cong (λ b → history (τ (slotOf slot b)) s) (agrees p e s))

      to : W e x → ∃ λ s → x ∈ history (τ (slotOf slot (D.least p e s))) s
      to w with appears e x w
      ... | s , seen = s , subst (x ∈_) (chosen s) seen

      from : (∃ λ s → x ∈ history (τ (slotOf slot (D.least p e s))) s) → W e x
      from (s , seen) = suc s , ∈-++⁺ˡ (subst (x ∈_) (sym (chosen s)) seen)

  switching : D.Switching slot
  switching = record { fix = fixBy ; fixed = fixed }

-- At every presentation with a normal form whose order and slots tree
-- programs compute, the classes of Classes for tree programs.
module Classes (P : Presentation) (F : Form.Normal P) (C : Computed P (Form.Normal.slot F)) =
  Decoded.Classes numbering P F (By.switching P C)
