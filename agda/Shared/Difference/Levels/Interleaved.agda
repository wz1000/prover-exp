{-# OPTIONS --safe #-}

-- Index tests at ω·2 as Classes reads them, one code with 2n for n and
-- 2n + 1 for ω + n, for tree programs. Two tree programs split such a test
-- into its lower and upper blocks, halving the reports of each parity; the
-- least decoded rank is then the least lower report if there is one and the
-- least upper report otherwise, so the fixed point for the two blocks is the
-- fixed point of the decoded switching procedure.
module Shared.Difference.Levels.Interleaved where

open import Shared.Difference.Omega.Programs
open import Shared.Difference.Omega.Machine
open import Shared.Difference.Omega.Trees using (numbering)
open import Shared.Difference.Levels.OmegaTwo using (Rank; split; slot; omega·2; normal)
open import Shared.Difference.Levels.Tracking numbering omega·2 using (slotOf)
import Shared.Difference.Levels.TwoTests numbering as Two
import Shared.Difference.Levels.Decoded numbering omega·2 as Decoded
open import Shared.Difference.Levels.Classes numbering using (module At)
open import Shared.Difference.Levels.Trees using (copy₂; fixed₂)
open import Data.Fin using (Fin; zero; suc)
open import Data.Fin.Properties using (fromℕ<-cong)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat as ℕ using (ℕ)
open import Data.Nat.DivMod using (_mod_)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (yes; no)

half : ℕ → ℕ
half ℕ.zero = 0
half (ℕ.suc ℕ.zero) = 0
half (ℕ.suc (ℕ.suc c)) = ℕ.suc (half c)

parity : ℕ → Fin 2
parity ℕ.zero = zero
parity (ℕ.suc ℕ.zero) = suc zero
parity (ℕ.suc (ℕ.suc c)) = parity c

by : {A : Set} → Fin 2 → A → A → A
by zero x y = x
by (suc zero) x y = y

lower upper : Rank → Maybe ℕ
lower (inj₁ a) = just a
lower (inj₂ _) = nothing
upper (inj₁ _) = nothing
upper (inj₂ a) = just a

-- The lower and the upper report a report codes.
lowerOf upperOf : Maybe ℕ → Maybe ℕ
lowerOf nothing = nothing
lowerOf (just c) = lower (split c)
upperOf nothing = nothing
upperOf (just c) = upper (split c)

private
  twice : ∀ r → ℕ.suc (ℕ.suc r) mod 2 ≡ r mod 2
  twice r = fromℕ<-cong _ _ refl _ _

  parities : ∀ c → c mod 2 ≡ parity c
  parities ℕ.zero = refl
  parities (ℕ.suc ℕ.zero) = refl
  parities (ℕ.suc (ℕ.suc c)) = trans (twice c) (parities c)

  through : ∀ {A : Set} r (a i j : A) → select (just r) a i j ≡ by (r mod 2) i j
  through r a i j with r mod 2
  ... | zero = refl
  ... | suc zero = refl

  chosen : ∀ {A : Set} r (a i j : A) → select (just r) a i j ≡ by (parity r) i j
  chosen r a i j = trans (through r a i j) (cong (λ b → by b i j) (parities r))

  parted : ∀ c → split c ≡ by (parity c) (inj₁ (half c)) (inj₂ (half c))
  parted ℕ.zero = refl
  parted (ℕ.suc ℕ.zero) = refl
  parted (ℕ.suc (ℕ.suc c)) with split c | parted c
  ... | inj₁ _ | eq with parity c | eq
  ...   | zero | refl = refl
  ...   | suc zero | ()
  parted (ℕ.suc (ℕ.suc c)) | inj₂ _ | eq with parity c | eq
  ...   | zero | ()
  ...   | suc zero | refl = refl

  sucBy : ∀ b x y → ℕ.suc (by b x y) ≡ by b (ℕ.suc x) (ℕ.suc y)
  sucBy zero x y = refl
  sucBy (suc zero) x y = refl

  halfSuc : ∀ k → half (ℕ.suc k) ≡ by (parity k) (half k) (ℕ.suc (half k))
  halfSuc ℕ.zero = refl
  halfSuc (ℕ.suc ℕ.zero) = refl
  halfSuc (ℕ.suc (ℕ.suc k)) = trans (cong ℕ.suc (halfSuc k)) (sucBy (parity k) _ _)

-- A tree whose left half has length n halves to one of length ⌊n/2⌋.
halfStep : Tree
halfStep = branch (pair (snd ∘ fst) (const ø)) (pair snd (pair snd (pair (const ø) snd)))

halver : Tree
halver = loop (const ø) halfStep ∘ pair (const ø) ø

private
  accumulated : ℕ → Tree
  accumulated = iterate (run (const ø)) (run halfStep) ø

  stepped : ∀ k x → run halfStep ((ø · num k) · x) ≡ by (parity k) x (ø · x)
  stepped k x = trans (cong (λ n → select (just n) x x (ø · x)) (decode k)) (chosen k x x (ø · x))

  natBy : ∀ b x → nat (by b x (ø · x)) ≡ by b (nat x) (ℕ.suc (nat x))
  natBy zero x = refl
  natBy (suc zero) x = refl

  counts : ∀ k → nat (accumulated k) ≡ half k
  counts ℕ.zero = refl
  counts (ℕ.suc k) =
    trans (cong nat (stepped k (accumulated k)))
      (trans (natBy (parity k) (accumulated k))
        (trans (cong (λ m → by (parity k) m (ℕ.suc m)) (counts k)) (sym (halfSuc k))))

halves : ∀ y → nat (run halver y) ≡ half (nat y)
halves y = counts (nat y)

-- The two blocks of a test: report n when it reports 2n, or 2n + 1.
lowerTest upperTest : Tree → Tree
lowerTest p = branch p (pair (const ø) (pair (pair (halver ∘ (fst ∘ p)) (const ø)) (const ø)))
upperTest p = branch p (pair (const ø) (pair (const ø) (pair (halver ∘ (fst ∘ p)) (const ø))))

private
  pickLower : ∀ c h → nat h ≡ half c → read (by (parity c) (h · ø) ø) ≡ lower (split c)
  pickLower c h eq rewrite parted c with parity c
  ... | zero = cong just eq
  ... | suc zero = refl

  pickUpper : ∀ c h → nat h ≡ half c → read (by (parity c) ø (h · ø)) ≡ upper (split c)
  pickUpper c h eq rewrite parted c with parity c
  ... | zero = refl
  ... | suc zero = cong just eq

lowered : ∀ p x → read (run (lowerTest p) x) ≡ lowerOf (read (run p x))
lowered p x with run p x
... | ø = refl
... | y · z = trans (cong read (chosen (nat y) ø (run halver y · ø) ø)) (pickLower (nat y) (run halver y) (halves y))

uppered : ∀ p x → read (run (upperTest p) x) ≡ upperOf (read (run p x))
uppered p x with run p x
... | ø = refl
... | y · z = trans (cong read (chosen (nat y) ø ø (run halver y · ø))) (pickUpper (nat y) (run halver y) (halves y))

private
  merge : ∀ bl bu r → Decoded.better (Two.combine bl bu) (At.reading omega·2 r) ≡
    Two.combine (better bl (lowerOf r)) (better bu (upperOf r))
  merge bl bu nothing = refl
  merge bl bu (just c) with split c
  merge (just m) bu (just c) | inj₁ a with a ℕ.<? m
  ... | yes _ = refl
  ... | no _ = refl
  merge nothing (just n) (just c) | inj₁ a = refl
  merge nothing nothing (just c) | inj₁ a = refl
  merge (just m) bu (just c) | inj₂ a = refl
  merge nothing (just n) (just c) | inj₂ a with a ℕ.<? n
  ... | yes _ = refl
  ... | no _ = refl
  merge nothing nothing (just c) | inj₂ a = refl

-- The least decoded rank is that of the two blocks.
agrees : ∀ p e s → Decoded.least p e s ≡ Two.track (lowerTest p , upperTest p) e s
agrees p e ℕ.zero = refl
agrees p e (ℕ.suc s)
  rewrite lowered p (e · num s) | uppered p (e · num s) | agrees p e s =
  merge (best (lowerTest p) e s) (best (upperTest p) e s) (report p e s)

fixD : Tree → (Fin 5 → Tree) → Tree
fixD p τ = copy₂ (lowerTest p , upperTest p) τ

fixedD : ∀ p τ x → let e = fixD p τ in
  (W e x → ∃ λ s → x ∈ history (τ (slotOf slot (Decoded.least p e s))) s) ×
  ((∃ λ s → x ∈ history (τ (slotOf slot (Decoded.least p e s))) s) → W e x)
fixedD p τ x = to , from
  where
    pq = lowerTest p , upperTest p
    e = fixD p τ
    at : ℕ → Tree
    at s = τ (slotOf slot (Two.track pq e s))

    to : W e x → ∃ λ s → x ∈ history (τ (slotOf slot (Decoded.least p e s))) s
    to w with proj₁ (fixed₂ pq τ x) w
    ... | s , m = s , subst (λ r → x ∈ history (τ (slotOf slot r)) s) (sym (agrees p e s)) m

    from : (∃ λ s → x ∈ history (τ (slotOf slot (Decoded.least p e s))) s) → W e x
    from (s , m) = proj₂ (fixed₂ pq τ x) (s , subst (λ r → x ∈ history (τ (slotOf slot r)) s) (agrees p e s) m)

switching : Decoded.Switching slot
switching = record { fix = fixD ; fixed = fixedD }

-- The classes of Classes at ω·2, for tree programs.
module Classes = Decoded.Classes normal switching
