{-# OPTIONS --safe #-}

-- Index tests at ω·2 given block by block: one code reports the lower ranks
-- n, another the upper ranks ω + n, both as the index tests of the numbering.
-- The least rank by each stage is the least lower report if there is one and
-- the least upper report otherwise. What remains is the recursion theorem for
-- the procedure that copies one of five sources by that rank: the source for
-- no rank, or one for each copy of ω and parity.
open import Shared.Difference.Omega.Numbering using (Numbering)

module Shared.Difference.Levels.TwoTests (N : Numbering) where

open Numbering N
open import Shared.Difference.Omega.Programs using (better; select)
open import Shared.Difference.Omega.Traces N using (module Simulation)
open import Shared.Difference.Levels.OmegaTwo using (Rank; _<_; slot; omega·2; normal)
open import Shared.Difference.Levels.Tracking N omega·2 using (Tracking; Lower; slotOf)
open import Shared.Difference.Levels.Presentation using (module Level)
import Shared.Difference.Levels.Forward as Forward
import Shared.Difference.Levels.Theorem
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Nat.DivMod using (_mod_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat as ℕ using (ℕ; suc; _≤_; _<?_)
open import Data.Nat.Properties using (≤⇒≯)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂)
open import Relation.Nullary using (yes; no)

Tester = Code × Code

Hits : Tester → Code → Rank → Set
Hits (p , q) e (inj₁ a) = Test p e a
Hits (p , q) e (inj₂ a) = Test q e a

combine : Maybe ℕ → Maybe ℕ → Maybe Rank
combine (just m) _ = just (inj₁ m)
combine nothing (just n) = just (inj₂ n)
combine nothing nothing = nothing

track : Tester → Code → ℕ → Maybe Rank
track (p , q) e s = combine (best p e s) (best q e s)

Switch₂ : Tester → Code → (Fin 5 → Code) → Obs → Set
Switch₂ pq e τ x = ∃ λ s → x ∈ history (τ (slotOf slot (track pq e s))) s

-- No rank, lower even and odd, upper even and odd.
s₀ s₁ s₂ s₃ s₄ : Fin 5
s₀ = zero
s₁ = suc zero
s₂ = suc (suc zero)
s₃ = suc (suc (suc zero))
s₄ = suc (suc (suc (suc zero)))

-- Selecting by the lower least rank, then by the upper one, picks the slot.
nest : ∀ {A : Set} (f : Fin 5 → A) bp bq →
  select bp (select bq (f s₀) (f s₃) (f s₄)) (f s₁) (f s₂) ≡ f (slotOf slot (combine bp bq))
nest f (just m) bq with m mod 2
... | zero = refl
... | suc zero = refl
nest f nothing (just n) with n mod 2
... | zero = refl
... | suc zero = refl
nest f nothing nothing = refl

-- The recursion theorem with parameters, for the one procedure used at ω·2.
record Twice : Set where
  field
    fix₂ : Tester → (Fin 5 → Code) → Code
    fixed₂ : ∀ pq τ x → let e = fix₂ pq τ in (W e x → Switch₂ pq e τ x) × (Switch₂ pq e τ x → W e x)

private
  Below : Maybe ℕ → Maybe ℕ → Set
  Below (just a) (just b) = a ℕ.< b
  Below (just a) nothing = Data.Unit.⊤
  Below nothing _ = ⊥

  moves : ∀ r t → better r t ≡ r ⊎ Below (better r t) r
  moves r nothing = inj₁ refl
  moves nothing (just t) = inj₂ tt
  moves (just r) (just t) with t <? r
  ... | yes lt = inj₂ lt
  ... | no _ = inj₁ refl

  combined : ∀ a a′ b b′ → (a′ ≡ a ⊎ Below a′ a) → (b′ ≡ b ⊎ Below b′ b) →
    combine a′ b′ ≡ combine a b ⊎ Lower (combine a′ b′) (combine a b)
  combined a .a b .b (inj₁ refl) (inj₁ refl) = inj₁ refl
  combined (just m) .(just m) b b′ (inj₁ refl) (inj₂ _) = inj₁ refl
  combined nothing .nothing (just n) (just n′) (inj₁ refl) (inj₂ lt) = inj₂ lt
  combined nothing .nothing nothing (just n′) (inj₁ refl) (inj₂ _) = inj₂ tt
  combined (just m) (just m′) b b′ (inj₂ lt) _ = inj₂ lt
  combined nothing (just m′) (just n) b′ (inj₂ _) _ = inj₂ tt
  combined nothing (just m′) nothing b′ (inj₂ _) _ = inj₂ tt

  module Sim (p : Code) = Simulation p 0 (λ ())

  under : ∀ p e a → Test p e a → ∃ λ j → ∀ l → j ≤ l → ∃ λ m → best p e l ≡ just m × m ≤ a
  under p e a hit with Sim.bound p e a hit
  ... | j , after = j , λ l le → found l (after l le)
    where
      found : ∀ l → Sim.Under p (best p e l) a → ∃ λ m → best p e l ≡ just m × m ≤ a
      found l u with best p e l
      ... | just m = m , refl , u

tracking : Twice → Tracking slot
tracking T = record
  { Tester = Tester
  ; Hits = Hits
  ; track = track
  ; start = λ _ _ → refl
  ; step = step
  ; genuine = genuine
  ; settles = settles
  ; fix = fix₂
  ; fixed = fixed₂
  }
  where
    open Twice T

    step : ∀ pq e s → track pq e (suc s) ≡ track pq e s ⊎ Lower (track pq e (suc s)) (track pq e s)
    step (p , q) e s = combined (best p e s) _ (best q e s) _
      (moves (best p e s) (report p e s)) (moves (best q e s) (report q e s))

    genuine : ∀ pq e s r → track pq e s ≡ just r → Hits pq e r
    genuine (p , q) e s r eq with best p e s in bp | best q e s in bq | eq
    ... | just m | _ | refl = Sim.genuine p e s m bp
    ... | nothing | just n | refl = Sim.genuine q e s n bq
    ... | nothing | nothing | ()

    settles : ∀ pq e r → Hits pq e r → ∃ λ s → ∀ t → s ≤ t → ∃ λ q → track pq e t ≡ just q × (r < q → ⊥)
    settles (p , q) e (inj₁ a) hit with under p e a hit
    ... | j , after = j , λ t le → found t (after t le)
      where
        found : ∀ t → (∃ λ m → best p e t ≡ just m × m ≤ a) →
          ∃ λ r → track (p , q) e t ≡ just r × (inj₁ a < r → ⊥)
        found t (m , eq , le) = inj₁ m , cong (λ b → combine b (best q e t)) eq , ≤⇒≯ le
    settles (p , q) e (inj₂ a) hit with under q e a hit
    ... | j , after = j , λ t le → found t (after t le)
      where
        found : ∀ t → (∃ λ m → best q e t ≡ just m × m ≤ a) →
          ∃ λ r → track (p , q) e t ≡ just r × (inj₂ a < r → ⊥)
        found t (m , eq , le) with best p e t
        ... | just m′ = inj₁ m′ , refl , λ ()
        ... | nothing = inj₂ m , cong (combine nothing) eq , ≤⇒≯ le

-- The translation at ω·2 for every numbering with this fixed point.
module Theorem (T : Twice) where
  open Forward N omega·2 normal (tracking T) public using (Event; Stream; Covers; enumerate; forward)

-- And the classes on any effective space.
module Classes (T : Twice) = Shared.Difference.Levels.Theorem N omega·2 normal (tracking T)
