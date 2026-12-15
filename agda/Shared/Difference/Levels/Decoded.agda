{-# OPTIONS --safe #-}

-- Index tests as in Classes: one code whose reports are read as codes of
-- ranks. The least rank by each stage is kept with the decidable order of the
-- presentation; it settles below every report by irreflexivity and
-- transitivity alone. What remains is the recursion theorem for the procedure
-- that copies the source of the slot of that rank.
open import Shared.Difference.Omega.Numbering using (Numbering)
open import Shared.Difference.Levels.Presentation using (Presentation)

module Shared.Difference.Levels.Decoded (N : Numbering) (P : Presentation) where

open Numbering N hiding (fix; fixed)
open Presentation P
open import Shared.Difference.Levels.Classes N using (module At)
open At P using (reading; Tests)
open import Shared.Difference.Levels.Tracking N P using (Tracking; Lower; slotOf)
open import Shared.Difference.Levels.Presentation using (Iff)
open import Shared.Difference.Omega.Classes N using (Space)
open import Shared.Difference.Omega.Levels using (Classical)
import Shared.Difference.Levels.Form as Form
import Shared.Difference.Levels.Theorem
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; _≤′_; ≤′-refl; ≤′-step)
open import Data.Nat.Properties using (≤⇒≤′)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Relation.Nullary using (yes; no; ¬_)

better : Maybe Rank → Maybe Rank → Maybe Rank
better old nothing = old
better nothing (just q) = just q
better (just r) (just q) with q <? r
... | yes _ = just q
... | no _ = just r

least : Code → Code → ℕ → Maybe Rank
least p e zero = nothing
least p e (suc s) = better (least p e s) (reading (report p e s))

record Switching {m : ℕ} (slot : Rank → Fin m) : Set where
  field
    fix : Code → (Fin (suc m) → Code) → Code
    fixed : ∀ p τ x → let e = fix p τ in
      (W e x → ∃ λ s → x ∈ history (τ (slotOf slot (least p e s))) s) ×
      ((∃ λ s → x ∈ history (τ (slotOf slot (least p e s))) s) → W e x)

private
  moves : ∀ r t → better r t ≡ r ⊎ Lower (better r t) r
  moves r nothing = inj₁ refl
  moves nothing (just t) = inj₂ tt
  moves (just r) (just t) with t <? r
  ... | yes lt = inj₂ lt
  ... | no _ = inj₁ refl

  genuine : ∀ p e s r → least p e s ≡ just r → Tests p e r
  genuine p e (suc s) r eq = check (least p e s) (reading (report p e s)) refl refl eq
    where
      check : ∀ m t → least p e s ≡ m → reading (report p e s) ≡ t → better m t ≡ just r → Tests p e r
      check m nothing prev _ refl = genuine p e s r prev
      check nothing (just _) _ now refl = s , now
      check (just m) (just t) prev now b with t <? m
      ... | yes _ = s , trans now b
      ... | no _ = genuine p e s r (trans prev b)

  Settled : Rank → Maybe Rank → Set
  Settled r m = ∃ λ q → m ≡ just q × ¬ (r < q)

  new : ∀ r m → Settled r (better m (just r))
  new r nothing = r , refl , irreflexive
  new r (just m) with r <? m
  ... | yes _ = r , refl , irreflexive
  ... | no ne = m , refl , ne

  keep : ∀ r m t → Settled r m → Settled r (better m t)
  keep r m nothing settled = settled
  keep r (just q) (just t) (.q , refl , above) with t <? q
  ... | yes lt = t , refl , λ rt → above (transitive rt lt)
  ... | no _ = q , refl , above

  settles : ∀ p e r → Tests p e r → ∃ λ s → ∀ t → s ≤ t → Settled r (least p e t)
  settles p e r (s , hit) = suc s , λ t le → go (≤⇒≤′ le)
    where
      go : ∀ {t} → suc s ≤′ t → Settled r (least p e t)
      go ≤′-refl rewrite hit = new r (least p e s)
      go {suc t} (≤′-step prev) = keep r (least p e t) (reading (report p e t)) (go prev)

tracking : ∀ {m} {slot : Rank → Fin m} → Switching slot → Tracking slot
tracking S = record
  { Tester = Code
  ; Hits = Tests
  ; track = least
  ; start = λ _ _ → refl
  ; step = λ p e s → moves (least p e s) (reading (report p e s))
  ; genuine = genuine
  ; settles = settles
  ; fix = Switching.fix S
  ; fixed = Switching.fixed S
  }

-- At a presentation with a normal form the tracked tests are the Markov
-- tests of Classes, so the class theorem is about the classes defined there.
module Classes (F : Form.Normal P) (S : Switching (Form.Normal.slot F)) (Sp : Space) where
  open Shared.Difference.Levels.Theorem N P F (tracking S) using (module Over′)
  open Over′ Sp public
  open At.Over P Sp using (MarkovBy; Markov; K; Procedure)

  same : ∀ A → Iff (Markov A) (Tracked A)
  same A = (λ m → m) , (λ m → m)

  classes : Classical → ∀ A → (Markov A → K A) × (K A → Procedure A)
  classes lem A = proj₁ (coincide lem A) , proj₁ (proj₂ (coincide lem A))
