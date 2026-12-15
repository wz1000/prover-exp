{-# OPTIONS --safe #-}

-- One requirement of the separation at a presentation of type ω, against
-- one bounded test. Ranks are read as their positions, whose parity is that
-- of the rank. In each round the test reports, for each of two points and at
-- each stage, its least rank so far, which never increases. The attempt
-- waits until both are odd, then until the report of the side made negative
-- is even; the points of the next round extend the evidence for that even
-- rank, so their reports lie at or below it. Completed rounds give a chain of
-- ranks decreasing by two below the first odd report, so with the
-- reservation of Budget some round among the reserved ones is never
-- completed; with excluded middle, there the final report of one point has
-- the parity of the wrong answer.
module Shared.Difference.Requirement where

open import Shared.Difference.Budget using (Side; first; second; module Reserve)
open import Shared.Difference.Omega.Levels using (Classical)
open import Data.Bool using (Bool; true; false; T; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat as ℕ using (ℕ; zero; suc; _≤_; _<_; _+_; _*_; z≤n; s≤s; _⊔_)
open import Data.Nat.Induction using (<-wellFounded)
open import Data.Nat.Properties as ℕₚ using
  (≤-refl; ≤-trans; <-≤-trans; ≤-<-trans; m≤m⊔n; m≤n⊔m; ≤∧≢⇒<; n≤1+n; +-suc; +-comm)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)

odd : ℕ → Bool
odd zero = false
odd (suc n) = not (odd n)

Odd Even : ℕ → Set
Odd n = T (odd n)
Even n = T (not (odd n))

private
  notBoth : ∀ p → T p → T (not p) → ⊥
  notBoth true _ ()
  notBoth false ()

  differ : ∀ {a b} → Odd a → Even b → a ≢ b
  differ {a} o e refl = notBoth (odd a) o e

  -- An odd rank is at least 1.
  oddPositive : ∀ {a} → Odd a → 1 ≤ a
  oddPositive {zero} ()
  oddPositive {suc a} _ = s≤s z≤n

-- The least rank reported by each stage, if any.
Report : Set
Report = ℕ → Maybe ℕ

data Step : Maybe ℕ → Maybe ℕ → Set where
  wait : ∀ {m} → Step nothing m
  lower : ∀ {a b} → b ≤ a → Step (just a) (just b)

-- Once there is a report it stays and never increases.
Settles : Report → Set
Settles r = ∀ s → Step (r s) (r (suc s))

stepJust : ∀ {x y a} → Step x y → x ≡ just a → ∃ λ b → y ≡ just b × b ≤ a
stepJust (lower le) refl = _ , refl , le

later : ∀ {r} → Settles r → ∀ {s a} t → s ≤ t → r s ≡ just a → ∃ λ b → r t ≡ just b × b ≤ a
later {r} st {s} {a} t le eq = go t le
  where
    go : ∀ t → s ≤ t → ∃ λ b → r t ≡ just b × b ≤ a
    go t le with ℕₚ.m≤n⇒m<n∨m≡n le
    ... | inj₂ refl = a , eq , ≤-refl
    ... | inj₁ (s≤s {n = t′} le′) with go t′ le′
    ...   | b , eb , ba with stepJust (st t′) eb
    ...     | c , ec , cb = c , ec , ≤-trans cb ba

-- The test answers yes on a point when its final report is odd.
Final : Report → ℕ → Set
Final r a = ∃ λ s → ∀ t → s ≤ t → r t ≡ just a

Yes : Report → Set
Yes r = ∃ λ a → Final r a × Odd a

-- With excluded middle, a report that has started settles at a final value.
settled : Classical → ∀ {r} → Settles r → ∀ {s a} → r s ≡ just a → ∃ (Final r)
settled lem {r} st {s} {a} eq = go a (<-wellFounded a) s eq
  where
    go : ∀ a → Acc _<_ a → ∀ s → r s ≡ just a → ∃ (Final r)
    go a (acc rs) s eq with lem (∃ λ t → s ≤ t × ∃ λ b → r t ≡ just b × b < a)
    ... | yes (t , _ , b , eb , lt) = go b (rs lt) t eb
    ... | no none = a , s , stays
      where
        stays : ∀ t → s ≤ t → r t ≡ just a
        stays t le with later st t le eq
        ... | b , eb , ba with ℕₚ.m≤n⇒m<n∨m≡n ba
        ...   | inj₂ refl = eb
        ...   | inj₁ lt = ⊥-elim (none (t , le , b , eb , lt))

record Round : Set where
  field
    report : Side → Report
    settles : ∀ i → Settles (report i)
    negative : Side

  BothOdd : ℕ → Set
  BothOdd s = ∀ i → ∃ λ a → report i s ≡ just a × Odd a

  Decided : Set
  Decided = ∃ BothOdd

  -- The negative report is even at s.
  EvenAt : ℕ → Set
  EvenAt s = ∃ λ e → report negative s ≡ just e × Even e

  -- A positive point the test rejects before any decision, or the negative
  -- point it accepts after one.
  Misclassified : Set
  Misclassified = (¬ Decided × ∃ λ i → ¬ Yes (report i)) ⊎ (Decided × Yes (report negative))

open Round

-- A completion: a stage where both reports are odd and a later one where the negative one is even.
record Completion (R : Round) : Set where
  field
    decided completed : ℕ
    ordered : decided ≤ completed
    odds : BothOdd R decided
    evens : EvenAt R completed

  -- The ranks the construction reads: odd at the decision, even at the completion.
  oddRank evenRank : ℕ
  oddRank = proj₁ (odds (negative R))
  evenRank = proj₁ evens

  falls : evenRank < oddRank
  falls with later (settles R (negative R)) completed ordered (proj₁ (proj₂ (odds (negative R))))
  ... | b , eb , ba with trans (sym eb) (proj₁ (proj₂ evens))
  ...   | refl = ≤∧≢⇒< ba (λ eq → differ (proj₂ (proj₂ (odds (negative R)))) (proj₂ (proj₂ evens)) (sym eq))

open Completion

-- The construction acts at the first such stages.
First : ∀ {R} → Completion R → Set
First {R} C = (∀ s → s < decided C → ¬ BothOdd R s) × (∀ s → decided C ≤ s → s < completed C → ¬ EvenAt R s)

-- The next round's reports lie at or below the even rank that completed a round.
Chained : (ℕ → Round) → Set
Chained R = ∀ k (C : Completion (R k)) → First C →
  ∀ i s → ∃ λ a → report (R (suc k)) i s ≡ just a × a ≤ evenRank C

-- With excluded middle, a completion gives a first one.
private
  least : Classical → (P : ℕ → Set) → ∀ s → P s → ∃ λ m → P m × (∀ t → t < m → ¬ P t)
  least lem P s p = go s p (<-wellFounded s)
    where
      go : ∀ t → P t → Acc _<_ t → ∃ λ m → P m × (∀ u → u < m → ¬ P u)
      go t q (acc rs) with lem (∃ λ u → u < t × P u)
      ... | no none = t , q , λ u lt r → none (u , lt , r)
      ... | yes (u , lt , r) = go u r (rs lt)

  lowest : ∀ {R} (C : Completion R) d → (∀ t → t < d → ¬ BothOdd R t) → d ≤ decided C
  lowest C d below with ℕₚ.≤-<-connex d (decided C)
  ... | inj₁ le = le
  ... | inj₂ gt = ⊥-elim (below (decided C) gt (odds C))

firstOf : Classical → ∀ {R} → Completion R → ∃ λ (C : Completion R) → First C
firstOf lem {R} C with least lem (BothOdd R) (decided C) (odds C)
... | d , od , below with least lem (λ s → d ≤ s × EvenAt R s) (completed C)
      (≤-trans (lowest C d below) (ordered C) , evens C)
...   | c , (dc , ec) , before =
  record { decided = d ; completed = c ; ordered = dc ; odds = od ; evens = ec } ,
  below , λ s ds sc es → before s sc (ds , es)

-- Completed rounds: their odd ranks fall by at least two from round to round.
private
  chain : ∀ {R} → Chained R → ∀ k (C : Completion (R k)) → First C → (C′ : Completion (R (suc k))) →
    suc (suc (oddRank C′)) ≤ oddRank C
  chain {R} ch k C f C′ with ch k C f (negative (R (suc k))) (decided C′)
  ... | a , ea , ae with trans (sym ea) (proj₁ (proj₂ (odds C′ (negative (R (suc k))))))
  ...   | refl = ≤-trans (s≤s (≤∧≢⇒< ae odd≢)) (falls C)
    where
      odd≢ : oddRank C′ ≢ evenRank C
      odd≢ = differ (proj₂ (proj₂ (odds C′ (negative (R (suc k)))))) (proj₂ (proj₂ (evens C)))

-- If rounds 0 to B are completed, the first odd rank read is at least 2 B + 1.
completedRounds : Classical → ∀ {R} → Chained R → ∀ B → (∀ k → k < suc B → Completion (R k)) →
  ∃ λ (C₀ : Completion (R 0)) → suc B * 2 ≤ suc (oddRank C₀)
completedRounds lem {R} ch B all = go B 0 (s≤s ≤-refl)
  where
    go : ∀ B′ j → j + B′ < suc B → ∃ λ (C : Completion (R j)) → suc B′ * 2 ≤ suc (oddRank C)
    go zero j lt with firstOf lem (all j (subst (_< suc B) (ℕₚ.+-identityʳ j) lt))
    ... | F , _ = F , s≤s (oddPositive (proj₂ (proj₂ (odds F (negative (R j))))))
    go (suc B′) j lt with firstOf lem (all j (≤-<-trans (ℕₚ.m≤m+n j (suc B′)) lt))
    ... | F , f with go B′ (suc j) (subst (_< suc B) (+-suc j B′) lt)
    ...   | G , bound = F , ≤-trans (s≤s (s≤s bound)) (s≤s (chain ch j F f G))

-- With excluded middle, a round never completed misclassifies one of its points.
stall : Classical → ∀ R → ¬ Completion R → Misclassified R
stall lem R none with lem (Decided R)
... | no nd = inj₁ (nd , someNo (lem (Yes (report R first))) (lem (Yes (report R second))))
  where
    someNo : Dec (Yes (report R first)) → Dec (Yes (report R second)) → ∃ λ i → ¬ Yes (report R i)
    someNo (no n₁) _ = first , n₁
    someNo (yes _) (no n₂) = second , n₂
    someNo (yes (a₁ , (s₁ , f₁) , o₁)) (yes (a₂ , (s₂ , f₂) , o₂)) = ⊥-elim (nd (t , both))
      where
        t = s₁ ⊔ s₂
        both : BothOdd R t
        both first = a₁ , f₁ t (m≤m⊔n s₁ s₂) , o₁
        both second = a₂ , f₂ t (m≤n⊔m s₁ s₂) , o₂
... | yes (d , od) = inj₂ ((d , od) , accepted)
  where
    neg = negative R
    start = proj₁ (proj₂ (od neg))

    accepted : Yes (report R neg)
    accepted with settled lem (settles R neg) start
    ... | b , sf , fin = b , (sf , fin) , parity (odd b) refl
      where
        t = sf ⊔ d
        at : report R neg t ≡ just b
        at = fin t (m≤m⊔n sf d)

        parity : (p : Bool) → odd b ≡ p → Odd b
        parity true eq = subst T (sym eq) _
        parity false eq = ⊥-elim (none record
          { decided = d ; completed = t ; ordered = m≤n⊔m sf d ; odds = od
          ; evens = b , at , subst (λ p → T (not p)) (sym eq) _ })

-- One requirement with the reservation of Budget: J elements allocated at
-- the snapshot and m early indices.
module Attempt (J m : ℕ) where
  open Reserve J m

  -- The first odd reports lie among the J + 2 N positions at or below the larger.
  Reserved : Round → Set
  Reserved R₀ = ∀ s → BothOdd R₀ s → ∀ i a → report R₀ i s ≡ just a → a < J + pairs * 2

  -- Some round among the reserved ones is never completed, and there the test
  -- misclassifies one of the two points.
  stalls : Classical → ∀ R → Chained R → Reserved (R 0) →
    ∃ λ k → k < rounds × ¬ Completion (R k) × Misclassified (R k)
  stalls lem R ch res with lem (∃ λ k → k < rounds × ¬ Completion (R k))
  ... | yes (k , lt , none) = k , lt , none , stall lem (R k) none
  ... | no someNot = ⊥-elim (shortage (≤-trans count (reserved C₀)))
    where
      all : ∀ k → k < rounds → Completion (R k)
      all k lt with lem (Completion (R k))
      ... | yes C = C
      ... | no none = ⊥-elim (someNot (k , lt , none))

      counted = completedRounds lem ch (J + pairs) all
      C₀ = proj₁ counted
      count = proj₂ counted

      reserved : ∀ C → suc (oddRank C) ≤ J + pairs * 2
      reserved C = res (decided C) (odds C) (negative (R 0)) (oddRank C) (proj₁ (proj₂ (odds C (negative (R 0)))))
