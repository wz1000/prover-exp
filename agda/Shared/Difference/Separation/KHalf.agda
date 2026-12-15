{-# OPTIONS --safe #-}

-- The K half of the separation, with excluded middle: if every point has a
-- name of length at most the bound of its attempt, no family of a
-- requirement puts the property at the level of the presentation. Take the
-- requirement's last attempt. If it never takes its snapshot, its two points
-- are members, so the test's least hits on both are odd; once both are read
-- the requirement acts. Otherwise, after the snapshot it carries a rank seen
-- on the side it reads next, an odd one while a side is negative and an even
-- one below it in the next round, each strictly below the last: counted
-- among the codes below the first appended at the snapshot, of which there
-- are at most J + 2 N, the schedule of B rounds can never be completed. So
-- its record changes only by raising 2 round + [negative] below 2 B, and is
-- constant from some stage on; there the least hits of its points are read
-- and change it again.
open import Shared.Difference.Omega.Numbering using (Numbering)
open import Shared.Difference.Omega.Programs using (Tree)
open import Data.List using (List)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_)

module Shared.Difference.Separation.KHalf (N : Numbering)
  (tokens : Numbering.Obs N → List (ℕ × ℕ))
  (obs : List (ℕ × ℕ) → Numbering.Obs N)
  (tokens-obs : ∀ F → tokens (obs F) ≡ F)
  (family : ℕ → ℕ → ℕ → Tree → Maybe (Numbering.Obs N))
  (bound : ℕ → ℕ) where

open Numbering N hiding (fix; fixed; Point; report)
open import Shared.Difference.Separation.Construction N tokens family bound
open import Shared.Difference.Separation.Reports N tokens family bound
open import Shared.Difference.Separation.Locality N tokens family bound
open import Shared.Difference.Separation.Objects N tokens obs tokens-obs family bound
import Shared.Difference.Separation.Order as O
import Shared.Difference.Separation.Count as Count
open import Shared.Difference.Budget using (Side; first; second; module Reserve)
open import Shared.Difference.Omega.Levels using (Classical)
open import Shared.Difference.Omega.Programs using (size)
open import Shared.Difference.Omega.Classes N using (Space)
open import Data.Bool using (Bool; true; false; _∧_; _∨_; not; T; if_then_else_)
open import Data.Bool.Properties using (∧-zeroʳ)
open import Data.Bool.ListAction using (all)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.List using ([]; _∷_)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.Maybe using (just; nothing; maybe′; is-nothing)
open import Data.Nat using (zero; suc; _+_; _*_; _∸_; _⊔_; _≤_; _<_; _≡ᵇ_; _<ᵇ_; z≤n; s≤s)
open import Data.Nat.Induction using (<-wellFounded)
import Data.Nat.Properties as ℕₚ
open import Data.Product using (Σ; ∃; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (case_of_)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open Attempt
open State
open Level.Over space
open Level using (Correct; answer; minimise)

private
  if-true : ∀ {A : Set} b {x y : A} → b ≡ true → (if b then x else y) ≡ x
  if-true true refl = refl

  if-false : ∀ {A : Set} b {x y : A} → b ≡ false → (if b then x else y) ≡ y
  if-false false refl = refl

  just-injective : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  just-injective refl = refl

  true≢false : true ≡ false → ⊥
  true≢false ()

  one≢zero : Fin.suc {1} zero ≡ zero → ⊥
  one≢zero ()

  ∧-intro : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
  ∧-intro refl refl = refl

  ∧-left : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧-left true _ = refl

  ∧-right : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧-right true eq = eq

  ∨-elim : ∀ a {b} → a ∨ b ≡ true → a ≡ true ⊎ b ≡ true
  ∨-elim true _ = inj₁ refl
  ∨-elim false eq = inj₂ eq

  ∨-left : ∀ {a} b → a ≡ true → a ∨ b ≡ true
  ∨-left b refl = refl

  fromT : ∀ {b} → T b → b ≡ true
  fromT {true} _ = refl

  not-true : ∀ {b} → not b ≡ true → b ≡ false
  not-true {false} _ = refl

  ≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
  ≡ᵇ-refl zero = refl
  ≡ᵇ-refl (suc n) = ≡ᵇ-refl n

  byBool : ∀ {X : Set} b → (b ≡ true → X) → (b ≡ false → X) → X
  byBool true t _ = t refl
  byBool false _ f = f refl

  decide : ∀ {P X : Set} → Dec P → (P → X) → (¬ P → X) → X
  decide (yes p) f _ = f p
  decide (no n) _ g = g n

  isOdd-true : ∀ {c} → isOdd c ≡ true → c ≡ suc zero
  isOdd-true {suc zero} _ = refl

  isOdd-false : ∀ {c} → isOdd c ≡ false → c ≡ zero
  isOdd-false {zero} _ = refl

  twoMore : ∀ a b → a + suc (suc b) ≡ suc (suc (a + b))
  twoMore a b = trans (ℕₚ.+-suc a (suc b)) (cong suc (ℕₚ.+-suc a b))

  all-All : ∀ {A : Set} {p : A → Bool} xs → all p xs ≡ true → All (λ x → p x ≡ true) xs
  all-All [] _ = []
  all-All (x ∷ xs) h = ∧-left _ h ∷ all-All xs (∧-right _ h)

  All-all : ∀ {A : Set} {p : A → Bool} xs → All (λ x → p x ≡ true) xs → all p xs ≡ true
  All-all [] [] = refl
  All-all (x ∷ xs) (px ∷ pxs) = ∧-intro px (All-all xs pxs)

  all-mono : ∀ {A : Set} {p q : A → Bool} → (∀ x → p x ≡ true → q x ≡ true) → ∀ xs →
    all p xs ≡ true → all q xs ≡ true
  all-mono f [] _ = refl
  all-mono f (x ∷ xs) h = ∧-intro (f x (∧-left _ h)) (all-mono f xs (∧-right _ h))

  hitIn-mono : ∀ {at at′ : Obs → Bool} → (∀ v → at v ≡ true → at′ v ≡ true) → ∀ m →
    hitIn at m ≡ true → hitIn at′ m ≡ true
  hitIn-mono f (just v) h = f v h

-- A token held in a round is held in every later round, by either side.
holds-up : ∀ τ j σ σ′ x → holds τ j σ x ≡ true → holds τ (suc j) σ′ x ≡ true
holds-up τ j σ σ′ (τ′ , zero) h = h
holds-up τ j σ σ′ (τ′ , suc c) h =
  ∧-intro (∧-left (τ ≡ᵇ τ′) h) (∨-left _ (later (∨-elim (c <ᵇ j * 2) (∧-right (τ ≡ᵇ τ′) h))))
  where
    sideBelow : ∀ σ → j * 2 + side σ < suc j * 2
    sideBelow first = s≤s (ℕₚ.≤-trans (ℕₚ.≤-reflexive (ℕₚ.+-identityʳ (j * 2))) (ℕₚ.n≤1+n _))
    sideBelow second = s≤s (ℕₚ.≤-reflexive (ℕₚ.+-comm (j * 2) 1))

    later : (c <ᵇ j * 2) ≡ true ⊎ (c ≡ᵇ j * 2 + side σ) ≡ true → (c <ᵇ suc j * 2) ≡ true
    later (inj₁ lt) = fromT (ℕₚ.<⇒<ᵇ (ℕₚ.<-≤-trans (ℕₚ.<ᵇ⇒< c _ (subst T (sym lt) tt)) (ℕₚ.m≤n+m (j * 2) 2)))
    later (inj₂ eq) = fromT (ℕₚ.<⇒<ᵇ (subst (_< suc j * 2) (sym (ℕₚ.≡ᵇ⇒≡ c _ (subst T (sym eq) tt))) (sideBelow σ)))

holds-mono : ∀ τ σ x {j j′} → j ≤ j′ → holds τ j σ x ≡ true → holds τ j′ σ x ≡ true
holds-mono τ σ x {j} {j′} le h with ℕₚ.m≤n⇒m<n∨m≡n le
... | inj₂ refl = h
... | inj₁ (s≤s {n = j″} lt) = holds-up τ j″ σ σ x (holds-mono τ σ x lt h)

-- The family shows rank r on the point by stage t.
Seen : ℕ → ℕ → (Obs → Bool) → ℕ → ℕ → Set
Seen i k at t r = r < t × ∃ λ z → size z ≤ t × hitIn at (family i k r z) ≡ true

seen-later : ∀ {i k at t u r} → t ≤ u → Seen i k at t r → Seen i k at u r
seen-later le (lt , z , sz , h) = ℕₚ.<-≤-trans lt le , z , ℕₚ.≤-trans sz le , h

-- What a round's point shows, the next round's points show.
seen-up : ∀ {i k t r} τ j σ σ′ → Seen i k (inside τ j σ) t r → Seen i k (inside τ (suc j) σ′) t r
seen-up {i} {k} {r = r} τ j σ σ′ (lt , z , sz , h) =
  lt , z , sz , hitIn-mono (λ v → all-mono (holds-up τ j σ σ′) (tokens v)) (family i k r z) h

-- No report lies above a rank seen by then.
notAbove : ∀ i k at t {r q} → Seen i k at t r → report i k at t ≡ just q →
  ¬ (Built.keyOf r O.≺ Built.keyOf q)
notAbove i k at t {r} (lt , z , sz , h) eq =
  let q′ , eq′ , nb = reports i k at t lt sz h
  in subst (λ x → ¬ (Built.keyOf r O.≺ Built.keyOf x)) (just-injective (trans (sym eq′) eq)) nb

-- A least hit seen by a stage is reported there.
settledAt : ∀ i k at t {m} → Seen i k at t m →
  (∀ q → Seen i k at t q → ¬ (Built.keyOf q O.≺ Built.keyOf m)) → report i k at t ≡ just m
settledAt i k at t {m} (lt , z , sz , h) least =
  let q , eq , nb = reports i k at t lt sz h
  in trans eq (cong just (sameRank q (O.compare (Built.keyOf q) (Built.keyOf m)) nb (least q (reported i k at t eq))))
  where
    sameRank : ∀ q → Built.keyOf q O.≺ Built.keyOf m ⊎ Built.keyOf q ≡ Built.keyOf m ⊎ Built.keyOf m O.≺ Built.keyOf q →
      ¬ (Built.keyOf m O.≺ Built.keyOf q) → ¬ (Built.keyOf q O.≺ Built.keyOf m) → q ≡ m
    sameRank q (inj₁ qm) _ nq = ⊥-elim (nq qm)
    sameRank q (inj₂ (inj₁ e)) _ _ = Built.injective {q} {m} e
    sameRank q (inj₂ (inj₂ mq)) nm _ = ⊥-elim (nm mq)

-- The rank an attempt reads on a side at a stage is the report there.
opaque
  unfolding report

  minimum-report : ∀ t τ A σ →
    Step.minimum (states t) t τ A σ ≡ report (req A) (bound τ) (inside τ (round A) σ) t
  minimum-report t τ A σ = refl

colourAt : ∀ t {r} → r < t → colour (order (states t)) r ≡ Built.colour r
colourAt t lt = cong (λ x → O.bit (O.offset x)) (keyAt t lt)

round-mono : ∀ τ {t u} → τ < made (states t) → t ≤ u →
  round (attempts (states t) τ) ≤ round (attempts (states u) τ)
round-mono τ {t} {u} lt le with ℕₚ.m≤n⇒m<n∨m≡n le
... | inj₂ refl = ℕₚ.≤-refl
... | inj₁ (s≤s {n = u′} tu) = ℕₚ.≤-trans (round-mono τ lt tu)
  (subst (λ B → round (attempts (states u′) τ) ≤ round B)
    (sym (Facts.attempts′-old (states u′) u′ (ℕₚ.<-≤-trans lt (made-mono tu))))
    (Moves.round-moved (states u′) u′ τ))

designation-positive : ∀ {A σ} → phase A ≡ positive → designation A σ ≡ suc zero
designation-positive {attempt r m j φ a sn} refl = refl

designation-negative : ∀ {A σ} → phase A ≡ negative σ → designation A σ ≡ zero
designation-negative {attempt r m j φ a sn} {first} refl = refl
designation-negative {attempt r m j φ a sn} {second} refl = refl

-- The decisions of one stage, for any state.
module Decisions (s : State) (t : ℕ) where
  open Step s t hiding (requests)

  local-decides : ∀ τ A S → decides τ A ≡ true →
    local τ A S ≡ record A { phase = negative (choose t τ (round A) S) }
  local-decides τ A S d = if-true (decides τ A) d

  local-finishes : ∀ τ A S → decides τ A ≡ false → finishes τ A ≡ true → further A S ≡ true →
    local τ A S ≡ record A { round = suc (round A) ; phase = positive }
  local-finishes τ A S d f u =
    trans (if-false (decides τ A) d) (trans (if-true (finishes τ A) f) (if-true (further A S) u))

  local-stops : ∀ τ A S → decides τ A ≡ false → finishes τ A ≡ true → further A S ≡ false →
    local τ A S ≡ record A { active = false }
  local-stops τ A S d f u =
    trans (if-false (decides τ A) d) (trans (if-true (finishes τ A) f) (if-false (further A S) u))

  local-waits : ∀ τ A S → decides τ A ≡ false → finishes τ A ≡ false → local τ A S ≡ A
  local-waits τ A S d f = trans (if-false (decides τ A) d) (if-false (finishes τ A) f)

  decides-positive : ∀ τ {A} → active A ≡ true → phase A ≡ positive → decides τ A ≡ bothOdd τ A
  decides-positive τ {A} a p = cong₂ (λ x y → x ∧ (isPositive y ∧ bothOdd τ A)) a p

  decides-negative : ∀ τ {A σ} → phase A ≡ negative σ → decides τ A ≡ false
  decides-negative τ {A} p = trans (cong (λ y → active A ∧ (isPositive y ∧ bothOdd τ A)) p) (∧-zeroʳ (active A))

  finishes-negative : ∀ τ {A σ} → active A ≡ true → phase A ≡ negative σ →
    finishes τ A ≡ evenly (order s) (minimum τ A σ)
  finishes-negative τ {attempt r m j φ a sn} refl refl = refl

  finishes-positive : ∀ τ {A} → phase A ≡ positive → finishes τ A ≡ false
  finishes-positive τ {attempt r m j φ a sn} refl = ∧-zeroʳ a

  oddly-elim : ∀ m → oddly (order s) m ≡ true → ∃ λ r → m ≡ just r × isOdd (colour (order s) r) ≡ true
  oddly-elim (just r) e = r , refl , e

  bothOdd-elim : ∀ τ A → bothOdd τ A ≡ true → ∀ σ →
    ∃ λ r → minimum τ A σ ≡ just r × isOdd (colour (order s) r) ≡ true
  bothOdd-elim τ A b first = oddly-elim (minimum τ A first) (∧-left _ b)
  bothOdd-elim τ A b second = oddly-elim (minimum τ A second) (∧-right _ b)

  bothOdd-intro : ∀ τ A {r₁ r₂} → minimum τ A first ≡ just r₁ → isOdd (colour (order s) r₁) ≡ true →
    minimum τ A second ≡ just r₂ → isOdd (colour (order s) r₂) ≡ true → bothOdd τ A ≡ true
  bothOdd-intro τ A m₁ o₁ m₂ o₂ =
    ∧-intro (trans (cong (oddly (order s)) m₁) o₁) (trans (cong (oddly (order s)) m₂) o₂)

  evenly-elim : ∀ m → evenly (order s) m ≡ true → ∃ λ r → m ≡ just r × isOdd (colour (order s) r) ≡ false
  evenly-elim (just r) e = r , refl , not-true e

  evenly-intro : ∀ {m r} → m ≡ just r → isOdd (colour (order s) r) ≡ false → evenly (order s) m ≡ true
  evenly-intro refl o = cong not o

  wants-intro : ∀ τ → active (attempts s τ) ≡ true → snap (attempts s τ) ≡ nothing →
    phase (attempts s τ) ≡ positive → bothOdd τ (attempts s τ) ≡ true → isCurrent τ ≡ true → wants τ ≡ true
  wants-intro τ a sn p b c = ∧-intro a (∧-intro (cong is-nothing sn) (∧-intro (cong isPositive p) (∧-intro b c)))

  wants-bothOdd : ∀ τ → wants τ ≡ true → bothOdd τ (attempts s τ) ≡ true
  wants-bothOdd τ w = ∧-left (bothOdd τ A) (∧-right (isPositive (phase A))
    (∧-right (is-nothing (snap A)) (∧-right (active A) w)))
    where A = attempts s τ

  isCurrent-intro : ∀ τ {i} → current s i ≡ just τ → req (attempts s τ) ≡ i → isCurrent τ ≡ true
  isCurrent-intro τ c r = trans (cong (λ x → maybe′ (λ τ′ → τ′ ≡ᵇ τ) false (current s x)) r)
    (trans (cong (maybe′ (λ τ′ → τ′ ≡ᵇ τ) false) c) (≡ᵇ-refl τ))

  acting-intro : ∀ {i τ} → current s i ≡ just τ → wants τ ≡ true → acting i ≡ true
  acting-intro c w = trans (cong (maybe′ wants false) c) w

  further-true : ∀ A S → further A S ≡ true → suc (round A) < roundsOf S
  further-true A S u = ℕₚ.<ᵇ⇒< _ _ (subst T (sym u) tt)

  further-false : ∀ A S → further A S ≡ false → roundsOf S ≤ suc (round A)
  further-false A S u = ℕₚ.≮⇒≥ λ lt → true≢false (trans (sym (fromT (ℕₚ.<⇒<ᵇ lt))) u)

-- Classically, what changes only by raising a bounded measure is constant from some stage on.
settle : Classical → ∀ {A : Set} (g : ℕ → A) (μ : A → ℕ) M T₀ →
  (∀ t → T₀ ≤ t → μ (g t) < M) →
  (∀ t → T₀ ≤ t → g (suc t) ≡ g t ⊎ μ (g (suc t)) ≡ suc (μ (g t))) →
  ∃ λ T → T₀ ≤ T × ∀ t → T ≤ t → g t ≡ g T
settle lem {A} g μ M T₀ bnd step = go T₀ ℕₚ.≤-refl (<-wellFounded (M ∸ μ (g T₀)))
  where
    rises : ∀ T → T₀ ≤ T → ∀ t → T ≤ t → μ (g T) ≤ μ (g t)
    rises T le t Tt with ℕₚ.m≤n⇒m<n∨m≡n Tt
    ... | inj₂ refl = ℕₚ.≤-refl
    ... | inj₁ (s≤s {n = t′} lt) with step t′ (ℕₚ.≤-trans le lt)
    ...   | inj₁ eq = subst (μ (g T) ≤_) (cong μ (sym eq)) (rises T le t′ lt)
    ...   | inj₂ up = subst (μ (g T) ≤_) (sym up) (ℕₚ.m≤n⇒m≤1+n (rises T le t′ lt))

    go : ∀ T → T₀ ≤ T → Acc _<_ (M ∸ μ (g T)) → ∃ λ T′ → T₀ ≤ T′ × ∀ t → T′ ≤ t → g t ≡ g T′
    go T le (acc rs) = decide (lem (∃ λ t → T ≤ t × ¬ (g (suc t) ≡ g t))) moves stays
      where
        stays : ¬ (∃ λ t → T ≤ t × ¬ (g (suc t) ≡ g t)) → ∃ λ T′ → T₀ ≤ T′ × ∀ t → T′ ≤ t → g t ≡ g T′
        stays none = T , le , still
          where
            still : ∀ t → T ≤ t → g t ≡ g T
            still t Tt with ℕₚ.m≤n⇒m<n∨m≡n Tt
            ... | inj₂ refl = refl
            ... | inj₁ (s≤s {n = t′} lt) with step t′ (ℕₚ.≤-trans le lt)
            ...   | inj₁ eq = trans eq (still t′ lt)
            ...   | inj₂ up = ⊥-elim (none (t′ , lt , λ eq → ℕₚ.1+n≢n (sym (trans (cong μ (sym eq)) up))))

        moves : (∃ λ t → T ≤ t × ¬ (g (suc t) ≡ g t)) → ∃ λ T′ → T₀ ≤ T′ × ∀ t → T′ ≤ t → g t ≡ g T′
        moves (t , Tt , ne) with step t (ℕₚ.≤-trans le Tt)
        ... | inj₁ eq = ⊥-elim (ne eq)
        ... | inj₂ up = go (suc t) (ℕₚ.≤-trans le (ℕₚ.m≤n⇒m≤1+n Tt)) (rs smaller)
          where
            smaller : M ∸ μ (g (suc t)) < M ∸ μ (g T)
            smaller = ℕₚ.∸-monoʳ-< (ℕₚ.≤-trans (s≤s (rises T le t Tt)) (ℕₚ.≤-reflexive (sym up)))
              (ℕₚ.<⇒≤ (bnd (suc t) (ℕₚ.≤-trans le (ℕₚ.m≤n⇒m≤1+n Tt))))

-- Its measure: two per round, one more for the negative phase.
neg : Phase → ℕ
neg positive = 0
neg (negative _) = 1

μ : Attempt → ℕ
μ B = neg (phase B) + round B * 2

-- With excluded middle a requirement's last attempt defeats its family.
module Defeat (lem : Classical)
  (named : ∀ (x : Point) → Bounded (bound (proj₁ (proj₁ x))) (Space.E space x))
  (i : ℕ) (ok : Cases.KBy (family i) property) where

  lastOf : ∃ λ τ → ∃ λ S → ∀ t → S ≤ t → current (states t) i ≡ just τ
  lastOf = decide (lem (∃ λ τ → ∃ λ S → ∀ t → S ≤ t → current (states t) i ≡ just τ)) (λ l → l)
    (λ n → ⊥-elim (last i n))

  τ = proj₁ lastOf
  S = proj₁ (proj₂ lastOf)
  k = bound τ

  cur : ∀ t → S ≤ t → current (states t) i ≡ just τ
  cur = proj₂ (proj₂ lastOf)

  -- The points of the attempt, when its record is constant from T on.
  module Constant (T : ℕ) (cT : current (states T) i ≡ just τ)
    (const : ∀ t → T ≤ t → attempts (states t) τ ≡ attempts (states T) τ) where

    A = attempts (states T) τ
    j = round A

    madeT : τ < made (states T)
    madeT = proj₁ (invariant T cT)

    reqT : req A ≡ i
    reqT = proj₂ (invariant T cT)

    point : Side → Point
    point σ = (τ , σ , designation A σ) , T , λ t le → cong (λ B → designation B σ) (const t le)

    held : ∀ σ x → Holds τ σ x → holds τ j σ x ≡ true
    held σ x (t , lt , h) = holds-mono τ σ x (rounds t lt) h
      where
        rounds : ∀ t → τ < made (states t) → round (attempts (states t) τ) ≤ j
        rounds t lt = case ℕₚ.≤-total t T of λ
          { (inj₁ tT) → round-mono τ lt tT
          ; (inj₂ Tt) → ℕₚ.≤-reflexive (cong round (const t Tt)) }

    -- Being in an open of the family is a hit on the point of the last round.
    toHit : ∀ σ r → InOpen (family i) k (point σ) r →
      ∃ λ z → hitIn (inside τ j σ) (family i k r z) ≡ true
    toHit σ r (z , v , eq , ev) =
      z , trans (cong (hitIn (inside τ j σ)) eq) (All-all (tokens v) (All.map (λ {x} h → held σ x h) ev))

    fromHit : ∀ σ r z → hitIn (inside τ j σ) (family i k r z) ≡ true → InOpen (family i) k (point σ) r
    fromHit σ r z h = byMaybe (family i k r z) refl h
      where
        byMaybe : ∀ m → family i k r z ≡ m → hitIn (inside τ j σ) m ≡ true → InOpen (family i) k (point σ) r
        byMaybe (just v) e h′ = z , v , e , All.map (λ hx → T , madeT , hx) (all-All (tokens v) h′)

    verdict : ∀ σ → Correct (InOpen (family i) k (point σ)) (answer (designation A σ))
    verdict σ = ok k (point σ) (named (point σ))

    Least : Side → ℕ → Set
    Least σ m = ∀ q z → hitIn (inside τ j σ) (family i k q z) ≡ true → ¬ (Built.keyOf q O.≺ Built.keyOf m)

    -- The least hit on a side, from any hit, with the colour the test gives it.
    leastHit : ∀ σ {r z} → hitIn (inside τ j σ) (family i k r z) ≡ true →
      ∃ λ m → ∃ λ z′ → hitIn (inside τ j σ) (family i k m z′) ≡ true × Least σ m ×
        Built.colour m ≡ answer (designation A σ)
    leastHit σ {r} {z} h =
      let m , hm , below = minimise lem (InOpen (family i) k (point σ)) r (fromHit σ r z h)
          z′ , h′ = toHit σ m hm
      in m , z′ , h′ , (λ q z″ hq qm → below q (fromHit σ q z″ hq) qm) , proj₁ (verdict σ) m hm below

    -- A member has a hit.
    someHit : ∀ σ → designation A σ ≡ suc zero → ∃ λ r → ∃ λ z → hitIn (inside τ j σ) (family i k r z) ≡ true
    someHit σ b = decide (lem (∃ (InOpen (family i) k (point σ))))
      (λ { (r , hr) → r , toHit σ r hr })
      (λ none → ⊥-elim (zero≢one (trans (proj₂ (verdict σ) λ q hq → none (q , hq)) (cong answer b))))
      where
        zero≢one : Fin.zero {1} ≡ suc zero → ⊥
        zero≢one ()

    -- From a late enough stage the attempt reads the least hit.
    reads : ∀ σ {m z} → hitIn (inside τ j σ) (family i k m z) ≡ true → Least σ m →
      ∀ t → T ≤ t → m < t → size z ≤ t → Step.minimum (states t) t τ (attempts (states t) τ) σ ≡ just m
    reads σ {m} {z} h least t Tt mt zt =
      trans (minimum-report t τ (attempts (states t) τ) σ)
        (trans (cong (λ B → report (req B) k (inside τ (round B) σ) t) (const t Tt))
          (trans (cong (λ x → report x k (inside τ j σ) t) reqT)
            (settledAt i k (inside τ j σ) t (mt , z , zt , h) λ q (_ , z″ , _ , hq) → least q z″ hq)))

    -- A member's least hit is odd, and read so.
    oddRead : ∀ σ → designation A σ ≡ suc zero →
      ∃ λ m → ∃ λ z → ∀ t → T ≤ t → m < t → size z ≤ t →
        Step.minimum (states t) t τ (attempts (states t) τ) σ ≡ just m ×
        isOdd (colour (order (states t)) m) ≡ true
    oddRead σ b =
      let r , z , h = someHit σ b
          m , z′ , h′ , least , c = leastHit σ h
      in m , z′ , λ t Tt mt zt → reads σ h′ least t Tt mt zt ,
        cong isOdd (trans (colourAt t mt) (trans c (cong answer b)))

    -- Some stage after T reads both members' least hits.
    lateStage : ∀ n → designation A first ≡ suc zero → designation A second ≡ suc zero →
      ∃ λ t → T ≤ t × n < t × Step.bothOdd (states t) t τ (attempts (states t) τ) ≡ true
    lateStage n b₁ b₂ =
      let m₁ , z₁ , r₁ = oddRead first b₁
          m₂ , z₂ , r₂ = oddRead second b₂
          X = T ⊔ m₁ ⊔ size z₁ ⊔ m₂ ⊔ size z₂ ⊔ n
          t = suc X
          le₁ : T ⊔ m₁ ⊔ size z₁ ⊔ m₂ ⊔ size z₂ ≤ X
          le₁ = ℕₚ.m≤m⊔n _ n
          le₂ : T ⊔ m₁ ⊔ size z₁ ⊔ m₂ ≤ X
          le₂ = ℕₚ.≤-trans (ℕₚ.m≤m⊔n _ (size z₂)) le₁
          le₃ : T ⊔ m₁ ⊔ size z₁ ≤ X
          le₃ = ℕₚ.≤-trans (ℕₚ.m≤m⊔n _ m₂) le₂
          le₄ : T ⊔ m₁ ≤ X
          le₄ = ℕₚ.≤-trans (ℕₚ.m≤m⊔n _ (size z₁)) le₃
          Tt : T ≤ t
          Tt = ℕₚ.m≤n⇒m≤1+n (ℕₚ.≤-trans (ℕₚ.m≤m⊔n T m₁) le₄)
          o₁ = r₁ t Tt (s≤s (ℕₚ.≤-trans (ℕₚ.m≤n⊔m T m₁) le₄))
            (ℕₚ.m≤n⇒m≤1+n (ℕₚ.≤-trans (ℕₚ.m≤n⊔m _ (size z₁)) le₃))
          o₂ = r₂ t Tt (s≤s (ℕₚ.≤-trans (ℕₚ.m≤n⊔m _ m₂) le₂))
            (ℕₚ.m≤n⇒m≤1+n (ℕₚ.≤-trans (ℕₚ.m≤n⊔m _ (size z₂)) le₁))
      in t , Tt , s≤s (ℕₚ.m≤n⊔m _ n) ,
        Decisions.bothOdd-intro (states t) t τ (attempts (states t) τ) (proj₁ o₁) (proj₂ o₁) (proj₁ o₂) (proj₂ o₂)

  -- If the last attempt never takes its snapshot, its requirement acts once both least hits are read.
  module Never (never : ¬ (∃ λ u → Acts i u × current (states u) i ≡ just τ)) where

    unsnappedAt : ∀ t → S ≤ t → snap (attempts (states t) τ) ≡ nothing
    unsnappedAt t le = byMaybe (snap (attempts (states t) τ)) refl
      where
        byMaybe : ∀ m → snap (attempts (states t) τ) ≡ m → snap (attempts (states t) τ) ≡ nothing
        byMaybe nothing e = e
        byMaybe (just S′) e = let u , _ , act , cu = snapWitness t (cur t le) e in ⊥-elim (never (u , act , cu))

    notSnapping : ∀ t → S ≤ t → Step.snapping (states t) t τ ≡ false
    notSnapping t le = byBool (Step.snapping (states t) t τ)
      (λ e → ⊥-elim (never (t , Moves.snapping-acts (states t) t e (proj₂ (invariant t (cur t le))) , cur t le)))
      (λ e → e)

    unchanged : ∀ t → S ≤ t → attempts (states (suc t)) τ ≡ attempts (states t) τ
    unchanged t le = trans (Facts.attempts′-old s t lt) (trans (if-false (Step.snapping s t τ) (notSnapping t le))
      (trans (if-false (Step.cancelling s t τ) (Moves.kept-cancelling s t i kept (proj₂ (invariant t (cur t le)))))
        (cong (maybe′ (Step.local s t τ B) B) (unsnappedAt t le))))
      where
        s = states t
        B = attempts s τ
        lt = proj₁ (invariant t (cur t le))

        keptOf : (Step.kept s t i ≡ just τ) ⊎ (∃ λ k′ → position i (Step.missing s t) ≡ just k′ × τ ≡ made s + k′) →
          Step.kept s t i ≡ just τ
        keptOf (inj₁ e) = e
        keptOf (inj₂ (k′ , _ , e)) =
          ⊥-elim (ℕₚ.<-irrefl refl (ℕₚ.≤-<-trans (ℕₚ.m≤m+n (made s) k′) (subst (_< made s) e lt)))

        kept : Step.kept s t i ≡ just τ
        kept = keptOf (Facts.current′-new s t i (cur (suc t) (ℕₚ.m≤n⇒m≤1+n le)))

    const : ∀ t → S ≤ t → attempts (states t) τ ≡ attempts (states S) τ
    const t le = go (t ∸ S) t (ℕₚ.m+[n∸m]≡n le)
      where
        go : ∀ n t → S + n ≡ t → attempts (states t) τ ≡ attempts (states S) τ
        go zero t e = cong (λ v → attempts (states v) τ) (sym (trans (sym (ℕₚ.+-identityʳ S)) e))
        go (suc n) t e = trans (cong (λ v → attempts (states v) τ) (sym (trans (sym (ℕₚ.+-suc S n)) e)))
          (trans (unchanged (S + n) (ℕₚ.m≤m+n S n)) (go n (S + n) refl))

    open Constant S (cur S ℕₚ.≤-refl) const

    fresh : Unsnapped A
    fresh = unsnapped S (cur S ℕₚ.≤-refl) (unsnappedAt S ℕₚ.≤-refl)


    contradiction : ⊥
    contradiction = onStage (lateStage i (designation-positive {A} {first} (proj₁ (proj₂ fresh)))
      (designation-positive {A} {second} (proj₁ (proj₂ fresh))))
      where
        onStage : (∃ λ t → S ≤ t × i < t × Step.bothOdd (states t) t τ (attempts (states t) τ) ≡ true) → ⊥
        onStage (t , St , it , both) = byOrder (ℕₚ.m≤n⇒m<n∨m≡n (proj₂ (proj₂ acts)))
          where
            s = states t
            e = const t St
            ready : Step.wants s t τ ≡ true
            ready = Decisions.wants-intro s t τ (trans (cong active e) (proj₁ fresh)) (unsnappedAt t St)
              (trans (cong phase e) (proj₁ (proj₂ fresh))) both
              (Decisions.isCurrent-intro s t τ (cur t St) (proj₂ (invariant t (cur t St))))
            acts = Moves.actor-first s t it (Decisions.acting-intro s t (cur t St) ready)
            a = proj₁ acts

            byOrder : a < i ⊎ a ≡ i → ⊥
            byOrder (inj₁ lt) = Moves.lost s t (proj₁ (proj₂ acts)) lt (proj₁ (invariant t (cur t St)))
              (cur (suc t) (ℕₚ.m≤n⇒m≤1+n St))
            byOrder (inj₂ eq) = never (t , subst (λ x → Step.actor s t ≡ just x) eq (proj₁ (proj₂ acts)) , cur t St)

  -- If the last attempt takes its snapshot, it carries evidence that bounds its rounds.
  module Taken (t₀ : ℕ) (acts : Acts i t₀) (cur₀ : current (states t₀) i ≡ just τ) where

    stays : ∀ t → t₀ ≤ t → current (states t) i ≡ just τ
    stays t le = between cur₀ (cur (t ⊔ S) (ℕₚ.m≤n⊔m t S)) t le (ℕₚ.m≤m⊔n t S)

    open AfterSnapshot i τ t₀ acts cur₀ stays

    Bn = roundsOf Sn
    σ₀ = choose t₀ τ 0 Sn

    read≡ : ∀ t B σ → req B ≡ i → Step.minimum (states t) t τ B σ ≡ report i k (inside τ (round B) σ) t
    read≡ t B σ r = trans (minimum-report t τ B σ) (cong (λ x → report x k (inside τ (round B) σ) t) r)

    -- The odd rank read at the snapshot on the side made negative.
    opening : ∃ λ o → Step.minimum s₀ t₀ τ A₀ σ₀ ≡ just o × isOdd (colour (order s₀) o) ≡ true
    opening = Decisions.bothOdd-elim s₀ t₀ τ A₀ ready σ₀
      where
        wants₀ : Step.wants s₀ t₀ τ ≡ true
        wants₀ = trans (sym (cong (maybe′ (Step.wants s₀ t₀) false) cur₀)) (Moves.actor-acting s₀ t₀ acts)

        ready : Step.bothOdd s₀ t₀ τ A₀ ≡ true
        ready = Decisions.wants-bothOdd s₀ t₀ τ wants₀

    o₀ = proj₁ opening

    seen₀ : Seen i k (inside τ (round A₀) σ₀) t₀ o₀
    seen₀ = reported i k _ t₀ (trans (sym (read≡ t₀ A₀ σ₀ (req₀ t₀ ℕₚ.≤-refl))) (proj₁ (proj₂ opening)))

    colour₀ : Built.colour o₀ ≡ suc zero
    colour₀ = isOdd-true (trans (sym (cong isOdd (colourAt t₀ (proj₁ seen₀)))) (proj₂ (proj₂ opening)))

    o₀<J : o₀ < J
    o₀<J = ℕₚ.<-≤-trans (proj₁ seen₀) (ℕₚ.≤-trans (ℕₚ.m≤m*n t₀ 2)
      (subst (t₀ * 2 ≤_) (cong O.State.count (sym (ordered t₀))) (Built.counted t₀)))

    o₀<L : o₀ < L
    o₀<L = ℕₚ.<-≤-trans o₀<J J≤L

    open Count {Built._<_} (λ q r → Built.keyOf q O.≺? Built.keyOf r) O.≺-irrefl O.≺-trans

    -- The codes below the first appended at the snapshot that lie below a code.
    pos : ℕ → ℕ
    pos r = under r L

    Below : ℕ → Set
    Below w = w ≡ o₀ ⊎ Built.keyOf w O.≺ Built.keyOf o₀

    below₀ : ∀ {e w} → Built.keyOf e O.≺ Built.keyOf w → Below w → Built.keyOf e O.≺ Built.keyOf o₀
    below₀ ew (inj₁ refl) = ew
    below₀ ew (inj₂ wo) = O.≺-trans ew wo

    belowL : ∀ {w} → Built.keyOf w O.≺ Built.keyOf o₀ → w < L
    belowL {w} wo = belowLate w o₀ o₀<J wo

    -- A rank not above another and of the other parity lies below it.
    falls : ∀ {w e} → ¬ (Built.keyOf w O.≺ Built.keyOf e) → ¬ (Built.colour e ≡ Built.colour w) →
      Built.keyOf e O.≺ Built.keyOf w
    falls {w} {e} nb ne = byCompare (O.compare (Built.keyOf e) (Built.keyOf w))
      where
        byCompare : Built.keyOf e O.≺ Built.keyOf w ⊎ Built.keyOf e ≡ Built.keyOf w ⊎ Built.keyOf w O.≺ Built.keyOf e →
          Built.keyOf e O.≺ Built.keyOf w
        byCompare (inj₁ ew) = ew
        byCompare (inj₂ (inj₁ same)) = ⊥-elim (ne (cong Built.colour (Built.injective {e} {w} same)))
        byCompare (inj₂ (inj₂ we)) = ⊥-elim (nb we)

    -- The evidence carried: while a side is negative, an odd rank seen on it at or below the
    -- first; in the next round's positive phase, an even rank below it seen on both sides.
    Evidence : ℕ → Phase → ℕ → Set
    Evidence t (negative σ) j = ∃ λ w → Seen i k (inside τ j σ) t w × Built.colour w ≡ suc zero ×
      Below w × pos w + j * 2 ≤ pos o₀
    Evidence t positive zero = ⊥
    Evidence t positive (suc j) = ∃ λ w → (∀ σ → Seen i k (inside τ (suc j) σ) t w) × Built.colour w ≡ zero ×
      Built.keyOf w O.≺ Built.keyOf o₀ × suc (pos w + j * 2) ≤ pos o₀

    Carries : ℕ → Attempt → Set
    Carries t B = active B ≡ true × snap B ≡ just Sn × round B < Bn × Evidence t (phase B) (round B)

    later′ : ∀ t φ j → Evidence t φ j → Evidence (suc t) φ j
    later′ t (negative σ) j (w , sw , c , b , p) = w , seen-later (ℕₚ.n≤1+n t) sw , c , b , p
    later′ t positive (suc j) (w , sw , c , b , p) = w , (λ σ → seen-later (ℕₚ.n≤1+n t) (sw σ)) , c , b , p

    lift : ∀ t B → Carries t B → Carries (suc t) B
    lift t B (a , sn , r , ev) = a , sn , r , later′ t (phase B) (round B) ev

    -- Completing round j would need 2 (j + 1) codes at or below the first odd rank.
    shortage : ∀ {j} → Bn ≤ suc j → suc (j * 2) ≤ pos o₀ → ⊥
    shortage {j} nf h = Reserve.shortage J (Data.List.length (Snap.early Sn))
      (ℕₚ.≤-trans (ℕₚ.*-monoˡ-≤ 2 nf) (ℕₚ.≤-trans (s≤s h) (ℕₚ.≤-trans (under-less o₀ L o₀<L) lateBound)))

    Change : Attempt → Attempt → Set
    Change B A = B ≡ A ⊎ μ B ≡ suc (μ A)

    carry : ∀ t → t₀ < t → Carries t (attempts (states t) τ) →
      Carries (suc t) (attempts (states (suc t)) τ) × Change (attempts (states (suc t)) τ) (attempts (states t) τ)
    carry t lt c = subst (λ B → Carries (suc t) B × Change B A) (sym (moves t lt)) (step (phase A) refl c)
      where
        s = states t
        A = attempts s τ
        r≡ = req₀ t (ℕₚ.<⇒≤ lt)

        Next : Set
        Next = Carries (suc t) (Step.local s t τ A Sn) × Change (Step.local s t τ A Sn) A

        via : ∀ {B} → Step.local s t τ A Sn ≡ B → Carries (suc t) B → Change B A → Next
        via e c′ ch = subst (λ B → Carries (suc t) B × Change B A) (sym e) (c′ , ch)

        step : ∀ φ → phase A ≡ φ → Carries t A → Next
        step positive p (a , sn , r , ev) = onRound (round A) refl
          where
            onRound : ∀ j → round A ≡ j → Next
            onRound zero e = ⊥-elim (subst (Evidence t positive) e (subst (λ φ → Evidence t φ (round A)) p ev))
            onRound (suc j) e = decideBoth (subst (Evidence t positive) e (subst (λ φ → Evidence t φ (round A)) p ev))
              where
                dec≡ : Step.decides s t τ A ≡ Step.bothOdd s t τ A
                dec≡ = Decisions.decides-positive s t τ {A} a p

                decideBoth : Evidence t positive (suc j) → Next
                decideBoth (w , sw , cw , wo , pw) = byBool (Step.bothOdd s t τ A) decided waiting
                  where
                    waiting : Step.bothOdd s t τ A ≡ false → Next
                    waiting b = via (Decisions.local-waits s t τ A Sn (trans dec≡ b) (Decisions.finishes-positive s t τ {A} p))
                      (lift t A (a , sn , r , ev)) (inj₁ refl)

                    decided : Step.bothOdd s t τ A ≡ true → Next
                    decided b = via (Decisions.local-decides s t τ A Sn (trans dec≡ b)) new (inj₂ up)
                      where
                        σd = choose t τ (round A) Sn
                        read = Decisions.bothOdd-elim s t τ A b σd
                        o = proj₁ read

                        rep : report i k (inside τ (round A) σd) t ≡ just o
                        rep = trans (sym (read≡ t A σd r≡)) (proj₁ (proj₂ read))

                        so = reported i k _ t rep

                        co : Built.colour o ≡ suc zero
                        co = isOdd-true (trans (sym (cong isOdd (colourAt t (proj₁ so)))) (proj₂ (proj₂ read)))

                        swd : Seen i k (inside τ (round A) σd) t w
                        swd = subst (λ x → Seen i k (inside τ x σd) t w) (sym e) (sw σd)

                        ow : Built.keyOf o O.≺ Built.keyOf w
                        ow = falls {w} {o} (notAbove i k _ t swd rep) (λ eq → one≢zero (trans (sym co) (trans eq cw)))

                        oo = O.≺-trans ow wo

                        po : pos o < pos w
                        po = under-strict {o} {w} ow L (belowL {o} oo)

                        new : Carries (suc t) (record A { phase = negative σd })
                        new = a , sn , r , o , seen-later (ℕₚ.n≤1+n t) so , co , inj₂ oo ,
                          subst (λ x → pos o + x * 2 ≤ pos o₀) (sym e)
                            (subst (_≤ pos o₀) (sym (twoMore (pos o) (j * 2)))
                              (ℕₚ.≤-trans (s≤s (ℕₚ.+-monoˡ-≤ (j * 2) po)) pw))

                        up : μ (record A { phase = negative σd }) ≡ suc (μ A)
                        up = cong (λ φ → suc (neg φ + round A * 2)) (sym p)
        step (negative σ) p (a , sn , r , ev) = completeOrWait (subst (λ φ → Evidence t φ (round A)) p ev)
          where
            dec : Step.decides s t τ A ≡ false
            dec = Decisions.decides-negative s t τ {A} p

            fin≡ : Step.finishes s t τ A ≡ evenly (order s) (Step.minimum s t τ A σ)
            fin≡ = Decisions.finishes-negative s t τ {A} a p

            completeOrWait : Evidence t (negative σ) (round A) → Next
            completeOrWait (w , sw , cw , wb , pw) = byBool (evenly (order s) (Step.minimum s t τ A σ)) completed waiting
              where
                waiting : evenly (order s) (Step.minimum s t τ A σ) ≡ false → Next
                waiting f = via (Decisions.local-waits s t τ A Sn dec (trans fin≡ f)) (lift t A (a , sn , r , ev)) (inj₁ refl)

                completed : evenly (order s) (Step.minimum s t τ A σ) ≡ true → Next
                completed f = byBool (Step.further s t A Sn) more stop
                  where
                    read = Decisions.evenly-elim s t (Step.minimum s t τ A σ) f
                    e = proj₁ read

                    rep : report i k (inside τ (round A) σ) t ≡ just e
                    rep = trans (sym (read≡ t A σ r≡)) (proj₁ (proj₂ read))

                    se = reported i k _ t rep

                    ce : Built.colour e ≡ zero
                    ce = isOdd-false (trans (sym (cong isOdd (colourAt t (proj₁ se)))) (proj₂ (proj₂ read)))

                    ew : Built.keyOf e O.≺ Built.keyOf w
                    ew = falls {w} {e} (notAbove i k _ t sw rep) (λ eq → one≢zero (trans (sym cw) (trans (sym eq) ce)))

                    eo = below₀ {e} {w} ew wb

                    pe : pos e < pos w
                    pe = under-strict {e} {w} ew L (belowL {e} eo)

                    deep : suc (pos e + round A * 2) ≤ pos o₀
                    deep = ℕₚ.≤-trans (ℕₚ.+-monoˡ-≤ (round A * 2) pe) pw

                    more : Step.further s t A Sn ≡ true → Next
                    more u = via (Decisions.local-finishes s t τ A Sn dec (trans fin≡ f) u)
                      (a , sn , Decisions.further-true s t A Sn u ,
                        e , (λ σ′ → seen-later (ℕₚ.n≤1+n t) (seen-up τ (round A) σ σ′ se)) , ce , eo , deep)
                      (inj₂ (cong (λ φ → suc (neg φ + round A * 2)) (sym p)))

                    stop : Step.further s t A Sn ≡ false → Next
                    stop u = ⊥-elim (shortage (Decisions.further-false s t A Sn u)
                      (ℕₚ.≤-trans (s≤s (ℕₚ.m≤n+m (round A * 2) (pos e))) deep))

    base : Carries (suc t₀) (attempts (states (suc t₀)) τ)
    base = subst (Carries (suc t₀)) (sym taken)
      (proj₁ fresh₀ , refl , subst (_< Bn) (sym (proj₂ (proj₂ fresh₀))) (s≤s z≤n) ,
        o₀ , seen-later (ℕₚ.n≤1+n t₀) seen₀ , colour₀ , inj₁ refl ,
        subst (λ x → pos o₀ + x * 2 ≤ pos o₀) (sym (proj₂ (proj₂ fresh₀))) (ℕₚ.≤-reflexive (ℕₚ.+-identityʳ (pos o₀))))

    carried : ∀ t → t₀ < t → Carries t (attempts (states t) τ)
    carried = after (λ t → Carries t (attempts (states t) τ)) base (λ t lt c → proj₁ (carry t lt c))

    μ-bound : ∀ B → round B < Bn → μ B < Bn * 2
    μ-bound B r = ℕₚ.<-≤-trans (s≤s (ℕₚ.+-monoˡ-≤ (round B * 2) (neg≤1 (phase B)))) (ℕₚ.*-monoˡ-≤ 2 r)
      where
        neg≤1 : ∀ φ → neg φ ≤ 1
        neg≤1 positive = z≤n
        neg≤1 (negative _) = s≤s z≤n

    -- From some stage on the record of the attempt is constant.
    settled : ∃ λ T → suc t₀ ≤ T × ∀ t → T ≤ t → attempts (states t) τ ≡ attempts (states T) τ
    settled = settle lem (λ t → attempts (states t) τ) μ (Bn * 2) (suc t₀)
      (λ t le → μ-bound (attempts (states t) τ) (proj₁ (proj₂ (proj₂ (carried t le)))))
      (λ t le → proj₂ (carry t le (carried t le)))

    Tf = proj₁ settled
    t₀<Tf = proj₁ (proj₂ settled)

    open Constant Tf (stays Tf (ℕₚ.<⇒≤ t₀<Tf)) (proj₂ (proj₂ settled))

    carriedTf = carried Tf t₀<Tf

    -- There the least hits of its points are read, and change it.
    contradiction : ⊥
    contradiction = onPhase (phase A) refl
      where
        later : ∀ t → Tf ≤ t → attempts (states (suc t)) τ ≡ Step.local (states t) t τ (attempts (states t) τ) Sn
        later t Tt = moves t (ℕₚ.<-≤-trans t₀<Tf Tt)

        back′ : ∀ t → Tf ≤ t → A ≡ attempts (states (suc t)) τ
        back′ t Tt = sym (proj₂ (proj₂ settled) (suc t) (ℕₚ.m≤n⇒m≤1+n Tt))

        onPhase : ∀ φ → phase A ≡ φ → ⊥
        onPhase positive p = onStage (lateStage 0 (designation-positive {A} {first} p) (designation-positive {A} {second} p))
          where
            onStage : (∃ λ t → Tf ≤ t × 0 < t × Step.bothOdd (states t) t τ (attempts (states t) τ) ≡ true) → ⊥
            onStage (t , Tt , _ , both) = noShift (trans (sym p) (trans (cong phase (back′ t Tt))
              (trans (cong phase (later t Tt)) (cong phase (Decisions.local-decides (states t) t τ (attempts (states t) τ) Sn dec)))))
              where
                e = proj₂ (proj₂ settled) t Tt
                dec = trans (Decisions.decides-positive (states t) t τ {attempts (states t) τ} (trans (cong active e) (proj₁ carriedTf))
                  (trans (cong phase e) p)) both
                noShift : ∀ {σ} → positive ≡ negative σ → ⊥
                noShift ()
        onPhase (negative σ) p = onEvidence (subst (λ φ → Evidence Tf φ j) p (proj₂ (proj₂ (proj₂ carriedTf))))
          where
            onEvidence : Evidence Tf (negative σ) j → ⊥
            onEvidence (w , (_ , _ , _ , hw) , _) = onLeast (leastHit σ hw)
              where
                onLeast : (∃ λ m → ∃ λ z′ → hitIn (inside τ j σ) (family i k m z′) ≡ true × Least σ m ×
                  Built.colour m ≡ answer (designation A σ)) → ⊥
                onLeast (m , z′ , h′ , least , cm) = byBool (Step.further (states t) t A* Sn) shifts stops
                  where
                    t = suc (Tf ⊔ m ⊔ size z′)
                    Tt : Tf ≤ t
                    Tt = ℕₚ.m≤n⇒m≤1+n (ℕₚ.≤-trans (ℕₚ.m≤m⊔n Tf m) (ℕₚ.m≤m⊔n _ (size z′)))
                    mt : m < t
                    mt = s≤s (ℕₚ.≤-trans (ℕₚ.m≤n⊔m Tf m) (ℕₚ.m≤m⊔n _ (size z′)))
                    zt : size z′ ≤ t
                    zt = ℕₚ.m≤n⇒m≤1+n (ℕₚ.m≤n⊔m _ (size z′))
                    e = proj₂ (proj₂ settled) t Tt
                    A* = attempts (states t) τ
                    pe = trans (cong phase e) p
                    even : isOdd (colour (order (states t)) m) ≡ false
                    even = cong isOdd (trans (colourAt t mt) (trans cm (cong answer (designation-negative {A} {σ} p))))
                    fin : Step.finishes (states t) t τ A* ≡ true
                    fin = trans (Decisions.finishes-negative (states t) t τ {A*} (trans (cong active e) (proj₁ carriedTf)) pe)
                      (Decisions.evenly-intro (states t) t (reads σ h′ least t Tt mt zt) even)
                    dec = Decisions.decides-negative (states t) t τ {A*} pe

                    shifts : Step.further (states t) t A* Sn ≡ true → ⊥
                    shifts u = noShift (trans (sym p) (trans (cong phase (back′ t Tt))
                      (trans (cong phase (later t Tt)) (cong phase (Decisions.local-finishes (states t) t τ A* Sn dec fin u)))))
                      where
                        noShift : negative σ ≡ positive → ⊥
                        noShift ()

                    stops : Step.further (states t) t A* Sn ≡ false → ⊥
                    stops u = true≢false (trans (sym (proj₁ carriedTf)) (trans (cong active (back′ t Tt))
                      (trans (cong active (later t Tt)) (cong active (Decisions.local-stops (states t) t τ A* Sn dec fin u)))))

  defeated : ⊥
  defeated = decide (lem (∃ λ t₀ → Acts i t₀ × current (states t₀) i ≡ just τ))
    (λ { (t₀ , acts , cur₀) → Taken.contradiction t₀ acts cur₀ })
    Never.contradiction

-- With excluded middle the K half holds: no family of a requirement puts the property at the
-- level, given for every point a name within the bound of its attempt.
kHalf : Classical → KHalf
kHalf lem named i ok = Defeat.defeated lem named i ok
