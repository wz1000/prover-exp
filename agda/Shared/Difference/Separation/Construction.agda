{-# OPTIONS --safe #-}

-- The priority construction of the separation at one presentation of ω
-- (claim C of the presentation arguments), stage by stage. Requirement i
-- addresses the bounded test family i at the bound of each of its attempts.
-- An attempt τ has a marker pair, two points made of tokens (its tag, and a
-- private token per side and round) and rounds: both points positive until
-- the least rank so far is odd on both, then one side negative until its
-- least rank is even, then the evidence is merged into the next round. At the
-- first decision it takes its snapshot: J codes allocated, the indices of
-- length at most the stage early, N pairs inserted below the marker and B
-- appended above everything, and every attempt of lower priority cancelled.
-- At most one requirement acts so per stage; every requirement without an
-- attempt gets one. The index test follows, for each index, the designation
-- of the side whose round token alone it shows, issuing ranks from its
-- attempt's lists. Here: the process, its order as a presentation of type ω,
-- and finite injury, so that every requirement has a last attempt.
open import Shared.Difference.Omega.Numbering using (Numbering)
open import Shared.Difference.Omega.Programs using (Tree; short)
open import Data.List using (List)
open import Data.Maybe using (Maybe)
open import Data.Nat as ℕ using (ℕ)
open import Data.Product using (_×_)

module Shared.Difference.Separation.Construction (N : Numbering)
  (tokens : Numbering.Obs N → List (ℕ × ℕ))
  (family : ℕ → ℕ → ℕ → Tree → Maybe (Numbering.Obs N))
  (bound : ℕ → ℕ) where

open Numbering N hiding (fix; fixed)
open import Shared.Difference.Budget using (Side; first; second; module Reserve)
import Shared.Difference.Separation.Order as O
open import Shared.Difference.Separation.Injury using (module Priority)
open import Shared.Difference.Levels.Presentation using (Presentation)
import Shared.Difference.Levels.Separation N as Sep
open import Data.Bool using (Bool; true; false; _∧_; _∨_; not; if_then_else_; T; T?)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool.ListAction using (any; all)
open import Data.Fin using (Fin; zero; suc)
open import Data.List using ([]; _∷_; _++_; upTo; length; replicate; filterᵇ)
open import Data.Maybe using (just; nothing; maybe′; is-nothing)
open import Data.Nat using (zero; suc; _+_; _*_; _∸_; _/_; _<ᵇ_; _≤ᵇ_; _≡ᵇ_; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕₚ
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺; ∈-upTo⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (∃; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (id)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (yes; no; ¬_)

Token = ℕ × ℕ

side : Side → ℕ
side first = 0
side second = 1

-- The private token of side σ of attempt τ in round j; the tag is (τ , 0).
own : ℕ → ℕ → Side → Token
own τ j σ = τ , suc (j * 2 + side σ)

sameToken : Token → Token → Bool
sameToken (a , b) (c , d) = (a ≡ᵇ c) ∧ (b ≡ᵇ d)

-- Side σ of attempt τ in round j: its tag, the private tokens of the earlier
-- rounds and its own.
holds : ℕ → ℕ → Side → Token → Bool
holds τ j σ (τ′ , zero) = τ ≡ᵇ τ′
holds τ j σ (τ′ , suc c) = (τ ≡ᵇ τ′) ∧ ((c <ᵇ j * 2) ∨ (c ≡ᵇ j * 2 + side σ))

inside : ℕ → ℕ → Side → Obs → Bool
inside τ j σ v = all (holds τ j σ) (tokens v)

colour : O.State → ℕ → Fin 2
colour o r = O.bit (O.offset (O.State.key o r))

isOdd : Fin 2 → Bool
isOdd zero = false
isOdd (suc _) = true

lesser : O.State → Maybe ℕ → ℕ → Maybe ℕ
lesser o nothing r = just r
lesser o (just q) r with O.State.key o r O.≺? O.State.key o q
... | yes _ = just r
... | no _ = just q

-- The least rank by stage t among the opens of family i at bound k whose
-- demands the point meets.
hitIn : (Obs → Bool) → Maybe Obs → Bool
hitIn at nothing = false
hitIn at (just v) = at v

-- Some z among zs gives an open of rank r whose demands the point meets.
hits : ℕ → ℕ → (Obs → Bool) → ℕ → List Tree → Bool
hits i k at r [] = false
hits i k at r (z ∷ zs) = hitIn at (family i k r z) ∨ hits i k at r zs

leastIn : O.State → ℕ → ℕ → (Obs → Bool) → List Tree → List ℕ → Maybe ℕ
leastIn o i k at zs [] = nothing
leastIn o i k at zs (r ∷ rs) =
  if hits i k at r zs then lesser o (leastIn o i k at zs rs) r else leastIn o i k at zs rs

least : O.State → ℕ → ℕ → ℕ → (Obs → Bool) → Maybe ℕ
least o t i k at = leastIn o i k at (short t) (upTo t)

oddly evenly : O.State → Maybe ℕ → Bool
oddly o nothing = false
oddly o (just r) = isOdd (colour o r)
evenly o nothing = false
evenly o (just r) = not (isOdd (colour o r))

data Phase : Set where
  positive : Phase
  negative : Side → Phase

isPositive : Phase → Bool
isPositive positive = true
isPositive (negative _) = false

-- At stage at, with J codes allocated and the indices of length at most at
-- early: the first codes of the inserted pairs and of the appended ones.
record Snap : Set where
  constructor snapped
  field
    at J : ℕ
    early : List Code
    low late : ℕ

pairsOf roundsOf : Snap → ℕ
pairsOf S = Reserve.pairs (Snap.J S) (length (Snap.early S))
roundsOf S = Reserve.rounds (Snap.J S) (length (Snap.early S))

record Attempt : Set where
  constructor attempt
  field
    req marker round : ℕ
    phase : Phase
    active : Bool
    snap : Maybe Snap

record State : Set where
  constructor state
  field
    order : O.State
    attempts : ℕ → Attempt
    made : ℕ
    current : ℕ → Maybe ℕ

open Attempt
open State

nth : {A : Set} → List A → ℕ → Maybe A
nth [] _ = nothing
nth (x ∷ _) zero = just x
nth (_ ∷ xs) (suc n) = nth xs n

position : ℕ → List ℕ → Maybe ℕ
position i [] = nothing
position i (x ∷ xs) = if i ≡ᵇ x then just 0 else maybe′ (λ k → just (suc k)) nothing (position i xs)

firstWith : (ℕ → Bool) → List ℕ → Maybe ℕ
firstWith p [] = nothing
firstWith p (i ∷ is) = if p i then just i else firstWith p is

-- Whether index d shows token x by stage t.
shows : Code → ℕ → Token → Bool
shows d t x = any (λ v → any (sameToken x) (tokens v)) (history d t)

rule : Bool → Bool → Side
rule true false = second
rule _ _ = first

-- The early index designated in round j shows one private token: make the
-- other side negative. Each early index is designated in 2 (J + 1) rounds.
choose : ℕ → ℕ → ℕ → Snap → Side
choose t τ j S with nth (Snap.early S) (j / (suc (Snap.J S) * 2))
... | just d = rule (shows d t (own τ j first)) (shows d t (own τ j second))
... | nothing = first

module Step (s : State) (t : ℕ) where
  minimum : ℕ → Attempt → Side → Maybe ℕ
  minimum τ A σ = least (order s) t (req A) (bound τ) (inside τ (round A) σ)

  bothOdd : ℕ → Attempt → Bool
  bothOdd τ A = oddly (order s) (minimum τ A first) ∧ oddly (order s) (minimum τ A second)

  isCurrent : ℕ → Bool
  isCurrent τ = maybe′ (λ τ′ → τ′ ≡ᵇ τ) false (current s (req (attempts s τ)))

  -- Attempt τ is ready for its snapshot.
  wants : ℕ → Bool
  wants τ = let A = attempts s τ in
    active A ∧ is-nothing (snap A) ∧ isPositive (phase A) ∧ bothOdd τ A ∧ isCurrent τ

  acting : ℕ → Bool
  acting i = maybe′ wants false (current s i)

  actor : Maybe ℕ
  actor = firstWith acting (upTo t)

  snapOf : Attempt → Snap
  snapOf A = snapped t J (upto t) J (O.State.count (O.insert (marker A) (Reserve.pairs J (length (upto t))) (order s)))
    where J = O.State.count (order s)

  snapRequests : List O.Request
  snapRequests with actor
  ... | nothing = []
  ... | just a with current s a
  ...   | nothing = []
  ...   | just τ = let A = attempts s τ ; S = snapOf A in
    O.below (marker A) (pairsOf S) ∷ O.above (roundsOf S) ∷ []

  -- The negative side has an even least rank.
  completes : ℕ → Attempt → Bool
  completes τ A with phase A
  ... | positive = false
  ... | negative σ = evenly (order s) (minimum τ A σ)

  -- After the snapshot: decide, complete a round, or stop when the schedule is done.
  decides finishes : ℕ → Attempt → Bool
  decides τ A = active A ∧ isPositive (phase A) ∧ bothOdd τ A
  finishes τ A = active A ∧ completes τ A

  further : Attempt → Snap → Bool
  further A S = suc (round A) <ᵇ roundsOf S

  local : ℕ → Attempt → Snap → Attempt
  local τ A S =
    if decides τ A then record A { phase = negative (choose t τ (round A) S) }
    else if finishes τ A
    then (if further A S then record A { round = suc (round A) ; phase = positive } else record A { active = false })
    else A

  snapping cancelling : ℕ → Bool
  snapping τ = isCurrent τ ∧ maybe′ (λ a → a ≡ᵇ req (attempts s τ)) false actor
  cancelling τ = isCurrent τ ∧ maybe′ (λ a → a <ᵇ req (attempts s τ)) false actor

  moved : ℕ → Attempt
  moved τ =
    if snapping τ then record A { snap = just (snapOf A) ; phase = negative (choose t τ 0 (snapOf A)) }
    else if cancelling τ then record A { active = false }
    else maybe′ (local τ A) A (snap A)
    where A = attempts s τ

  -- Requirements of lower priority than the actor lose their attempts.
  kept : ℕ → Maybe ℕ
  kept i with actor
  ... | nothing = current s i
  ... | just a = if a <ᵇ i then nothing else current s i

  missing : List ℕ
  missing = filterᵇ (λ i → is-nothing (kept i)) (upTo t)

  requests : List O.Request
  requests = snapRequests ++ replicate (length missing) (O.above 1)

  base : ℕ
  base = O.State.count (O.applyAll snapRequests (order s))

  launched : ℕ → Maybe Attempt
  launched k = maybe′ (λ i → just (attempt i (base + k * 2) 0 positive true nothing)) nothing (nth missing k)

  attempts′ : ℕ → Attempt
  attempts′ τ with τ <ᵇ made s
  ... | true = moved τ
  ... | false = maybe′ id (attempts s τ) (launched (τ ∸ made s))

  current′ : ℕ → Maybe ℕ
  current′ i with kept i
  ... | just τ = just τ
  ... | nothing = maybe′ (λ k → just (made s + k)) nothing (position i missing)

  next : State
  next = state (O.next requests (order s)) attempts′ (made s + length missing) current′

private
  if-both : ∀ {A : Set} (P : A → Set) b {x y : A} → P x → P y → P (if b then x else y)
  if-both P true px _ = px
  if-both P false _ py = py

  nothing≢just : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
  nothing≢just ()

  just-injective : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  just-injective refl = refl

  ≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
  ≡ᵇ-refl zero = refl
  ≡ᵇ-refl (suc n) = ≡ᵇ-refl n

  ∧-left : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧-left true _ = refl

  ∧-right : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧-right true eq = eq

  is-nothing-sound : ∀ {A : Set} (m : Maybe A) → is-nothing m ≡ true → m ≡ nothing
  is-nothing-sound nothing _ = refl

  firstWith-sound : ∀ p xs {i} → firstWith p xs ≡ just i → p i ≡ true
  firstWith-sound p (x ∷ xs) eq with p x in px
  ... | true with eq
  ...   | refl = px
  firstWith-sound p (x ∷ xs) eq | false = firstWith-sound p xs eq

  position-nth : ∀ i xs {k} → position i xs ≡ just k → nth xs k ≡ just i × k < length xs
  position-nth i (x ∷ xs) eq with i ≡ᵇ x in ix
  ... | true with eq
  ...   | refl = cong just (sym (ℕₚ.≡ᵇ⇒≡ i x (subst T (sym ix) _))) , s≤s z≤n
  position-nth i (x ∷ xs) eq | false with position i xs in px
  ... | just k′ with eq
  ...   | refl = let n , l = position-nth i xs px in n , s≤s l
  position-nth i (x ∷ xs) eq | false | nothing = ⊥-elim (nothing≢just eq)

  position-complete : ∀ i xs → i ∈ xs → ∃ λ k → position i xs ≡ just k
  position-complete i (x ∷ xs) m with i ≡ᵇ x in ix
  ... | true = 0 , refl
  ... | false with m
  ...   | here refl = ⊥-elim (true≢false (trans (sym (≡ᵇ-refl i)) ix))
    where
      true≢false : true ≡ false → ⊥
      true≢false ()
  ...   | there m′ with position-complete i xs m′
  ...     | k , p = suc k , cong (maybe′ (λ k → just (suc k)) nothing) p

-- An attempt of requirement i is the requirement's current one.
Inv : State → Set
Inv s = ∀ {i τ} → current s i ≡ just τ → τ < made s × req (attempts s τ) ≡ i

module Facts (s : State) (t : ℕ) where
  open Step s t

  req-moved : ∀ τ → req (moved τ) ≡ req (attempts s τ)
  req-moved τ = if-both P (snapping τ) refl (if-both P (cancelling τ) refl (onSnap (snap A)))
    where
      A = attempts s τ
      P = λ B → req B ≡ req A
      onSnap : ∀ m → P (maybe′ (local τ A) A m)
      onSnap nothing = refl
      onSnap (just S) = if-both P (decides τ A) refl (if-both P (finishes τ A) (if-both P (further A S) refl refl) refl)

  snap-moved : ∀ τ {S} → snap (attempts s τ) ≡ just S → ∃ λ S′ → snap (moved τ) ≡ just S′
  snap-moved τ {S} eq = if-both P (snapping τ) (_ , refl) (if-both P (cancelling τ) (S , eq) (onSnap (snap A)))
    where
      A = attempts s τ
      P = λ B → ∃ λ S′ → snap B ≡ just S′
      onSnap : ∀ m → P (maybe′ (local τ A) A m)
      onSnap nothing = S , eq
      onSnap (just S₀) = if-both P (decides τ A) (S , eq) (if-both P (finishes τ A)
        (if-both P (further A S₀) (S , eq) (S , eq)) (S , eq))

  snap-snapping : ∀ τ → snapping τ ≡ true → ∃ λ S → snap (moved τ) ≡ just S
  snap-snapping τ eq rewrite eq = _ , refl

  snapping-actor : ∀ {i τ} → actor ≡ just i → current s i ≡ just τ → req (attempts s τ) ≡ i →
    snapping τ ≡ true
  snapping-actor {i} {τ} a c r = cong₂ _∧_ cur act
    where
      cur : isCurrent τ ≡ true
      cur = trans (cong (λ x → maybe′ (λ τ′ → τ′ ≡ᵇ τ) false (current s x)) r)
        (trans (cong (maybe′ (λ τ′ → τ′ ≡ᵇ τ) false) c) (≡ᵇ-refl τ))
      act : maybe′ (λ x → x ≡ᵇ req (attempts s τ)) false actor ≡ true
      act = trans (cong (maybe′ (λ x → x ≡ᵇ req (attempts s τ)) false) a)
        (trans (cong (i ≡ᵇ_) r) (≡ᵇ-refl i))

  -- The actor's attempt is current and has no snapshot yet.
  actor-attempt : ∀ {i} → actor ≡ just i → ∃ λ τ → current s i ≡ just τ × snap (attempts s τ) ≡ nothing
  actor-attempt {i} eq with firstWith-sound acting (upTo t) eq
  ... | acts with current s i
  ...   | just τ = τ , refl , is-nothing-sound _ (∧-left (is-nothing (snap (attempts s τ))) (∧-right (active (attempts s τ)) acts))
  ...   | nothing = ⊥-elim (false≢true acts)
    where
      false≢true : false ≡ true → ⊥
      false≢true ()

  attempts′-old : ∀ {τ} → τ < made s → attempts′ τ ≡ moved τ
  attempts′-old {τ} lt with τ <ᵇ made s in eq
  ... | true = refl
  ... | false = ⊥-elim (subst T eq (ℕₚ.<⇒<ᵇ lt))

  kept-current : ∀ i {τ} → kept i ≡ just τ → current s i ≡ just τ
  kept-current i eq with actor
  ... | nothing = eq
  ... | just a with a <ᵇ i
  ...   | true = ⊥-elim (nothing≢just eq)
  ...   | false = eq

  kept-stays : ∀ i {τ} → current s i ≡ just τ → (∀ a → actor ≡ just a → ¬ a < i) → kept i ≡ just τ
  kept-stays i c ok with actor
  ... | nothing = c
  ... | just a with a <ᵇ i in lt
  ...   | true = ⊥-elim (ok a refl (ℕₚ.<ᵇ⇒< a i (subst T (sym lt) _)))
  ...   | false = c

  current′-kept : ∀ i {τ} → kept i ≡ just τ → current′ i ≡ just τ
  current′-kept i eq with kept i
  ... | just _ = eq
  ... | nothing = ⊥-elim (nothing≢just eq)

  current′-new : ∀ i {τ} → current′ i ≡ just τ →
    kept i ≡ just τ ⊎ ∃ λ k → position i missing ≡ just k × τ ≡ made s + k
  current′-new i eq with kept i
  ... | just _ = inj₁ eq
  ... | nothing with position i missing
  ...   | just k = inj₂ (k , refl , sym (just-injective eq))
  ...   | nothing = ⊥-elim (nothing≢just eq)

  attempts′-new : ∀ {i k} → position i missing ≡ just k → req (attempts′ (made s + k)) ≡ i
  attempts′-new {i} {k} eq with (made s + k) <ᵇ made s in lt
  ... | true = ⊥-elim (ℕₚ.<-irrefl refl (ℕₚ.≤-<-trans (ℕₚ.m≤m+n (made s) k)
    (ℕₚ.<ᵇ⇒< _ _ (subst T (sym lt) _))))
  ... | false = trans (cong (λ n → req (maybe′ id (attempts s (made s + k)) (launched n)))
    (ℕₚ.m+n∸m≡n (made s) k)) (onNth (nth missing k) (proj₁ (position-nth i missing eq)))
    where
      onNth : ∀ m → m ≡ just i → req (maybe′ id (attempts s (made s + k))
        (maybe′ (λ i → just (attempt i (base + k * 2) 0 positive true nothing)) nothing m)) ≡ i
      onNth (just _) refl = refl

  -- A requirement before the stage has an attempt after it.
  attended : ∀ i → i < t → ∃ λ τ → current′ i ≡ just τ
  attended i lt = cases (kept i) refl
    where
      launch : ∀ {n} → kept i ≡ nothing → position i missing ≡ just n → current′ i ≡ just (made s + n)
      launch eq p with kept i
      ... | just _ = ⊥-elim (nothing≢just (sym eq))
      ... | nothing = cong (maybe′ (λ k → just (made s + k)) nothing) p

      cases : ∀ m → kept i ≡ m → ∃ λ τ → current′ i ≡ just τ
      cases (just τ) k = τ , current′-kept i k
      cases nothing k with position-complete i missing
        (∈-filter⁺ (λ j → T? (is-nothing (kept j))) (∈-upTo⁺ lt) (subst (λ m → T (is-nothing m)) (sym k) _))
      ... | n , p = made s + n , launch k p

  invariant : Inv s → Inv next
  invariant I {i} {τ} eq with current′-new i eq
  ... | inj₁ k with I (kept-current i k)
  ...   | lt , r = ℕₚ.<-≤-trans lt (ℕₚ.m≤m+n _ _) , trans (cong req (attempts′-old lt)) (trans (req-moved τ) r)
  invariant I {i} {τ} eq | inj₂ (k , p , refl) =
    ℕₚ.+-monoʳ-< (made s) (proj₂ (position-nth i missing p)) , attempts′-new p

initial : State
initial = state O.empty (λ _ → attempt 0 0 0 positive false nothing) 0 (λ _ → nothing)

states : ℕ → State
states zero = initial
states (suc t) = Step.next (states t) t

requests : ℕ → List O.Request
requests t = Step.requests (states t) t

module Built = O.Built requests

ordered : ∀ t → order (states t) ≡ Built.history t
ordered zero = refl
ordered (suc t) = cong (O.next (requests t)) (ordered t)

-- The order of the construction: a presentation of type ω.
presentation : Presentation
presentation = Built.presentation

ofTypeω : Sep.OfTypeω presentation
ofTypeω = (λ r k → k (Built.higher r)) , Built.finitelyBelow

invariant : ∀ t → Inv (states t)
invariant zero ()
invariant (suc t) = Facts.invariant (states t) t (invariant t)

-- Requirement i takes its snapshot at stage t.
Acts : ℕ → ℕ → Set
Acts i t = Step.actor (states t) t ≡ just i

-- Requirement i loses its attempt at stage t.
Cancels : ℕ → ℕ → Set
Cancels i t = ∃ λ a → Step.actor (states t) t ≡ just a × a < i × ∃ λ τ → current (states t) i ≡ just τ

-- Unless cancelled, a requirement keeps its attempt.
keeps : ∀ i t {τ} → current (states t) i ≡ just τ → ¬ Cancels i t → current (states (suc t)) i ≡ just τ
keeps i t c nc = Facts.current′-kept (states t) t i
  (Facts.kept-stays (states t) t i c λ a eq lt → nc (a , eq , lt , _ , c))

-- An attempt keeps its snapshot.
snapKept : ∀ t {τ S} → τ < made (states t) → snap (attempts (states t) τ) ≡ just S →
  ∃ λ S′ → snap (attempts (states (suc t)) τ) ≡ just S′
snapKept t {τ} lt eq rewrite Facts.attempts′-old (states t) t lt = Facts.snap-moved (states t) t τ eq

-- Between two snapshots of a requirement one of higher priority takes one.
once : ∀ i {s s′} → Acts i s → Acts i s′ → s ℕ.< s′ →
  ∃ λ u → s ℕ.< u × u ℕ.< s′ × ∃ λ j → j ℕ.< i × Acts j u
once i {s} {s′} act act′ lt with Facts.actor-attempt (states s) s act
... | τ , c₀ , _ with invariant s c₀
...   | made₀ , req₀ = go (s′ ∸ suc s) (suc s) (ℕₚ.m+[n∸m]≡n lt) ℕₚ.≤-refl
  (keeps i s c₀ λ { (a , eq , a<i , _) → ℕₚ.<-irrefl (just-injective (trans (sym eq) act)) a<i })
  (subst (λ A → ∃ λ S → snap A ≡ just S) (sym (Facts.attempts′-old (states s) s made₀))
    (Facts.snap-snapping (states s) s τ (Facts.snapping-actor (states s) s act c₀ req₀)))
  where
    Goal = ∃ λ u → s ℕ.< u × u ℕ.< s′ × ∃ λ j → j ℕ.< i × Acts j u

    go : ∀ n u → u + n ≡ s′ → s ℕ.< u → current (states u) i ≡ just τ →
      (∃ λ S → snap (attempts (states u) τ) ≡ just S) → Goal
    go zero u e su c (S , sn) with Facts.actor-attempt (states u) u
      (subst (λ v → Step.actor (states v) v ≡ just i) (sym (trans (sym (ℕₚ.+-identityʳ u)) e)) act′)
    ... | τ′ , c′ , none with trans (sym c) c′
    ...   | refl = ⊥-elim (nothing≢just (trans (sym none) sn))
    go (suc n) u e su c (S , sn) with Step.actor (states u) u in ea
    ... | just j with j ℕ.<? i
    ...   | yes ji = u , su ,
      ℕₚ.≤-trans (s≤s (ℕₚ.m≤m+n u n)) (ℕₚ.≤-reflexive (trans (sym (ℕₚ.+-suc u n)) e)) , j , ji , ea
    ...   | no nji = go n (suc u) (trans (sym (ℕₚ.+-suc u n)) e) (ℕₚ.m≤n⇒m≤1+n su)
      (keeps i u c λ { (a , eq , a<i , _) → nji (subst (ℕ._< i) (just-injective (trans (sym eq) ea)) a<i) })
      (snapKept u (proj₁ (invariant u c)) sn)
    go (suc n) u e su c (S , sn) | nothing = go n (suc u) (trans (sym (ℕₚ.+-suc u n)) e) (ℕₚ.m≤n⇒m≤1+n su)
      (keeps i u c λ { (a , eq , _) → nothing≢just (trans (sym ea) eq) })
      (snapKept u (proj₁ (invariant u c)) sn)

cancelled : ∀ i t → Cancels i t → ∃ λ j → j ℕ.< i × Acts j t
cancelled i t (a , eq , lt , _) = a , lt , eq

module Injured = Priority.Cancelling Acts once Cancels cancelled

-- From some stage on a requirement keeps whatever attempt it has: that
-- attempt is its last. Under double negation, and with excluded middle.
lastAttempt : ∀ i → ¬ ¬ ∃ λ S → ∀ t {τ} → S ℕ.≤ t → current (states t) i ≡ just τ →
  current (states (suc t)) i ≡ just τ
lastAttempt i k = Injured.last i λ { (S , never) → k (S , λ t le c → keeps i t c (never t le)) }

-- So every requirement has a last attempt.
last : ∀ i → ¬ ¬ ∃ λ τ → ∃ λ S → ∀ t → S ℕ.≤ t → current (states t) i ≡ just τ
last i k = lastAttempt i λ { (S , stays) → k (from S stays) }
  where
    from : ∀ S → (∀ t {τ} → S ℕ.≤ t → current (states t) i ≡ just τ → current (states (suc t)) i ≡ just τ) →
      ∃ λ τ → ∃ λ S′ → ∀ t → S′ ℕ.≤ t → current (states t) i ≡ just τ
    from S stays with Facts.attended (states (suc (S ℕ.⊔ i))) (suc (S ℕ.⊔ i)) i (s≤s (ℕₚ.m≤n⊔m S i))
    ... | τ , c = τ , suc (suc (S ℕ.⊔ i)) , go
      where
        go : ∀ t → suc (suc (S ℕ.⊔ i)) ℕ.≤ t → current (states t) i ≡ just τ
        go t le with ℕₚ.m≤n⇒m<n∨m≡n le
        ... | inj₂ refl = c
        ... | inj₁ (s≤s {n = t′} lt) = stays t′
          (ℕₚ.≤-trans (ℕₚ.m≤m⊔n S i) (ℕₚ.≤-trans (ℕₚ.n≤1+n (S ℕ.⊔ i)) (ℕₚ.≤-trans (ℕₚ.n≤1+n _) lt)))
          (go t′ lt)
