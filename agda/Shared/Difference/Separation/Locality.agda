{-# OPTIONS --safe #-}

-- Locality of the construction. An attempt keeps its marker, its round only
-- grows and, until its snapshot, it is active, positive and in round 0; a
-- launched attempt's marker is a code at or above the count at its launch;
-- the snapshot's requests name exactly the actor's marker. After the snapshot
-- of an attempt that its requirement keeps, every requirement that acts is of
-- lower priority, with an attempt launched after the snapshot, so every code
-- allocated later is appended above the J codes allocated before it or
-- inserted below a marker above them: every code from the first of the B
-- appended pairs on lies in a block at or above J, and every code below a
-- code allocated before the snapshot is below J + 2N.
open import Shared.Difference.Omega.Numbering using (Numbering)
open import Shared.Difference.Omega.Programs using (Tree)
open import Data.List using (List)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_)

module Shared.Difference.Separation.Locality (N : Numbering)
  (tokens : Numbering.Obs N → List (ℕ × ℕ))
  (family : ℕ → ℕ → ℕ → Tree → Maybe (Numbering.Obs N))
  (bound : ℕ → ℕ) where

open import Shared.Difference.Separation.Construction N tokens family bound
import Shared.Difference.Separation.Order as O
open import Data.Bool using (Bool; true; false; _∧_; T; if_then_else_)
open import Data.Bool.Properties using (∧-zeroʳ)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; _++_; replicate; length; applyUpTo; upTo)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-upTo⁺)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.Any.Properties using (++⁻)
open import Data.Maybe using (just; nothing; maybe′; is-nothing)
open import Data.Nat using (zero; suc; _+_; _*_; _∸_; _≤_; _<_; _≡ᵇ_; _<ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as ℕₚ
open import Data.Product using (∃; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Function using (id; case_of_)
open import Relation.Binary using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (yes; no; ¬_)

open Attempt
open State

private
  if-both : ∀ {A : Set} (P : A → Set) b {x y : A} → P x → P y → P (if b then x else y)
  if-both P true px _ = px
  if-both P false _ py = py

  if-false : ∀ {A : Set} b {x y : A} → b ≡ false → (if b then x else y) ≡ y
  if-false false refl = refl

  if-true : ∀ {A : Set} b {x y : A} → b ≡ true → (if b then x else y) ≡ x
  if-true true refl = refl

  nothing≢just : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
  nothing≢just ()

  just-injective : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  just-injective refl = refl

  true≢false : true ≡ false → ⊥
  true≢false ()

  noAny : ∀ {A : Set} {P : A → Set} → Any P [] → ⊥
  noAny ()

  ≡ᵇ-false : ∀ {a r} → r < a → (a ≡ᵇ r) ≡ false
  ≡ᵇ-false {a} {r} lt with a ≡ᵇ r in eq
  ... | false = refl
  ... | true = ⊥-elim (ℕₚ.<-irrefl (sym (ℕₚ.≡ᵇ⇒≡ a r (subst T (sym eq) _))) lt)

  <ᵇ-false : ∀ {a r} → r < a → (a <ᵇ r) ≡ false
  <ᵇ-false {a} {r} lt with a <ᵇ r in eq
  ... | false = refl
  ... | true = ⊥-elim (ℕₚ.<-asym lt (ℕₚ.<ᵇ⇒< a r (subst T (sym eq) _)))

  ≡ᵇ-true : ∀ {a r} → (a ≡ᵇ r) ≡ true → a ≡ r
  ≡ᵇ-true {a} {r} eq = ℕₚ.≡ᵇ⇒≡ a r (subst T (sym eq) _)

  firstWith-sound : ∀ p xs {i} → firstWith p xs ≡ just i → p i ≡ true
  firstWith-sound p (x ∷ xs) eq with p x in px
  ... | true with eq
  ...   | refl = px
  firstWith-sound p (x ∷ xs) eq | false = firstWith-sound p xs eq

  firstWith-some : ∀ p xs {b} → p b ≡ true → b ∈ xs → ∃ λ a → firstWith p xs ≡ just a
  firstWith-some p (x ∷ xs) pb m with p x in px
  ... | true = x , refl
  ... | false with m
  ...   | here refl = ⊥-elim (true≢false (trans (sym pb) px))
  ...   | there m′ = firstWith-some p xs pb m′

  firstWith-least : ∀ p (f : ℕ → ℕ) n {a} → firstWith p (applyUpTo f n) ≡ just a →
    ∃ λ m → a ≡ f m × ∀ m′ → m′ < m → p (f m′) ≡ false
  firstWith-least p f (suc n) eq with p (f 0) in pf
  ... | true = 0 , just-injective (sym eq) , λ _ ()
  ... | false with firstWith-least p (λ x → f (suc x)) n eq
  ...   | m , am , before = suc m , am , λ { zero _ → pf ; (suc m′) (s≤s lt) → before m′ lt }

  position-nth : ∀ i xs {k} → position i xs ≡ just k → nth xs k ≡ just i × k < length xs
  position-nth i (x ∷ xs) eq with i ≡ᵇ x in ix
  ... | true with eq
  ...   | refl = cong just (sym (≡ᵇ-true ix)) , s≤s z≤n
  position-nth i (x ∷ xs) eq | false with position i xs in px
  ... | just k′ with eq
  ...   | refl = let n , l = position-nth i xs px in n , s≤s l
  position-nth i (x ∷ xs) eq | false | nothing = ⊥-elim (nothing≢just eq)

  noTargets : ∀ n {b} → Any (O.Targets b) (replicate n (O.above 1)) → ⊥
  noTargets (suc n) (there h) = noTargets n h

-- One stage of the process, for any state.
module Moves (s : State) (t : ℕ) where
  open Step s t hiding (requests)
  open Facts s t hiding (invariant)

  marker-moved : ∀ τ → marker (moved τ) ≡ marker (attempts s τ)
  marker-moved τ = if-both P (snapping τ) refl (if-both P (cancelling τ) refl (onSnap (snap A)))
    where
      A = attempts s τ
      P = λ B → marker B ≡ marker A
      onSnap : ∀ m → P (maybe′ (local τ A) A m)
      onSnap nothing = refl
      onSnap (just S) = if-both P (decides τ A) refl (if-both P (finishes τ A) (if-both P (further A S) refl refl) refl)

  round-moved : ∀ τ → round (attempts s τ) ≤ round (moved τ)
  round-moved τ = if-both P (snapping τ) ℕₚ.≤-refl (if-both P (cancelling τ) ℕₚ.≤-refl (onSnap (snap A)))
    where
      A = attempts s τ
      P = λ B → round A ≤ round B
      onSnap : ∀ m → P (maybe′ (local τ A) A m)
      onSnap nothing = ℕₚ.≤-refl
      onSnap (just S) = if-both P (decides τ A) ℕₚ.≤-refl
        (if-both P (finishes τ A) (if-both P (further A S) (ℕₚ.n≤1+n _) ℕₚ.≤-refl) ℕₚ.≤-refl)

  -- Unless it takes its snapshot, an attempt keeps whether and which snapshot it has.
  snap-kept : ∀ τ → snapping τ ≡ false → snap (moved τ) ≡ snap (attempts s τ)
  snap-kept τ ns = trans (cong snap (if-false (snapping τ) ns))
    (if-both P (cancelling τ) refl (onSnap (snap A)))
    where
      A = attempts s τ
      P = λ B → snap B ≡ snap A
      onSnap : ∀ m → P (maybe′ (local τ A) A m)
      onSnap nothing = refl
      onSnap (just S) = if-both P (decides τ A) refl (if-both P (finishes τ A) (if-both P (further A S) refl refl) refl)

  moved-snapping : ∀ τ → snapping τ ≡ true →
    moved τ ≡ record (attempts s τ)
      { snap = just (snapOf (attempts s τ)) ; phase = negative (choose t τ 0 (snapOf (attempts s τ))) }
  moved-snapping τ eq = if-true (snapping τ) eq

  -- With no actor of priority at or above its requirement, an attempt makes only its own moves.
  moved-quiet : ∀ τ → (∀ a → actor ≡ just a → req (attempts s τ) < a) →
    moved τ ≡ maybe′ (local τ (attempts s τ)) (attempts s τ) (snap (attempts s τ))
  moved-quiet τ ok = trans (if-false (snapping τ) noSnap) (if-false (cancelling τ) noCancel)
    where
      r = req (attempts s τ)

      calm : ∀ (f : ℕ → Bool) → (∀ a → actor ≡ just a → f a ≡ false) → maybe′ f false actor ≡ false
      calm f none = go actor refl
        where
          go : ∀ m → actor ≡ m → maybe′ f false m ≡ false
          go nothing _ = refl
          go (just a) e = none a e

      noSnap : snapping τ ≡ false
      noSnap = trans (cong (isCurrent τ ∧_) (calm (λ a → a ≡ᵇ r) λ a e → ≡ᵇ-false (ok a e)))
        (∧-zeroʳ (isCurrent τ))

      noCancel : cancelling τ ≡ false
      noCancel = trans (cong (isCurrent τ ∧_) (calm (λ a → a <ᵇ r) λ a e → <ᵇ-false (ok a e)))
        (∧-zeroʳ (isCurrent τ))

  attempts′-launched : ∀ {i k} → position i missing ≡ just k →
    attempts′ (made s + k) ≡ attempt i (base + k * 2) 0 positive true nothing
  attempts′-launched {i} {k} eq with (made s + k) <ᵇ made s in lt
  ... | true = ⊥-elim (ℕₚ.<-irrefl refl (ℕₚ.≤-<-trans (ℕₚ.m≤m+n (made s) k)
    (ℕₚ.<ᵇ⇒< _ _ (subst T (sym lt) _))))
  ... | false = trans (cong (λ n → maybe′ id (attempts s (made s + k)) (launched n))
    (ℕₚ.m+n∸m≡n (made s) k)) (onNth (nth missing k) (proj₁ (position-nth i missing eq)))
    where
      onNth : ∀ m → m ≡ just i → maybe′ id (attempts s (made s + k))
        (maybe′ (λ i → just (attempt i (base + k * 2) 0 positive true nothing)) nothing m) ≡
        attempt i (base + k * 2) 0 positive true nothing
      onNth (just _) refl = refl

  base-count : O.State.count (order s) ≤ base
  base-count = O.Grows.more (O.applyAll-grows snapRequests (order s))

  actor-acting : ∀ {a} → actor ≡ just a → acting a ≡ true
  actor-acting = firstWith-sound acting (upTo t)

  -- The actor is the first requirement whose attempt is ready.
  actor-first : ∀ {b} → b < t → acting b ≡ true → ∃ λ a → actor ≡ just a × a ≤ b
  actor-first {b} lt ab with firstWith-some acting (upTo t) ab (∈-upTo⁺ lt)
  ... | a , ea with firstWith-least acting id t ea
  ...   | m , am , before with ℕₚ.<-cmp m b
  ...     | tri< l _ _ = a , ea , subst (_≤ b) (sym am) (ℕₚ.<⇒≤ l)
  ...     | tri≈ _ mb _ = a , ea , ℕₚ.≤-reflexive (trans am mb)
  ...     | tri> _ _ g = ⊥-elim (true≢false (trans (sym ab) (before b g)))

  -- An attempt with a snapshot is not ready for one.
  notActing : ∀ {i τ S} → current s i ≡ just τ → snap (attempts s τ) ≡ just S → acting i ≡ false
  notActing {i} {τ} {S} c sn = trans (cong (maybe′ wants false) c)
    (trans (cong (λ m → active A ∧ (is-nothing m ∧ (isPositive (phase A) ∧ (bothOdd τ A ∧ isCurrent τ)))) sn)
      (∧-zeroʳ (active A)))
    where A = attempts s τ

  private
    ∧-right : ∀ a {b} → a ∧ b ≡ true → b ≡ true
    ∧-right true eq = eq

  snapping-acts : ∀ {i τ} → snapping τ ≡ true → req (attempts s τ) ≡ i → actor ≡ just i
  snapping-acts {i} {τ} eq r = go actor refl (∧-right (isCurrent τ) eq)
    where
      go : ∀ m → actor ≡ m → maybe′ (λ a → a ≡ᵇ req (attempts s τ)) false m ≡ true → actor ≡ just i
      go nothing _ ()
      go (just a) e h = trans e (cong just (trans (≡ᵇ-true h) r))

  kept-lost : ∀ {a i} → actor ≡ just a → a < i → kept i ≡ nothing
  kept-lost {a} {i} ea lt with actor | ea
  ... | just .a | refl with a <ᵇ i in l
  ...   | true = refl
  ...   | false = ⊥-elim (subst T l (ℕₚ.<⇒<ᵇ lt))

  kept-cancelling : ∀ i {τ} → kept i ≡ just τ → req (attempts s τ) ≡ i → cancelling τ ≡ false
  kept-cancelling i {τ} k r with actor
  ... | nothing = ∧-zeroʳ (isCurrent τ)
  ... | just a with a <ᵇ i in lt
  ...   | true = ⊥-elim (nothing≢just k)
  ...   | false = trans (cong (λ x → isCurrent τ ∧ (a <ᵇ x)) r) (trans (cong (isCurrent τ ∧_) lt) (∧-zeroʳ _))

  -- A requirement loses its attempt to an actor of higher priority.
  lost : ∀ {a i τ} → actor ≡ just a → a < i → τ < made s → current′ i ≡ just τ → ⊥
  lost {a} {i} ea lt old c with current′-new i c
  ... | inj₁ k = nothing≢just (trans (sym (kept-lost ea lt)) k)
  ... | inj₂ (k , _ , refl) = ℕₚ.<-irrefl refl (ℕₚ.≤-<-trans (ℕₚ.m≤m+n (made s) k) old)

  snapTargets : ∀ {b} → Any (O.Targets b) snapRequests →
    ∃ λ a → ∃ λ τ → actor ≡ just a × current s a ≡ just τ × marker (attempts s τ) ≡ b
  snapTargets hit with actor in ea
  ... | nothing = ⊥-elim (noAny hit)
  ... | just a with current s a in ec
  ...   | nothing = ⊥-elim (noAny hit)
  ...   | just τ with hit
  ...     | here eq = a , τ , refl , ec , eq
  ...     | there (here ())
  ...     | there (there ())

  -- The only block an insertion request of the stage targets is the actor's marker.
  targets : ∀ {b} → Any (O.Targets b) (Step.requests s t) →
    ∃ λ a → ∃ λ τ → actor ≡ just a × current s a ≡ just τ × marker (attempts s τ) ≡ b
  targets hit with ++⁻ snapRequests hit
  ... | inj₁ h = snapTargets h
  ... | inj₂ h = ⊥-elim (noTargets (length missing) h)

  snapRequests-at : ∀ {a τ} → actor ≡ just a → current s a ≡ just τ →
    snapRequests ≡ O.below (marker (attempts s τ)) (pairsOf (snapOf (attempts s τ))) ∷
      O.above (roundsOf (snapOf (attempts s τ))) ∷ []
  snapRequests-at {a} {τ} ea ec with actor | ea
  ... | just .a | refl with current s a | ec
  ...   | just .τ | refl = refl


-- The number of attempts only grows.
made-mono : ∀ {a b} → a ≤ b → made (states a) ≤ made (states b)
made-mono {a} {b} le with ℕₚ.m≤n⇒m<n∨m≡n le
... | inj₂ refl = ℕₚ.≤-refl
... | inj₁ (s≤s {n = b′} lt) = ℕₚ.≤-trans (made-mono lt) (ℕₚ.m≤m+n (made (states b′)) _)

count-mono : ∀ {a b} → a ≤ b → O.State.count (order (states a)) ≤ O.State.count (order (states b))
count-mono {a} {b} le = subst₂ (λ x y → O.State.count x ≤ O.State.count y) (sym (ordered a)) (sym (ordered b))
  (O.Grows.more (Built.grows* le))

-- A requirement's attempt at a stage was its attempt before or is new.
back : ∀ t {i τ} → current (states (suc t)) i ≡ just τ →
  current (states t) i ≡ just τ ⊎ made (states t) ≤ τ
back t {i} c with Facts.current′-new (states t) t i c
... | inj₁ k = inj₁ (Facts.kept-current (states t) t i k)
... | inj₂ (k , _ , refl) = inj₂ (ℕₚ.m≤m+n _ k)

-- An attempt current at two stages is current between them.
between : ∀ {i τ a b} → current (states a) i ≡ just τ → current (states b) i ≡ just τ →
  ∀ t → a ≤ t → t ≤ b → current (states t) i ≡ just τ
between {i} {τ} {a} {b} ca cb t at tb = go (b ∸ t) t (ℕₚ.m+[n∸m]≡n tb) at
  where
    go : ∀ n u → u + n ≡ b → a ≤ u → current (states u) i ≡ just τ
    go zero u e _ = subst (λ v → current (states v) i ≡ just τ) (sym (trans (sym (ℕₚ.+-identityʳ u)) e)) cb
    go (suc n) u e au with back u (go n (suc u) (trans (sym (ℕₚ.+-suc u n)) e) (ℕₚ.m≤n⇒m≤1+n au))
    ... | inj₁ c = c
    ... | inj₂ le = ⊥-elim (ℕₚ.<-irrefl refl
      (ℕₚ.<-≤-trans (proj₁ (invariant a ca)) (ℕₚ.≤-trans (made-mono au) le)))

-- Until its snapshot a current attempt is active, positive and in round 0.
Unsnapped : Attempt → Set
Unsnapped A = active A ≡ true × phase A ≡ positive × round A ≡ 0

unsnapped : ∀ t {i τ} → current (states t) i ≡ just τ → snap (attempts (states t) τ) ≡ nothing →
  Unsnapped (attempts (states t) τ)
unsnapped zero ()
unsnapped (suc t) {i} {τ} c none with Facts.current′-new (states t) t i c
... | inj₂ (k , p , refl) = subst Unsnapped (sym (Moves.attempts′-launched (states t) t p)) (refl , refl , refl)
... | inj₁ k = subst Unsnapped (sym (trans (Facts.attempts′-old s t lt) still)) (unsnapped t c₀ unsnappedA)
  where
    s = states t
    c₀ = Facts.kept-current s t i k
    lt = proj₁ (invariant t c₀)
    A = attempts s τ

    notSnapping : Step.snapping s t τ ≡ false
    notSnapping = byCase (Step.snapping s t τ) refl
      where
        byCase : ∀ b → Step.snapping s t τ ≡ b → Step.snapping s t τ ≡ false
        byCase false e = e
        byCase true e = ⊥-elim (nothing≢just (trans (sym none)
          (cong snap (trans (Facts.attempts′-old s t lt) (Moves.moved-snapping s t τ e)))))

    unsnappedA : snap A ≡ nothing
    unsnappedA = trans (sym (Moves.snap-kept s t τ notSnapping))
      (trans (cong snap (sym (Facts.attempts′-old s t lt))) none)

    still : Step.moved s t τ ≡ A
    still = trans (if-false (Step.snapping s t τ) notSnapping)
      (trans (if-false (Step.cancelling s t τ) (Moves.kept-cancelling s t i k (proj₂ (invariant t c₀))))
        (cong (maybe′ (Step.local s t τ A) A) unsnappedA))

-- An attempt with a snapshot took it at an earlier stage, as its requirement's attempt.
snapWitness : ∀ t {i τ S} → current (states t) i ≡ just τ → snap (attempts (states t) τ) ≡ just S →
  ∃ λ u → u < t × Acts i u × current (states u) i ≡ just τ
snapWitness zero ()
snapWitness (suc t) {i} {τ} c sn with Facts.current′-new (states t) t i c
... | inj₂ (k , p , refl) =
  ⊥-elim (nothing≢just (trans (sym (cong snap (Moves.attempts′-launched (states t) t p))) sn))
... | inj₁ k = byCase (Step.snapping s t τ) refl
  where
    s = states t
    c₀ = Facts.kept-current s t i k
    lt = proj₁ (invariant t c₀)

    byCase : ∀ b → Step.snapping s t τ ≡ b → ∃ λ u → u < suc t × Acts i u × current (states u) i ≡ just τ
    byCase true e = t , ℕₚ.≤-refl , Moves.snapping-acts s t e (proj₂ (invariant t c₀)) , c₀
    byCase false e with snapWitness t c₀
      (trans (sym (Moves.snap-kept s t τ e)) (trans (cong snap (sym (Facts.attempts′-old s t lt))) sn))
    ... | u , ut , act , cu = u , ℕₚ.m≤n⇒m≤1+n ut , act , cu

-- After the snapshot of an attempt that its requirement keeps from then on.
module AfterSnapshot (i τ t₀ : ℕ) (acts : Acts i t₀) (cur₀ : current (states t₀) i ≡ just τ)
  (stays : ∀ t → t₀ ≤ t → current (states t) i ≡ just τ) where

  s₀ = states t₀
  A₀ = attempts s₀ τ
  Sn = Step.snapOf s₀ t₀ A₀
  J = Snap.J Sn
  L = Snap.late Sn
  M = marker A₀

  made₀ : τ < made s₀
  made₀ = proj₁ (invariant t₀ cur₀)

  req₀ : ∀ t → t₀ ≤ t → req (attempts (states t) τ) ≡ i
  req₀ t le = proj₂ (invariant t (stays t le))

  unsnapped₀ : snap A₀ ≡ nothing
  unsnapped₀ with Facts.actor-attempt s₀ t₀ acts
  ... | τ′ , c′ , none with trans (sym cur₀) c′
  ...   | refl = none

  fresh₀ : Unsnapped A₀
  fresh₀ = unsnapped t₀ cur₀ unsnapped₀

  snapping₀ : Step.snapping s₀ t₀ τ ≡ true
  snapping₀ = Facts.snapping-actor s₀ t₀ acts cur₀ (req₀ t₀ ℕₚ.≤-refl)

  -- The attempt right after its snapshot.
  taken : attempts (states (suc t₀)) τ ≡
    record A₀ { snap = just Sn ; phase = negative (choose t₀ τ 0 Sn) }
  taken = trans (Facts.attempts′-old s₀ t₀ made₀) (Moves.moved-snapping s₀ t₀ τ snapping₀)

  after : (P : ℕ → Set) → P (suc t₀) → (∀ t → t₀ < t → P t → P (suc t)) → ∀ t → t₀ < t → P t
  after P base step (suc t) (s≤s le) with ℕₚ.m≤n⇒m<n∨m≡n le
  ... | inj₂ refl = base
  ... | inj₁ lt = step t lt (after P base step t lt)

  current′ : ∀ t → t₀ < t → current (states t) i ≡ just τ
  current′ t lt = stays t (ℕₚ.<⇒≤ lt)

  made′ : ∀ t → t₀ < t → τ < made (states t)
  made′ t lt = proj₁ (invariant t (current′ t lt))

  snapStays : ∀ t → t₀ < t → snap (attempts (states t) τ) ≡ just Sn
  snapStays = after (λ t → snap (attempts (states t) τ) ≡ just Sn) (cong snap taken) step
    where
      step : ∀ t → t₀ < t → snap (attempts (states t) τ) ≡ just Sn →
        snap (attempts (states (suc t)) τ) ≡ just Sn
      step t lt sn = byCase (Step.snapping (states t) t τ) refl
        where
          byCase : ∀ b → Step.snapping (states t) t τ ≡ b → snap (attempts (states (suc t)) τ) ≡ just Sn
          byCase true e = ⊥-elim (true≢false (trans (sym (Moves.actor-acting (states t) t
            (Moves.snapping-acts (states t) t e (req₀ t (ℕₚ.<⇒≤ lt)))))
            (Moves.notActing (states t) t (current′ t lt) sn)))
          byCase false e = trans (cong snap (Facts.attempts′-old (states t) t (made′ t lt)))
            (trans (Moves.snap-kept (states t) t τ e) sn)

  -- After the snapshot every actor has lower priority.
  others : ∀ t → t₀ < t → ∀ a → Step.actor (states t) t ≡ just a → i < a
  others t lt a ea with ℕₚ.<-cmp a i
  ... | tri< ai _ _ = ⊥-elim (Moves.lost (states t) t ea ai (made′ t lt)
    (stays (suc t) (ℕₚ.m≤n⇒m≤1+n (ℕₚ.<⇒≤ lt))))
  ... | tri≈ _ refl _ = ⊥-elim (true≢false (trans (sym (Moves.actor-acting (states t) t ea))
    (Moves.notActing (states t) t (current′ t lt) (snapStays t lt))))
  ... | tri> _ _ ia = ia

  -- After the snapshot the attempt makes only its own moves.
  moves : ∀ t → t₀ < t →
    attempts (states (suc t)) τ ≡ Step.local (states t) t τ (attempts (states t) τ) Sn
  moves t lt = trans (Facts.attempts′-old (states t) t (made′ t lt))
    (trans (Moves.moved-quiet (states t) t τ λ a ea → subst (_< a) (sym (req₀ t (ℕₚ.<⇒≤ lt))) (others t lt a ea))
      (cong (maybe′ (Step.local (states t) t τ (attempts (states t) τ)) (attempts (states t) τ)) (snapStays t lt)))

  J-count : ∀ t → t₀ ≤ t → J ≤ O.State.count (order (states t))
  J-count t le = count-mono le

  -- Attempts of lower priority are launched after the snapshot, with markers at or above J.
  markers : ∀ t → t₀ < t → ∀ a {τ′} → i < a → current (states t) a ≡ just τ′ →
    J ≤ marker (attempts (states t) τ′)
  markers = after P base step
    where
      P = λ t → ∀ a {τ′} → i < a → current (states t) a ≡ just τ′ → J ≤ marker (attempts (states t) τ′)

      launchedAbove : ∀ t a {k} → position a (Step.missing (states t) t) ≡ just k →
        O.State.count (order (states t)) ≤ marker (Step.attempts′ (states t) t (made (states t) + k))
      launchedAbove t a p = subst (λ B → O.State.count (order (states t)) ≤ marker B)
        (sym (Moves.attempts′-launched (states t) t p))
        (ℕₚ.≤-trans (Moves.base-count (states t) t) (ℕₚ.m≤m+n _ _))

      base : P (suc t₀)
      base a ia c with Facts.current′-new s₀ t₀ a c
      ... | inj₁ k = ⊥-elim (nothing≢just (trans (sym (Moves.kept-lost s₀ t₀ acts ia)) k))
      ... | inj₂ (k , p , refl) = launchedAbove t₀ a p

      step : ∀ t → t₀ < t → P t → P (suc t)
      step t lt ih a ia c with Facts.current′-new (states t) t a c
      ... | inj₂ (k , p , refl) = ℕₚ.≤-trans (J-count t (ℕₚ.<⇒≤ lt)) (launchedAbove t a p)
      ... | inj₁ k = subst (J ≤_) (sym (trans (cong marker (Facts.attempts′-old (states t) t (proj₁ (invariant t c′))))
        (Moves.marker-moved (states t) t _))) (ih a ia c′)
        where c′ = Facts.kept-current (states t) t a k

  private
    o = Built.history t₀
    Np = pairsOf Sn
    o₁ = O.insert M Np o
    rest = O.above (roundsOf Sn) ∷ replicate (length (Step.missing s₀ t₀)) (O.above 1)

    J≡ : J ≡ O.State.count o
    J≡ = cong O.State.count (ordered t₀)

    L≡ : L ≡ O.State.count o₁
    L≡ = cong (λ x → O.State.count (O.insert M Np x)) (ordered t₀)

    J≤o₁ : J ≤ O.State.count o₁
    J≤o₁ = subst (_≤ O.State.count o₁) (sym J≡) (O.Grows.more (O.apply-grows (O.below M Np) o))

    history₀ : Built.history (suc t₀) ≡ O.appended 1 (O.applyAll rest o₁)
    history₀ = cong (λ rs → O.next rs o)
      (cong (_++ replicate (length (Step.missing s₀ t₀)) (O.above 1)) (Moves.snapRequests-at s₀ t₀ acts cur₀))

    grown : O.Grows o₁ (O.appended 1 (O.applyAll rest o₁))
    grown = O.grows-trans (O.applyAll-grows rest o₁) (O.appended-grows 1 _)

    onRest : ∀ {a} → Any (O.Targets a) rest → ⊥
    onRest (here ())
    onRest (there h) = noTargets _ h

    atSnapshot : ∀ q → L ≤ q → q < O.State.count (Built.history (suc t₀)) → J ≤ O.block (Built.keyOf q)
    atSnapshot q le hi = case O.Grows.new grown (subst (_≤ q) L≡ le) (subst (λ h → q < O.State.count h) history₀ hi) of λ
      { (inj₁ (cb , _)) → ℕₚ.≤-trans J≤o₁ (subst (λ k → O.State.count o₁ ≤ O.block k) (keys q hi) cb)
      ; (inj₂ (a , b , eq , f , tr)) → ⊥-elim (onRest (O.marks rest o₁ f tr)) }
      where
        keys : ∀ q → q < O.State.count (Built.history (suc t₀)) →
          O.State.key (O.appended 1 (O.applyAll rest o₁)) q ≡ Built.keyOf q
        keys q hi = trans (cong (λ h → O.State.key h q) (sym history₀)) (Built.final (suc t₀) hi)

  J≤L : J ≤ L
  J≤L = subst (J ≤_) (sym L≡) J≤o₁

  -- Every code from the first appended at the snapshot on lies in a block at or above J.
  locality : ∀ q → L ≤ q → J ≤ O.block (Built.keyOf q)
  locality q le = byStage (Built.stageOf q)
    where
      byStage : (∃ λ u → O.State.count (Built.history u) ≤ q × q < O.State.count (Built.history (suc u))) →
        J ≤ O.block (Built.keyOf q)
      byStage (u , lo , hi) = byOrder (ℕₚ.<-cmp u t₀)
        where
          before : u < t₀ → ⊥
          before ut = ℕₚ.<-irrefl refl (ℕₚ.<-≤-trans hi (ℕₚ.≤-trans early (ℕₚ.≤-trans J≤L le)))
            where
              early : O.State.count (Built.history (suc u)) ≤ J
              early = subst (O.State.count (Built.history (suc u)) ≤_) (sym J≡) (O.Grows.more (Built.grows* ut))

          afterwards : t₀ < u → J ≤ O.block (Built.keyOf q)
          afterwards tu = case Built.newCode u lo hi of λ
            { (inj₁ cb) → ℕₚ.≤-trans (subst (_≤ O.State.count (Built.history u)) (sym J≡)
                (O.Grows.more (Built.grows* (ℕₚ.<⇒≤ tu)))) cb
            ; (inj₂ hit) → let a , τ′ , ea , ec , mk = Moves.targets (states u) u hit
                in subst (J ≤_) mk (markers u tu a (others u tu a ea) ec) }

          byOrder : Tri (u < t₀) (u ≡ t₀) (t₀ < u) → J ≤ O.block (Built.keyOf q)
          byOrder (tri< ut _ _) = ⊥-elim (before ut)
          byOrder (tri≈ _ ut _) = atSnapshot q le (subst (λ v → q < O.State.count (Built.history (suc v))) ut hi)
          byOrder (tri> _ _ tu) = afterwards tu

  -- Every code below a code allocated before the snapshot is below L.
  belowLate : ∀ q r → r < J → Built.keyOf q O.≺ Built.keyOf r → q < L
  belowLate q r rJ qr = case q ℕₚ.<? L of λ
    { (yes l) → l
    ; (no nl) → ⊥-elim (O.≺-irrefl (O.≺-trans qr (O.byBlock
        (ℕₚ.≤-<-trans (Built.blockBelow r) (ℕₚ.<-≤-trans rJ (locality q (ℕₚ.≮⇒≥ nl))))))) }

  -- At most 2 N codes are inserted at the snapshot.
  lateBound : L ≤ J + pairsOf Sn * 2
  lateBound = case O.insert-cases M (pairsOf Sn) (order s₀) of λ
    { (inj₁ (_ , eq)) → ℕₚ.≤-reflexive (cong O.State.count eq)
    ; (inj₂ eq) → subst (_≤ J + pairsOf Sn * 2) (sym (cong O.State.count eq)) (ℕₚ.m≤m+n J _) }
