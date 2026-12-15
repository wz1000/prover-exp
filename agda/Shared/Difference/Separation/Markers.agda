{-# OPTIONS --safe #-}

-- Markers, snapshots and rounds of every attempt. At each stage an attempt
-- waits, stops, takes its snapshot (only once), decides or completes a
-- round, and its round stays below its snapshot's number of rounds. A marker
-- pair is appended at the attempt's launch, markers increase with the
-- attempt, a block is marked only below a code already allocated, and no
-- block is marked below an attempt's marker before its snapshot: so the
-- snapshot's insertion is the first below the marker, and the codes it
-- inserts and the pairs appended after them have the keys the index test's
-- lists assume. Every attempt is launched.
open import Shared.Difference.Omega.Numbering using (Numbering)
open import Shared.Difference.Omega.Programs using (Tree)
open import Data.List using (List)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_)

module Shared.Difference.Separation.Markers (N : Numbering)
  (tokens : Numbering.Obs N → List (ℕ × ℕ))
  (family : ℕ → ℕ → ℕ → Tree → Maybe (Numbering.Obs N))
  (bound : ℕ → ℕ) where

open import Shared.Difference.Separation.Construction N tokens family bound
open import Shared.Difference.Separation.Locality N tokens family bound
import Shared.Difference.Separation.Order as O
open import Data.Bool using (Bool; true; false; _∧_; T; T?; if_then_else_)
open import Data.Bool.Properties using (∧-zeroʳ)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using ([]; _∷_; _++_; replicate; length; upTo; filterᵇ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-upTo⁺; ∈-upTo⁻; ∈-filter⁺; ∈-filter⁻)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Maybe using (just; nothing; maybe′; is-nothing)
open import Data.Nat using (zero; suc; _+_; _*_; _∸_; _≤_; _<_; _≡ᵇ_; _<ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as ℕₚ
open import Data.Product using (∃; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (id; case_of_)
open import Relation.Binary using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open Attempt
open State

private
  if-true : ∀ {A : Set} b {x y : A} → b ≡ true → (if b then x else y) ≡ x
  if-true true refl = refl

  if-false : ∀ {A : Set} b {x y : A} → b ≡ false → (if b then x else y) ≡ y
  if-false false refl = refl

  byBool : ∀ {X : Set} b → (b ≡ true → X) → (b ≡ false → X) → X
  byBool true t _ = t refl
  byBool false _ f = f refl

  nothing≢just : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
  nothing≢just ()

  just-injective : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  just-injective refl = refl

  true≢false : true ≡ false → ⊥
  true≢false ()

  ∧-left : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧-left true _ = refl

  ∧-right : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧-right true eq = eq

  ≡ᵇ-true : ∀ {a r} → (a ≡ᵇ r) ≡ true → a ≡ r
  ≡ᵇ-true {a} {r} eq = ℕₚ.≡ᵇ⇒≡ a r (subst T (sym eq) tt)

  nth-some : ∀ {A : Set} (xs : List A) {k} → k < length xs → ∃ λ x → nth xs k ≡ just x
  nth-some (x ∷ xs) {zero} _ = x , refl
  nth-some (x ∷ xs) {suc k} (s≤s lt) = nth-some xs lt

-- Order-level facts.
applyAll-++ : ∀ xs ys s → O.applyAll (xs ++ ys) s ≡ O.applyAll ys (O.applyAll xs s)
applyAll-++ [] ys s = refl
applyAll-++ (x ∷ xs) ys s = applyAll-++ xs ys (O.apply x s)

appendedKey : ∀ p s b → O.State.key (O.appended p s) (O.State.count s + b) ≡ O.⟨ O.State.count s , true , b ⟩
appendedKey p s b = trans (O.extend-new {O.State.count s} {O.State.key s} {λ c → O.⟨ O.State.count s , true , c ∸ O.State.count s ⟩} (ℕₚ.m≤m+n _ b))
  (cong (λ x → O.⟨ O.State.count s , true , x ⟩) (ℕₚ.m+n∸m≡n (O.State.count s) b))

insertedKey : ∀ a n s x → O.State.key (O.inserted a n s) (O.State.count s + x) ≡ O.⟨ a , false , x ⟩
insertedKey a n s x = trans (O.extend-new {O.State.count s} {O.State.key s} {λ c → O.⟨ a , false , c ∸ O.State.count s ⟩} (ℕₚ.m≤m+n _ x)) (cong (λ y → O.⟨ a , false , y ⟩) (ℕₚ.m+n∸m≡n (O.State.count s) x))

insert-fresh : ∀ a n s → O.Fresh s a → O.insert a n s ≡ O.inserted a n s
insert-fresh a n s f with O.fresh? s a
... | yes _ = refl
... | no nf = ⊥-elim (nf f)

count-replicate : ∀ n s → O.State.count (O.applyAll (replicate n (O.above 1)) s) ≡ O.State.count s + n * 2
count-replicate zero s = sym (ℕₚ.+-identityʳ _)
count-replicate (suc n) s = trans (count-replicate n (O.appended 1 s)) (ℕₚ.+-assoc (O.State.count s) 2 (n * 2))

-- The k-th pair appended one by one.
pairKeys : ∀ n s k b → k < n → b < 2 →
  O.State.key (O.applyAll (replicate n (O.above 1)) s) (O.State.count s + (k * 2 + b)) ≡
    O.⟨ O.State.count s + k * 2 , true , b ⟩
pairKeys (suc n) s zero b _ lt = trans (O.Grows.kept (O.applyAll-grows (replicate n (O.above 1)) (O.appended 1 s))
  (ℕₚ.+-monoʳ-< (O.State.count s) (ℕₚ.<-≤-trans lt (s≤s (s≤s z≤n)))))
  (trans (appendedKey 1 s b) (cong (λ x → O.⟨ x , true , b ⟩) (sym (ℕₚ.+-identityʳ _))))
pairKeys (suc n) s (suc k) b (s≤s lt) blt =
  subst₂ (λ c x → O.State.key (O.applyAll (replicate n (O.above 1)) (O.appended 1 s)) c ≡ O.⟨ x , true , b ⟩)
    (ℕₚ.+-assoc (O.State.count s) 2 (k * 2 + b)) (ℕₚ.+-assoc (O.State.count s) 2 (k * 2))
    (pairKeys n (O.appended 1 s) k b lt blt)

-- Blocks are marked only below codes already allocated.
DoneBelow : O.State → Set
DoneBelow s = ∀ a → O.State.done s a ≡ true → a < O.State.count s

apply-doneBelow : ∀ r s → DoneBelow s → DoneBelow (O.apply r s)
apply-doneBelow (O.above p) s db a d = ℕₚ.<-≤-trans (db a d) (ℕₚ.m≤m+n _ _)
apply-doneBelow (O.below a′ n) s db a d = case O.insert-cases a′ n s of λ
  { (inj₁ ((lt , _) , eq)) → subst (λ x → a < O.State.count x) (sym eq)
      (case a′ ℕₚ.≟ a of λ
        { (yes refl) → ℕₚ.<-≤-trans lt (ℕₚ.m≤m+n _ _)
        ; (no ne) → ℕₚ.<-≤-trans (db a (trans (sym (O.update-other true (O.State.done s) ne))
            (trans (cong (λ x → O.State.done x a) (sym eq)) d))) (ℕₚ.m≤m+n _ _) })
  ; (inj₂ eq) → subst (λ x → a < O.State.count x) (sym eq) (db a (trans (cong (λ x → O.State.done x a) (sym eq)) d)) }

applyAll-doneBelow : ∀ rs s → DoneBelow s → DoneBelow (O.applyAll rs s)
applyAll-doneBelow [] s db = db
applyAll-doneBelow (r ∷ rs) s db = applyAll-doneBelow rs (O.apply r s) (apply-doneBelow r s db)

doneBelow : ∀ t → DoneBelow (order (states t))
doneBelow zero a ()
doneBelow (suc t) = apply-doneBelow (O.above 1) (O.applyAll (requests t) (order (states t))) (applyAll-doneBelow (requests t) (order (states t)) (doneBelow t))

-- How an attempt moves at one stage.
module Moving (s : State) (t : ℕ) where
  open Step s t hiding (requests)

  data Move (τ : ℕ) (A B : Attempt) : Set where
    waits : B ≡ A → Move τ A B
    stops : B ≡ record A { active = false } → Move τ A B
    snaps : snap A ≡ nothing → phase A ≡ positive →
      B ≡ record A { snap = just (snapOf A) ; phase = negative (choose t τ 0 (snapOf A)) } → Move τ A B
    decides′ : ∀ {S} → snap A ≡ just S → phase A ≡ positive →
      B ≡ record A { phase = negative (choose t τ (round A) S) } → Move τ A B
    completes′ : ∀ {S σ} → snap A ≡ just S → phase A ≡ negative σ → suc (round A) < roundsOf S →
      B ≡ record A { round = suc (round A) ; phase = positive } → Move τ A B

  isCurrent-elim : ∀ τ → isCurrent τ ≡ true → current s (req (attempts s τ)) ≡ just τ
  isCurrent-elim τ c = go (current s (req (attempts s τ))) refl c
    where
      go : ∀ m → current s (req (attempts s τ)) ≡ m → maybe′ (λ τ′ → τ′ ≡ᵇ τ) false m ≡ true →
        current s (req (attempts s τ)) ≡ just τ
      go (just τ′) e h = trans e (cong just (≡ᵇ-true h))

  -- An attempt takes its snapshot when it is ready for it: only once, in the positive phase.
  snapping-ready : ∀ τ → snapping τ ≡ true → wants τ ≡ true
  snapping-ready τ e = trans (sym (cong (maybe′ wants false) (isCurrent-elim τ (∧-left (isCurrent τ) e))))
    (Moves.actor-acting s t (Moves.snapping-acts s t e refl))

  snapping-unsnapped : ∀ τ → snapping τ ≡ true → snap (attempts s τ) ≡ nothing
  snapping-unsnapped τ e = unsnap (snap A) refl (∧-right (active A) (snapping-ready τ e))
    where
      A = attempts s τ

      unsnap : ∀ m → snap A ≡ m → is-nothing m ∧ (isPositive (phase A) ∧ (bothOdd τ A ∧ isCurrent τ)) ≡ true →
        snap A ≡ nothing
      unsnap nothing eq _ = eq
      unsnap (just _) eq ()

  snapping-positive : ∀ τ → snapping τ ≡ true → phase (attempts s τ) ≡ positive
  snapping-positive τ e = pos (phase A) refl
    (∧-left (isPositive (phase A)) (∧-right (is-nothing (snap A)) (∧-right (active A) (snapping-ready τ e))))
    where
      A = attempts s τ

      pos : ∀ φ → phase A ≡ φ → isPositive φ ≡ true → phase A ≡ positive
      pos positive eq _ = eq

  private
    positive-of : ∀ τ A → decides τ A ≡ true → phase A ≡ positive
    positive-of τ (attempt r m j positive a sn) d = refl
    positive-of τ (attempt r m j (negative _) true sn) ()
    positive-of τ (attempt r m j (negative _) false sn) ()

    negative-of : ∀ τ A → finishes τ A ≡ true → ∃ λ σ → phase A ≡ negative σ
    negative-of τ (attempt r m j (negative σ) a sn) f = σ , refl
    negative-of τ (attempt r m j positive true sn) ()
    negative-of τ (attempt r m j positive false sn) ()

  classify : ∀ τ → Move τ (attempts s τ) (moved τ)
  classify τ = byBool (snapping τ) onSnap onRest
    where
      A = attempts s τ

      onSnap : snapping τ ≡ true → Move τ A (moved τ)
      onSnap e = snaps (snapping-unsnapped τ e) (snapping-positive τ e) (Moves.moved-snapping s t τ e)

      onLocal : ∀ S → snap A ≡ just S → ∀ {B} → B ≡ local τ A S → Move τ A B
      onLocal S sn eq = byBool (decides τ A)
        (λ d → decides′ sn (positive-of τ A d) (trans eq (if-true (decides τ A) d)))
        (λ d → byBool (finishes τ A)
          (λ f → byBool (further A S)
            (λ u → completes′ sn (proj₂ (negative-of τ A f)) (ℕₚ.<ᵇ⇒< _ _ (subst T (sym u) tt))
              (trans eq (trans (if-false (decides τ A) d) (trans (if-true (finishes τ A) f) (if-true (further A S) u)))))
            (λ u → stops
              (trans eq (trans (if-false (decides τ A) d) (trans (if-true (finishes τ A) f) (if-false (further A S) u))))))
          (λ f → waits (trans eq (trans (if-false (decides τ A) d) (if-false (finishes τ A) f)))))

      bySnap : ∀ m → snap A ≡ m → ∀ {B} → B ≡ maybe′ (local τ A) A m → Move τ A B
      bySnap nothing e eq = waits eq
      bySnap (just S) e eq = onLocal S e eq

      onRest : snapping τ ≡ false → Move τ A (moved τ)
      onRest ns = byBool (cancelling τ)
        (λ c → stops (trans (if-false (snapping τ) ns) (if-true (cancelling τ) c)))
        (λ c → bySnap (snap A) refl (trans (if-false (snapping τ) ns) (if-false (cancelling τ) c)))

  -- A new attempt is launched with a fresh marker pair.
  launchedAt : ∀ τ → made s ≤ τ → τ < made s + length missing →
    ∃ λ i → attempts′ τ ≡ attempt i (base + (τ ∸ made s) * 2) 0 positive true nothing
  launchedAt τ le lt with τ <ᵇ made s in e
  ... | true = ⊥-elim (ℕₚ.<-irrefl refl (ℕₚ.<-≤-trans (ℕₚ.<ᵇ⇒< τ _ (subst T (sym e) tt)) le))
  ... | false = let i , ni = nth-some missing {τ ∸ made s}
                      (subst (τ ∸ made s <_) (ℕₚ.m+n∸m≡n (made s) _) (ℕₚ.∸-monoˡ-< lt le))
    in i , cong (maybe′ id (attempts s τ))
      (cong (maybe′ (λ i → just (attempt i (base + (τ ∸ made s) * 2) 0 positive true nothing)) nothing) ni)

-- An attempt at the next stage is one that moved or one just launched.
OldOrNew : ℕ → ℕ → Set
OldOrNew t τ = τ < made (states t) ⊎
  (made (states t) ≤ τ × τ < made (states t) + length (Step.missing (states t) t))

oldOrNew : ∀ t τ → τ < made (states (suc t)) → OldOrNew t τ
oldOrNew t τ lt = case τ ℕₚ.<? made (states t) of λ
  { (yes l) → inj₁ l
  ; (no nl) → inj₂ (ℕₚ.≮⇒≥ nl , lt) }

moving : ∀ t τ → τ < made (states t) →
  Moving.Move (states t) t τ (attempts (states t) τ) (attempts (states (suc t)) τ)
moving t τ lt = subst (Moving.Move (states t) t τ (attempts (states t) τ))
  (sym (Facts.attempts′-old (states t) t lt)) (Moving.classify (states t) t τ)

marker-step : ∀ t τ → τ < made (states t) → marker (attempts (states (suc t)) τ) ≡ marker (attempts (states t) τ)
marker-step t τ lt = trans (cong marker (Facts.attempts′-old (states t) t lt)) (Moves.marker-moved (states t) t τ)

private
  position-nth : ∀ i xs {k} → position i xs ≡ just k → nth xs k ≡ just i
  position-nth i (x ∷ xs) eq with i ≡ᵇ x in ix
  ... | true with eq
  ...   | refl = cong just (sym (≡ᵇ-true ix))
  position-nth i (x ∷ xs) eq | false with position i xs in px
  ... | just k′ with eq
  ...   | refl = position-nth i xs px
  position-nth i (x ∷ xs) eq | false | nothing = ⊥-elim (nothing≢just eq)

  nth-∈ : ∀ {A : Set} (xs : List A) {k x} → nth xs k ≡ just x → x ∈ xs
  nth-∈ (y ∷ ys) {zero} refl = here refl
  nth-∈ (y ∷ ys) {suc k} eq = there (nth-∈ ys eq)

  notMarked : ∀ rs o a → O.State.done o a ≡ false → (Any (O.Targets a) rs → ⊥) →
    O.State.done (O.next rs o) a ≡ false
  notMarked rs o a f none = byBool (O.State.done (O.applyAll rs o) a)
    (λ tr → ⊥-elim (none (O.marks rs o f tr))) (λ e → e)

-- The pairs appended at a launch.
module Appended (t : ℕ) where
  rs = Step.snapRequests (states t) t
  n = length (Step.missing (states t) t)
  rep = replicate n (O.above 1)
  s₁ = O.applyAll rs (Built.history t)
  X = O.applyAll (requests t) (Built.history t)
  base = Step.base (states t) t

  base≡ : base ≡ O.State.count s₁
  base≡ = cong (λ o → O.State.count (O.applyAll rs o)) (ordered t)

  X≡ : X ≡ O.applyAll rep s₁
  X≡ = applyAll-++ rs rep (Built.history t)

  countX : O.State.count X ≡ O.State.count s₁ + n * 2
  countX = trans (cong O.State.count X≡) (count-replicate n s₁)

  module Launch (k : ℕ) (kn : k < n) where
    m = base + k * 2

    private
      within : ∀ b → b < 2 → k * 2 + b < n * 2
      within b b2 = ℕₚ.<-≤-trans (ℕₚ.+-monoʳ-< (k * 2) b2)
        (subst (_≤ n * 2) (ℕₚ.+-comm 2 (k * 2)) (ℕₚ.*-monoˡ-≤ 2 kn))

      code≡ : ∀ b → m + b ≡ O.State.count s₁ + (k * 2 + b)
      code≡ b = trans (ℕₚ.+-assoc base (k * 2) b) (cong (_+ (k * 2 + b)) base≡)

      inX : ∀ b → b < 2 → m + b < O.State.count X
      inX b b2 = subst₂ _<_ (sym (code≡ b)) (sym countX) (ℕₚ.+-monoʳ-< (O.State.count s₁) (within b b2))

      keyAt : ∀ b → b < 2 → Built.keyOf (m + b) ≡ O.⟨ m , true , b ⟩
      keyAt b b2 = trans (sym (Built.final (suc t) (ℕₚ.<-≤-trans (inX b b2) (ℕₚ.m≤m+n _ 2))))
        (trans (O.extend-old {O.State.count X} {O.State.key X}
          {λ c → O.⟨ O.State.count X , true , c ∸ O.State.count X ⟩} (inX b b2))
          (trans (cong (λ x → O.State.key x (m + b)) X≡) (trans (cong (O.State.key (O.applyAll rep s₁)) (code≡ b))
            (trans (pairKeys n s₁ k b kn b2) (cong (λ x → O.⟨ x + k * 2 , true , b ⟩) (sym base≡))))))

    key₀ : Built.keyOf m ≡ O.⟨ m , true , 0 ⟩
    key₀ = subst (λ c → Built.keyOf c ≡ O.⟨ m , true , 0 ⟩) (ℕₚ.+-identityʳ m) (keyAt 0 (s≤s z≤n))

    key₁ : Built.keyOf (suc m) ≡ O.⟨ m , true , 1 ⟩
    key₁ = subst (λ c → Built.keyOf c ≡ O.⟨ m , true , 1 ⟩) (ℕₚ.+-comm m 1) (keyAt 1 (s≤s (s≤s z≤n)))

    allocated : suc m < O.State.count (order (states (suc t)))
    allocated = subst (suc m <_) (cong O.State.count (sym (ordered (suc t))))
      (ℕₚ.<-≤-trans (subst (_< O.State.count X) (ℕₚ.+-comm m 1) (inX 1 (s≤s (s≤s z≤n)))) (ℕₚ.m≤m+n _ 2))

-- A new attempt's marker is the first code of its pair.
newMarker : ∀ t τ → (made (states t) ≤ τ × τ < made (states t) + length (Step.missing (states t) t)) →
  ∃ λ k → ∃ λ (kn : k < Appended.n t) → marker (attempts (states (suc t)) τ) ≡ Appended.Launch.m t k kn ×
    snap (attempts (states (suc t)) τ) ≡ nothing × round (attempts (states (suc t)) τ) ≡ 0 × phase (attempts (states (suc t)) τ) ≡ positive
newMarker t τ (le , lt) = let i , eq = Moving.launchedAt (states t) t τ le lt in
  τ ∸ made (states t) , kn , cong marker eq , cong snap eq , cong round eq , cong phase eq
  where
    kn = subst (τ ∸ made (states t) <_) (ℕₚ.m+n∸m≡n (made (states t)) _) (ℕₚ.∸-monoˡ-< lt le)

-- The marker pair of a launched attempt.
Keyed : ℕ → ℕ → Set
Keyed t τ = Built.keyOf (marker (attempts (states t) τ)) ≡ O.⟨ marker (attempts (states t) τ) , true , 0 ⟩ ×
  Built.keyOf (suc (marker (attempts (states t) τ))) ≡ O.⟨ marker (attempts (states t) τ) , true , 1 ⟩ ×
  suc (marker (attempts (states t) τ)) < O.State.count (order (states t))

keyed : ∀ t τ → τ < made (states t) → Keyed t τ
keyed zero τ ()
keyed (suc t) τ lt = case oldOrNew t τ lt of λ
  { (inj₁ old) → let k₀ , k₁ , c = keyed t τ old in
      subst P (sym (marker-step t τ old)) (k₀ , k₁ , ℕₚ.<-≤-trans c (count-mono (ℕₚ.n≤1+n t)))
  ; (inj₂ new) → let k , kn , m≡ , _ = newMarker t τ new in
      subst P (sym m≡) (Appended.Launch.key₀ t k kn , Appended.Launch.key₁ t k kn , Appended.Launch.allocated t k kn) }
  where
    P = λ m → Built.keyOf m ≡ O.⟨ m , true , 0 ⟩ × Built.keyOf (suc m) ≡ O.⟨ m , true , 1 ⟩ ×
      suc m < O.State.count (order (states (suc t)))

-- Markers increase with the attempt.
increasing : ∀ t {τ₁ τ₂} → τ₁ < τ₂ → τ₂ < made (states t) →
  marker (attempts (states t) τ₁) < marker (attempts (states t) τ₂)
increasing zero _ ()
increasing (suc t) {τ₁} {τ₂} lt₁₂ lt₂ = case oldOrNew t τ₂ lt₂ of λ
  { (inj₁ old₂) → subst₂ _<_ (sym (marker-step t τ₁ (ℕₚ.<-trans lt₁₂ old₂))) (sym (marker-step t τ₂ old₂))
      (increasing t lt₁₂ old₂)
  ; (inj₂ new₂) → let k₂ , kn₂ , m₂ , _ = newMarker t τ₂ new₂ in
      subst (marker (attempts (states (suc t)) τ₁) <_) (sym m₂) (case oldOrNew t τ₁ (ℕₚ.<-trans lt₁₂ lt₂) of λ
        { (inj₁ old₁) → subst (_< Appended.Launch.m t k₂ kn₂) (sym (marker-step t τ₁ old₁))
            (ℕₚ.<-≤-trans (ℕₚ.<-trans (ℕₚ.n<1+n _) (proj₂ (proj₂ (keyed t τ₁ old₁))))
              (ℕₚ.≤-trans (Moves.base-count (states t) t) (ℕₚ.m≤m+n _ _)))
        ; (inj₂ new₁) → let k₁ , kn₁ , m₁ , _ = newMarker t τ₁ new₁ in
            subst (_< Appended.Launch.m t k₂ kn₂) (sym m₁)
              (ℕₚ.+-monoʳ-< (Appended.base t) (ℕₚ.*-monoˡ-< 2 (ℕₚ.∸-monoˡ-< lt₁₂ (proj₁ new₁)))) }) }

-- No block is marked below an attempt's marker before its snapshot.
unmarked : ∀ t τ → τ < made (states t) → snap (attempts (states t) τ) ≡ nothing →
  O.State.done (order (states t)) (marker (attempts (states t) τ)) ≡ false
unmarked zero τ ()
unmarked (suc t) τ lt sn = case oldOrNew t τ lt of λ
  { (inj₁ old) → subst (λ m → O.State.done (order (states (suc t))) m ≡ false) (sym (marker-step t τ old))
      (notMarked (requests t) (order s) _ (unmarked t τ old (wasUnsnapped old)) (onOld old))
  ; (inj₂ new) → let k , kn , m≡ , _ = newMarker t τ new in
      subst (λ m → O.State.done (order (states (suc t))) m ≡ false) (sym m≡)
        (notMarked (requests t) (order s) _ (byBool (O.State.done (order s) (Appended.Launch.m t k kn))
          (λ d → ⊥-elim (ℕₚ.<-irrefl refl (ℕₚ.<-≤-trans (doneBelow t (Appended.Launch.m t k kn) d) (aboveCount k kn)))) (λ e → e))
          (onNew k kn)) }
  where
    s = states t

    aboveCount : ∀ k kn → O.State.count (order s) ≤ Appended.Launch.m t k kn
    aboveCount k kn = ℕₚ.≤-trans (Moves.base-count s t) (ℕₚ.m≤m+n _ _)

    wasUnsnapped : τ < made s → snap (attempts s τ) ≡ nothing
    wasUnsnapped old = byMaybe (snap (attempts s τ)) refl
      where
        byMaybe : ∀ m → snap (attempts s τ) ≡ m → snap (attempts s τ) ≡ nothing
        byMaybe nothing e = e
        byMaybe (just S) e = ⊥-elim (nothing≢just (trans (sym sn) (proj₂ (snapKept t old e))))

    onOld : τ < made s → Any (O.Targets (marker (attempts s τ))) (requests t) → ⊥
    onOld old hit = let a , τa , ea , ec , mk = Moves.targets s t hit in
      case ℕₚ.<-cmp τa τ of λ
        { (tri< l _ _) → ℕₚ.<-irrefl mk (increasing t l old)
        ; (tri≈ _ eq _) → nothing≢just (trans (sym sn) (cong snap (trans (Facts.attempts′-old s t old)
            (Moves.moved-snapping s t τ (subst (λ x → Step.snapping s t x ≡ true) eq (Facts.snapping-actor s t ea ec (proj₂ (invariant t ec))))))))
        ; (tri> _ _ g) → ℕₚ.<-irrefl (sym mk) (increasing t g (proj₁ (invariant t ec))) }

    onNew : ∀ k kn → Any (O.Targets (Appended.Launch.m t k kn)) (requests t) → ⊥
    onNew k kn hit = let a , τa , ea , ec , mk = Moves.targets s t hit in
      ℕₚ.<-irrefl mk (ℕₚ.<-≤-trans (ℕₚ.<-trans (ℕₚ.n<1+n _) (proj₂ (proj₂ (keyed t τa (proj₁ (invariant t ec))))))
        (aboveCount k kn))

-- Rounds stay below the snapshot's number of rounds.
Rounded : Attempt → Set
Rounded A = (snap A ≡ nothing → round A ≡ 0 × phase A ≡ positive) × (∀ S → snap A ≡ just S → round A < roundsOf S)

rounded : ∀ t τ → τ < made (states t) → Rounded (attempts (states t) τ)
rounded zero τ ()
rounded (suc t) τ lt = case oldOrNew t τ lt of λ
  { (inj₁ old) → byMove (moving t τ old) (rounded t τ old)
  ; (inj₂ new) → let _ , _ , _ , sn , r , ph = newMarker t τ new in
      (λ _ → r , ph) , λ S e → ⊥-elim (nothing≢just (trans (sym sn) e)) }
  where
    byMove : ∀ {A B} → Moving.Move (states t) t τ A B → Rounded A → Rounded B
    byMove (Moving.waits eq) r = subst Rounded (sym eq) r
    byMove (Moving.stops eq) r = subst Rounded (sym eq) r
    byMove {A} (Moving.snaps sn _ eq) (r₀ , _) = subst Rounded (sym eq)
      ((λ ()) , λ { S refl → subst (_< roundsOf S) (sym (proj₁ (r₀ sn))) (s≤s z≤n) })
    byMove (Moving.decides′ sn p eq) (_ , r₁) = subst Rounded (sym eq) ((λ e → ⊥-elim (nothing≢just (trans (sym e) sn))) , r₁)
    byMove {A} (Moving.completes′ {S} sn p up eq) _ = subst Rounded (sym eq)
      ((λ e → ⊥-elim (nothing≢just (trans (sym e) sn))) ,
       λ S′ e → subst (λ x → suc (round A) < roundsOf x) (just-injective (trans (sym sn) e)) up)

-- An attempt keeps its snapshot.
snapSame : ∀ t τ {S} → τ < made (states t) → snap (attempts (states t) τ) ≡ just S →
  snap (attempts (states (suc t)) τ) ≡ just S
snapSame t τ {S} lt sn = byMove (moving t τ lt)
  where
    byMove : ∀ {B} → Moving.Move (states t) t τ (attempts (states t) τ) B → snap B ≡ just S
    byMove (Moving.waits eq) = trans (cong snap eq) sn
    byMove (Moving.stops eq) = trans (cong snap eq) sn
    byMove (Moving.snaps none _ eq) = ⊥-elim (nothing≢just (trans (sym none) sn))
    byMove (Moving.decides′ _ _ eq) = trans (cong snap eq) sn
    byMove (Moving.completes′ _ _ _ eq) = trans (cong snap eq) sn

-- Every attempt is launched.
private
  kept-nothing : ∀ s t i → current s i ≡ nothing → Step.kept s t i ≡ nothing
  kept-nothing s t i c with Step.actor s t
  ... | nothing = c
  ... | just a with a <ᵇ i
  ...   | true = refl
  ...   | false = c

unattended : ∀ v i → v ≤ suc i → current (states v) i ≡ nothing
unattended zero i _ = refl
unattended (suc u) i (s≤s le) = byMaybe (Step.current′ (states u) u i) refl
  where
    byMaybe : ∀ m → Step.current′ (states u) u i ≡ m → Step.current′ (states u) u i ≡ nothing
    byMaybe nothing e = e
    byMaybe (just τ) e = case Facts.current′-new (states u) u i e of λ
      { (inj₁ k) → ⊥-elim (nothing≢just (trans (sym (unattended u i (ℕₚ.m≤n⇒m≤1+n le)))
          (Facts.kept-current (states u) u i k)))
      ; (inj₂ (k , p , _)) → ⊥-elim (ℕₚ.<-irrefl refl (ℕₚ.<-≤-trans (∈-upTo⁻ (proj₁ (∈-filter⁻ (λ j → T? (is-nothing (Step.kept (states u) u j)))
          (nth-∈ (Step.missing (states u) u) (position-nth i (Step.missing (states u) u) p))))) le)) }

made-grows : ∀ t → t ≤ made (states (suc t))
made-grows zero = z≤n
made-grows (suc t) = ℕₚ.≤-trans (s≤s (made-grows t)) (subst (_≤ made (states (suc (suc t))))
  (ℕₚ.+-comm (made s) 1) (ℕₚ.+-monoʳ-≤ (made s) (member (Step.missing s (suc t)) inMissing)))
  where
    s = states (suc t)
    member : ∀ {A : Set} (xs : List A) {x} → x ∈ xs → 1 ≤ length xs
    member (_ ∷ _) _ = s≤s z≤n
    inMissing : t ∈ Step.missing s (suc t)
    inMissing = ∈-filter⁺ (λ j → T? (is-nothing (Step.kept s (suc t) j))) (∈-upTo⁺ ℕₚ.≤-refl)
      (subst (λ m → T (is-nothing m)) (sym (kept-nothing s (suc t) t (unattended (suc t) t ℕₚ.≤-refl))) tt)

launched : ∀ τ → τ < made (states (suc (suc τ)))
launched τ = made-grows (suc τ)

-- At an attempt's snapshot its insertion is the first below its marker, so the
-- codes inserted and the pairs appended after them have the keys of the lists.
module SnapKeys (i τ t₀ : ℕ) (acts : Acts i t₀) (cur₀ : current (states t₀) i ≡ just τ) where
  s₀ = states t₀
  A₀ = attempts s₀ τ
  Sn = Step.snapOf s₀ t₀ A₀
  J = Snap.J Sn
  M = marker A₀
  Np = pairsOf Sn
  Bn = roundsOf Sn
  o = Built.history t₀
  rep = replicate (length (Step.missing s₀ t₀)) (O.above 1)
  I = O.inserted M Np o

  made₀ : τ < made s₀
  made₀ = proj₁ (invariant t₀ cur₀)

  unsnapped₀ : snap A₀ ≡ nothing
  unsnapped₀ = let τ′ , c′ , none = Facts.actor-attempt s₀ t₀ acts in
    subst (λ x → snap (attempts s₀ x) ≡ nothing) (just-injective (trans (sym c′) cur₀)) none

  J≡ : J ≡ O.State.count o
  J≡ = cong O.State.count (ordered t₀)

  fresh : O.Fresh o M
  fresh = subst (λ x → O.Fresh x M) (ordered t₀)
    (ℕₚ.<-trans (ℕₚ.n<1+n M) (proj₂ (proj₂ (keyed t₀ τ made₀))) , unmarked t₀ τ made₀ unsnapped₀)

  late≡ : Snap.late Sn ≡ O.State.count I
  late≡ = trans (cong (λ x → O.State.count (O.insert M Np x)) (ordered t₀))
    (cong O.State.count (insert-fresh M Np o fresh))

  low≡ : Snap.low Sn ≡ J
  low≡ = refl

  lateCount : Snap.late Sn ≡ J + Np * 2
  lateCount = trans late≡ (cong (_+ Np * 2) (sym J≡))

  private
    hist : Built.history (suc t₀) ≡ O.appended 1 (O.applyAll rep (O.appended Bn I))
    hist = trans (cong (λ rs → O.next rs o) (cong (_++ rep) (Moves.snapRequests-at s₀ t₀ acts cur₀)))
      (cong (λ x → O.appended 1 (O.applyAll rep (O.appended Bn x))) (insert-fresh M Np o fresh))

    grown : O.Grows (O.appended Bn I) (O.appended 1 (O.applyAll rep (O.appended Bn I)))
    grown = O.grows-trans (O.applyAll-grows rep _) (O.appended-grows 1 _)

    keepKey : ∀ c → c < O.State.count (O.appended Bn I) → Built.keyOf c ≡ O.State.key (O.appended Bn I) c
    keepKey c lt = trans (sym (Built.final (suc t₀) inH)) (trans (cong (λ h → O.State.key h c) hist) (O.Grows.kept grown lt))
      where
        inH : c < O.State.count (Built.history (suc t₀))
        inH = subst (λ h → c < O.State.count h) (sym hist) (ℕₚ.<-≤-trans lt (O.Grows.more grown))

  -- The codes inserted below the marker.
  lowKey : ∀ x → x < Np * 2 → Built.keyOf (J + x) ≡ O.⟨ M , false , x ⟩
  lowKey x lt = trans (keepKey (J + x) (ℕₚ.<-≤-trans inI (ℕₚ.m≤m+n _ _)))
    (trans (O.extend-old {O.State.count I} {O.State.key I}
      {λ c → O.⟨ O.State.count I , true , c ∸ O.State.count I ⟩} inI)
      (subst (λ y → O.State.key I (y + x) ≡ O.⟨ M , false , x ⟩) (sym J≡) (insertedKey M Np o x)))
    where
      inI : J + x < O.State.count I
      inI = subst (λ y → y + x < O.State.count I) (sym J≡) (ℕₚ.+-monoʳ-< (O.State.count o) lt)

  -- The pairs appended at the snapshot.
  lateKey : ∀ y → y < Bn * 2 → Built.keyOf (Snap.late Sn + y) ≡ O.⟨ Snap.late Sn , true , y ⟩
  lateKey y lt = subst (λ L → Built.keyOf (L + y) ≡ O.⟨ L , true , y ⟩) (sym late≡)
    (trans (keepKey (O.State.count I + y) (ℕₚ.+-monoʳ-< (O.State.count I) lt)) (appendedKey Bn I y))
