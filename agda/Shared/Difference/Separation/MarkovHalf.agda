{-# OPTIONS --safe #-}

-- The Markov half of the separation, with excluded middle: the index test
-- classifies the property on every name of every point. A name shows only
-- its point's tokens, so the index follows the point's attempt from some
-- stage on and predicts, in the final round, the final designation of its
-- point's side, which it shows alone. Each change of its bit issues the next
-- rank of its list: the odd and even marker, then the codes inserted below
-- the marker for an index at most as long as the snapshot's stage, the pairs
-- appended at the snapshot for the others, each list falling in the order
-- with alternating parities. The allowance of Allowance, with the snapshot's
-- designations, bounds the changes so that every change finds its rank: at
-- most one before the snapshot, 2 N + 1 for an early index, 2 B for a late
-- one. So the least rank reported is the last, whose parity is the final bit.
open import Shared.Difference.Omega.Numbering using (Numbering)
open import Shared.Difference.Omega.Programs using (Tree)
open import Data.List using (List)
open import Data.Maybe using (Maybe)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_)

module Shared.Difference.Separation.MarkovHalf (N : Numbering)
  (tokens : Numbering.Obs N → List (ℕ × ℕ))
  (obs : List (ℕ × ℕ) → Numbering.Obs N)
  (tokens-obs : ∀ F → tokens (obs F) ≡ F)
  (family : ℕ → ℕ → ℕ → Tree → Maybe (Numbering.Obs N))
  (bound : ℕ → ℕ) where

open Numbering N hiding (fix; fixed; Point; report; grows)
open import Shared.Difference.Separation.Construction N tokens family bound
open import Shared.Difference.Separation.Locality N tokens family bound using (made-mono; count-mono; module Moves)
open import Shared.Difference.Separation.Markers N tokens family bound
open import Shared.Difference.Separation.Objects N tokens obs tokens-obs family bound
open import Shared.Difference.Separation.KHalf N tokens obs tokens-obs family bound
  using (settle; holds-up; holds-mono; round-mono)
import Shared.Difference.Separation.Allowance N tokens family bound as Al
open Al using (Status; none; one; both; status; guess; allow; Change; keep; turn; Grows; grows;
  within; spent; decision; positiveAllow; capOf; protect; rule-protect; predicted)
import Shared.Difference.Separation.Order as O
open import Shared.Difference.Budget using (Side; first; second; module Reserve)
open import Shared.Difference.Omega.Levels using (Classical)
open import Shared.Difference.Omega.Programs using (nat; num; decode)
open import Shared.Difference.Omega.Classes N using (Space)
open import Shared.Difference.Levels.Presentation using (flip)
open import Data.Bool using (Bool; true; false; _∧_; _∨_; not; T; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.List using ([]; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Maybe using (just; nothing; maybe′)
open import Data.Nat using (zero; suc; _+_; _*_; _∸_; _⊔_; _/_; _≤_; _<_; _≡ᵇ_; _<ᵇ_; _≤ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as ℕₚ
import Data.Nat.DivMod as DivMod
open import Data.Product using (Σ; ∃; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (tt)
open import Function using (case_of_)
open import Relation.Binary using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (Dec; yes; no; ¬_; does)

open Attempt
open State
open Level.Over space
open Level using (Correct; answer)

private
  if-true : ∀ {A : Set} b {x y : A} → b ≡ true → (if b then x else y) ≡ x
  if-true true refl = refl

  if-false : ∀ {A : Set} b {x y : A} → b ≡ false → (if b then x else y) ≡ y
  if-false false refl = refl

  byBool : ∀ {X : Set} b → (b ≡ true → X) → (b ≡ false → X) → X
  byBool true t _ = t refl
  byBool false _ f = f refl

  decide : ∀ {P X : Set} → Dec P → (P → X) → (¬ P → X) → X
  decide (yes p) f _ = f p
  decide (no n) _ g = g n

  just-injective : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  just-injective refl = refl

  nothing≢just : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
  nothing≢just ()

  true≢false : true ≡ false → ⊥
  true≢false ()

  zero≢suc : ∀ {n} → 0 ≡ suc n → ⊥
  zero≢suc ()

  ∧-left : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧-left true _ = refl

  ∧-right : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧-right true eq = eq

  ∨-true : ∀ b → b ∨ true ≡ true
  ∨-true true = refl
  ∨-true false = refl

  ≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
  ≡ᵇ-refl zero = refl
  ≡ᵇ-refl (suc n) = ≡ᵇ-refl n

  ≡ᵇ-true : ∀ {a r} → (a ≡ᵇ r) ≡ true → a ≡ r
  ≡ᵇ-true {a} {r} eq = ℕₚ.≡ᵇ⇒≡ a r (subst T (sym eq) tt)

  fromT : ∀ {b} → T b → b ≡ true
  fromT {true} _ = refl

-- Lists of observations and the tokens an index shows.
any-++ʳ : ∀ {A : Set} (p : A → Bool) xs {ys} → any p ys ≡ true → any p (xs ++ ys) ≡ true
any-++ʳ p [] h = h
any-++ʳ p (x ∷ xs) h = trans (cong (p x ∨_) (any-++ʳ p xs h)) (∨-true (p x))

any-elim : ∀ {A : Set} (p : A → Bool) xs → any p xs ≡ true → ∃ λ x → x ∈ xs × p x ≡ true
any-elim p (x ∷ xs) h = byBool (p x) (λ e → x , here refl , e)
  (λ e → let y , m , py = any-elim p xs (trans (sym (cong (_∨ any p xs) e)) h) in y , there m , py)

any-intro : ∀ {A : Set} (p : A → Bool) xs {x} → x ∈ xs → p x ≡ true → any p xs ≡ true
any-intro p (x ∷ xs) (here refl) h = cong (_∨ any p xs) h
any-intro p (x ∷ xs) (there m) h = trans (cong (p x ∨_) (any-intro p xs m h)) (∨-true (p x))

sameToken-refl : ∀ y → sameToken y y ≡ true
sameToken-refl (a , b) = cong₂ _∧_ (≡ᵇ-refl a) (≡ᵇ-refl b)

sameToken-elim : ∀ y z → sameToken y z ≡ true → y ≡ z
sameToken-elim (a , b) (c , d) h = cong₂ _,_ (≡ᵇ-true (∧-left (a ≡ᵇ c) h)) (≡ᵇ-true (∧-right (a ≡ᵇ c) h))

shows-elim : ∀ e t y → shows e t y ≡ true → ∃ λ v → v ∈ history e t × y ∈ tokens v
shows-elim e t y h =
  let v , m , h′ = any-elim (λ v → any (sameToken y) (tokens v)) (history e t) h
      z , m′ , h″ = any-elim (sameToken y) (tokens v) h′
  in v , m , subst (_∈ tokens v) (sym (sameToken-elim y z h″)) m′

shows-intro : ∀ e t y {v} → v ∈ history e t → y ∈ tokens v → shows e t y ≡ true
shows-intro e t y {v} m m′ = any-intro (λ v → any (sameToken y) (tokens v)) (history e t) m
  (any-intro (sameToken y) (tokens v) m′ (sameToken-refl y))

shows-mono : ∀ e {t u} y → t ≤ u → shows e t y ≡ true → shows e u y ≡ true
shows-mono e {t} {u} y le h with ℕₚ.m≤n⇒m<n∨m≡n le
... | inj₂ refl = h
... | inj₁ (s≤s {n = u′} lt) = any-++ʳ (λ v → any (sameToken y) (tokens v)) (stage e u′) (shows-mono e y lt h)

-- The attempt an index follows.
follows-stays : ∀ e t {τ} → follows e t ≡ just τ → follows e (suc t) ≡ just τ
follows-stays e t eq with follows e t
... | just τ = eq
... | nothing = ⊥-elim (nothing≢just eq)

follows-later : ∀ e {t u τ} → t ≤ u → follows e t ≡ just τ → follows e u ≡ just τ
follows-later e {t} {u} le eq with ℕₚ.m≤n⇒m<n∨m≡n le
... | inj₂ refl = eq
... | inj₁ (s≤s {n = u′} lt) = follows-stays e u′ (follows-later e lt eq)

firstTag-elim : ∀ vs {τ} → firstTag vs ≡ just τ → ∃ λ v → v ∈ vs × ∃ λ c → (τ , c) ∈ tokens v
firstTag-elim (v ∷ vs) eq with tokens v in tv
... | (τ′ , c) ∷ ys = v , here refl , c , subst (λ ts → (_ , c) ∈ ts) (sym tv)
  (subst (λ x → (x , c) ∈ (τ′ , c) ∷ ys) (just-injective eq) (here refl))
... | [] = let w , m , c , m′ = firstTag-elim vs eq in w , there m , c , m′

firstTag-some : ∀ vs {v y ys} → v ∈ vs → tokens v ≡ y ∷ ys → ∃ λ τ → firstTag vs ≡ just τ
firstTag-some (w ∷ ws) m tv with tokens w in tw
... | (τ′ , _) ∷ _ = τ′ , refl
... | [] with m
...   | here refl = case trans (sym tw) tv of λ ()
...   | there m′ = firstTag-some ws m′ tv

follows-shown : ∀ e t {τ} → follows e t ≡ just τ → ∃ λ v → v ∈ history e t × ∃ λ c → (τ , c) ∈ tokens v
follows-shown e (suc t) eq with follows e t in ft
... | just τ₀ = let v , m , c , m′ = follows-shown e t (trans ft eq) in v , ∈-++⁺ʳ (stage e t) m , c , m′
... | nothing = let v , m , c , m′ = firstTag-elim (stage e t) eq in v , ∈-++⁺ˡ m , c , m′

follows-intro : ∀ e t {v y ys} → v ∈ history e t → tokens v ≡ y ∷ ys → ∃ λ τ → follows e t ≡ just τ
follows-intro e (suc t) {v} m tv with ∈-++⁻ (stage e t) m
... | inj₂ m′ = let τ , f = follows-intro e t m′ tv in τ , follows-stays e t f
... | inj₁ m′ = onFollow (follows e t) refl
  where
    onFollow : ∀ r → follows e t ≡ r → ∃ λ τ → follows e (suc t) ≡ just τ
    onFollow (just τ) f = τ , follows-stays e t f
    onFollow nothing f = let τ , ft = firstTag-some (stage e t) m′ tv in τ , trans (follows-next f) ft
      where
        follows-next : follows e t ≡ nothing → follows e (suc t) ≡ firstTag (stage e t)
        follows-next eq with follows e t
        ... | nothing = refl
        ... | just _ = ⊥-elim (nothing≢just (sym eq))

-- The track of an index from stage to stage.
same-false : ∀ v b → same v b ≡ false → v ≡ not b
same-false true false _ = refl
same-false false true _ = refl

tracked-step : ∀ e t → tracked e (suc t) ≡ tracked e t ⊎
  ∃ λ v → predicts e t ≡ just v × v ≡ not (Track.bit (tracked e t)) ×
    tracked e (suc t) ≡ track v (suc (Track.changes (tracked e t)))
tracked-step e t = onP (predicts e t) refl
  where
    k = tracked e t
    up : ∀ {p} → predicts e t ≡ p → tracked e (suc t) ≡ update p k
    up eq = cong (λ p → update p k) eq

    onP : ∀ p → predicts e t ≡ p → tracked e (suc t) ≡ k ⊎
      ∃ λ v → predicts e t ≡ just v × v ≡ not (Track.bit k) × tracked e (suc t) ≡ track v (suc (Track.changes k))
    onP nothing eq = inj₁ (up eq)
    onP (just v) eq = byBool (same v (Track.bit k))
      (λ s → inj₁ (trans (up eq) (if-true (same v (Track.bit k)) s)))
      (λ s → inj₂ (v , eq , same-false v _ s , trans (up eq) (if-false (same v (Track.bit k)) s)))

predicts-just : ∀ e t {v} → predicts e t ≡ just v →
  ∃ λ τ → follows e t ≡ just τ × len e ≤ t × predictsOn e t τ ≡ just v
predicts-just e t {v} eq = onL (len e ≤ᵇ t) refl (follows e t) refl
  where
    at : ∀ {l f} → (len e ≤ᵇ t) ≡ l → follows e t ≡ f → predicts e t ≡ predictsFor l f e t
    at le ft = cong₂ (λ l f → predictsFor l f e t) le ft

    onL : ∀ l → (len e ≤ᵇ t) ≡ l → ∀ f → follows e t ≡ f →
      ∃ λ τ → follows e t ≡ just τ × len e ≤ t × predictsOn e t τ ≡ just v
    onL true le (just τ) ft = τ , ft , ℕₚ.≤ᵇ⇒≤ (len e) t (subst T (sym le) tt) , trans (sym (at le ft)) eq
    onL true le nothing ft = ⊥-elim (nothing≢just (trans (sym (at le ft)) eq))
    onL false le f ft = ⊥-elim (nothing≢just (trans (sym (at le ft)) eq))

predictsOn-just : ∀ e t τ {v} → predictsOn e t τ ≡ just v → τ < made (states t) ×
  alone (attempts (states t) τ) (shows e t (own τ (round (attempts (states t) τ)) first))
    (shows e t (own τ (round (attempts (states t) τ)) second)) ≡ just v
predictsOn-just e t τ eq = byBool (τ <ᵇ made (states t))
  (λ l → ℕₚ.<ᵇ⇒< τ _ (subst T (sym l) tt) , trans (sym (if-true (τ <ᵇ made (states t)) l)) eq)
  (λ l → ⊥-elim (nothing≢just (trans (sym (if-false (τ <ᵇ made (states t)) l)) eq)))

dbit-designation : ∀ A σ → dbit (designation A σ) ≡ predicted (phase A) σ
dbit-designation (attempt r m j positive a sn) σ = refl
dbit-designation (attempt r m j (negative first) a sn) first = refl
dbit-designation (attempt r m j (negative first) a sn) second = refl
dbit-designation (attempt r m j (negative second) a sn) first = refl
dbit-designation (attempt r m j (negative second) a sn) second = refl

alone-guess : ∀ A f s → alone A f s ≡ guess (phase A) (status f s)
alone-guess A true false = cong just (dbit-designation A first)
alone-guess A false true = cong just (dbit-designation A second)
alone-guess A false false = refl
alone-guess A true true = refl

private
  reportAt : ∀ e t {p f} → predicts e t ≡ p → follows e t ≡ f → index e t ≡ reportFor p f (tracked e t) e t
  reportAt e t pe fe = cong₂ (λ p f → reportFor p f (tracked e t) e t) pe fe

  not-same : ∀ v b → v ≡ not b → same v b ≡ false
  not-same true false _ = refl
  not-same false true _ = refl

index-change : ∀ e t {v} → predicts e t ≡ just v → v ≡ not (Track.bit (tracked e t)) →
  ∃ λ τ → follows e t ≡ just τ × index e t ≡ issued (attempts (states t) τ) e (Track.changes (tracked e t))
index-change e t {v} eq ne = let τ , ft , _ = predicts-just e t eq in
  τ , ft , trans (reportAt e t eq ft) (if-false (same v (Track.bit (tracked e t))) (not-same v _ ne))

index-just : ∀ e t {r} → index e t ≡ just r →
  ∃ λ v → predicts e t ≡ just v × v ≡ not (Track.bit (tracked e t)) ×
    ∃ λ τ → follows e t ≡ just τ × issued (attempts (states t) τ) e (Track.changes (tracked e t)) ≡ just r
index-just e t {r} eq = onPF (predicts e t) refl (follows e t) refl
  where
    k = tracked e t
    onPF : ∀ p → predicts e t ≡ p → ∀ f → follows e t ≡ f →
      ∃ λ v → predicts e t ≡ just v × v ≡ not (Track.bit k) ×
        ∃ λ τ → follows e t ≡ just τ × issued (attempts (states t) τ) e (Track.changes k) ≡ just r
    onPF (just v) pe (just τ) fe = byBool (same v (Track.bit k))
      (λ s → ⊥-elim (nothing≢just (trans (sym (trans (reportAt e t pe fe) (if-true (same v (Track.bit k)) s))) eq)))
      (λ s → v , pe , same-false v _ s , τ , fe ,
        trans (sym (trans (reportAt e t pe fe) (if-false (same v (Track.bit k)) s))) eq)
    onPF (just v) pe nothing fe = ⊥-elim (nothing≢just (trans (sym (reportAt e t pe fe)) eq))
    onPF nothing pe f fe = ⊥-elim (nothing≢just (trans (sym (reportAt e t pe fe)) eq))

-- The bit is the parity of the number of changes.
parity : ℕ → Bool
parity zero = false
parity (suc n) = not (parity n)

bit-parity : ∀ e t → Track.bit (tracked e t) ≡ parity (Track.changes (tracked e t))
bit-parity e zero = refl
bit-parity e (suc t) = case tracked-step e t of λ
  { (inj₁ eq) → trans (cong Track.bit eq) (trans (bit-parity e t) (cong (λ k → parity (Track.changes k)) (sym eq)))
  ; (inj₂ (v , _ , vn , eq)) → trans (cong Track.bit eq) (trans vn (trans (cong not (bit-parity e t))
      (cong (λ k → parity (Track.changes k)) (sym eq)))) }

-- In a designated round the decision protects the designated index.
choose-designated : ∀ t τ j S {d} → nth (Snap.early S) (j / (suc (Snap.J S) * 2)) ≡ just d →
  choose t τ j S ≡ rule (shows d t (own τ j first)) (shows d t (own τ j second))
choose-designated t τ j S eq with nth (Snap.early S) (j / (suc (Snap.J S) * 2)) | eq
... | just _ | refl = refl

fromDoes : ∀ {P : Set} (d : Dec P) → does d ≡ true → P
fromDoes (yes p) _ = p

-- The issued ranks.
rankE : ℕ → Snap → ℕ → ℕ
rankE M S zero = suc M
rankE M S (suc zero) = M
rankE M S (suc (suc k)) = Snap.low S + (pairsOf S * 2 ∸ suc k)

rankL : Snap → ℕ → ℕ
rankL S c = Snap.late S + (roundsOf S * 2 ∸ suc c)

issued-pre : ∀ A e → snap A ≡ nothing → issued A e 0 ≡ just (suc (marker A))
issued-pre (attempt r m j φ a .nothing) e refl = refl

issued-early : ∀ A e S c → snap A ≡ just S → (len e ≤ᵇ Snap.at S) ≡ true → c < suc (suc (pairsOf S * 2)) →
  issued A e c ≡ just (rankE (marker A) S c)
issued-early (attempt r m j φ a .(just S)) e S zero refl le _ with len e ≤ᵇ Snap.at S | le
... | true | refl = refl
issued-early (attempt r m j φ a .(just S)) e S (suc zero) refl le _ with len e ≤ᵇ Snap.at S | le
... | true | refl = refl
issued-early (attempt r m j φ a .(just S)) e S (suc (suc k)) refl le (s≤s (s≤s lt))
  with len e ≤ᵇ Snap.at S | le
... | true | refl = if-true (k <ᵇ pairsOf S * 2) (fromT (ℕₚ.<⇒<ᵇ lt))

issued-late : ∀ A e S c → snap A ≡ just S → (len e ≤ᵇ Snap.at S) ≡ false → c < roundsOf S * 2 →
  issued A e c ≡ just (rankL S c)
issued-late (attempt r m j φ a .(just S)) e S c refl le lt with len e ≤ᵇ Snap.at S | le
... | false | refl = if-true (c <ᵇ roundsOf S * 2) (fromT (ℕₚ.<⇒<ᵇ lt))

-- An index that follows at most attempt τ changes its bit within the budget of its rounds.
module Budgeted (lem : Classical) (e : Code) (τ : ℕ) (follow : ∀ t τ′ → follows e t ≡ just τ′ → τ′ ≡ τ) where

  A : ℕ → Attempt
  A t = attempts (states t) τ

  bitAt changesAt : ℕ → _
  bitAt t = Track.bit (tracked e t)
  changesAt t = Track.changes (tracked e t)

  shownFor : ℕ → Attempt → Status
  shownFor t B = status (shows e t (own τ (round B) first)) (shows e t (own τ (round B) second))

  shown : ℕ → Status
  shown t = shownFor t (A t)

  Designated : Snap → ℕ → Set
  Designated S j = nth (Snap.early S) (j / (suc (Snap.J S) * 2)) ≡ just e

  desig : Snap → ℕ → Bool
  desig S zero = false
  desig S (suc j) = does (lem (Designated S (suc j)))

  capTo : Snap → ℕ → ℕ
  capTo S zero = 2
  capTo S (suc j) = capTo S j + capOf (desig S (suc j))

  dOf : Attempt → Bool
  dOf B = maybe′ (λ S → desig S (round B)) false (snap B)

  capA : Attempt → ℕ
  capA B = maybe′ (λ S → capTo S (round B)) 2 (snap B)

  BudgetOf : ℕ → Attempt → Set
  BudgetOf t B = changesAt t + allow (phase B) (dOf B) (shownFor t B) (bitAt t) ≤ capA B

  -- A launched attempt's index changes its bit only towards its guess.
  changed : ∀ t → τ < made (states t) → ∃ λ δ →
    Change (guess (phase (A t)) (shown t)) (bitAt t) (bitAt (suc t)) δ × changesAt (suc t) ≡ δ + changesAt t
  changed t lt = case tracked-step e t of λ
    { (inj₁ eq) → 0 , subst (λ b′ → Change (guess (phase (A t)) (shown t)) (bitAt t) b′ 0)
        (sym (cong Track.bit eq)) keep , cong Track.changes eq
    ; (inj₂ (v , p , vn , eq)) → 1 , subst (λ b′ → Change (guess (phase (A t)) (shown t)) (bitAt t) b′ 1)
        (sym (trans (cong Track.bit eq) vn)) (turn (guessed v p vn)) , cong Track.changes eq }
    where
      guessed : ∀ v → predicts e t ≡ just v → v ≡ not (bitAt t) →
        guess (phase (A t)) (shown t) ≡ just (not (bitAt t))
      guessed v p vn = let τ′ , ft , _ , po = predicts-just e t p
                           po′ = subst (λ x → predictsOn e t x ≡ just v) (follow t τ′ ft) po
        in trans (sym (alone-guess (A t) _ _)) (trans (proj₂ (predictsOn-just e t τ po′)) (cong just vn))

  quiet : ∀ t → ¬ (τ < made (states t)) → tracked e (suc t) ≡ tracked e t
  quiet t nl = case tracked-step e t of λ
    { (inj₁ eq) → eq
    ; (inj₂ (v , p , _)) → let τ′ , ft , _ , po = predicts-just e t p in
        ⊥-elim (nl (proj₁ (predictsOn-just e t τ (subst (λ x → predictsOn e t x ≡ just v) (follow t τ′ ft) po)))) }

  growsFor : ∀ t B → Grows (shownFor t B) (shownFor (suc t) B)
  growsFor t B = grows (shows-mono e (own τ (round B) first) (ℕₚ.n≤1+n t))
    (shows-mono e (own τ (round B) second) (ℕₚ.n≤1+n t))

  desig-elim : ∀ S j → desig S j ≡ true → Designated S j
  desig-elim S (suc j) d = fromDoes (lem (Designated S (suc j))) d

  dOf≡ : ∀ B {S} → snap B ≡ just S → dOf B ≡ desig S (round B)
  dOf≡ B sn = cong (maybe′ (λ S → desig S (round B)) false) sn

  capA≡ : ∀ B {S} → snap B ≡ just S → capA B ≡ capTo S (round B)
  capA≡ B sn = cong (maybe′ (λ S → capTo S (round B)) 2) sn

  step : ∀ t → τ < made (states t) → BudgetOf t (A t) → BudgetOf (suc t) (A (suc t))
  step t lt bud = byMove (moving t τ lt)
    where
      B = A t
      δ = proj₁ (changed t lt)
      ch = proj₁ (proj₂ (changed t lt))
      c≡ = proj₂ (proj₂ (changed t lt))
      c = changesAt t

      pay : ∀ {a a′ k} → δ + a′ ≤ a → c + a ≤ k → changesAt (suc t) + a′ ≤ k
      pay {a} {a′} {k} le bnd = subst (_≤ k) (sym (trans (cong (_+ a′) c≡)
          (trans (cong (_+ a′) (ℕₚ.+-comm δ c)) (ℕₚ.+-assoc c δ a′))))
        (ℕₚ.≤-trans (ℕₚ.+-monoʳ-≤ c le) bnd)

      byMove : Moving.Move (states t) t τ B (A (suc t)) → BudgetOf (suc t) (A (suc t))
      byMove (Moving.waits eq) = subst (BudgetOf (suc t)) (sym eq) (pay (within (phase B) (dOf B) (growsFor t B) ch) bud)
      byMove (Moving.stops eq) = subst (BudgetOf (suc t)) (sym eq) (pay (within (phase B) (dOf B) (growsFor t B) ch) bud)
      byMove (Moving.snaps sn ph eq) = subst (BudgetOf (suc t)) (sym eq)
        (subst (λ r → changesAt (suc t) + allow (negative σ₀) d′ (shownFor (suc t) B) (bitAt (suc t)) ≤ capTo S′ r)
          (sym (proj₁ (proj₁ (rounded t τ lt) sn)))
          (pay (decision false σ₀ d′ (growsFor t B) (subst (λ φ → Change (guess φ (shown t)) (bitAt t) (bitAt (suc t)) δ) ph ch)
            (λ ())) (subst (λ φ → c + allow φ false (shown t) (bitAt t) ≤ 2) ph bud′)))
        where
          S′ = Step.snapOf (states t) t B
          σ₀ = choose t τ 0 S′
          d′ = desig S′ (round B)
          bud′ : c + allow (phase B) false (shown t) (bitAt t) ≤ 2
          bud′ = subst (λ m → c + allow (phase B) (maybe′ (λ S → desig S (round B)) false m) (shown t) (bitAt t) ≤
            maybe′ (λ S → capTo S (round B)) 2 m) sn bud
      byMove (Moving.decides′ {S} sn p eq) = subst (BudgetOf (suc t)) (sym eq)
        (pay (decision (dOf B) σd (dOf B) (growsFor t B) (subst (λ φ → Change (guess φ (shown t)) (bitAt t) (bitAt (suc t)) δ) p ch)
          protects) (subst (λ φ → c + allow φ (dOf B) (shown t) (bitAt t) ≤ capA B) p bud))
        where
          σd = choose t τ (round B) S
          protects : dOf B ≡ true → σd ≡ protect (shown t)
          protects d = trans (choose-designated t τ (round B) S (desig-elim S (round B) (trans (sym (dOf≡ B sn)) d)))
            (rule-protect _ _)
      byMove (Moving.completes′ {S} {σ} sn p up eq) = subst (BudgetOf (suc t)) (sym eq) bound′
        where
          j = round B
          B′ = record B { round = suc j ; phase = positive }
          d′ = desig S (suc j)
          sp : δ ≤ allow (negative σ) (dOf B) (shown t) (bitAt t)
          sp = spent (negative σ) (dOf B) (subst (λ φ → Change (guess φ (shown t)) (bitAt t) (bitAt (suc t)) δ) p ch)
          bud′ : c + allow (negative σ) (dOf B) (shown t) (bitAt t) ≤ capTo S j
          bud′ = subst (λ φ → c + allow φ (dOf B) (shown t) (bitAt t) ≤ capTo S j) p (trans′ bud (capA≡ B sn))
            where
              trans′ : ∀ {x y z} → x ≤ y → y ≡ z → x ≤ z
              trans′ le refl = le
          pa : allow positive (dOf B′) (shownFor (suc t) B′) (bitAt (suc t)) ≤ capOf d′
          pa = subst (λ d → allow positive d (shownFor (suc t) B′) (bitAt (suc t)) ≤ capOf d′) (sym (dOf≡ B′ sn))
            (positiveAllow d′ (shownFor (suc t) B′) (bitAt (suc t)))
          bound′ : BudgetOf (suc t) B′
          bound′ = subst (λ k → changesAt (suc t) + allow positive (dOf B′) (shownFor (suc t) B′) (bitAt (suc t)) ≤ k)
            (sym (capA≡ B′ sn))
            (ℕₚ.≤-trans (ℕₚ.≤-reflexive (cong (_+ allow positive (dOf B′) (shownFor (suc t) B′) (bitAt (suc t))) c≡))
              (ℕₚ.≤-trans (ℕₚ.+-mono-≤ (ℕₚ.+-mono-≤ sp ℕₚ.≤-refl) pa)
                (ℕₚ.+-monoˡ-≤ (capOf d′) (subst (_≤ capTo S j) (ℕₚ.+-comm c _) bud′))))

  -- A record just launched, with no change yet, is within budget.
  launchBudget : ∀ t B → snap B ≡ nothing → phase B ≡ positive → changesAt t ≡ 0 → BudgetOf t B
  launchBudget t (attempt r m j φ a sn) refl refl c0 =
    subst (λ k → k + allow positive false (shownFor t (attempt r m j positive a nothing)) (bitAt t) ≤ 2) (sym c0)
      (positiveAllow false (shownFor t (attempt r m j positive a nothing)) (bitAt t))

  budget : ∀ t → (τ < made (states t) → BudgetOf t (A t)) × (¬ (τ < made (states t)) → changesAt t ≡ 0)
  budget zero = (λ ()) , λ _ → refl
  budget (suc t) = case τ ℕₚ.<? made (states t) of λ
    { (yes lt) → (λ _ → step t lt (proj₁ (budget t) lt)) ,
        λ nl → ⊥-elim (nl (ℕₚ.<-≤-trans lt (made-mono (ℕₚ.n≤1+n t))))
    ; (no nl) → let c0 = trans (cong Track.changes (quiet t nl)) (proj₂ (budget t) nl) in
        (λ lt′ → let _ , _ , _ , sn , _ , ph = newMarker t τ (ℕₚ.≮⇒≥ nl , lt′) in launchBudget (suc t) (A (suc t)) sn ph c0) ,
        λ _ → c0 }

  -- A change at a stage.
  Changes : ℕ → Set
  Changes t = changesAt (suc t) ≡ suc (changesAt t)

  launchedAt : ∀ t → Changes t → τ < made (states t)
  launchedAt t ch = case τ ℕₚ.<? made (states t) of λ
    { (yes lt) → lt
    ; (no nl) → ⊥-elim (ℕₚ.1+n≢n (sym (trans (sym (cong Track.changes (quiet t nl))) ch))) }

  private
    onTurn : ∀ {g b b′ c c′} → (∃ λ δ → Change g b b′ δ × c′ ≡ δ + c) → c′ ≡ suc c → g ≡ just (not b)
    onTurn (_ , keep , e) ch = ⊥-elim (ℕₚ.1+n≢n (trans (sym ch) e))
    onTurn (_ , turn g , e) ch = g

    onSpent : ∀ φ d {x b b′ c c′} → (∃ λ δ → Change (guess φ x) b b′ δ × c′ ≡ δ + c) → c′ ≡ suc c →
      1 ≤ allow φ d x b
    onSpent φ d (_ , keep , e) ch = ⊥-elim (ℕₚ.1+n≢n (trans (sym ch) e))
    onSpent φ d (_ , turn g , e) ch = spent φ d (turn g)

  turned : ∀ t → Changes t → guess (phase (A t)) (shown t) ≡ just (not (bitAt t))
  turned t ch = onTurn (changed t (launchedAt t ch)) ch

  -- A change is paid by the budget of the rounds so far.
  afterChange : ∀ t → Changes t → suc (changesAt t) ≤ capA (A t)
  afterChange t ch = ℕₚ.≤-trans (subst (_≤ changesAt t + allow (phase (A t)) (dOf (A t)) (shown t) (bitAt t))
      (ℕₚ.+-comm (changesAt t) 1)
      (ℕₚ.+-monoʳ-≤ (changesAt t) (onSpent (phase (A t)) (dOf (A t)) (changed t lt) ch)))
    (proj₁ (budget t) lt)
    where lt = launchedAt t ch

  private
    guessTrue : ∀ x {v} → guess positive x ≡ just v → v ≡ true
    guessTrue (one σ) refl = refl

    notFalse : ∀ {b} → not b ≡ true → b ≡ false
    notFalse {false} _ = refl

    evenZero : ∀ c → c ≤ 1 → parity c ≡ false → c ≡ 0
    evenZero zero _ _ = refl
    evenZero (suc zero) _ ()
    evenZero (suc (suc c)) (s≤s ()) _

  -- Before the snapshot an index changes at most once, towards yes.
  preFirst : ∀ t → snap (A t) ≡ nothing → Changes t → changesAt t ≡ 0
  preFirst t sn ch = evenZero (changesAt t)
    (ℕₚ.≤-pred (subst (suc (changesAt t) ≤_) (cong (maybe′ (λ S → capTo S (round (A t))) 2) sn) (afterChange t ch)))
    (trans (sym (bit-parity e t)) (notFalse (guessTrue (shown t)
      (subst (λ φ → guess φ (shown t) ≡ just (not (bitAt t))) (proj₂ (proj₁ (rounded t τ lt) sn)) (turned t ch)))))
    where lt = launchedAt t ch

  -- The budget of the rounds so far: two per round, one less for each designated round.
  oneIf : Bool → ℕ
  oneIf true = 1
  oneIf false = 0

  des : Snap → ℕ → ℕ
  des S zero = 0
  des S (suc j) = des S j + oneIf (desig S (suc j))

  private
    swap : ∀ a x b y → (a + x) + (b + y) ≡ (a + b) + (x + y)
    swap a x b y = trans (ℕₚ.+-assoc a x (b + y)) (trans (cong (a +_) (trans (sym (ℕₚ.+-assoc x b y))
      (trans (cong (_+ y) (ℕₚ.+-comm x b)) (ℕₚ.+-assoc b x y)))) (sym (ℕₚ.+-assoc a b (x + y))))

    capOne : ∀ d → capOf d + oneIf d ≡ 2
    capOne true = refl
    capOne false = refl

  capTo-des : ∀ S j → capTo S j + des S j ≡ suc j * 2
  capTo-des S zero = refl
  capTo-des S (suc j) = trans (swap (capTo S j) (capOf (desig S (suc j))) (des S j) (oneIf (desig S (suc j))))
    (trans (cong₂ _+_ (capTo-des S j) (capOne (desig S (suc j)))) (ℕₚ.+-comm (suc j * 2) 2))

  capTo-mono : ∀ S {j j′} → j ≤ j′ → capTo S j ≤ capTo S j′
  capTo-mono S {j} {j′} le with ℕₚ.m≤n⇒m<n∨m≡n le
  ... | inj₂ refl = ℕₚ.≤-refl
  ... | inj₁ (s≤s {n = j″} lt) = ℕₚ.≤-trans (capTo-mono S lt) (ℕₚ.m≤m+n _ _)

  des-mono : ∀ S {j j′} → j ≤ j′ → des S j ≤ des S j′
  des-mono S {j} {j′} le with ℕₚ.m≤n⇒m<n∨m≡n le
  ... | inj₂ refl = ℕₚ.≤-refl
  ... | inj₁ (s≤s {n = j″} lt) = ℕₚ.≤-trans (des-mono S lt) (ℕₚ.m≤m+n _ _)

  capTo-bound : ∀ S j → capTo S j ≤ suc j * 2
  capTo-bound S j = subst (capTo S j ≤_) (capTo-des S j) (ℕₚ.m≤m+n _ _)

  private
    does-yes : ∀ {P : Set} (d : Dec P) → P → does d ≡ true
    does-yes (yes _) _ = refl
    does-yes (no n) p = ⊥-elim (n p)

    block-div : ∀ p r n → r < suc n → (p * suc n + r) / suc n ≡ p
    block-div p r n lt = trans (cong (_/ suc n) (ℕₚ.+-comm (p * suc n) r))
      (trans (DivMod.+-distrib-/ r (p * suc n) (subst₂ (λ x y → x + y < suc n) (sym (DivMod.m<n⇒m%n≡m lt))
        (sym (DivMod.m*n%n≡0 p (suc n))) (subst (_< suc n) (sym (ℕₚ.+-identityʳ r)) lt)))
        (cong₂ _+_ (DivMod.m<n⇒m/n≡0 lt) (DivMod.m*n/n≡m p (suc n))))

  -- An index of the early list is designated in a block of rounds.
  designatedBlock : ∀ S p → nth (Snap.early S) p ≡ just e → ∀ r → r < suc (Snap.J S) * 2 →
    r ≤ des S (p * (suc (Snap.J S) * 2) + r)
  designatedBlock S p np zero _ = z≤n
  designatedBlock S p np (suc r) lt = subst (λ j → suc r ≤ des S j) (sym (ℕₚ.+-suc (p * turns) r))
    (subst (λ k → suc r ≤ des S (p * turns + r) + k) (sym (cong oneIf (does-yes (lem (Designated S (suc (p * turns + r))))
      (subst (λ j → nth (Snap.early S) j ≡ just e) (sym (trans (cong (_/ turns) (sym (ℕₚ.+-suc (p * turns) r)))
        (block-div p (suc r) (suc (Snap.J S * 2)) lt))) np))))
      (subst (_≤ des S (p * turns + r) + 1) (ℕₚ.+-comm r 1)
        (ℕₚ.+-monoˡ-≤ 1 (designatedBlock S p np r (ℕₚ.<-trans (ℕₚ.n<1+n r) lt)))))
    where turns = suc (Snap.J S) * 2

  -- So an early index's budget for the whole schedule is 2 N + 1.
  earlyBound : ∀ S p → nth (Snap.early S) p ≡ just e → p < length (Snap.early S) →
    capTo S (Snap.J S + pairsOf S) ≤ suc (pairsOf S * 2)
  earlyBound S p np pm = ℕₚ.+-cancelʳ-≤ (suc (J * 2)) _ _
    (ℕₚ.≤-trans (ℕₚ.+-monoʳ-≤ (capTo S (J + Np)) (ℕₚ.≤-trans (designatedBlock S p np (suc (J * 2)) ℕₚ.≤-refl)
      (des-mono S inBlock)))
      (ℕₚ.≤-reflexive (trans (capTo-des S (J + Np)) total)))
    where
      J = Snap.J S
      Np = pairsOf S
      turns = suc J * 2
      inBlock : p * turns + suc (J * 2) ≤ J + Np
      inBlock = ℕₚ.≤-trans (ℕₚ.<⇒≤ (ℕₚ.+-monoʳ-< (p * turns) ℕₚ.≤-refl))
        (ℕₚ.≤-trans (subst (_≤ length (Snap.early S) * turns) (ℕₚ.+-comm turns (p * turns)) (ℕₚ.*-monoˡ-≤ turns pm))
          (ℕₚ.m≤n+m Np J))
      total : suc (J + Np) * 2 ≡ suc (Np * 2) + suc (J * 2)
      total = cong suc (trans (cong suc (trans (ℕₚ.*-distribʳ-+ 2 J Np) (ℕₚ.+-comm (J * 2) (Np * 2))))
        (sym (ℕₚ.+-suc (Np * 2) (J * 2))))

  -- A launched attempt keeps its marker.
  markerSame : ∀ {t u} → τ < made (states t) → t ≤ u → marker (A u) ≡ marker (A t)
  markerSame {t} {u} lt le with ℕₚ.m≤n⇒m<n∨m≡n le
  ... | inj₂ refl = refl
  ... | inj₁ (s≤s {n = u′} tu) = trans (marker-step u′ τ (ℕₚ.<-≤-trans lt (made-mono tu))) (markerSame lt tu)

  markerAt : ∀ {t u} → τ < made (states t) → τ < made (states u) → marker (A u) ≡ marker (A t)
  markerAt {t} {u} lt lu = case ℕₚ.≤-total t u of λ
    { (inj₁ tu) → markerSame lt tu
    ; (inj₂ ut) → sym (markerSame lu ut) }

  private
    flip² : ∀ c → flip (flip c) ≡ c
    flip² zero = refl
    flip² (suc zero) = refl

    bit-even : ∀ n → O.bit (n * 2) ≡ zero
    bit-even zero = refl
    bit-even (suc n) = trans (flip² (O.bit (n * 2))) (bit-even n)

  colourKey : ∀ c {k} → Built.keyOf c ≡ k → Built.colour c ≡ O.bit (O.offset k)
  colourKey c eq = cong (λ k → O.bit (O.offset k)) eq

  bit-sub : ∀ n k → k ≤ n * 2 → O.bit (n * 2 ∸ k) ≡ O.bit k
  bit-sub zero zero _ = refl
  bit-sub (suc n) zero _ = bit-even (suc n)
  bit-sub (suc n) (suc zero) _ = cong flip (bit-even n)
  bit-sub (suc n) (suc (suc k)) (s≤s (s≤s le)) = trans (bit-sub n k le) (sym (flip² (O.bit k)))

  -- The stage of τ's snapshot.
  SnapshotAt : ℕ → Set
  SnapshotAt t₀ = τ < made (states t₀) × Step.snapping (states t₀) t₀ τ ≡ true

  -- A snapshot is taken at some stage.
  snapTaken : ∀ t {S} → τ < made (states t) → snap (A t) ≡ just S → ∃ λ u → u < t × SnapshotAt u
  snapTaken zero ()
  snapTaken (suc t) {S} lt sn = case oldOrNew t τ lt of λ
    { (inj₁ old) → byBool (Step.snapping (states t) t τ)
        (λ sp → t , ℕₚ.≤-refl , old , sp)
        (λ ns → let u , ut , su = snapTaken t old (trans (sym (Moves.snap-kept (states t) t τ ns))
                      (trans (cong snap (sym (Facts.attempts′-old (states t) t old))) sn))
                in u , ℕₚ.m≤n⇒m≤1+n ut , su)
    ; (inj₂ new) → let _ , _ , _ , ns , _ = newMarker t τ new in ⊥-elim (nothing≢just (trans (sym ns) sn)) }

  -- A change comes from a prediction other than the bit.
  changeData : ∀ t → Changes t → ∃ λ v → predicts e t ≡ just v × v ≡ not (bitAt t)
  changeData t ch = case tracked-step e t of λ
    { (inj₁ eq) → ⊥-elim (ℕₚ.1+n≢n (sym (trans (sym (cong Track.changes eq)) ch)))
    ; (inj₂ (v , p , vn , _)) → v , p , vn }

  -- And reports the next rank of the attempt's list.
  reportsIssued : ∀ t → Changes t → index e t ≡ issued (A t) e (changesAt t)
  reportsIssued t ch = let v , p , vn = changeData t ch
                           τ′ , ft , eq = index-change e t p vn
    in subst (λ x → index e t ≡ issued (attempts (states t) x) e (changesAt t)) (follow t τ′ ft) eq

  snapPersist : ∀ {t u S} → τ < made (states t) → t ≤ u → snap (A t) ≡ just S → snap (A u) ≡ just S
  snapPersist {t} {u} lt le sn with ℕₚ.m≤n⇒m<n∨m≡n le
  ... | inj₂ refl = sn
  ... | inj₁ (s≤s {n = u′} tu) = snapSame u′ τ (ℕₚ.<-≤-trans lt (made-mono tu)) (snapPersist lt tu sn)

  private
    ∈-nth : ∀ {X : Set} (xs : List X) {x} → x ∈ xs → ∃ λ p → nth xs p ≡ just x × p < length xs
    ∈-nth (y ∷ ys) (here refl) = 0 , refl , s≤s z≤n
    ∈-nth (y ∷ ys) (there m) = let p , np , pl = ∈-nth ys m in suc p , np , s≤s pl

    below2 : ∀ n x → suc x ≤ n → n ∸ suc x < n
    below2 n x le = ℕₚ.∸-monoʳ-< {m = n} {n = suc x} {o = 0} (s≤s z≤n) le

  -- What every change reports.
  Ranked : Set
  Ranked = ∃ λ (rank : ℕ → ℕ) →
    (∀ t → Changes t → index e t ≡ just (rank (changesAt t))) ×
    (∀ t₁ t₂ → Changes t₁ → Changes t₂ → changesAt t₂ ≡ suc (changesAt t₁) →
      Built.keyOf (rank (changesAt t₂)) O.≺ Built.keyOf (rank (changesAt t₁))) ×
    (∀ t → Changes t → Built.colour (rank (changesAt t)) ≡ O.bit (suc (changesAt t)))

  -- An attempt that never takes its snapshot: one change, to its odd marker.
  module Unsnapped (never : ¬ ∃ SnapshotAt) (L₀ : ℕ) (lL : τ < made (states L₀)) where
    M₀ = marker (A L₀)

    nosnap : ∀ t → τ < made (states t) → snap (A t) ≡ nothing
    nosnap t lt = byMaybe (snap (A t)) refl
      where
        byMaybe : ∀ m → snap (A t) ≡ m → snap (A t) ≡ nothing
        byMaybe nothing eq = eq
        byMaybe (just S) eq = let u , _ , su = snapTaken t lt eq in ⊥-elim (never (u , su))

    zeroAt : ∀ t → Changes t → changesAt t ≡ 0
    zeroAt t ch = preFirst t (nosnap t (launchedAt t ch)) ch

    ranked : Ranked
    ranked = (λ _ → suc M₀) , reports , (λ t₁ t₂ _ ch₂ eq → ⊥-elim (zero≢suc (trans (sym (zeroAt t₂ ch₂)) eq))) , colours
      where
        reports : ∀ t → Changes t → index e t ≡ just (suc M₀)
        reports t ch = trans (reportsIssued t ch) (trans (cong (issued (A t) e) (zeroAt t ch))
          (trans (issued-pre (A t) e (nosnap t lt)) (cong (λ m → just (suc m)) (markerAt {L₀} {t} lL lt))))
          where lt = launchedAt t ch

        colours : ∀ t → Changes t → Built.colour (suc M₀) ≡ O.bit (suc (changesAt t))
        colours t ch = trans (colourKey (suc M₀) (proj₁ (proj₂ (keyed L₀ τ lL))))
          (cong (λ c → O.bit (suc c)) (sym (zeroAt t ch)))

  -- An attempt that takes its snapshot at t₀: the early or the late list.
  module Snapped (t₀ : ℕ) (at₀ : SnapshotAt t₀) where
    lt₀ = proj₁ at₀
    i₀ = req (A t₀)
    acts₀ : Acts i₀ t₀
    acts₀ = Moves.snapping-acts (states t₀) t₀ (proj₂ at₀) refl
    cur₀ : current (states t₀) i₀ ≡ just τ
    cur₀ = Moving.isCurrent-elim (states t₀) t₀ τ (∧-left (Step.isCurrent (states t₀) t₀ τ) (proj₂ at₀))

    open SnapKeys i₀ τ t₀ acts₀ cur₀

    early : Bool
    early = len e ≤ᵇ t₀

    rankBy : Bool → ℕ → ℕ
    rankBy true = rankE M Sn
    rankBy false = rankL Sn

    afterSnap : ∀ t → t₀ < t → snap (A t) ≡ just Sn
    afterSnap t lt = snapPersist (ℕₚ.<-≤-trans lt₀ (made-mono (ℕₚ.n≤1+n t₀))) lt
      (trans (cong snap (Facts.attempts′-old (states t₀) t₀ lt₀)) (cong snap (Moves.moved-snapping (states t₀) t₀ τ (proj₂ at₀))))

    beforeSnap : ∀ t → t ≤ t₀ → τ < made (states t) → snap (A t) ≡ nothing
    beforeSnap t le lt = byMaybe (snap (A t)) refl
      where
        byMaybe : ∀ m → snap (A t) ≡ m → snap (A t) ≡ nothing
        byMaybe nothing eq = eq
        byMaybe (just S) eq = ⊥-elim (nothing≢just (trans (sym unsnapped₀) (snapPersist lt le eq)))

    -- A change before the snapshot is the first, by an early index.
    pre : ∀ t → Changes t → t ≤ t₀ → changesAt t ≡ 0 × early ≡ true
    pre t ch le = preFirst t (beforeSnap t le (launchedAt t ch)) ch ,
      fromT (ℕₚ.≤⇒≤ᵇ (ℕₚ.≤-trans (proj₁ (proj₂ (proj₂ (predicts-just e t (proj₁ (proj₂ (changeData t ch))))))) le))

    -- A change after it finds a rank in the list.
    post : ∀ t → Changes t → t₀ < t → (early ≡ true → changesAt t ≤ pairsOf Sn * 2) ×
      (early ≡ false → changesAt t < roundsOf Sn * 2)
    post t ch lt = (λ ee → let p , np , pm = ∈-nth (Snap.early Sn) (listed t₀ e (ℕₚ.≤ᵇ⇒≤ (len e) t₀ (subst T (sym ee) tt)))
                             in ℕₚ.≤-pred (ℕₚ.≤-trans spentAll (earlyBound Sn p np pm))) ,
      (λ _ → ℕₚ.≤-trans spentAll (capTo-bound Sn (J + Np)))
      where
        sn = afterSnap t lt
        r< : round (A t) < roundsOf Sn
        r< = proj₂ (rounded t τ (launchedAt t ch)) Sn sn
        spentAll : suc (changesAt t) ≤ capTo Sn (J + Np)
        spentAll = ℕₚ.≤-trans (subst (suc (changesAt t) ≤_) (capA≡ (A t) sn) (afterChange t ch))
          (capTo-mono Sn (ℕₚ.≤-pred r<))

    countBound : ∀ t → Changes t → (early ≡ true → changesAt t ≤ pairsOf Sn * 2) × (early ≡ false → changesAt t < roundsOf Sn * 2)
    countBound t ch = case ℕₚ.≤-<-connex t t₀ of λ
      { (inj₁ le) → let c0 , ee = pre t ch le in (λ _ → subst (_≤ _) (sym c0) z≤n) , (λ ef → ⊥-elim (true≢false (trans (sym ee) ef)))
      ; (inj₂ lt) → post t ch lt }

    M≡ : ∀ t → τ < made (states t) → marker (A t) ≡ M
    M≡ t lt = markerAt {t₀} {t} lt₀ lt

    reports : ∀ t → Changes t → index e t ≡ just (rankBy early (changesAt t))
    reports t ch = trans (reportsIssued t ch) (case ℕₚ.≤-<-connex t t₀ of λ
      { (inj₁ le) → let c0 , ee = pre t ch le in
          subst (λ b → issued (A t) e (changesAt t) ≡ just (rankBy b (changesAt t))) (sym ee)
            (trans (cong (issued (A t) e) c0) (trans (issued-pre (A t) e (beforeSnap t le lt))
              (trans (cong (λ m → just (suc m)) (M≡ t lt)) (cong (λ c → just (rankE M Sn c)) (sym c0)))))
      ; (inj₂ after) → byBool early
          (λ ee → subst (λ b → issued (A t) e (changesAt t) ≡ just (rankBy b (changesAt t))) (sym ee)
            (trans (issued-early (A t) e Sn (changesAt t) (afterSnap t after) ee (s≤s (ℕₚ.m≤n⇒m≤1+n (proj₁ (post t ch after) ee))))
              (cong (λ m → just (rankE m Sn (changesAt t))) (M≡ t lt))))
          (λ ef → subst (λ b → issued (A t) e (changesAt t) ≡ just (rankBy b (changesAt t))) (sym ef)
            (issued-late (A t) e Sn (changesAt t) (afterSnap t after) ef (proj₂ (post t ch after) ef))) })
      where
        lt = launchedAt t ch

    private
      k₀ = proj₁ (keyed t₀ τ lt₀)
      k₁ = proj₁ (proj₂ (keyed t₀ τ lt₀))

    fallsE : ∀ c → suc c ≤ pairsOf Sn * 2 → Built.keyOf (rankE M Sn (suc c)) O.≺ Built.keyOf (rankE M Sn c)
    fallsE zero _ = subst₂ O._≺_ (sym k₀) (sym k₁) (O.offsets (s≤s z≤n))
    fallsE (suc zero) le = subst₂ O._≺_ (sym (lowKey (pairsOf Sn * 2 ∸ 1) (below2 _ 0 (ℕₚ.≤-trans (s≤s z≤n) le))))
      (sym k₀) O.tiers
    fallsE (suc (suc k)) le = subst₂ O._≺_
      (sym (lowKey (pairsOf Sn * 2 ∸ suc (suc k)) (below2 _ (suc k) (ℕₚ.≤-trans (ℕₚ.n≤1+n _) le))))
      (sym (lowKey (pairsOf Sn * 2 ∸ suc k) (below2 _ k (ℕₚ.≤-trans (ℕₚ.≤-trans (ℕₚ.n≤1+n _) (ℕₚ.n≤1+n _)) le))))
      (O.offsets (ℕₚ.∸-monoʳ-< (ℕₚ.n<1+n (suc k)) (ℕₚ.≤-trans (ℕₚ.n≤1+n _) le)))

    fallsL : ∀ c → suc c < roundsOf Sn * 2 → Built.keyOf (rankL Sn (suc c)) O.≺ Built.keyOf (rankL Sn c)
    fallsL c lt = subst₂ O._≺_ (sym (lateKey (roundsOf Sn * 2 ∸ suc (suc c)) (below2 _ (suc c) lt)))
      (sym (lateKey (roundsOf Sn * 2 ∸ suc c) (below2 _ c (ℕₚ.<⇒≤ lt))))
      (O.offsets (ℕₚ.∸-monoʳ-< (ℕₚ.n<1+n (suc c)) lt))

    colourE : ∀ c → c ≤ pairsOf Sn * 2 → Built.colour (rankE M Sn c) ≡ O.bit (suc c)
    colourE zero _ = colourKey (suc M) k₁
    colourE (suc zero) _ = colourKey M k₀
    colourE (suc (suc k)) le = trans (colourKey (J + (pairsOf Sn * 2 ∸ suc k)) (lowKey (pairsOf Sn * 2 ∸ suc k)
      (below2 _ k (ℕₚ.≤-trans (ℕₚ.n≤1+n _) le))))
      (trans (bit-sub (pairsOf Sn) (suc k) (ℕₚ.≤-trans (ℕₚ.n≤1+n _) le)) (sym (flip² (O.bit (suc k)))))

    colourL : ∀ c → c < roundsOf Sn * 2 → Built.colour (rankL Sn c) ≡ O.bit (suc c)
    colourL c lt = trans (colourKey (Snap.late Sn + (roundsOf Sn * 2 ∸ suc c)) (lateKey (roundsOf Sn * 2 ∸ suc c) (below2 _ c lt)))
      (bit-sub (roundsOf Sn) (suc c) lt)

    ranked : Ranked
    ranked = rankBy early , reports , falls , colours
      where
        falls : ∀ t₁ t₂ → Changes t₁ → Changes t₂ → changesAt t₂ ≡ suc (changesAt t₁) →
          Built.keyOf (rankBy early (changesAt t₂)) O.≺ Built.keyOf (rankBy early (changesAt t₁))
        falls t₁ t₂ ch₁ ch₂ eq = byBool early
          (λ ee → subst (λ b → Built.keyOf (rankBy b (changesAt t₂)) O.≺ Built.keyOf (rankBy b (changesAt t₁))) (sym ee)
            (subst (λ c → Built.keyOf (rankE M Sn c) O.≺ Built.keyOf (rankE M Sn (changesAt t₁))) (sym eq)
              (fallsE (changesAt t₁) (subst (_≤ _) eq (proj₁ (countBound t₂ ch₂) ee)))))
          (λ ef → subst (λ b → Built.keyOf (rankBy b (changesAt t₂)) O.≺ Built.keyOf (rankBy b (changesAt t₁))) (sym ef)
            (subst (λ c → Built.keyOf (rankL Sn c) O.≺ Built.keyOf (rankL Sn (changesAt t₁))) (sym eq)
              (fallsL (changesAt t₁) (subst (_< _) eq (proj₂ (countBound t₂ ch₂) ef)))))

        colours : ∀ t → Changes t → Built.colour (rankBy early (changesAt t)) ≡ O.bit (suc (changesAt t))
        colours t ch = byBool early
          (λ ee → subst (λ b → Built.colour (rankBy b (changesAt t)) ≡ O.bit (suc (changesAt t))) (sym ee)
            (colourE (changesAt t) (proj₁ (countBound t ch) ee)))
          (λ ef → subst (λ b → Built.colour (rankBy b (changesAt t)) ≡ O.bit (suc (changesAt t))) (sym ef)
            (colourL (changesAt t) (proj₂ (countBound t ch) ef)))

  ranked : Ranked
  ranked = decide (lem (∃ SnapshotAt)) (λ { (t₀ , at₀) → Snapped.ranked t₀ at₀ })
    (λ never → Unsnapped.ranked never (suc (suc τ)) (launched τ))

private
  consOf : ∀ {X : Set} (xs : List X) {x} → x ∈ xs → ∃ λ y → ∃ λ ys → xs ≡ y ∷ ys
  consOf (y ∷ ys) _ = y , ys , refl

  finOf : Bool → Fin 2
  finOf false = zero
  finOf true = suc zero

  finOf-dbit : ∀ b → finOf (dbit b) ≡ b
  finOf-dbit zero = refl
  finOf-dbit (suc zero) = refl

  flip-finOf : ∀ p → flip (finOf p) ≡ finOf (not p)
  flip-finOf false = refl
  flip-finOf true = refl

  bit-finOf : ∀ n → O.bit n ≡ finOf (parity n)
  bit-finOf zero = refl
  bit-finOf (suc n) = trans (cong flip (bit-finOf n)) (flip-finOf (parity n))

  update-bit : ∀ v k → Track.bit (update (just v) k) ≡ v
  update-bit true (track true c) = refl
  update-bit true (track false c) = refl
  update-bit false (track true c) = refl
  update-bit false (track false c) = refl

  <ᵇ-false : ∀ a b → b ≤ a → (a <ᵇ b) ≡ false
  <ᵇ-false a b le = byBool (a <ᵇ b) (λ t → ⊥-elim (ℕₚ.<-irrefl refl (ℕₚ.<-≤-trans (ℕₚ.<ᵇ⇒< a b (subst T (sym t) tt)) le)))
    (λ f → f)

  ≡ᵇ-false : ∀ a b → ¬ (a ≡ b) → (a ≡ᵇ b) ≡ false
  ≡ᵇ-false a b ne = byBool (a ≡ᵇ b) (λ t → ⊥-elim (ne (≡ᵇ-true t))) (λ f → f)

other : Side → Side
other first = second
other second = first

-- The private token of a round is held by its own side only.
ownHeld : ∀ τ j σ → holds τ j σ (own τ j σ) ≡ true
ownHeld τ j σ = cong₂ _∧_ (≡ᵇ-refl τ)
  (trans (cong ((j * 2 + side σ <ᵇ j * 2) ∨_) (≡ᵇ-refl (j * 2 + side σ))) (∨-true _))

private
  ∧-false : ∀ a → a ∧ false ≡ false
  ∧-false true = refl
  ∧-false false = refl

otherNotHeld : ∀ τ j σ → holds τ j σ (own τ j (other σ)) ≡ false
otherNotHeld τ j first = trans (cong ((τ ≡ᵇ τ) ∧_) (cong₂ _∨_ (<ᵇ-false (j * 2 + 1) (j * 2) (ℕₚ.m≤m+n _ 1))
  (≡ᵇ-false (j * 2 + 1) (j * 2 + 0) (λ e → case ℕₚ.+-cancelˡ-≡ (j * 2) 1 0 e of λ ()))))
  (∧-false (τ ≡ᵇ τ))
otherNotHeld τ j second = trans (cong ((τ ≡ᵇ τ) ∧_) (cong₂ _∨_ (<ᵇ-false (j * 2 + 0) (j * 2) (ℕₚ.m≤m+n _ 0))
  (≡ᵇ-false (j * 2 + 0) (j * 2 + 1) (λ e → case ℕₚ.+-cancelˡ-≡ (j * 2) 0 1 e of λ ()))))
  (∧-false (τ ≡ᵇ τ))

answer-id : ∀ b → answer b ≡ b
answer-id zero = refl
answer-id (suc zero) = refl

-- A name of a point: its index test is correct.
module Valid (lem : Classical) (τ : ℕ) (σ : Side) (b : Fin 2) (fin : Final τ σ b)
  (e : Code) (names : Names e (Space.E space ((τ , σ , b) , fin))) where

  held : ∀ {v} → W e v → All (Holds τ σ) (tokens v)
  held {v} w = proj₁ names v w

  shownHeld : ∀ t y → shows e t y ≡ true → Holds τ σ y
  shownHeld t y h = let v , m , ym = shows-elim e t y h in All.lookup (held (t , m)) ym

  holdsTag : ∀ τ′ c → Holds τ σ (τ′ , c) → τ′ ≡ τ
  holdsTag τ′ zero (t , _ , h) = sym (≡ᵇ-true h)
  holdsTag τ′ (suc c) (t , _ , h) = sym (≡ᵇ-true (∧-left (τ ≡ᵇ τ′) h))

  follow : ∀ t τ′ → follows e t ≡ just τ′ → τ′ ≡ τ
  follow t τ′ ft = let v , m , c , m′ = follows-shown e t ft in holdsTag τ′ c (All.lookup (held (t , m)) m′)

  open Budgeted lem e τ follow

  eventually : ∀ y → Holds τ σ y → ∃ λ T → ∀ t → T ≤ t → shows e t y ≡ true
  eventually y h = let u , m = appears e (obs (y ∷ [])) (proj₂ names (obs (y ∷ [])) inE)
    in suc u , λ t le → shows-mono e y le (shows-intro e (suc u) y (∈-++⁺ˡ m) yIn)
    where
      inE : All (Holds τ σ) (tokens (obs (y ∷ [])))
      inE = subst (All (Holds τ σ)) (sym (tokens-obs (y ∷ []))) (h ∷ [])
      yIn : y ∈ tokens (obs (y ∷ []))
      yIn = subst (y ∈_) (sym (tokens-obs (y ∷ []))) (here refl)

  followsEventually : ∃ λ T → ∀ t → T ≤ t → follows e t ≡ just τ
  followsEventually =
    let T , sh = eventually (τ , 0) (suc (suc τ) , launched τ , ≡ᵇ-refl τ)
        v , m , ym = shows-elim e T (τ , 0) (sh T ℕₚ.≤-refl)
        y , ys , tv = consOf (tokens v) ym
        τ′ , ft = follows-intro e T m tv
    in T , λ t le → follows-later e le (subst (λ x → follows e T ≡ just x) (follow T τ′ ft) ft)

  roundStep : ∀ t → τ < made (states t) → round (A (suc t)) ≡ round (A t) ⊎ round (A (suc t)) ≡ suc (round (A t))
  roundStep t lt = byMove (moving t τ lt)
    where
      byMove : ∀ {B} → Moving.Move (states t) t τ (A t) B → round B ≡ round (A t) ⊎ round B ≡ suc (round (A t))
      byMove (Moving.waits eq) = inj₁ (cong round eq)
      byMove (Moving.stops eq) = inj₁ (cong round eq)
      byMove (Moving.snaps _ _ eq) = inj₁ (cong round eq)
      byMove (Moving.decides′ _ _ eq) = inj₁ (cong round eq)
      byMove (Moving.completes′ _ _ _ eq) = inj₂ (cong round eq)

  -- The round of the attempt is constant from some stage on.
  finalRound : ∃ λ T → τ < made (states T) × ∀ t → T ≤ t → round (A t) ≡ round (A T)
  finalRound = decide (lem (∃ λ t → τ < made (states t) × ∃ λ S → snap (A t) ≡ just S)) withSnap unsnapped′
    where
      withSnap : (∃ λ t → τ < made (states t) × ∃ λ S → snap (A t) ≡ just S) →
        ∃ λ T → τ < made (states T) × ∀ t → T ≤ t → round (A t) ≡ round (A T)
      withSnap (t₁ , lt₁ , S , sn) =
        let T , le , const = settle lem (λ t → round (A t)) (λ n → n) (roundsOf S) t₁
              (λ t le → proj₂ (rounded t τ (ℕₚ.<-≤-trans lt₁ (made-mono le))) S (snapPersist lt₁ le sn))
              (λ t le → roundStep t (ℕₚ.<-≤-trans lt₁ (made-mono le)))
        in T , ℕₚ.<-≤-trans lt₁ (made-mono le) , const

      unsnapped′ : ¬ (∃ λ t → τ < made (states t) × ∃ λ S → snap (A t) ≡ just S) →
        ∃ λ T → τ < made (states T) × ∀ t → T ≤ t → round (A t) ≡ round (A T)
      unsnapped′ noSnap = suc (suc τ) , launched τ , λ t le → trans (zeroAt t le) (sym (zeroAt _ ℕₚ.≤-refl))
        where
          zeroAt : ∀ t → suc (suc τ) ≤ t → round (A t) ≡ 0
          zeroAt t le = proj₁ (proj₁ (rounded t τ lt) (byMaybe (snap (A t)) refl))
            where
              lt = ℕₚ.<-≤-trans (launched τ) (made-mono le)
              byMaybe : ∀ m → snap (A t) ≡ m → snap (A t) ≡ nothing
              byMaybe nothing eq = eq
              byMaybe (just S) eq = ⊥-elim (noSnap (t , lt , S , eq))

  Tr = proj₁ finalRound
  j = round (A Tr)

  roundBelow : ∀ t → τ < made (states t) → round (A t) ≤ j
  roundBelow t lt = case ℕₚ.≤-total t Tr of λ
    { (inj₁ le) → round-mono τ lt le
    ; (inj₂ le) → ℕₚ.≤-reflexive (proj₂ (proj₂ finalRound) t le) }

  -- The name shows its side's private token of the last round, and never the other side's.
  showsOwn : ∃ λ T → ∀ t → T ≤ t → shows e t (own τ j σ) ≡ true
  showsOwn = eventually (own τ j σ) (Tr , proj₁ (proj₂ finalRound) , ownHeld τ j σ)

  hidesOther : ∀ t → shows e t (own τ j (other σ)) ≡ false
  hidesOther t = byBool (shows e t (own τ j (other σ)))
    (λ h → let t′ , lt′ , h′ = shownHeld t (own τ j (other σ)) h in
      ⊥-elim (true≢false (trans (sym (holds-mono τ σ (own τ j (other σ)) (roundBelow t′ lt′) h′)) (otherNotHeld τ j σ))))
    (λ f → f)

  -- From some stage on the name predicts the bit of its point's final designation.
  Tp = Tr ⊔ proj₁ showsOwn ⊔ proj₁ fin ⊔ proj₁ followsEventually ⊔ len e

  private
    le₁ : ∀ t → Tp ≤ t → Tr ⊔ proj₁ showsOwn ⊔ proj₁ fin ⊔ proj₁ followsEventually ≤ t
    le₁ t le = ℕₚ.≤-trans (ℕₚ.m≤m⊔n _ (len e)) le
    le₂ : ∀ t → Tp ≤ t → Tr ⊔ proj₁ showsOwn ⊔ proj₁ fin ≤ t
    le₂ t le = ℕₚ.≤-trans (ℕₚ.m≤m⊔n _ _) (le₁ t le)
    le₃ : ∀ t → Tp ≤ t → Tr ⊔ proj₁ showsOwn ≤ t
    le₃ t le = ℕₚ.≤-trans (ℕₚ.m≤m⊔n _ _) (le₂ t le)

  predictsFinal : ∀ t → Tp ≤ t → predicts e t ≡ just (dbit b)
  predictsFinal t le = trans (cong₂ (λ l f → predictsFor l f e t) lenOk followOk)
    (trans (if-true (τ <ᵇ made (states t)) (fromT (ℕₚ.<⇒<ᵇ launchedT)))
      (trans (cong (λ r → alone (A t) (shows e t (own τ r first)) (shows e t (own τ r second))) roundT)
        (trans (alonePick σ shown′ (hidesOther t))
          (cong (λ d → just (dbit d)) (proj₂ fin t (ℕₚ.≤-trans (ℕₚ.m≤n⊔m _ (proj₁ fin)) (le₂ t le)))))))
    where
      lenOk : (len e ≤ᵇ t) ≡ true
      lenOk = fromT (ℕₚ.≤⇒≤ᵇ (ℕₚ.≤-trans (ℕₚ.m≤n⊔m _ (len e)) le))
      followOk : follows e t ≡ just τ
      followOk = proj₂ followsEventually t (ℕₚ.≤-trans (ℕₚ.m≤n⊔m _ _) (le₁ t le))
      TrT : Tr ≤ t
      TrT = ℕₚ.≤-trans (ℕₚ.m≤m⊔n Tr _) (le₃ t le)
      launchedT : τ < made (states t)
      launchedT = ℕₚ.<-≤-trans (proj₁ (proj₂ finalRound)) (made-mono TrT)
      roundT : round (A t) ≡ j
      roundT = proj₂ (proj₂ finalRound) t TrT
      shown′ : shows e t (own τ j σ) ≡ true
      shown′ = proj₂ showsOwn t (ℕₚ.≤-trans (ℕₚ.m≤n⊔m Tr _) (le₃ t le))
      alonePick : ∀ σ′ → shows e t (own τ j σ′) ≡ true → shows e t (own τ j (other σ′)) ≡ false →
        alone (A t) (shows e t (own τ j first)) (shows e t (own τ j second)) ≡ just (dbit (designation (A t) σ′))
      alonePick first s h = cong₂ (alone (A t)) s h
      alonePick second s h = cong₂ (alone (A t)) h s

  bitFinal : ∀ t → suc Tp ≤ t → bitAt t ≡ dbit b
  bitFinal (suc t) (s≤s le) = trans (cong (λ p → Track.bit (update p (tracked e t))) (predictsFinal t le))
    (update-bit (dbit b) (tracked e t))

  -- Between two stages with different bits the bit changes.
  firstChange : ∀ t₁ n → ¬ (bitAt (t₁ + n) ≡ bitAt t₁) → ∃ λ t → t₁ ≤ t × Changes t × changesAt t ≡ changesAt t₁
  firstChange t₁ zero ne = ⊥-elim (ne (cong bitAt (ℕₚ.+-identityʳ t₁)))
  firstChange t₁ (suc n) ne = case tracked-step e t₁ of λ
    { (inj₁ eq) → let t , le , ch , c≡ = firstChange (suc t₁) n
                        (λ e′ → ne (trans (cong bitAt (ℕₚ.+-suc t₁ n)) (trans e′ (cong Track.bit eq))))
                  in t , ℕₚ.≤-trans (ℕₚ.n≤1+n t₁) le , ch , trans c≡ (cong Track.changes eq)
    ; (inj₂ (_ , _ , _ , eq)) → t₁ , ℕₚ.≤-refl , cong Track.changes eq , refl }

  changesOf : ∀ t {q} → index e t ≡ just q → Changes t
  changesOf t iq = let v , p , vn , _ = index-just e t iq in
    trans (cong (λ p → Track.changes (update p (tracked e t))) p)
      (cong Track.changes (if-false (same v (bitAt t)) (not-same v (bitAt t) vn)))

  Reported : ℕ → Set
  Reported q = ∃ λ z → index e (nat z) ≡ just q

  rank = proj₁ ranked
  reportsRank = proj₁ (proj₂ ranked)
  falls = proj₁ (proj₂ (proj₂ ranked))
  colours = proj₂ (proj₂ (proj₂ ranked))

  reported : ∀ t → Changes t → Reported (rank (changesAt t))
  reported t ch = num t , subst (λ n → index e n ≡ just (rank (changesAt t))) (sym (decode t)) (reportsRank t ch)

  -- The least rank reported is the last, of the parity of the final bit; with no report the bit is 0.
  correct : Correct Reported (answer b)
  correct = leastCase , noneCase
    where
      leastCase : ∀ q → Reported q → (∀ q′ → Reported q′ → Built.keyOf q′ O.≺ Built.keyOf q → ⊥) →
        Built.colour q ≡ answer b
      leastCase q (z , iq) least = trans (cong Built.colour q≡) (trans (colours t ch)
        (trans (bit-finOf (suc c₀)) (trans (cong finOf settled) (trans (finOf-dbit b) (sym (answer-id b))))))
        where
          t = nat z
          ch = changesOf t iq
          c₀ = changesAt t
          q≡ : q ≡ rank c₀
          q≡ = just-injective (trans (sym iq) (reportsRank t ch))

          settled : parity (suc c₀) ≡ dbit b
          settled = decide (parity (suc c₀) Data.Bool.≟ dbit b) (λ p → p) (λ ne → ⊥-elim (later ne))
            where
              later : ¬ (parity (suc c₀) ≡ dbit b) → ⊥
              later ne = let t₁ , le , ch₁ , c≡ = firstChange (suc t) n differ
                in least (rank (changesAt t₁)) (reported t₁ ch₁)
                  (subst (λ x → Built.keyOf (rank (changesAt t₁)) O.≺ Built.keyOf x) (sym q≡)
                    (falls t t₁ ch ch₁ (trans c≡ ch)))
                where
                  t* = suc Tp ⊔ suc t
                  n = t* ∸ suc t
                  at* : suc t + n ≡ t*
                  at* = ℕₚ.m+[n∸m]≡n (ℕₚ.m≤n⊔m (suc Tp) (suc t))
                  differ : ¬ (bitAt (suc t + n) ≡ bitAt (suc t))
                  differ eq = ne (trans (sym (trans (bit-parity e (suc t)) (cong parity ch)))
                    (trans (sym eq) (trans (cong bitAt at*) (bitFinal t* (ℕₚ.m≤m⊔n (suc Tp) (suc t))))))

      noneCase : (∀ q → Reported q → ⊥) → zero ≡ answer b
      noneCase noReport = byFin b refl
        where
          byFin : ∀ b′ → b ≡ b′ → zero ≡ answer b
          byFin zero eq = trans (sym (answer-id zero)) (cong answer (sym eq))
          byFin (suc zero) eq = ⊥-elim (let t₁ , _ , ch₁ , _ = firstChange 0 (suc Tp) differ in noReport _ (reported t₁ ch₁))
            where
              differ : ¬ (bitAt (0 + suc Tp) ≡ bitAt 0)
              differ e′ = true≢false (trans (sym (trans (bitFinal (suc Tp) ℕₚ.≤-refl) (cong dbit eq))) e′)

-- With excluded middle the Markov half holds: the index test classifies the
-- property on every name of every point.
markovHalf : Classical → MarkovHalf
markovHalf lem ((τ , σ , b) , fin) e names = Valid.correct lem τ σ b fin e names
