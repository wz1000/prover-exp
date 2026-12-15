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
open import Shared.Difference.Separation.Locality N tokens family bound using (made-mono; count-mono)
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
