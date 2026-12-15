{-# OPTIONS --safe #-}

-- A power block in the abstract: a decidable well-order with a least element
-- and a successor, a parity rewritten by a tag, a natural sum strictly
-- increasing in each argument, and codes. A block is a singleton or such a
-- power. Every block on top of a block code is again a block code, all built
-- by one layer whose ranks are those of the block: a singleton takes the
-- source of its index, a power block that of the vote of its table, scored by
-- the sum of the ranks below, each raised by one, with the vote as tag.
module Shared.Difference.Levels.Powers where

open import Shared.Difference.Blocks using (module Codes)
open import Shared.Difference.Finite
open import Shared.Difference.Matrix using (module Vote)
open import Shared.Difference.Levels.Search using (module Searches)
open import Shared.Difference.Levels.Presentation using (flip)
open import Shared.Difference.Omega.Programs using (diagonal; reached)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
import Data.Fin.Properties as Finₚ
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Induction.WellFounded using (Acc)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)

-- The code of a pair in the diagonal enumeration.
pairCode : ℕ → ℕ → ℕ
pairCode a b = proj₁ (reached a b)

paired : ∀ a b → diagonal (pairCode a b) ≡ (a , b)
paired a b = proj₂ (reached a b)

record Power : Set₁ where
  infix 4 _⊏_
  infixl 6 _⊕_
  field
    B : Set
    _⊏_ : B → B → Set
    _⊏?_ : ∀ v w → Dec (v ⊏ w)
    irreflexive : ∀ {v} → v ⊏ v → ⊥
    transitive : ∀ {u v w} → u ⊏ v → v ⊏ w → u ⊏ w
    trichotomous : ∀ v w → v ⊏ w ⊎ v ≡ w ⊎ w ⊏ v
    accessible : ∀ v → Acc _⊏_ v
    nought : B
    least : ∀ v → v ⊏ nought → ⊥
    step : B → B
    stepped : ∀ v → v ⊏ step v
    next : ∀ {v w} → v ⊏ w → step v ≡ w ⊎ step v ⊏ w
    colour : B → Fin 2
    colourStep : ∀ v → colour (step v) ≡ flip (colour v)
    predecessor : ∀ v → colour v ≡ zero ⊎ ∃ λ u → step u ≡ v
    _⊕_ : B → B → B
    left : ∀ {x y} z → x ⊏ y → x ⊕ z ⊏ y ⊕ z
    right : ∀ {x y} z → x ⊏ y → z ⊕ x ⊏ z ⊕ y
    tag : B → Fin 2 → B
    read-tag : ∀ v b → colour (tag v b) ≡ b
    separate : ∀ {x y} a b → x ⊏ y → tag x a ⊏ tag y b
    decode : ℕ → B
    encode : B → ℕ
    decoded : ∀ v → decode (encode v) ≡ v

module Facts (P : Power) where
  open Power P

  nonzero : ∀ v → v ≡ nought ⊎ nought ⊏ v
  nonzero v with trichotomous v nought
  ... | inj₁ lt = ⊥-elim (least v lt)
  ... | inj₂ (inj₁ eq) = inj₁ eq
  ... | inj₂ (inj₂ gt) = inj₂ gt

  bottom : ∀ v → nought ⊏ step v
  bottom v with nonzero v
  ... | inj₁ refl = stepped nought
  ... | inj₂ lt = transitive lt (stepped v)

  bumped : ∀ {v w} → v ⊏ w → step v ⊏ step w
  bumped {v} {w} lt with next lt
  ... | inj₁ refl = stepped (step v)
  ... | inj₂ lt′ = transitive lt′ (stepped w)

  sum : (s : Shape) → (⟦ s ⟧ → B) → B
  sum (axis 0) f = nought
  sum (axis (ℕ.suc m)) f = f zero ⊕ sum (axis m) (λ i → f (suc i))
  sum (a ⊗ b) f = sum a λ i → sum b λ j → f (i , j)

  same : ∀ s {f g : ⟦ s ⟧ → B} → (∀ i → f i ≡ g i) → sum s f ≡ sum s g
  same (axis 0) p = refl
  same (axis (ℕ.suc m)) p = cong₂ _⊕_ (p zero) (same (axis m) (λ i → p (suc i)))
  same (a ⊗ b) p = same a (λ i → same b (λ j → p (i , j)))

  improve : ∀ s {f g : ⟦ s ⟧ → B} i → f i ⊏ g i → (∀ j → i ≢ j → f j ≡ g j) → sum s f ⊏ sum s g
  improve (axis (ℕ.suc m)) {f} {g} zero p eq
    rewrite same (axis m) {λ j → f (suc j)} {λ j → g (suc j)} (λ j → eq (suc j) λ ()) = left _ p
  improve (axis (ℕ.suc m)) (suc i) p eq rewrite eq zero (λ ()) =
    right _ (improve (axis m) i p (λ j ne → eq (suc j) (λ e → ne (Finₚ.suc-injective e))))
  improve (a ⊗ b) (i , j) p eq =
    improve a i (improve b j p (λ k ne → eq (i , k) (λ e → ne (cong proj₂ e))))
      (λ k ne → same b (λ l → eq (k , l) (λ e → ne (cong proj₁ e))))

data Kind : Set₁ where
  one : Kind
  power : Power → Kind

Slot : Kind → Set
Slot one = ⊤
Slot (power P) = Power.B P

Within : (k : Kind) → Slot k → Slot k → Set
Within one _ _ = ⊥
Within (power P) = Power._⊏_ P

within? : (k : Kind) (v w : Slot k) → Dec (Within k v w)
within? one _ _ = no λ ()
within? (power P) = Power._⊏?_ P

-- The colour of a rank of a block, a singleton taking the parity below it.
hue : (k : Kind) → Fin 2 → Slot k → Fin 2
hue one p _ = p
hue (power P) _ = Power.colour P

module Blocks (n : ℕ) where
  open Codes 1 n
  open Searches n

  module On (L : Code) (SL : Search L) where
    module L = Code L
    open Vote 1 n L.shape hiding (Colour; Index)

    shapeOf : Kind → Shape
    shapeOf one = axis n
    shapeOf (power _) = probes

    pickOf : (k : Kind) → ⟦ shapeOf k ⟧ → Slot k → Index
    pickOf one i _ = i
    pickOf (power P) p r = source p (Power.colour P r)

    module Score (P : Power) where
      open Power P
      open Facts P

      charge : L.Rank ⊎ B → B
      charge (inj₁ _) = nought
      charge (inj₂ v) = step v

      entry : L.Rank ⊎ B → Maybe Colour
      entry (inj₁ _) = nothing
      entry (inj₂ v) = just (colour v)

      score : (⟦ cells ⟧ → L.Rank ⊎ B) → B
      score f = tag (sum cells (λ j → charge (f j))) (Table.result (λ j → entry (f j)))

    scoreOf : (k : Kind) → (⟦ shapeOf k ⊗ L.shape ⟧ → L.Rank ⊎ Slot k) → Slot k
    scoreOf one _ = tt
    scoreOf (power P) = Score.score P

    module Lay (k : Kind) (p : Fin 2) = Layer L (Slot k) (Within k) (hue k p) (shapeOf k) (pickOf k) (scoreOf k)

    module Proofs (P : Power) where
      open Power P
      open Facts P
      open Score P
      open Layer L B _⊏_ colour probes (λ p r → source p (colour r)) score hiding (module L)

      cheaper : ∀ r b → r ≪ inj₂ b → charge r ⊏ charge (inj₂ b)
      cheaper (inj₁ _) b _ = bottom b
      cheaper (inj₂ _) _ lt = bumped lt

      prove : Top
      prove Q d t force noChild f hit leastOf =
        trans (read-tag (sum cells (λ j → charge (f j))) _) Proof.correct
        where
          present : ∀ p → ¬ (∀ k → entry (f (p , k)) ≡ nothing)
          present p absent = noChild p lower
            where
              lower : L.Full (below Q p)
              lower k with f (p , k) | hit (p , k) | absent k
              ... | inj₁ r | seen | _ = r , seen
              ... | inj₂ _ | _ | ()

          minimal : ∀ j b → f j ≡ inj₂ b → ∀ r → Q j r → r ≪ inj₂ b → ⊥
          minimal j b eq r seen lt = leastOf g covers
            (separate _ _ (improve cells {λ i → charge (g i)} {λ i → charge (f i)} j strict sameElse))
            where
              g : Key → R
              g i with equal cells j i
              ... | yes _ = r
              ... | no _ = f i

              covers : Covers Q g
              covers i with equal cells j i
              ... | yes refl = seen
              ... | no _ = hit i

              strict : charge (g j) ⊏ charge (f j)
              strict with equal cells j j
              ... | yes _ = subst (λ x → charge r ⊏ charge x) (sym eq) (cheaper r b lt)
              ... | no ne = ⊥-elim (ne refl)

              sameElse : ∀ i → j ≢ i → charge (g i) ≡ charge (f i)
              sameElse i ne with equal cells j i
              ... | yes e = ⊥-elim (ne e)
              ... | no _ = refl

          forced : ∀ p k r → entry (f (p , k)) ≡ just r → source p r ≡ d → r ≡ t
          forced p k r with f (p , k) in eq
          ... | inj₁ _ = λ ()
          ... | inj₂ b = λ { refl picks → force (p , k) b (subst (Q (p , k)) eq (hit (p , k)))
                                picks (minimal (p , k) b eq) }

          module Proof = Table.Proof (λ j → entry (f j)) d t present forced

    proveOne : (c : Colour) → Lay.Top one c
    proveOne c P d t force noChild f hit _ with c Finₚ.≟ t
    ... | yes eq = eq
    ... | no different = ⊥-elim (shift L.shape lower (noChild d))
      where
        open Lay one c using (below)
        lower : ∀ k → ¬ ¬ (∃ λ r → below P d k r)
        lower k deny with f (d , k) in eq
        ... | inj₁ r = deny (r , subst (P (d , k)) eq (hit (d , k)))
        ... | inj₂ tt = different (force (d , k) tt
          (subst (P (d , k)) eq (hit (d , k))) refl
          λ { (inj₁ r) seen _ → deny (r , seen) ; (inj₂ _) _ () })

    proveOf : (k : Kind) (c : Colour) → Lay.Top k c
    proveOf one c = proveOne c
    proveOf (power P) _ = Proofs.prove P

    noughtOf : (k : Kind) → Slot k
    noughtOf one = tt
    noughtOf (power P) = Power.nought P

    scored : (k : Kind) → ∀ {f g} → (∀ j → f j ≡ g j) → scoreOf k f ≡ scoreOf k g
    scored one _ = refl
    scored (power P) eq = cong₂ (Power.tag P) (Facts.same P cells (λ j → cong (Score.charge P) (eq j)))
      (Searches.Votes.voted n L.shape (λ j → cong (Score.entry P) (eq j)))

    -- A block of kind k and singleton colour c on top of L.
    block : (k : Kind) (c : Colour) → Code
    block k c = Lay.build k c (proveOf k c)

    search : (k : Kind) (c : Colour) → Search (block k c)
    search k c = Layered.search L SL (Slot k) (Within k) (hue k c) (shapeOf k) (pickOf k) (scoreOf k)
      (noughtOf k) (scored k) (proveOf k c)
