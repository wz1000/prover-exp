{-# OPTIONS --safe #-}

-- A hit of a block code read off records as finite data: the way down the
-- stack to the block it lies in, coded by a tree, and one record per cell of
-- that block. The ranks of the records are whatever the records have; the
-- rank of the hit is a function of them that respects pointwise equality.
module Shared.Difference.Levels.Search where

open import Shared.Difference.Blocks using (module Codes)
open import Shared.Difference.Finite
open import Shared.Difference.Matrix using (module Vote)
open import Shared.Difference.PowerBlock using (module Extend)
open import Shared.Difference.Score using (module Power)
open import Shared.Difference.Omega.Programs using (Tree; ø; _·_; num; nat; decode; left; right)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ<n; fromℕ<-toℕ; any?)
open import Data.List using ([])
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _<?_)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
open import Relation.Nullary using (Dec; yes; no)

-- Positions in a shape, coded by trees.
bounded : ∀ n → ℕ → Maybe (Fin n)
bounded n m with m <? n
... | yes lt = just (fromℕ< lt)
... | no _ = nothing

bounded-toℕ : ∀ {n} (i : Fin n) → bounded n (toℕ i) ≡ just i
bounded-toℕ {n} i with toℕ i <? n
... | yes lt = cong just (fromℕ<-toℕ i lt)
... | no ne = ⊥-elim (ne (toℕ<n i))

place : (s : Shape) → ⟦ s ⟧ → Tree
place (axis n) i = num (toℕ i)
place (a ⊗ b) (i , j) = place a i · place b j

both : {A B : Set} → Maybe A → Maybe B → Maybe (A × B)
both (just x) (just y) = just (x , y)
both _ _ = nothing

index : (s : Shape) → Tree → Maybe ⟦ s ⟧
index (axis n) t = bounded n (nat t)
index (a ⊗ b) t = both (index a (left t)) (index b (right t))

indexed : ∀ s i → index s (place s i) ≡ just i
indexed (axis n) i rewrite decode (toℕ i) = bounded-toℕ i
indexed (a ⊗ b) (i , j) rewrite indexed a i | indexed b j = refl

module Searches (n : ℕ) where
  open Codes 1 n

  record Search (L : Code) : Set₁ where
    field
      Way : Set
      way : Tree → Maybe Way
      route : Way → Tree
      routed : ∀ w → way (route w) ≡ just w
      cells : Way → Shape
      key : ∀ w → ⟦ cells w ⟧ → ⟦ Code.shape L ⟧
      Fits : Way → Code.Rank L → Set
      fits? : ∀ w r → Dec (Fits w r)
      fallback : Way → Code.Rank L
      result : ∀ w → (⟦ cells w ⟧ → Code.Rank L) → Code.Rank L
      same : ∀ w {f g} → (∀ j → f j ≡ g j) → result w f ≡ result w g
      read : ∀ P r → Code.Test L P r → ∃ λ w → ∃ λ f →
        (∀ j → Fits w (f j) × P (key w j) (f j)) × result w f ≡ r
      write : ∀ P w f → (∀ j → Fits w (f j) × P (key w j) (f j)) → Code.Test L P (result w f)

  none : Search empty
  none = record
    { Way = ⊥
    ; way = λ _ → nothing
    ; route = λ ()
    ; routed = λ ()
    ; cells = λ ()
    ; key = λ ()
    ; Fits = λ ()
    ; fits? = λ ()
    ; fallback = λ ()
    ; result = λ ()
    ; same = λ ()
    ; read = λ _ ()
    ; write = λ _ ()
    }

  module Layered (L : Code) (SL : Search L) (B : Set) (_<_ : B → B → Set) (colour : B → Colour)
    (a : Shape) (pick : ⟦ a ⟧ → B → Index)
    (score : (⟦ a ⊗ Code.shape L ⟧ → Code.Rank L ⊎ B) → B)
    (b₀ : B) (scored : ∀ {f g} → (∀ j → f j ≡ g j) → score f ≡ score g) where
    open Layer L B _<_ colour a pick score hiding (read)
    module S = Search SL

    Way = (⟦ a ⟧ × S.Way) ⊎ ⊤

    join : Maybe ⟦ a ⟧ → Maybe S.Way → Maybe Way
    join (just i) (just w) = just (inj₁ (i , w))
    join _ _ = nothing

    way : Tree → Maybe Way
    way ø = just (inj₂ tt)
    way (x · y) = join (index a x) (S.way y)

    route : Way → Tree
    route (inj₁ (i , w)) = place a i · S.route w
    route (inj₂ _) = ø

    routed : ∀ w → way (route w) ≡ just w
    routed (inj₁ (i , w)) rewrite indexed a i | S.routed w = refl
    routed (inj₂ tt) = refl

    cells : Way → Shape
    cells (inj₁ (_ , w)) = S.cells w
    cells (inj₂ _) = a ⊗ Code.shape L

    key : ∀ w → ⟦ cells w ⟧ → Key
    key (inj₁ (i , w)) j = i , S.key w j
    key (inj₂ _) j = j

    Fits : Way → R → Set
    Fits (inj₁ (_ , w)) (inj₁ r) = S.Fits w r
    Fits (inj₁ _) (inj₂ _) = ⊥
    Fits (inj₂ _) _ = ⊤

    fits? : ∀ w r → Dec (Fits w r)
    fits? (inj₁ (_ , w)) (inj₁ r) = S.fits? w r
    fits? (inj₁ _) (inj₂ _) = no λ ()
    fits? (inj₂ _) _ = yes tt

    fallback : Way → R
    fallback (inj₁ (_ , w)) = inj₁ (S.fallback w)
    fallback (inj₂ _) = inj₂ b₀

    lower : S.Way → R → Code.Rank L
    lower w (inj₁ r) = r
    lower w (inj₂ _) = S.fallback w

    result : ∀ w → (⟦ cells w ⟧ → R) → R
    result (inj₁ (_ , w)) f = inj₁ (S.result w (λ j → lower w (f j)))
    result (inj₂ _) f = inj₂ (score f)

    same : ∀ w {f g} → (∀ j → f j ≡ g j) → result w f ≡ result w g
    same (inj₁ (_ , w)) eq = cong inj₁ (S.same w (λ j → cong (lower w) (eq j)))
    same (inj₂ _) eq = cong inj₂ (scored eq)

    read : ∀ P r → test P r → ∃ λ w → ∃ λ f →
      (∀ j → Fits w (f j) × P (key w j) (f j)) × result w f ≡ r
    read P (inj₁ r) (i , hit) with S.read (below P i) r hit
    ... | w , f , ok , eq = inj₁ (i , w) , (λ j → inj₁ (f j)) , ok , cong inj₁ eq
    read P (inj₂ b) (f , covers , eq) = inj₂ tt , f , (λ j → tt , covers j) , cong inj₂ eq

    descend : ∀ {Q : R → Set} i w r → Fits (inj₁ (i , w)) r → Q r →
      S.Fits w (lower w r) × Q (inj₁ (lower w r))
    descend i w (inj₁ r) fit q = fit , q

    write : ∀ P w f → (∀ j → Fits w (f j) × P (key w j) (f j)) → test P (result w f)
    write P (inj₁ (i , w)) f ok =
      i , S.write (below P i) w (λ j → lower w (f j))
        (λ j → descend {P (i , S.key w j)} i w (f j) (proj₁ (ok j)) (proj₂ (ok j)))
    write P (inj₂ _) f ok = f , (λ j → proj₂ (ok j)) , refl

    search : ∀ top → Search (build top)
    search top = record
      { Way = Way
      ; way = way
      ; route = route
      ; routed = routed
      ; cells = cells
      ; key = key
      ; Fits = Fits
      ; fits? = fits?
      ; fallback = fallback
      ; result = result
      ; same = same
      ; read = read
      ; write = write
      }

  -- The vote of a binary table depends only on the entries.
  module Votes (rest : Shape) where
    open Vote 1 n rest hiding (Colour; Index)

    voted : ∀ {v w : ⟦ cells ⟧ → Maybe Colour} → (∀ j → v j ≡ w j) →
      Table.result v ≡ Table.result w
    voted {v} {w} eq with any? (Table.win? v) | any? (Table.win? w)
    ... | yes (Fin.zero , _) | yes (Fin.zero , _) = refl
    ... | no _ | no _ = refl
    ... | yes (b , i , row) | no none = ⊥-elim (none (b , i , λ j → let k , r = row j in k , trans (sym (eq _)) r))
    ... | no none | yes (b , i , row) = ⊥-elim (none (b , i , λ j → let k , r = row j in k , trans (eq _) r))

  power : ∀ L → Search L → (E : Set) (_≺_ : E → E → Set) (_≟_ : (e f : E) → Dec (e ≡ f)) →
    Search (Extend.power L E _≺_ _≟_)
  power L SL E _≺_ _≟_ =
    Layered.search L SL P.Rank P._◁_ P.colour V.probes (λ p r → V.source p (P.colour r)) X.score
      ([] , 0) scored X.prove
    where
      module P = Power E _≺_ _≟_
      module V = Vote 1 n (Code.shape L)
      module X = Extend L E _≺_ _≟_
      open Votes (Code.shape L) using (voted)

      scored : ∀ {f g} → (∀ j → f j ≡ g j) → X.score f ≡ X.score g
      scored eq = cong₂ P.tag (P.same V.cells (λ j → cong X.charge (eq j)))
        (voted (λ j → cong X.entry (eq j)))
