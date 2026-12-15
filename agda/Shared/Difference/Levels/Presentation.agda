{-# OPTIONS --safe #-}

-- Level α of the difference hierarchy, for an ordinal α given by a
-- presentation: a decidable well-order on ranks coded by natural numbers,
-- with the parity of each rank and of α. For a growing family (A_β)_{β<α} the
-- level holds the points whose least β with x ∈ A_β has parity different from
-- that of α (A. S. Kechris, "Classical descriptive set theory", 22.E); at ω
-- this is the definition of M. Hoyrup, "Topological aspects of
-- representations in computable analysis", habilitation, Université de
-- Lorraine, 2023, p. 59, read in Omega.Levels.
--
-- What each field is for:
--   _<?_                 tracking the least rank reported so far
--   irreflexive, transitive  that tracking settles below every report
--   trichotomous         the least hit is the β of the definition
--   wellFounded          a hit gives a least hit, with excluded middle
--   colour, top          choosing a source by the parity of the current rank
--   limit … greatest     colour and top are the parities of rank and of α
--   decode, encode       ranks as natural numbers in index tests
module Shared.Difference.Levels.Presentation where

open import Shared.Difference.Omega.Numbering as Ω using ()
open import Shared.Difference.Omega.Levels as Λ using (Classical)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc)
open import Data.Fin.Properties using (fromℕ<-cong) renaming (_≟_ to _≟ᶠ_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat as ℕ using (ℕ)
open import Data.Nat.DivMod using (_mod_)
open import Data.Nat.Induction using (<-wellFounded)
open import Data.Nat.Properties as ℕₚ using (<-cmp; <⇒≤; ≤-refl; ≤-pred; m≤n⇒m<n∨m≡n)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Induction.WellFounded using (WellFounded; Acc; acc)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)

flip : Fin 2 → Fin 2
flip zero = suc zero
flip (suc zero) = zero

-- The membership bit of a point in the level.
member : Fin 2
member = suc zero

Iff : Set → Set → Set
Iff A B = (A → B) × (B → A)

record Presentation : Set₁ where
  field
    Rank : Set
    _<_ : Rank → Rank → Set
    _<?_ : ∀ r q → Dec (r < q)
    irreflexive : ∀ {r} → r < r → ⊥
    transitive : ∀ {r q s} → r < q → q < s → r < s
    trichotomous : ∀ r q → r < q ⊎ r ≡ q ⊎ q < r
    wellFounded : WellFounded _<_
    colour : Rank → Fin 2
    top : Fin 2
    limit : ∀ q → (∀ r → r < q → ∃ λ s → r < s × s < q) → colour q ≡ zero
    successor : ∀ r q → r < q → (∀ s → r < s → s < q → ⊥) → colour q ≡ flip (colour r)
    unbounded : (∀ r → ∃ λ q → r < q) → top ≡ zero
    greatest : ∀ m → (∀ r → r < m ⊎ r ≡ m) → top ≡ flip (colour m)
    decode : ℕ → Maybe Rank
    encode : Rank → ℕ
    decoded : ∀ r → decode (encode r) ≡ just r

private
  flip-differs : ∀ c → flip c ≢ c
  flip-differs zero ()
  flip-differs (suc zero) ()

  other : ∀ c d → c ≢ d → c ≡ flip d
  other zero zero ne = ⊥-elim (ne refl)
  other zero (suc zero) _ = refl
  other (suc zero) zero _ = refl
  other (suc zero) (suc zero) ne = ⊥-elim (ne refl)

module Level (P : Presentation) where
  open Presentation P

  _⊑_ : Rank → Rank → Set
  r ⊑ q = r < q ⊎ r ≡ q

  Growing : (Rank → Set) → Set
  Growing A = ∀ {r q} → r < q → A r → A q

  -- x ∈ ⋃ {A_β \ ⋃_{γ<β} A_γ : β < α, parity β ≠ parity α}
  D : (Rank → Set) → Set
  D A = ∃ λ β → A β × (∀ γ → γ < β → ¬ A γ) × colour β ≢ top

  -- The growing family of unions A_β = ⋃_{γ ≤ β} H_γ of any family.
  Upto : (Rank → Set) → Rank → Set
  Upto H β = ∃ λ γ → γ ⊑ β × H γ

  growing : ∀ H → Growing (Upto H)
  growing H lt (γ , inj₁ below , hit) = γ , inj₁ (transitive below lt) , hit
  growing H lt (γ , inj₂ refl , hit) = γ , inj₁ lt , hit

  Least : (Rank → Set) → Rank → Set
  Least H r = H r × (∀ q → H q → q < r → ⊥)

  -- The colour a least hit must have when the membership bit is b.
  answer : Fin 2 → Fin 2
  answer zero = top
  answer (suc zero) = flip top

  -- A least witnessed hit has colour t, and no hit at all means t = top.
  Correct : (Rank → Set) → Fin 2 → Set
  Correct H t = (∀ r → H r → (∀ q → H q → q < r → ⊥) → colour r ≡ t) ×
    ((∀ q → H q → ⊥) → top ≡ t)

  -- x ∈ A iff x ∈ D_α of the unions of the hit opens.
  Literal : (Rank → Set) → Fin 2 → Set
  Literal H b = Iff (b ≡ member) (D (Upto H))

  transport : ∀ {H H′ : Rank → Set} {t} → (∀ q → H q → H′ q) → (∀ q → H′ q → H q) →
    Correct H t → Correct H′ t
  transport to from (least , none) =
    (λ r hit below → least r (from r hit) (λ q found → below q (to q found))) ,
    (λ none′ → none (λ q found → none′ q (to q found)))

  respects : ∀ {H H′ : Rank → Set} → (∀ q → H q → H′ q) → (∀ q → H′ q → H q) →
    D (Upto H) → D (Upto H′)
  respects to from (β , (γ , le , hit) , outside , differs) =
    β , (γ , le , to γ hit) , (λ δ lt → λ { (ε , le′ , found) → outside δ lt (ε , le′ , from ε found) }) ,
    differs

  relabel : ∀ {H H′ b} → (∀ q → H q → H′ q) → (∀ q → H′ q → H q) → Literal H b → Literal H′ b
  relabel to from (toD , fromD) =
    (λ isMember → respects to from (toD isMember)) , (λ inside → fromD (respects from to inside))

  unique : ∀ {H r q} → Least H r → Least H q → r ≡ q
  unique {r = r} {q} (hr , lr) (hq , lq) with trichotomous r q
  ... | inj₁ lt = ⊥-elim (lq r hr lt)
  ... | inj₂ (inj₁ eq) = eq
  ... | inj₂ (inj₂ gt) = ⊥-elim (lr q hq gt)

  -- The β of the definition is the least hit.
  leastOf : ∀ H → D (Upto H) → ∃ λ β → Least H β × colour β ≢ top
  leastOf H (β , (γ , inj₁ lt , hit) , outside , _) = ⊥-elim (outside γ lt (γ , inj₂ refl , hit))
  leastOf H (β , (γ , inj₂ refl , hit) , outside , differs) =
    β , (hit , λ q found lt → outside q lt (q , inj₂ refl , found)) , differs

  ofLeast : ∀ H β → Least H β → colour β ≢ top → D (Upto H)
  ofLeast H β (hit , below) differs =
    β , (β , inj₂ refl , hit) , outside , differs
    where
      outside : ∀ γ → γ < β → ¬ Upto H γ
      outside γ lt (δ , inj₁ lt′ , found) = below δ found (transitive lt′ lt)
      outside γ lt (δ , inj₂ refl , found) = below δ found lt

  private
    flipTop : ∀ b → answer b ≢ top → b ≡ member
    flipTop zero ne = ⊥-elim (ne refl)
    flipTop (suc zero) _ = refl

    isTop : ∀ b → answer b ≡ top → b ≡ zero
    isTop zero _ = refl
    isTop (suc zero) eq = ⊥-elim (flip-differs top eq)

    notMember : ∀ b → (b ≡ member → ⊥) → b ≡ zero
    notMember zero _ = refl
    notMember (suc zero) ne = ⊥-elim (ne refl)

  -- From the definition to the two cases, constructively.
  fromLiteral : ∀ H b → Literal H b → Correct H (answer b)
  fromLiteral H zero (toD , fromD) = onLeast , λ _ → refl
    where
      onLeast : ∀ r → H r → (∀ q → H q → q < r → ⊥) → colour r ≡ top
      onLeast r hit below with colour r ≟ᶠ top
      ... | yes same = same
      ... | no differs with fromD (ofLeast H r (hit , below) differs)
      ...   | ()
  fromLiteral H (suc zero) (toD , fromD) = onLeast , onNone
    where
      onLeast : ∀ r → H r → (∀ q → H q → q < r → ⊥) → colour r ≡ flip top
      onLeast r hit below with colour r ≟ᶠ top
      ... | no differs = other (colour r) top differs
      ... | yes same with leastOf H (toD refl)
      ...   | β , least , differs with unique (hit , below) least
      ...     | refl = ⊥-elim (differs same)

      onNone : (∀ q → H q → ⊥) → top ≡ flip top
      onNone none with toD refl
      ... | _ , (γ , _ , hit) , _ = ⊥-elim (none γ hit)

  -- A point in the level has membership bit 1, constructively.
  toMember : ∀ H b → Correct H (answer b) → D (Upto H) → b ≡ member
  toMember H b (onLeast , _) inside =
    let β , (hit , below) , differs = leastOf H inside
    in flipTop b λ same → differs (trans (onLeast β hit below) same)

  minimise : Classical → ∀ H r → H r → ∃ (Least H)
  minimise lem H r hit = go r (wellFounded r) hit
    where
      go : ∀ r → Acc _<_ r → H r → ∃ (Least H)
      go r (acc down) hit with lem (∃ λ q → q < r × H q)
      ... | yes (q , lt , found) = go q (down lt) found
      ... | no none = r , hit , λ q found lt → none (q , lt , found)

  -- Bit 1 puts the point in the level, using excluded middle.
  toD : Classical → ∀ H b → Correct H (answer b) → b ≡ member → D (Upto H)
  toD lem H b (onLeast , onNone) refl with lem (∃ H)
  ... | no none = ⊥-elim (flip-differs top (sym (onNone λ q hit → none (q , hit))))
  ... | yes (r , hit) =
    let m , (found , below) = minimise lem H r hit
    in ofLeast H m (found , below) λ same → flip-differs top (trans (sym (onLeast m found below)) same)

  cases : ∀ {H b} → Literal H b → Correct H (answer b)
  cases {H} {b} = fromLiteral H b

  literal : Classical → ∀ {H b} → Correct H (answer b) → Literal H b
  literal lem {H} {b} correct = toD lem H b correct , toMember H b correct

-- The natural presentation of ω.
omega : Presentation
omega = record
  { Rank = ℕ
  ; _<_ = ℕ._<_
  ; _<?_ = ℕ._<?_
  ; irreflexive = ℕₚ.<-irrefl refl
  ; transitive = ℕₚ.<-trans
  ; trichotomous = cmp
  ; wellFounded = <-wellFounded
  ; colour = _mod 2
  ; top = zero
  ; limit = limit
  ; successor = successor
  ; unbounded = λ _ → refl
  ; greatest = λ m all → ⊥-elim (above m (all (ℕ.suc m)))
  ; decode = just
  ; encode = λ r → r
  ; decoded = λ _ → refl
  }
  where
    cmp : ∀ r q → r ℕ.< q ⊎ r ≡ q ⊎ q ℕ.< r
    cmp r q with <-cmp r q
    ... | tri< lt _ _ = inj₁ lt
    ... | tri≈ _ eq _ = inj₂ (inj₁ eq)
    ... | tri> _ _ gt = inj₂ (inj₂ gt)

    twice : ∀ r → ℕ.suc (ℕ.suc r) mod 2 ≡ r mod 2
    twice r = fromℕ<-cong _ _ refl _ _

    flips : ∀ r → ℕ.suc r mod 2 ≡ flip (r mod 2)
    flips ℕ.zero = refl
    flips (ℕ.suc ℕ.zero) = refl
    flips (ℕ.suc (ℕ.suc r)) = trans (twice (ℕ.suc r)) (trans (flips r) (cong flip (sym (twice r))))

    limit : ∀ q → (∀ r → r ℕ.< q → ∃ λ s → r ℕ.< s × s ℕ.< q) → q mod 2 ≡ zero
    limit ℕ.zero _ = refl
    limit (ℕ.suc m) dense with dense m ≤-refl
    ... | s , lt , gt = ⊥-elim (ℕₚ.<-irrefl refl (ℕₚ.≤-trans lt (≤-pred gt)))

    successor : ∀ r q → r ℕ.< q → (∀ s → r ℕ.< s → s ℕ.< q → ⊥) → q mod 2 ≡ flip (r mod 2)
    successor r q lt between with m≤n⇒m<n∨m≡n lt
    ... | inj₁ far = ⊥-elim (between (ℕ.suc r) ≤-refl far)
    ... | inj₂ refl = flips r

    above : ∀ m → ℕ.suc m ℕ.< m ⊎ ℕ.suc m ≡ m → ⊥
    above m (inj₁ lt) = ℕₚ.<-irrefl refl (ℕₚ.<-trans (ℕₚ.n<1+n m) lt)
    above m (inj₂ ())

module Natural = Level omega

-- At ω both forms are those of Omega.Numbering and Omega.Levels.
correct-ω : ∀ H t → Natural.Correct H t ≡ Ω.Correct H t
correct-ω H t = refl

D-ω : ∀ H → Iff (Natural.D (Natural.Upto H)) (Λ.Dω (Λ.Upto H))
D-ω H = to , from
  where
    odd : ∀ c → c ≢ zero → c ≡ Λ.odd
    odd zero ne = ⊥-elim (ne refl)
    odd (suc zero) _ = refl

    to : Natural.D (Natural.Upto H) → Λ.Dω (Λ.Upto H)
    to inside = let β , least , differs = Natural.leastOf H inside
                in Λ.oddLeast H β least (odd _ differs)

    from : Λ.Dω (Λ.Upto H) → Natural.D (Natural.Upto H)
    from inside = let r , least , isOdd = Λ.leastOdd H inside
                  in Natural.ofLeast H r least λ same → zeroOdd (trans (sym same) isOdd)
      where
        zeroOdd : zero ≡ Λ.odd → ⊥
        zeroOdd ()
