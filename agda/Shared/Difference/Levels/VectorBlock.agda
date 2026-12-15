{-# OPTIONS --safe #-}

-- The blocks of a Cantor normal form below ω^ω, as block codes. A power
-- ω^(k+1) has as ranks the vectors of its k + 1 coefficients, compared
-- lexicographically from the highest; the natural sum adds them
-- componentwise and is strictly increasing in each argument. A score charges
-- a record of the block its rank with one added to the last coefficient,
-- doubles the last coefficient of the sum and adds the vote. A singleton is
-- the singleton block of Blocks, with its proof written out so that its
-- search can be named.
module Shared.Difference.Levels.VectorBlock where

open import Shared.Difference.Blocks using (module Codes)
open import Shared.Difference.Finite
open import Shared.Difference.Matrix using (module Vote)
open import Shared.Difference.Levels.Search using (module Searches)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n; toℕ-injective; toℕ-fromℕ<)
import Data.Fin.Properties as Finₚ
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _<_; _≤_; z≤n; s≤s)
open import Data.Nat.DivMod using (_mod_; [m+kn]%n≡m%n; m<n⇒m%n≡m)
open import Data.Nat.Properties using
  (+-monoˡ-<; +-monoʳ-<; +-mono-<; ≤-refl; <-≤-trans; +-mono-≤; *-monoˡ-≤; +-identityʳ)
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Data.Vec using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using
  (_≡_; _≢_; refl; cong; cong₂; subst; sym; trans)
open import Relation.Nullary using (Dec; yes; no; ¬_)

infix 4 _⊏_
_⊏_ : ∀ {k} → Vec ℕ k → Vec ℕ k → Set
[] ⊏ [] = ⊥
(a ∷ v) ⊏ (b ∷ w) = a < b ⊎ (a ≡ b × v ⊏ w)

infixl 6 _⊕_
_⊕_ : ∀ {k} → Vec ℕ k → Vec ℕ k → Vec ℕ k
[] ⊕ [] = []
(a ∷ v) ⊕ (b ∷ w) = a + b ∷ v ⊕ w

nought : ∀ {k} → Vec ℕ k
nought {zero} = []
nought {suc k} = 0 ∷ nought

left : ∀ {k} {x y : Vec ℕ k} z → x ⊏ y → x ⊕ z ⊏ y ⊕ z
left {x = []} {[]} [] ()
left {x = a ∷ x} {b ∷ y} (c ∷ z) (inj₁ lt) = inj₁ (+-monoˡ-< c lt)
left {x = a ∷ x} {b ∷ y} (c ∷ z) (inj₂ (refl , rest)) = inj₂ (refl , left z rest)

right : ∀ {k} {x y : Vec ℕ k} z → x ⊏ y → z ⊕ x ⊏ z ⊕ y
right {x = []} {[]} [] ()
right {x = a ∷ x} {b ∷ y} (c ∷ z) (inj₁ lt) = inj₁ (+-monoʳ-< c lt)
right {x = a ∷ x} {b ∷ y} (c ∷ z) (inj₂ (refl , rest)) = inj₂ (refl , right z rest)

sum : ∀ {k} (s : Shape) → (⟦ s ⟧ → Vec ℕ k) → Vec ℕ k
sum (axis 0) f = nought
sum (axis (suc n)) f = f Fin.zero ⊕ sum (axis n) (λ i → f (Fin.suc i))
sum (a ⊗ b) f = sum a λ i → sum b λ j → f (i , j)

same : ∀ {k} s {f g : ⟦ s ⟧ → Vec ℕ k} → (∀ i → f i ≡ g i) → sum s f ≡ sum s g
same (axis 0) p = refl
same (axis (suc n)) p = cong₂ _⊕_ (p Fin.zero) (same (axis n) (λ i → p (Fin.suc i)))
same (a ⊗ b) p = same a (λ i → same b (λ j → p (i , j)))

improve : ∀ {k} s {f g : ⟦ s ⟧ → Vec ℕ k} i → f i ⊏ g i →
  (∀ j → i ≢ j → f j ≡ g j) → sum s f ⊏ sum s g
improve (axis (suc n)) {f} {g} Fin.zero p eq
  rewrite same (axis n) {λ j → f (Fin.suc j)} {λ j → g (Fin.suc j)}
    (λ j → eq (Fin.suc j) λ ()) = left _ p
improve (axis (suc n)) (Fin.suc i) p eq rewrite eq Fin.zero (λ ()) =
  right _ (improve (axis n) i p (λ j ne → eq (Fin.suc j) (λ e → ne (Finₚ.suc-injective e))))
improve (a ⊗ b) (i , j) p eq =
  improve a i (improve b j p (λ k ne → eq (i , k) (λ e → ne (cong proj₂ e))))
    (λ k ne → same b (λ l → eq (k , l) (λ e → ne (cong proj₁ e))))

-- The last coefficient.
final : ∀ {k} → Vec ℕ (suc k) → ℕ
final {zero} (a ∷ []) = a
final {suc k} (a ∷ v) = final v

atFinal : ∀ {k} → (ℕ → ℕ) → Vec ℕ (suc k) → Vec ℕ (suc k)
atFinal {zero} f (a ∷ []) = f a ∷ []
atFinal {suc k} f (a ∷ v) = a ∷ atFinal f v

finalOf : ∀ {k} f (v : Vec ℕ (suc k)) → final (atFinal f v) ≡ f (final v)
finalOf {zero} f (a ∷ []) = refl
finalOf {suc k} f (a ∷ v) = finalOf f v


colour : ∀ {k} → Vec ℕ (suc k) → Fin 2
colour v = final v mod 2

tag : ∀ {k} → Vec ℕ (suc k) → Fin 2 → Vec ℕ (suc k)
tag v b = atFinal (λ t → toℕ b + t * 2) v

read-tag : ∀ {k} (v : Vec ℕ (suc k)) b → colour (tag v b) ≡ b
read-tag v b = trans (cong (_mod 2) (finalOf (λ t → toℕ b + t * 2) v)) (toℕ-injective
  (trans (toℕ-fromℕ< _) (trans ([m+kn]%n≡m%n (toℕ b) (final v) 2) (m<n⇒m%n≡m (toℕ<n b)))))

separate : ∀ {k} {x y : Vec ℕ (suc k)} (a b : Fin 2) → x ⊏ y → tag x a ⊏ tag y b
separate {zero} {p ∷ []} {q ∷ []} a b (inj₁ lt) =
  inj₁ (<-≤-trans (+-monoˡ-< (p * 2) (toℕ<n a)) (+-mono-≤ z≤n (*-monoˡ-≤ 2 lt)))
separate {zero} {p ∷ []} {q ∷ []} a b (inj₂ (_ , ()))
separate {suc k} {p ∷ x} {q ∷ y} a b (inj₁ lt) = inj₁ lt
separate {suc k} {p ∷ x} {q ∷ y} a b (inj₂ (eq , rest)) = inj₂ (eq , separate a b rest)

bumped : ∀ {k} {x y : Vec ℕ (suc k)} → x ⊏ y → atFinal suc x ⊏ atFinal suc y
bumped {zero} {p ∷ []} {q ∷ []} (inj₁ lt) = inj₁ (s≤s lt)
bumped {zero} {p ∷ []} {q ∷ []} (inj₂ (_ , ()))
bumped {suc k} {p ∷ x} {q ∷ y} (inj₁ lt) = inj₁ lt
bumped {suc k} {p ∷ x} {q ∷ y} (inj₂ (eq , rest)) = inj₂ (eq , bumped rest)

bottom : ∀ {k} (v : Vec ℕ (suc k)) → nought ⊏ atFinal suc v
bottom {zero} (a ∷ []) = inj₁ (s≤s z≤n)
bottom {suc k} (zero ∷ v) = inj₂ (refl , bottom v)
bottom {suc k} (suc a ∷ v) = inj₁ (s≤s z≤n)

module Blocks (n : ℕ) where
  open Codes 1 n
  open Searches n

  -- ω^(k+1) on top of L.
  module Power (L : Code) (SL : Search L) (k : ℕ) where
    module L = Code L
    open Vote 1 n L.shape hiding (Colour; Index)

    B = Vec ℕ (suc k)

    charge : L.Rank ⊎ B → B
    charge (inj₁ _) = nought
    charge (inj₂ v) = atFinal suc v

    entry : L.Rank ⊎ B → Maybe Colour
    entry (inj₁ _) = nothing
    entry (inj₂ v) = just (colour v)

    score : (⟦ cells ⟧ → L.Rank ⊎ B) → B
    score f = tag (sum cells (λ j → charge (f j))) (Table.result (λ j → entry (f j)))

    open Layer L B _⊏_ colour probes (λ p r → source p (colour r)) score hiding (module L)

    cheaper : ∀ r b → r ≪ inj₂ b → charge r ⊏ charge (inj₂ b)
    cheaper (inj₁ _) b _ = bottom b
    cheaper (inj₂ _) _ lt = bumped lt

    prove : Top
    prove P d t force noChild f hit least =
      trans (read-tag (sum cells (λ j → charge (f j))) _) Proof.correct
      where
        present : ∀ p → ¬ (∀ k → entry (f (p , k)) ≡ nothing)
        present p absent = noChild p lower
          where
            lower : L.Full (below P p)
            lower k with f (p , k) | hit (p , k) | absent k
            ... | inj₁ r | seen | _ = r , seen
            ... | inj₂ _ | _ | ()

        minimal : ∀ j b → f j ≡ inj₂ b → ∀ r → P j r → r ≪ inj₂ b → ⊥
        minimal j b eq r seen lt = least g covers
          (separate _ _ (improve cells {λ i → charge (g i)} {λ i → charge (f i)} j strict sameElse))
          where
            g : Key → R
            g i with equal cells j i
            ... | yes _ = r
            ... | no _ = f i

            covers : Covers P g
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
        ... | inj₂ b = λ { refl picks → force (p , k) b (subst (P (p , k)) eq (hit (p , k)))
                              picks (minimal (p , k) b eq) }

        module Proof = Table.Proof (λ j → entry (f j)) d t present forced

    block : Code
    block = build prove

    voted : ∀ {v w : ⟦ cells ⟧ → Maybe Colour} → (∀ j → v j ≡ w j) → Table.result v ≡ Table.result w
    voted = Searches.Votes.voted n L.shape

    search : Search block
    search = Layered.search L SL B _⊏_ colour probes (λ p r → source p (colour r)) score nought
      (λ eq → cong₂ tag (same cells (λ j → cong charge (eq j))) (voted (λ j → cong entry (eq j))))
      prove

  -- A singleton of colour c on top of L.
  module Single (L : Code) (SL : Search L) (c : Colour) where
    open Layer L ⊤ (λ _ _ → ⊥) (λ _ → c) (axis n) (λ i _ → i) (λ _ → tt)

    prove : Top
    prove P d t force noChild f hit _ with c Finₚ.≟ t
    ... | yes eq = eq
    ... | no different = ⊥-elim (shift (Code.shape L) lower (noChild d))
      where
        lower : ∀ k → ¬ ¬ (∃ λ r → below P d k r)
        lower k deny with f (d , k) in eq
        ... | inj₁ r = deny (r , subst (P (d , k)) eq (hit (d , k)))
        ... | inj₂ tt = different (force (d , k) tt
          (subst (P (d , k)) eq (hit (d , k))) refl
          λ { (inj₁ r) seen _ → deny (r , seen) ; (inj₂ _) _ () })

    block : Code
    block = build prove

    search : Search block
    search = Layered.search L SL ⊤ (λ _ _ → ⊥) (λ _ → c) (axis n) (λ i _ → i) (λ _ → tt) tt (λ _ → refl) prove
