{-# OPTIONS --safe #-}

module Shared.Semantics.Signed.Agreement where

open import Axiom.ExcludedMiddle using (ExcludedMiddle)
open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ᴺ_)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂; map₁)
open import Function using (case_of_)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary using (¬_; yes; no)

open import Shared.Kernel.Syntax hiding (up)
open import Shared.Semantics.Signed.Raw
open import Shared.Semantics.Signed.Formation
open import Shared.Semantics.Types using
  (Rel; _·_⇓_; ⇓-deterministic; numeral-injective; At; both; pi; isect; sigma; set)
import Shared.Semantics.Types as Old
open At

private
  variable
    A B a b f x y c c′ : Tree

module Compare (n : ℕ) (L M : ℕ → Rel)
  (forth : ∀ i {a b} → L i a b → M i a b)
  (back : ∀ i {a b} → M i a b → L i a b)
  where

  open Stage n L
  open Build n L
  module O = Old.Level n M

  align : ∀ {s} → f · x ⇓ c → f · x ⇓ c′ → Raw s c a b → Raw s c′ a b
  align p q e with ⇓-deterministic p q
  ... | refl = e

  mutual
    decode : (p : O.Ty A B) → Raw ⁺ A a b → O.El p a b
    decode O.nat (fold (nat⁺ e)) = e
    decode O.tree (fold (tree⁺ e)) = e
    decode (O.univ i _ r) (fold (univ⁺ j _ s e)) with numeral-injective (trans (sym r) s)
    ... | refl = forth i e
    decode (O.ident p _ _) (fold (id⁺ e)) = refl , refl , decode p e
    decode (O.binder pi p h) (fold (pi⁺ g)) x y e with g x y
    ... | inj₁ bad = ⊥-elim (refute p bad e)
    ... | inj₂ (c , u , v , fc , au , bv , r) =
      let t = h x y e in u , v , au , bv , decode (ty t) (align fc (onˡ t) r)
    decode (O.binder isect p h) (fold (isect⁺ g)) x y e with g x y
    ... | inj₁ bad = ⊥-elim (refute p bad e)
    ... | inj₂ (c , fc , r) = let t = h x y e in decode (ty t) (align fc (onˡ t) r)
    decode (O.binder sigma p h) (fold (sigma⁺ d fc r)) =
      let e = decode p d
          t = h _ _ e
       in _ , _ , _ , _ , refl , refl , e , decode (ty t) (align fc (onˡ t) r)
    decode (O.binder set p h) (fold (set⁺ d fc r)) =
      let e = decode p d
          t = h _ _ e
       in e , _ , decode (ty t) (align fc (onˡ t) r)

    refute : (p : O.Ty A B) → Raw ⁻ A a b → ¬ O.El p a b
    refute O.nat (fold (nat⁻ q)) = q
    refute O.tree (fold (tree⁻ q)) = q
    refute (O.univ i _ r) (fold (univ⁻ j _ s q)) with numeral-injective (trans (sym r) s)
    ... | refl = λ e → q (back i e)
    refute (O.ident p _ _) (fold (id⁻ q)) (l , r , e) = refute p (q l r) e
    refute (O.binder pi p h) (fold (pi⁻ d q)) g =
      let e = decode p d
          t = h _ _ e
          u , v , au , bv , r = g _ _ e
       in refute (ty t) (q _ u v (onˡ t) au bv) r
    refute (O.binder isect p h) (fold (isect⁻ d q)) g =
      let e = decode p d
          t = h _ _ e
       in refute (ty t) (q _ (onˡ t)) (g _ _ e)
    refute (O.binder sigma p h) (fold (sigma⁻ q)) (x , a , y , b , l , r , e , u)
      with q x a y b l r
    ... | inj₁ bad = refute p bad e
    ... | inj₂ bad = let t = h x y e in refute (ty t) (bad _ (onˡ t)) u
    refute (O.binder set p h) (fold (set⁻ (inj₁ bad))) (e , w , r) = refute p bad e
    refute (O.binder set p h) (fold (set⁻ (inj₂ bad))) (e , w , r) =
      let t = h _ _ e in refute (ty t) (bad _ w (onˡ t)) r

  module Classical (em : ExcludedMiddle 0ℓ) where
    private
      choose : ∀ {X : Set} {R : X → Set} → ¬ (∀ x → R x) → Σ[ x ∈ X ] ¬ R x
      choose {X} {R} bad with em {Σ[ x ∈ X ] ¬ R x}
      ... | yes e = e
      ... | no all = ⊥-elim (bad λ x → case em {R x} of λ where
        (yes p) → p
        (no q) → ⊥-elim (all (x , q)))

      witness : ∀ {D : Rel} {V : ∀ x y → D x y → Set}
        → ¬ (∀ x y e → V x y e) → Σ[ x ∈ Tree ] Σ[ y ∈ Tree ] Σ[ e ∈ D x y ] ¬ V x y e
      witness {D} {V} bad =
        let x , a = choose {R = λ x → ∀ y e → V x y e} bad
            y , b = choose {R = λ y → ∀ e → V x y e} a
            e , c = choose {R = V x y} b
         in x , y , e , c

    mutual
      encode : (p : O.Ty A B) → O.El p a b → Raw ⁺ A a b
      encode O.nat e = fold (nat⁺ e)
      encode O.tree e = fold (tree⁺ e)
      encode (O.univ i lt eq) e = fold (univ⁺ i lt eq (back i e))
      encode (O.ident p _ _) (refl , refl , e) = fold (id⁺ (encode p e))
      encode (O.binder pi p h) g = fold (pi⁺ λ x y → case em {O.El p x y} of λ where
        (no bad) → inj₁ (exclude p bad)
        (yes e) →
          let t = h x y e
              u , v , au , bv , r = g x y e
           in inj₂ (left t , u , v , onˡ t , au , bv , encode (ty t) r))
      encode (O.binder isect p h) g = fold (isect⁺ λ x y → case em {O.El p x y} of λ where
        (no bad) → inj₁ (exclude p bad)
        (yes e) →
          let t = h x y e in inj₂ (left t , onˡ t , encode (ty t) (g x y e)))
      encode (O.binder sigma p h) (x , a , y , b , refl , refl , e , r) =
        let t = h x y e in fold (sigma⁺ (encode p e) (onˡ t) (encode (ty t) r))
      encode (O.binder set p h) (e , w , r) =
        let t = h _ _ e in fold (set⁺ (encode p e) (onˡ t) (encode (ty t) r))

      exclude : (p : O.Ty A B) → ¬ O.El p a b → Raw ⁻ A a b
      exclude O.nat q = fold (nat⁻ q)
      exclude O.tree q = fold (tree⁻ q)
      exclude (O.univ i lt eq) q = fold (univ⁻ i lt eq λ e → q (forth i e))
      exclude (O.ident p _ _) q = fold (id⁻ λ l r → exclude p (λ e → q (l , r , e)))
      exclude (O.binder pi p h) q =
        let x , y , e , bad = witness {D = O.El p} q
            t = h x y e
         in fold (pi⁻ (encode p e) λ c u v fc au bv →
              align (onˡ t) fc (exclude (ty t) λ r → bad (u , v , au , bv , r)))
      exclude (O.binder isect p h) q =
        let x , y , e , bad = witness {D = O.El p} q
            t = h x y e
         in fold (isect⁻ (encode p e) λ c fc → align (onˡ t) fc (exclude (ty t) bad))
      exclude (O.binder sigma p h) q = fold (sigma⁻ λ x a y b l r → case em {O.El p x y} of λ where
        (no bad) → inj₁ (exclude p bad)
        (yes e) →
          let t = h x y e in inj₂ λ c fc → align (onˡ t) fc
            (exclude (ty t) λ m → q (x , a , y , b , l , r , e , m)))
      exclude {a = a} {b} (O.binder set p h) q with em {O.El p a b}
      ... | no bad = fold (set⁻ (inj₁ (exclude p bad)))
      ... | yes e =
        let t = h a b e in fold (set⁻ (inj₂ λ c w fc → align (onˡ t) fc
          (exclude (ty t) λ r → q (e , w , r))))

    exhaustive : (p : O.Ty A B) → ∀ a b → Raw ⁺ A a b ⊎ Raw ⁻ A a b
    exhaustive p a b with em {O.El p a b}
    ... | yes e = inj₁ (encode p e)
    ... | no q = inj₂ (exclude p q)

    private
      lift-rule : Rule O.Ty A B → O.Ty A B
      lift-rule nat = O.nat
      lift-rule tree = O.tree
      lift-rule (univ i lt eq) = O.univ i lt eq
      lift-rule (ident p l r) = O.ident p (map₁ (decode p) l) (map₁ (decode p) r)
      lift-rule (binder k p h) = O.binder k p (λ x y e → h x y (encode p e))

    to-old : Form A B → O.Ty A B
    to-old = least-form lift-rule

    from-old : O.Ty A B → Form A B
    from-old O.nat = form nat
    from-old O.tree = form tree
    from-old (O.univ i lt eq) = form (univ i lt eq)
    from-old (O.ident p l r) =
      form (ident (from-old p) (map₁ (encode p) l) (map₁ (encode p) r))
    from-old (O.binder k p h) = form (binder k (from-old p) λ x y e →
      let t = h x y (decode p e) in both (onˡ t) (onʳ t) (from-old (ty t)))

module Towers (em : ExcludedMiddle 0ℓ) where
  open Old using (Lowers)
  open Compare.Classical

  private
    mutual
      up : ∀ n i {a b} → Lower n i a b → Lowers n i a b
      up zero i ()
      up (suc n) i with i ≟ᴺ n
      ... | yes _ = to-old n (Lower n) (Lowers n) (up n) (down n) em
      ... | no _ = up n i

      down : ∀ n i {a b} → Lowers n i a b → Lower n i a b
      down zero i ()
      down (suc n) i with i ≟ᴺ n
      ... | yes _ = from-old n (Lower n) (Lowers n) (up n) (down n) em
      ... | no _ = down n i

  module AtLevel (n : ℕ) where
    open Compare n (Lower n) (Lowers n) (up n) (down n) public using (decode; refute)
    open Compare.Classical n (Lower n) (Lowers n) (up n) (down n) em public
