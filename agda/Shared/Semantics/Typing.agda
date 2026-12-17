{-# OPTIONS --safe #-}

-- The type predicates, meaning the model, are fixed points of their
-- clauses.
module Shared.Semantics.Typing where

open import Data.Integer using (ℤ; +_)
open import Data.List using (List; []; _∷_; length; applyUpTo)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Any.Properties using (++⁺ˡ; ++⁺ʳ; ++⁻; applyUpTo⁺; applyUpTo⁻)
open import Data.Nat using (ℕ; zero; suc; _<_)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong) renaming (sym to ≡-sym; trans to ≡-trans)

open import Shared.Kernel.Definition as Definition
import Shared.Semantics.Model as Model
open import Shared.Kernel.Syntax as Syntax
open import Shared.Semantics.Types as Types using
  (At; both; _·_⇓_; ⇓-deterministic; pi; isect; sigma; set; zero; succ; Seed)

open At

module WithSeed (S : Seed) where
  open Types.WithSeed S
  open Model.WithSeed S

  private
    variable
      A B a a′ d d′ f f′ x₀ x₁ x₂ : Tree

    -- A tree with a name bound around it twice means itself.
    twice :
      ∀ {i j k} (σ : Var j → Tm k) (τ : Var i → Tm j) (t : Tree) (η : Env k)
      → ⟦ sub σ (sub τ (embed t)) ⟧ᵗ η ≡ t
    twice σ τ t η =
      ≡-trans
        (cong (λ z → ⟦ sub σ z ⟧ᵗ η) (sub-embed τ t))
        (≡-trans (cong (λ z → ⟦ z ⟧ᵗ η) (sub-embed σ t)) (embed-sem t η))

    types : Env 0 → Tree → Tree → Env 0
    types η x₀ x₁ = fill (x₀ ∷ x₁ ∷ []) η

    members : Env 0 → Tree → Tree → Tree → Env 0
    members η x₀ x₁ x₂ = fill (x₀ ∷ x₁ ∷ x₂ ∷ []) η

    -- The clause for the level below.

    type-lower : ∀ l η → Some (lowerTypes l) (types η x₀ x₁) → Typeᴹ l x₀ x₁
    type-lower (+ suc l) η (c₀ (t , t′ , refl , refl , p)) = Next.lift l p

    member-lower : ∀ l η → Some (lowerMembers l) (members η x₀ x₁ x₂) → Memberᴹ l x₀ x₁ x₂
    member-lower (+ suc l) η (c₀ (t , a , b , refl , refl , refl , p , e)) =
      Next.lift l p , Next.lift-el l p e

  module _ (l : ℤ) (η : Env 0) where
    open OfLevel (below l)
    open Seed (current (below l)) using (repeats)

    private
      -- A family as the clauses have it, over the members of its domain,
      -- and as the model does.

      Family : Tree → Tree → Tree → Set
      Family d f f′ =
        ∀ x y → Memberᴹ l d x y → Σ[ c ∈ Tree ] Σ[ c′ ∈ Tree ] (f · x ⇓ c) × (f′ · y ⇓ c′) × Ty c c′

      family : (pd : Ty d d′) → Family d f f′ → Fam pd f f′
      family pd h x y e =
        let c , c′ , fc , fc′ , tc = h x y (member pd e)
         in both fc fc′ tc

      family⁻ : (pd : Ty d d′) → Fam pd f f′ → Family d f f′
      family⁻ pd pf x y (q , e) =
        let r = pf x y (uv q pd e)
         in left r , right r , onˡ r , onʳ r , ty r

      end : (p : Ty A B) → Memberᴹ l A a a′ ⊎ a ≡ a′ → El p a a′ ⊎ a ≡ a′
      end p (inj₁ (q , e)) = inj₁ (uv q p e)
      end p (inj₂ eq) = inj₂ eq

      end⁻ : (p : Ty A B) → El p a a′ ⊎ a ≡ a′ → Memberᴹ l A a a′ ⊎ a ≡ a′
      end⁻ p (inj₁ e) = inj₁ (member p e)
      end⁻ p (inj₂ eq) = inj₂ eq

      -- Types.

      type-formed : Some (typeFormers l) (types η x₀ x₁) → Ty x₀ x₁
      type-formed (c₀ (refl , refl)) = nat
      type-formed (c₁ (refl , refl)) = tree
      type-formed (c₂ (d , f , d′ , f′ , refl , refl , pd , h)) = binder pi pd (family pd h)
      type-formed (c₃ (d , f , d′ , f′ , refl , refl , pd , h)) = binder isect pd (family pd h)
      type-formed (c₄ (d , f , d′ , f′ , refl , refl , pd , h)) = binder sigma pd (family pd h)
      type-formed (c₅ (d , f , d′ , f′ , refl , refl , pd , h)) = binder set pd (family pd h)
      type-formed (c₆ (t , a , b , t′ , a′ , b′ , refl , refl , pt , ea , eb)) =
        ident pt (end pt ea) (end pt eb)

      type-universe : ∀ {i} → i < below l → ⟦ disjunct (universeType i) ⟧ (types η x₀ x₁) → Ty x₀ x₁
      type-universe {i = i} lt (e₀ , e₁) = given (≡-trans e₀ same) (≡-trans e₁ same)
        where
          same = cong (λ z → TUniverse z) (embed-sem (numeral i) _)

          given : ∀ {x₀ x₁} → x₀ ≡ TUniverse (numeral i) → x₁ ≡ TUniverse (numeral i) → Ty x₀ x₁
          given refl refl = univ i lt refl

      from-type : Some (sameType l) (types η x₀ x₁) → Ty x₀ x₁
      from-type h with ++⁻ (typeFormers l) h
      ... | inj₁ formed = type-formed formed
      ... | inj₂ rest with ++⁻ (applyUpTo universeType (below l)) rest
      ... | inj₂ lower = type-lower l η lower
      ... | inj₁ universes with applyUpTo⁻ universeType universes
      ... | i , lt , u = type-universe lt u

      formed-type : Some (typeFormers l) (types η x₀ x₁) → Some (sameType l) (types η x₀ x₁)
      formed-type = ++⁺ˡ

      universe-type :
        ∀ {i} → i < below l → ⟦ disjunct (universeType i) ⟧ (types η x₀ x₁) → Some (sameType l) (types η x₀ x₁)
      universe-type lt u =
        ++⁺ʳ (typeFormers l) (++⁺ˡ {xs = applyUpTo universeType (below l)} (applyUpTo⁺ universeType u lt))

      to-type : Ty x₀ x₁ → Some (sameType l) (types η x₀ x₁)
      to-type nat = formed-type (c₀ (refl , refl))
      to-type tree = formed-type (c₁ (refl , refl))
      to-type (seed ok) = formed-type (c₃ (_ , _ , _ , _ , refl , refl , tree ,
        λ x y _ → _ , _ , repeats ok x , repeats ok y , seed ok))
      to-type (binder pi pd pf) = formed-type (c₂ (_ , _ , _ , _ , refl , refl , pd , family⁻ pd pf))
      to-type (binder isect pd pf) = formed-type (c₃ (_ , _ , _ , _ , refl , refl , pd , family⁻ pd pf))
      to-type (binder sigma pd pf) = formed-type (c₄ (_ , _ , _ , _ , refl , refl , pd , family⁻ pd pf))
      to-type (binder set pd pf) = formed-type (c₅ (_ , _ , _ , _ , refl , refl , pd , family⁻ pd pf))
      to-type (ident pt ea eb) =
        formed-type (c₆ (_ , _ , _ , _ , _ , _ , refl , refl , pt , end⁻ pt ea , end⁻ pt eb))
      to-type (univ i lt refl) =
        universe-type lt (same , same)
        where
          same : TUniverse (numeral i) ≡ TUniverse (⟦ embed (numeral i) ⟧ᵗ (types η _ _))
          same = cong (λ z → TUniverse z) (≡-sym (embed-sem (numeral i) _))

      -- Members.

      member-formed : Some (memberFormers l) (members η x₀ x₁ x₂) → Memberᴹ l x₀ x₁ x₂
      member-formed (c₀ (refl , refl , refl)) = nat , zero
      member-formed (c₁ (a , b , refl , refl , refl , nat , m)) = nat , succ m
      member-formed (c₂ (a , refl , refl , refl)) = tree , refl
      member-formed (c₃ (d , f , a , b , refl , refl , refl , binder pi pd pf , pointwise)) =
        binder pi pd pf , λ x y e →
          let c , u , v , fc , au , bv , q , m = pointwise x y (pd , e)
           in u , v , au , bv , uv′ q (ty (pf x y e)) (⇓-deterministic fc (onˡ (pf x y e))) m
      member-formed (c₄ (_ , _ , a , b , refl , refl , refl , seed ok , everywhere)) =
        let c , fc , q , m = everywhere Nil Nil (tree , refl)
         in seed ok , uv′ q (seed ok) (⇓-deterministic fc (repeats ok Nil)) m
      member-formed (c₄ (d , f , a , b , refl , refl , refl , binder isect pd pf , everywhere)) =
        binder isect pd pf , λ x y e →
          let c , fc , q , m = everywhere x y (pd , e)
           in uv′ q (ty (pf x y e)) (⇓-deterministic fc (onˡ (pf x y e))) m
      member-formed
        (c₅ (d , f , a , a′ , b , b′ , c , refl , refl , refl , binder sigma pd pf , (q , e) , fc , r , m)) =
        let e′ = uv q pd e
         in binder sigma pd pf
              , a
              , a′
              , b
              , b′
              , refl
              , refl
              , e′
              , uv′ r (ty (pf a b e′)) (⇓-deterministic fc (onˡ (pf a b e′))) m
      member-formed
        (c₆ (d , f , a , b , c , w , refl , refl , refl , binder set pd pf , (q , e) , fc , r , m)) =
        let e′ = uv q pd e
         in binder set pd pf , e′ , w , uv′ r (ty (pf a b e′)) (⇓-deterministic fc (onˡ (pf a b e′))) m
      member-formed (c₇ (t , a , b , refl , refl , refl , ident pt ea eb , q , e)) =
        ident pt ea eb , refl , refl , uv q pt e

      member-universe :
        ∀ {i} → i < below l → ⟦ disjunct (universeMember i) ⟧ (members η x₀ x₁ x₂) → Memberᴹ l x₀ x₁ x₂
      member-universe {i = i} lt (a , b , e₀ , refl , refl , p) =
        given (≡-trans e₀ (cong (λ z → TUniverse z) (twice _ _ (numeral i) _)))
        where
          given : ∀ {x₀} → x₀ ≡ TUniverse (numeral i) → Memberᴹ l x₀ a b
          given refl = univ i lt refl , lowers← lt p

      from-member : Some (sameMember l) (members η x₀ x₁ x₂) → Memberᴹ l x₀ x₁ x₂
      from-member h with ++⁻ (memberFormers l) h
      ... | inj₁ formed = member-formed formed
      ... | inj₂ rest with ++⁻ (applyUpTo universeMember (below l)) rest
      ... | inj₂ lower = member-lower l η lower
      ... | inj₁ universes with applyUpTo⁻ universeMember universes
      ... | i , lt , u = member-universe lt u

      formed-member :
        Some (memberFormers l) (members η x₀ x₁ x₂) → Some (sameMember l) (members η x₀ x₁ x₂)
      formed-member = ++⁺ˡ

      universe-member :
        ∀ {i}
        → i < below l
        → ⟦ disjunct (universeMember i) ⟧ (members η x₀ x₁ x₂)
        → Some (sameMember l) (members η x₀ x₁ x₂)
      universe-member lt u =
        ++⁺ʳ (memberFormers l) (++⁺ˡ {xs = applyUpTo universeMember (below l)} (applyUpTo⁺ universeMember u lt))

      to-member : (p : Ty x₀ x₀) → El p x₁ x₂ → Some (sameMember l) (members η x₀ x₁ x₂)
      to-member nat zero = formed-member (c₀ (refl , refl , refl))
      to-member nat (succ m) = formed-member (c₁ (_ , _ , refl , refl , refl , nat , m))
      to-member tree refl = formed-member (c₂ (_ , refl , refl , refl))
      to-member (seed ok) e = formed-member (c₄ (_ , _ , _ , _ , refl , refl , refl , seed ok ,
        λ x y _ → _ , repeats ok x , seed ok , e))
      to-member (binder pi pd pf) h =
        formed-member (c₃ (_ , _ , _ , _ , refl , refl , refl , binder pi pd pf , pointwise))
        where
          pointwise = λ x y ((q , e′) : Memberᴹ l _ x y) →
            let e = uv q pd e′
                u , v , au , bv , m = h x y e
                r = pf x y e
             in left r , u , v , onˡ r , au , bv , member (ty r) m
      to-member (binder isect pd pf) h =
        formed-member (c₄ (_ , _ , _ , _ , refl , refl , refl , binder isect pd pf , everywhere))
        where
          everywhere = λ x y ((q , e′) : Memberᴹ l _ x y) →
            let r = pf x y (uv q pd e′)
             in left r , onˡ r , member (ty r) (h x y (uv q pd e′))
      to-member (binder sigma pd pf) (a , a′ , b , b′ , refl , refl , e , m) =
        let r = pf a b e
         in formed-member
              ( c₅
                  ( _
                  , _
                  , a
                  , a′
                  , b
                  , b′
                  , left r
                  , refl
                  , refl
                  , refl
                  , binder sigma pd pf
                  , (pd , e)
                  , onˡ r
                  , member (ty r) m
                  )
              )
      to-member (binder set pd pf) (e , w , m) =
        let r = pf _ _ e
         in formed-member
              ( c₆
                  ( _
                  , _
                  , _
                  , _
                  , left r
                  , w
                  , refl
                  , refl
                  , refl
                  , binder set pd pf
                  , (pd , e)
                  , onˡ r
                  , member (ty r) m
                  )
              )
      to-member (ident pt ea eb) (refl , refl , e) =
        formed-member (c₇ (_ , _ , _ , refl , refl , refl , ident pt ea eb , pt , e))
      to-member (univ i lt refl) e =
        universe-member lt (_ , _ , same , refl , refl , lowers→ lt e)
        where
          same = cong (λ z → TUniverse z) (≡-sym (twice _ _ (numeral i) _))

    unfolds-type :
      ∀ args
      → length args ≡ arity (SameType l)
      → ⟦ unfold (SameType l) args ⟧ η ↔ ⟦ Atomic (SameType l) args ⟧ η
    unfolds-type (s ∷ t ∷ []) refl =
      (λ h → from-type (proj₁ (unfold-sem (SameType l) actual η) h))
        , (λ p → proj₂ (unfold-sem (SameType l) actual η) (to-type p))
      where
        actual = s ∷ t ∷ []

    unfolds-member :
      ∀ args
      → length args ≡ arity (SameMember l)
      → ⟦ unfold (SameMember l) args ⟧ η ↔ ⟦ Atomic (SameMember l) args ⟧ η
    unfolds-member (ty ∷ s ∷ t ∷ []) refl =
      (λ h → from-member (proj₁ (unfold-sem (SameMember l) actual η) h))
        , (λ (p , e) → proj₂ (unfold-sem (SameMember l) actual η) (to-member p e))
      where
        actual = ty ∷ s ∷ t ∷ []

open WithSeed Types.noSeed public
