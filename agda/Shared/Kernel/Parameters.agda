{-# OPTIONS --safe #-}

module Shared.Kernel.Parameters where

open import Data.Integer using (+_; -[1+_])
open import Data.List using (List; []; _∷_; length; map)
open import Data.List.Relation.Unary.All using ([]; _∷_) renaming (All to Every)
open import Data.List.Relation.Unary.All.Properties using (++⁺; applyUpTo⁺₂)
open import Data.Nat using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open import Shared.Kernel.Definition
open import Shared.Kernel.Names
open import Shared.Kernel.Substitution using (subst-subst)
open import Shared.Kernel.Syntax

sub-embed : ∀ {m n} (σ : Var m → Tm n) t → sub σ (embed t) ≡ embed t
sub-embed σ (atom _) = refl
sub-embed σ (l ∙ r) = cong₂ _∙_ (sub-embed σ l) (sub-embed σ r)

private
  module Arguments (σ : Var 0 → Tm 0) (ts : List (Tm 0)) where
    first last : Var 0 → Tm 0
    first v = sub σ (place ts v)
    last = place (subs σ ts)

    Agrees : Clause → Set
    Agrees c = subst first (disjunct c) ≡ subst last (disjunct c)

    together : ∀ cs → Every Agrees cs →
      subst first (fold1 Or (map disjunct cs)) ≡ subst last (fold1 Or (map disjunct cs))
    together [] [] = refl
    together (_ ∷ []) (e ∷ []) = e
    together (_ ∷ c ∷ cs) (e ∷ es) = cong₂ Or e (together (c ∷ cs) es)

  module Tables (σ : Var 0 → Tm 0) where
    types : ∀ a b l → Every (Arguments.Agrees σ (a ∷ b ∷ [])) (sameType l)
    types a b l = ++⁺ {xs = typeFormers l} fixed
      (++⁺ (applyUpTo⁺₂ universeType (below l) universes) (lower l))
      where
        open Arguments σ (a ∷ b ∷ [])
        fixed : Every Agrees (typeFormers l)
        fixed = refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ []

        universes : ∀ i → Agrees (universeType i)
        universes i = cong₂ And
          (cong (λ t → Equal (sub σ a) (TUniverse t)) eq)
          (cong (λ t → Equal (sub σ b) (TUniverse t)) eq)
          where
            eq = trans (sub-embed first (numeral i)) (sym (sub-embed last (numeral i)))

        lower : ∀ j → Every Agrees (lowerTypes j)
        lower (+ zero) = []
        lower (+ suc _) = refl ∷ []
        lower -[1+ _ ] = []

    members : ∀ a b c l → Every (Arguments.Agrees σ (a ∷ b ∷ c ∷ [])) (sameMember l)
    members a b c l = ++⁺ {xs = memberFormers l} fixed
      (++⁺ (applyUpTo⁺₂ universeMember (below l) universes) (lower l))
      where
        open Arguments σ (a ∷ b ∷ c ∷ [])
        fixed : Every Agrees (memberFormers l)
        fixed = refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ []

        universes : ∀ i → Agrees (universeMember i)
        universes i = cong Ex (cong Ex (cong₂ And
          (cong (λ t → Equal (weaken (weaken (sub σ a))) (TUniverse t)) eq) refl))
          where
            closed : ∀ (δ : Var 2 → Tm 2) →
              sub δ (sub (under (binding (named "a"))) (sub (binding (named "b")) (embed (numeral i))))
              ≡ embed (numeral i)
            closed δ rewrite sub-embed (binding (named "b")) (numeral i)
                           | sub-embed (under (binding (named "a"))) (numeral i) =
              sub-embed δ (numeral i)

            eq = trans (closed (under (under first))) (sym (closed (under (under last))))

        lower : ∀ j → Every Agrees (lowerMembers j)
        lower (+ zero) = []
        lower (+ suc _) = refl ∷ []
        lower -[1+ _ ] = []

    agrees : ∀ p ts → length ts ≡ arity p → Every (Arguments.Agrees σ ts) (clauses p)
    agrees Evaluates (_ ∷ _ ∷ _ ∷ _ ∷ []) refl =
      refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ []
    agrees (SameType l) (a ∷ b ∷ []) refl = types a b l
    agrees (SameMember l) (a ∷ b ∷ c ∷ []) refl = members a b c l

-- A definition has no free parameters beyond its declared slots.
unfold-sub : ∀ (σ : Var 0 → Tm 0) p ts → length ts ≡ arity p →
  subst σ (unfold p ts) ≡ unfold p (subs σ ts)
unfold-sub σ p ts ar =
  trans (subst-subst (place ts) σ (fold1 Or (map disjunct (clauses p))))
        (Arguments.together σ ts (clauses p) (Tables.agrees σ p ts ar))
