{-# OPTIONS --safe #-}

-- Whether code evaluates to a value, at a depth, can be decided.
--
-- Evaluation at a depth is given by recursion on the depth and the code
-- together: an application goes one level down in the depth, everything
-- else to a part of the code. The value so given is the one there is.
module Shared.Evaluation.Decision where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import Shared.Kernel.Equality as Equality using (_≟ᵗʳᵉᵉ_)
open import Shared.Evaluation.Evaluation as Evaluation
open import Shared.Evaluation.Evaluator as Evaluator using (Form; form; isVar; isQuote; isPair; isLam; isApp; isLet; isSplit; isEq; isNone)
open import Shared.Evaluation.Evaluator as Evaluator using (lookupVar; index; isZero; isSucc; isNeither; Closure; closure; isClo; isNot)
open import Shared.Kernel.Syntax as Syntax

private
  variable
    k r a b e f s t u v x y n i env code : Tree

-- The value, if there is one.
mutual
  value : Tree → Tree → Tree → Maybe Tree
  value k env code with form code
  ... | isVar n = lookupVar env n
  ... | isQuote w = just w
  ... | isPair l m = both (value k env l) (value k env m)
  ... | isLam captured body = closing (value k env captured) body
  ... | isApp g h = applying k env g h
  ... | isLet h body = letting k env (value k env h) body
  ... | isSplit sc onPair onAtom = splitting k env (value k env sc) onPair onAtom
  ... | isEq l m same different = comparing k env (value k env l) (value k env m) same different
  ... | isNone = nothing

  both : Maybe Tree → Maybe Tree → Maybe Tree
  both (just w) (just w′) = just (w ∙ w′)
  both _ _ = nothing

  closing : Maybe Tree → Tree → Maybe Tree
  closing (just w) body = just (Clo w body)
  closing nothing _ = nothing

  applying : Tree → Tree → Tree → Tree → Maybe Tree
  applying k env g h with index k
  ... | isSucc k′ = calling k′ (value k′ env g) (value k′ env h)
  ... | isZero = nothing
  ... | isNeither = nothing

  calling : Tree → Maybe Tree → Maybe Tree → Maybe Tree
  calling k (just g) (just w) = call k (closure g) w
  calling k _ _ = nothing

  call : ∀ {g} → Tree → Closure g → Tree → Maybe Tree
  call k (isClo captured body) w = value k (w ∙ captured) body
  call k isNot w = nothing

  letting : Tree → Tree → Maybe Tree → Tree → Maybe Tree
  letting k env (just w) body = value k (w ∙ env) body
  letting k env nothing body = nothing

  splitting : Tree → Tree → Maybe Tree → Tree → Tree → Maybe Tree
  splitting k env (just (l ∙ m)) onPair onAtom = value k (l ∙ m ∙ env) onPair
  splitting k env (just (atom _)) onPair onAtom = value k env onAtom
  splitting k env nothing onPair onAtom = nothing

  comparing : Tree → Tree → Maybe Tree → Maybe Tree → Tree → Tree → Maybe Tree
  comparing k env (just l) (just m) same different with l ≟ᵗʳᵉᵉ m
  ... | yes _ = value k env same
  ... | no _ = value k env different
  comparing k env _ _ same different = nothing

private
  lookup-sound : ∀ env i → lookupVar env i ≡ just v → Evalᵣ k env (CVar i) v
  lookup-sound (u ∙ env) i eq with index i
  lookup-sound (u ∙ env) .Zero refl | isZero = var-here
  lookup-sound (u ∙ env) .(Succ i) eq | isSucc i = var-there (lookup-sound env i eq)

  lookup-complete : Evalᵣ k env (CVar i) v → lookupVar env i ≡ just v
  lookup-complete var-here = refl
  lookup-complete (var-there p) = lookup-complete p

-- What it gives is an evaluation.
mutual
  sound : ∀ k env code → value k env code ≡ just v → Evalᵣ k env code v
  sound k env code eq with form code
  ... | isVar n = lookup-sound env n eq
  ... | isQuote w with eq
  ...   | refl = quote′
  sound k env code eq | isPair l m with value k env l in el | value k env m in em
  ...   | just x | just y with eq
  ...     | refl = pair (sound k env l el) (sound k env m em)
  sound k env code eq | isLam captured body with value k env captured in ec
  ...   | just w with eq
  ...     | refl = lam (sound k env captured ec)
  sound k env code eq | isApp g h with index k
  ...   | isSucc k′ with value k′ env g in eg | value k′ env h in eh
  ...     | just c | just w with closure c
  ...       | isClo captured body = app (sound k′ env g eg) (sound k′ env h eh) (sound k′ _ body eq)
  sound k env code eq | isLet h body with value k env h in eh
  ...   | just w = let′ (sound k env h eh) (sound k _ body eq)
  sound k env code eq | isSplit sc onPair onAtom with value k env sc in es
  ...   | just (l ∙ m) = split-pair (sound k env sc es) (sound k _ onPair eq)
  ...   | just (atom _) = split-atom (sound k env sc es) (λ _ _ ()) (sound k env onAtom eq)
  sound k env code eq | isEq l m same different with value k env l in el | value k env m in em
  ...   | just x | just y with x ≟ᵗʳᵉᵉ y
  ...     | yes refl = eq-same (sound k env l el) (sound k env m em) (sound k env same eq)
  ...     | no differ = eq-different (sound k env l el) (sound k env m em) differ (sound k env different eq)

-- And every evaluation is what it gives.
complete : Evalᵣ k env code v → value k env code ≡ just v
complete var-here = refl
complete (var-there p) = complete p
complete quote′ = refl
complete (pair p q) rewrite complete p | complete q = refl
complete (lam p) rewrite complete p = refl
complete (app p q w) rewrite complete p | complete q = complete w
complete (let′ p q) rewrite complete p = complete q
complete (split-pair p q) rewrite complete p = complete q
complete (split-atom {u = atom _} p _ q) rewrite complete p = complete q
complete (split-atom {u = _ ∙ _} p atomic q) = ⊥-elim (atomic _ _ refl)
complete (eq-same {x = x} p q w) rewrite complete p | complete q with x ≟ᵗʳᵉᵉ x
... | yes _ = complete w
... | no differ = ⊥-elim (differ refl)
complete (eq-different {x = x} {y = y} p q differ w) rewrite complete p | complete q with x ≟ᵗʳᵉᵉ y
... | yes same = ⊥-elim (differ same)
... | no _ = complete w

-- So whether there is an evaluation can be told.
evaluates? : ∀ k env code v → Dec (Evalᵣ k env code v)
evaluates? k env code v with value k env code in found
... | nothing = no λ p → nowhere (trans (sym found) (complete p))
  where
    nowhere : nothing ≡ just v → ⊥
    nowhere ()
... | just w with w ≟ᵗʳᵉᵉ v
...   | yes refl = yes (sound k env code found)
...   | no differ = no λ p → differ (just-injective (trans (sym found) (complete p)))
  where
    just-injective : ∀ {x y : Tree} → just x ≡ just y → x ≡ y
    just-injective refl = refl
