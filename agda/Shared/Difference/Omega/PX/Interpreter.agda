{-# OPTIONS --safe #-}

-- A PX program that evaluates PX code within a depth of applications, and
-- gives what Evaluator gives: Some value as `value ∷ Nil`, none as Nil.
module Shared.Difference.Omega.PX.Interpreter where

open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; _,_)
open import Data.String using (String)
open import Function using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (yes; no)

open import Shared.Kernel.Syntax
open import Shared.Kernel.Equality using (_≟ᵗʳᵉᵉ_)
open import Shared.Difference.Omega.PX.Run
open import Shared.Difference.Omega.PX.Evaluator

opt : Maybe Tree → Tree
opt nothing = Nil
opt (just v) = v ∙ Nil

-- The value at a numeral in an environment, given the fetcher itself.
fetcher : Tree
fetcher = program
  (split (V "arg") "self" "rn"
    (split (V "rn") "r" "n"
      (split (V "r") "u" "rest"
        (same (V "n") (K Zero)
          (V "u" ⊗ K Nil)
          (split (V "n") "h" "m"
            (same (V "h") (K (atom "S"))
              (V "self" ⋆ (V "self" ⊗ (V "rest" ⊗ V "m")))
              (K Nil))
            (K Nil)))
        (K Nil))
      (K Nil))
    (K Nil))

fetches : ∀ r n → Gives fetcher (fetcher ∙ r ∙ n) (opt (fetch r n))
fetches (atom _) n = gives (computed refl)
fetches (u ∙ r) n with n ≟ᵗʳᵉᵉ Zero
... | yes refl = gives (computed refl)
fetches (u ∙ r) (atom s) | no differ = gives (pairsᵉ (computed refl) (pairsᵉ (computed refl)
  (pairsᵉ (computed refl) (otherᵉ (computed refl) quoteᵉ differ (computed refl)))))
fetches (u ∙ r) (h ∙ m) | no differ with h ≟ᵗʳᵉᵉ atom "S"
... | yes refl = gives (pairsᵉ (computed refl) (pairsᵉ (computed refl) (pairsᵉ (computed refl)
  (otherᵉ (computed refl) quoteᵉ differ (pairsᵉ (computed refl) (sameᵉ (computed refl) quoteᵉ
    (callᵉ (computed refl) (computed refl) (fetches r m))))))))
... | no other = gives (pairsᵉ (computed refl) (pairsᵉ (computed refl) (pairsᵉ (computed refl)
  (otherᵉ (computed refl) quoteᵉ differ (pairsᵉ (computed refl)
    (otherᵉ (computed refl) quoteᵉ other quoteᵉ))))))

-- The handlers receive the interpreter, the depth, the environment and the
-- fields of the code.
private
  recur : Px → Px → Px → Px
  recur d r c = V "self" ⋆ (V "self" ⊗ (d ⊗ (r ⊗ c)))

  opening : Px → Px
  opening body =
    split (V "arg") "self" "drt" (split (V "drt") "d" "rt" (split (V "rt") "r" "t" body (K Nil)) (K Nil))
      (K Nil)

  ended : String → Px → Px
  ended rest body = same (V rest) (K Nil) body (K Nil)

  one : String → Px → Px
  one a body = split (V "t") a "t1" (ended "t1" body) (K Nil)

  two : String → String → Px → Px
  two a b body = split (V "t") a "t1" (split (V "t1") b "t2" (ended "t2" body) (K Nil)) (K Nil)

  three : String → String → String → Px → Px
  three a b c body =
    split (V "t") a "t1" (split (V "t1") b "t2" (split (V "t2") c "t3" (ended "t3" body) (K Nil)) (K Nil))
      (K Nil)

  four : String → String → String → String → Px → Px
  four a b c e body = split (V "t") a "t1" (split (V "t1") b "t2" (split (V "t2") c "t3"
    (split (V "t3") e "t4" (ended "t4" body) (K Nil)) (K Nil)) (K Nil)) (K Nil)

  -- Go on with the value of the call, if it has one.
  after : String → Px → String → Px → Px
  after result call x body = bind result call (split (V result) x "_" body (K Nil))

  handler : Tag → Px
  handler tVar = one "n" (K fetcher ⋆ (K fetcher ⊗ (V "r" ⊗ V "n")))
  handler tQuote = one "w" (V "w" ⊗ K Nil)
  handler tPair = two "a" "b"
    (after "ra" (recur (V "d") (V "r") (V "a")) "x"
      (after "rb" (recur (V "d") (V "r") (V "b")) "y" ((V "x" ⊗ V "y") ⊗ K Nil)))
  handler tLam = two "a" "b"
    (after "ra" (recur (V "d") (V "r") (V "a")) "x"
      ((K (atom "Clo") ⊗ (V "x" ⊗ (V "b" ⊗ K Nil))) ⊗ K Nil))
  handler tApp = two "f" "a"
    (split (V "d") "_" "e"
      (after "rf" (recur (V "e") (V "r") (V "f")) "g"
        (split (V "g") "h" "gt"
          (same (V "h") (K (atom "Clo"))
            (split (V "gt") "s" "gt1" (split (V "gt1") "b" "gt2" (ended "gt2"
              (after "ra" (recur (V "e") (V "r") (V "a")) "w"
                (recur (V "e") (V "w" ⊗ V "s") (V "b")))) (K Nil)) (K Nil))
            (K Nil))
          (K Nil)))
      (K Nil))
  handler tLet = two "a" "b"
    (after "ra" (recur (V "d") (V "r") (V "a")) "u" (recur (V "d") (V "u" ⊗ V "r") (V "b")))
  handler tSplit = three "s" "a" "b"
    (after "rs" (recur (V "d") (V "r") (V "s")) "sv"
      (split (V "sv") "x" "y"
        (recur (V "d") (V "x" ⊗ (V "y" ⊗ V "r")) (V "a"))
        (recur (V "d") (V "r") (V "b"))))
  handler tEq = four "a" "b" "x" "y"
    (after "ra" (recur (V "d") (V "r") (V "a")) "u"
      (after "rb" (recur (V "d") (V "r") (V "b")) "w"
        (same (V "u") (V "w") (recur (V "d") (V "r") (V "x")) (recur (V "d") (V "r") (V "y")))))

opaque
  case : Tag → Tree
  case τ = program (opening (handler τ))

  none : Tree
  none = program (K Nil)

pick : Maybe Tag → Tree
pick nothing = none
pick (just τ) = case τ

chooser : List (String × Tag) → Px
chooser [] = K none
chooser ((s , τ) ∷ rest) = same (V "h") (K (atom s)) (K (case τ)) (chooser rest)

opaque
  interpreter : Tree
  interpreter = program
    (split (V "arg") "self" "drc"
      (split (V "drc") "d" "rc"
        (split (V "rc") "r" "c"
          (split (V "c") "h" "t"
            (chooser table ⋆ (V "self" ⊗ (V "d" ⊗ (V "r" ⊗ V "t"))))
            (K Nil))
          (K Nil))
        (K Nil))
      (K Nil))

Input : ℕ → Tree → Tree → Tree
Input d r c = interpreter ∙ numeral d ∙ r ∙ c

private
  variable
    h e : Tree

  choice : ∀ names l → (h ∙ e) ⊢ compile ("h" ∷ names) (chooser l) ⇓ pick (find l h)
  choice names [] = quoteᵉ
  choice {h} names ((s , τ) ∷ rest) with h ≟ᵗʳᵉᵉ atom s
  ... | yes refl = sameᵉ (computed refl) quoteᵉ quoteᵉ
  ... | no differ = otherᵉ (computed refl) quoteᵉ differ (choice names rest)

opaque
  unfolding interpreter

  -- The interpreter looks at the head of the code and hands it on.
  enters : ∀ d r h t {v} → Gives (pick (tag h)) (Input d r t) v → Gives interpreter (Input d r (h ∙ t)) v
  enters d r h t handled = gives $ step refl $ step refl $ step refl $ step refl $
    callᵉ (choice scope table) (computed refl) handled
    where
      scope : List String
      scope = "t" ∷ "r" ∷ "c" ∷ "d" ∷ "rc" ∷ "self" ∷ "drc" ∷ "arg" ∷ []

  atomic : ∀ d r s → Gives interpreter (Input d r (atom s)) Nil
  atomic d r s = gives (computed refl)

-- The interpreter gives what the evaluator gives.
opaque
 unfolding case
 mutual
  interprets : ∀ d r c → Gives interpreter (Input d r c) (opt (ev d r c))
  interprets d r (atom s) = atomic d r s
  interprets d r (h ∙ t) = enters d r h t (dispatched d r h t)

  dispatched : ∀ d r h t → Gives (pick (tag h)) (Input d r t) (opt (ev d r (h ∙ t)))
  dispatched d r h t with tag h
  ... | nothing = gives (computed refl)
  ... | just τ = handles τ d r t

  handles : ∀ τ d r t → Gives (case τ) (Input d r t) (opt (handle τ d r t))
  handles tVar d r (n ∙ t) with t ≟ᵗʳᵉᵉ Nil
  ... | yes refl = gives $ step refl $ step refl $ step refl $ step refl $ ends refl $
    invoke refl refl (fetches r n)
  ... | no differ = gives $ step refl $ step refl $ step refl $ step refl $ fails refl differ
  handles tVar d r (atom _) = gives (computed refl)
  handles tQuote d r (w ∙ t) with t ≟ᵗʳᵉᵉ Nil
  ... | yes refl = gives (computed refl)
  ... | no differ = gives $ step refl $ step refl $ step refl $ step refl $ fails refl differ
  handles tQuote d r (atom _) = gives (computed refl)
  handles tPair d r (a ∙ b ∙ t) with t ≟ᵗʳᵉᵉ Nil
  ... | no differ = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ fails refl differ
  ... | yes refl with ev d r a | interprets d r a
  ...   | nothing | ia = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ ends refl $
    letᵉ (invoke refl refl ia) (computed refl)
  ...   | just x | ia with ev d r b | interprets d r b
  ...     | nothing | ib = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ ends refl $
    letᵉ (invoke refl refl ia) $ step refl $ letᵉ (invoke refl refl ib) (computed refl)
  ...     | just y | ib = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ ends refl $
    letᵉ (invoke refl refl ia) $ step refl $ letᵉ (invoke refl refl ib) (computed refl)
  handles tPair d r (atom _) = gives (computed refl)
  handles tPair d r (_ ∙ atom _) = gives (computed refl)
  handles tLam d r (a ∙ b ∙ t) with t ≟ᵗʳᵉᵉ Nil
  ... | no differ = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ fails refl differ
  ... | yes refl with ev d r a | interprets d r a
  ...   | nothing | ia = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ ends refl $
    letᵉ (invoke refl refl ia) (computed refl)
  ...   | just x | ia = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ ends refl $
    letᵉ (invoke refl refl ia) (computed refl)
  handles tLam d r (atom _) = gives (computed refl)
  handles tLam d r (_ ∙ atom _) = gives (computed refl)
  handles tApp d r (f ∙ a ∙ t) with t ≟ᵗʳᵉᵉ Nil
  ... | no differ = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ fails refl differ
  handles tApp zero r (f ∙ a ∙ t) | yes refl =
    gives $ step refl $ step refl $ step refl $ step refl $ step refl $ ends refl (computed refl)
  handles tApp (suc d) r (f ∙ a ∙ t) | yes refl with ev d r f | interprets d r f
  ... | nothing | i = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ ends refl $
    step refl $ letᵉ (invoke refl refl i) (computed refl)
  ... | just (atom _) | i = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ ends refl $
    step refl $ letᵉ (invoke refl refl i) (computed refl)
  ... | just (h ∙ gt) | i with h ≟ᵗʳᵉᵉ atom "Clo"
  ...   | no differ = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ ends refl $
    step refl $ letᵉ (invoke refl refl i) $ step refl $ step refl $
      otherᵉ (computed refl) quoteᵉ differ quoteᵉ
  ...   | yes refl with gt
  ...     | atom _ = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ ends refl $
    step refl $ letᵉ (invoke refl refl i) $ step refl $ step refl $
      sameᵉ (computed refl) quoteᵉ (computed refl)
  ...     | _ ∙ atom _ = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ ends refl $
    step refl $ letᵉ (invoke refl refl i) $ step refl $ step refl $
      sameᵉ (computed refl) quoteᵉ (computed refl)
  ...     | s ∙ b ∙ t′ with t′ ≟ᵗʳᵉᵉ Nil
  ...       | no differ = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ ends refl $
    step refl $ letᵉ (invoke refl refl i) $ step refl $ step refl $
      sameᵉ (computed refl) quoteᵉ $ step refl $ step refl $ fails refl differ
  ...       | yes refl with ev d r a | interprets d r a
  ...         | nothing | ia = gives $ step refl $ step refl $ step refl $ step refl $ step refl $
    ends refl $ step refl $ letᵉ (invoke refl refl i) $ step refl $ step refl $
      sameᵉ (computed refl) quoteᵉ $ step refl $ step refl $ ends refl $
        letᵉ (invoke refl refl ia) (computed refl)
  ...         | just w | ia = gives $ step refl $ step refl $ step refl $ step refl $ step refl $
    ends refl $ step refl $ letᵉ (invoke refl refl i) $ step refl $ step refl $
      sameᵉ (computed refl) quoteᵉ $ step refl $ step refl $ ends refl $
        letᵉ (invoke refl refl ia) $ step refl $ invoke refl refl (interprets d (w ∙ s) b)
  handles tApp d r (atom _) = gives (computed refl)
  handles tApp d r (_ ∙ atom _) = gives (computed refl)
  handles tLet d r (a ∙ b ∙ t) with t ≟ᵗʳᵉᵉ Nil
  ... | no differ = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ fails refl differ
  ... | yes refl with ev d r a | interprets d r a
  ...   | nothing | ia = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ ends refl $
    letᵉ (invoke refl refl ia) (computed refl)
  ...   | just u | ia = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ ends refl $
    letᵉ (invoke refl refl ia) $ step refl $ invoke refl refl (interprets d (u ∙ r) b)
  handles tLet d r (atom _) = gives (computed refl)
  handles tLet d r (_ ∙ atom _) = gives (computed refl)
  handles tSplit d r (s ∙ a ∙ b ∙ t) with t ≟ᵗʳᵉᵉ Nil
  ... | no differ = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ step refl $
    fails refl differ
  ... | yes refl with ev d r s | interprets d r s
  ...   | nothing | is = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ step refl $
    ends refl $ letᵉ (invoke refl refl is) (computed refl)
  ...   | just (x ∙ y) | is = gives $ step refl $ step refl $ step refl $ step refl $ step refl $
    step refl $ ends refl $ letᵉ (invoke refl refl is) $ step refl $ step refl $
      invoke refl refl (interprets d (x ∙ y ∙ r) a)
  ...   | just (atom _) | is = gives $ step refl $ step refl $ step refl $ step refl $ step refl $
    step refl $ ends refl $ letᵉ (invoke refl refl is) $ step refl $
      atomᵉ (computed refl) (invoke refl refl (interprets d r b))
  handles tSplit d r (atom _) = gives (computed refl)
  handles tSplit d r (_ ∙ atom _) = gives (computed refl)
  handles tSplit d r (_ ∙ _ ∙ atom _) = gives (computed refl)
  handles tEq d r (a ∙ b ∙ x ∙ y ∙ t) with t ≟ᵗʳᵉᵉ Nil
  ... | no differ = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ step refl $
    step refl $ fails refl differ
  ... | yes refl with ev d r a | interprets d r a
  ...   | nothing | ia = gives $ step refl $ step refl $ step refl $ step refl $ step refl $ step refl $
    step refl $ ends refl $ letᵉ (invoke refl refl ia) (computed refl)
  ...   | just u | ia with ev d r b | interprets d r b
  ...     | nothing | ib = gives $ step refl $ step refl $ step refl $ step refl $ step refl $
    step refl $ step refl $ ends refl $ letᵉ (invoke refl refl ia) $ step refl $
      letᵉ (invoke refl refl ib) (computed refl)
  ...     | just w | ib with u ≟ᵗʳᵉᵉ w
  ...       | yes refl = gives $ step refl $ step refl $ step refl $ step refl $ step refl $
    step refl $ step refl $ ends refl $ letᵉ (invoke refl refl ia) $ step refl $
      letᵉ (invoke refl refl ib) $ step refl $
        sameᵉ (computed refl) (computed refl) (invoke refl refl (interprets d r x))
  ...       | no differ = gives $ step refl $ step refl $ step refl $ step refl $ step refl $
    step refl $ step refl $ ends refl $ letᵉ (invoke refl refl ia) $ step refl $
      letᵉ (invoke refl refl ib) $ step refl $
        otherᵉ (computed refl) (computed refl) differ (invoke refl refl (interprets d r y))
  handles tEq d r (atom _) = gives (computed refl)
  handles tEq d r (_ ∙ atom _) = gives (computed refl)
  handles tEq d r (_ ∙ _ ∙ atom _) = gives (computed refl)
  handles tEq d r (_ ∙ _ ∙ _ ∙ atom _) = gives (computed refl)
