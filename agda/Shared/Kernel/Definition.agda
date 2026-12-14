{-# OPTIONS --safe #-}

-- What the predicates mean: Kernel.Definition.
module Shared.Kernel.Definition where

open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F)
open import Data.Integer using (ℤ; +_; -[1+_])
open import Data.List using (List; []; _∷_; _++_; map; foldr; applyUpTo)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.Show using (show)
open import Data.String using (String) renaming (_++_ to _<>_)
open import Function using (_∘_)

open import Shared.Kernel.Names as Names
open import Shared.Kernel.Syntax as Syntax

private
  variable
    n : ℕ

-- The predicate holds of the arguments, for any values of the variables,
-- whenever the premises do.
record Clause : Set where
  constructor clause
  field
    name : String
    vars : List String
    args : List (Tm 0)
    premises : List (Fm 0)

open Clause public

arity : Pred → ℕ
arity Evaluates = 4
arity (SameType _) = 2
arity (SameMember _) = 3

private
  ` : String → Tm n
  ` x = var (free (named x))

  # : ∀ {n} → _ → Tm n
  # i = var (bound i)

  up2 : Tm n → Tm (2 Data.Nat.+ n)
  up2 = weaken ∘ weaken

  up3 : Tm n → Tm (3 Data.Nat.+ n)
  up3 = weaken ∘ up2

  up4 : Tm n → Tm (4 Data.Nat.+ n)
  up4 = up2 ∘ up2

  up5 : Tm n → Tm (5 Data.Nat.+ n)
  up5 = up2 ∘ up3

evaluation : List Clause
evaluation =
  clause "var-here" ("k" ∷ "u" ∷ "r" ∷ []) (k ∷ u ∙ r ∷ CVar Zero ∷ u ∷ []) []
    ∷ clause
      "var-there"
      ("k" ∷ "u" ∷ "r" ∷ "n" ∷ "v" ∷ [])
      (k ∷ u ∙ r ∷ CVar (Succ m) ∷ v ∷ [])
      (Eval k r (CVar m) v ∷ [])
    ∷ clause "quote" ("k" ∷ "r" ∷ "v" ∷ []) (k ∷ r ∷ CQuote v ∷ v ∷ []) []
    ∷ clause
      "pair"
      ("k" ∷ "r" ∷ "a" ∷ "b" ∷ "x" ∷ "y" ∷ [])
      (k ∷ r ∷ CPair a b ∷ x ∙ y ∷ [])
      (Eval k r a x ∷ Eval k r b y ∷ [])
    ∷ clause
      "lam"
      ("k" ∷ "r" ∷ "e" ∷ "b" ∷ "s" ∷ [])
      (k ∷ r ∷ CLam e b ∷ Clo s b ∷ [])
      (Eval k r e s ∷ [])
    ∷ clause
      "app"
      ("k" ∷ "r" ∷ "f" ∷ "a" ∷ "s" ∷ "b" ∷ "u" ∷ "v" ∷ [])
      (Succ k ∷ r ∷ CApp f a ∷ v ∷ [])
      (Eval k r f (Clo s b) ∷ Eval k r a u ∷ Eval k (u ∙ s) b v ∷ [])
    ∷ clause
      "let"
      ("k" ∷ "r" ∷ "a" ∷ "b" ∷ "u" ∷ "v" ∷ [])
      (k ∷ r ∷ CLet a b ∷ v ∷ [])
      (Eval k r a u ∷ Eval k (u ∙ r) b v ∷ [])
    ∷ clause
      "split-pair"
      ("k" ∷ "r" ∷ "s" ∷ "a" ∷ "b" ∷ "x" ∷ "y" ∷ "v" ∷ [])
      (k ∷ r ∷ CSplit s a b ∷ v ∷ [])
      (Eval k r s (x ∙ y) ∷ Eval k (x ∙ y ∙ r) a v ∷ [])
    ∷ clause
      "split-atom"
      ("k" ∷ "r" ∷ "s" ∷ "a" ∷ "b" ∷ "u" ∷ "v" ∷ [])
      (k ∷ r ∷ CSplit s a b ∷ v ∷ [])
      (Eval k r s u ∷ instantiate u notPair ∷ Eval k r b v ∷ [])
    ∷ clause
      "eq-same"
      ("k" ∷ "r" ∷ "a" ∷ "b" ∷ "t" ∷ "e" ∷ "x" ∷ "v" ∷ [])
      (k ∷ r ∷ CEq a b t e ∷ v ∷ [])
      (Eval k r a x ∷ Eval k r b x ∷ Eval k r t v ∷ [])
    ∷ clause
      "eq-different"
      ("k" ∷ "r" ∷ "a" ∷ "b" ∷ "t" ∷ "e" ∷ "x" ∷ "y" ∷ "v" ∷ [])
      (k ∷ r ∷ CEq a b t e ∷ v ∷ [])
      (Eval k r a x ∷ Eval k r b y ∷ Imp (Equal x y) Bot ∷ Eval k r e v ∷ [])
    ∷ []
  where
    a = ` "a"
    b = ` "b"
    e = ` "e"
    f = ` "f"
    k = ` "k"
    m = ` "n"
    r = ` "r"
    s = ` "s"
    t = ` "t"
    u = ` "u"
    v = ` "v"
    x = ` "x"
    y = ` "y"

-- Families over equal domains that are equal at equal arguments.
sameFamily : ℤ → Tm 0 → Tm 0 → Tm 0 → Fm 0
sameFamily l d f f′ =
  All (All (Imp (EqMember l (up2 d) (# 1F) (# 0F))
    (Ex (Ex (And (applies (up4 f) (# 3F) (# 1F))
      (And (applies (up4 f′) (# 2F) (# 0F)) (EqType l (# 1F) (# 0F))))))))

universe : ℕ → String
universe i = "universe-" <> show i

-- How many levels are below a level. A level is any integer, as in the
-- kernel; one under the lowest has none below it either.
below : ℤ → ℕ
below (+ l) = l
below -[1+ _ ] = 0

-- Types are equal when built alike from equal parts; a type of a lower
-- level is a type. The clauses come in three lots, as in the kernel:
-- those every level has, one for each universe below, and one for the
-- level below if there is one.

typeFormers : ℤ → List Clause
typeFormers l =
  clause "nat" [] (TNat ∷ TNat ∷ []) []
    ∷ clause "tree" [] (TTree ∷ TTree ∷ []) []
    ∷ binder "pi" (λ d f → TPi d f)
    ∷ binder "isect" (λ d f → TIsect d f)
    ∷ binder "sigma" (λ d f → TSigma d f)
    ∷ binder "set" (λ d f → TSet d f)
    ∷ clause
      "id"
      ("t" ∷ "a" ∷ "b" ∷ "t'" ∷ "a'" ∷ "b'" ∷ [])
      (TId t a b ∷ TId t′ a′ b′ ∷ [])
      (EqType l t t′ ∷ Or (EqMember l t a a′) (Equal a a′) ∷ Or (EqMember l t b b′) (Equal b b′) ∷ [])
    ∷ []
  where
    a = ` "a"
    a′ = ` "a'"
    b = ` "b"
    b′ = ` "b'"
    d = ` "d"
    d′ = ` "d'"
    f = ` "f"
    f′ = ` "f'"
    t = ` "t"
    t′ = ` "t'"

    binder : String → (Tm 0 → Tm 0 → Tm 0) → Clause
    binder name form =
      clause
        name
        ("d" ∷ "f" ∷ "d'" ∷ "f'" ∷ [])
        (form d f ∷ form d′ f′ ∷ [])
        (EqType l d d′ ∷ sameFamily l d f f′ ∷ [])

universeType : ℕ → Clause
universeType i =
  clause (universe i) [] (TUniverse (embed (numeral i)) ∷ TUniverse (embed (numeral i)) ∷ []) []

lowerTypes : ℤ → List Clause
lowerTypes (+ suc l) =
  clause "lower" ("t" ∷ "t'" ∷ []) (` "t" ∷ ` "t'" ∷ []) (EqType (+ l) (` "t") (` "t'") ∷ []) ∷ []
lowerTypes _ = []

sameType : ℤ → List Clause
sameType l = typeFormers l ++ applyUpTo universeType (below l) ++ lowerTypes l

memberFormers : ℤ → List Clause
memberFormers l =
  clause "zero" [] (TNat ∷ Zero ∷ Zero ∷ []) []
    ∷ clause "succ" ("a" ∷ "b" ∷ []) (TNat ∷ Succ a ∷ Succ b ∷ []) (EqMember l TNat a b ∷ [])
    ∷ clause "tree" ("a" ∷ []) (TTree ∷ a ∷ a ∷ []) []
    ∷ clause
      "pi"
      ("d" ∷ "f" ∷ "a" ∷ "b" ∷ [])
      (TPi d f ∷ a ∷ b ∷ [])
      (EqType l (TPi d f) (TPi d f) ∷ pointwise ∷ [])
    ∷ clause
      "isect"
      ("d" ∷ "f" ∷ "a" ∷ "b" ∷ [])
      (TIsect d f ∷ a ∷ b ∷ [])
      (EqType l (TIsect d f) (TIsect d f) ∷ everywhere ∷ [])
    ∷ clause
      "sigma"
      ("d" ∷ "f" ∷ "a" ∷ "a'" ∷ "b" ∷ "b'" ∷ "c" ∷ [])
      (TSigma d f ∷ a ∙ a′ ∷ b ∙ b′ ∷ [])
      ( EqType l (TSigma d f) (TSigma d f)
          ∷ EqMember l d a b
          ∷ applies f a c
          ∷ EqMember l c a′ b′
          ∷ []
      )
    ∷ clause
      "set"
      ("d" ∷ "f" ∷ "a" ∷ "b" ∷ "c" ∷ "w" ∷ [])
      (TSet d f ∷ a ∷ b ∷ [])
      ( EqType l (TSet d f) (TSet d f)
          ∷ EqMember l d a b
          ∷ applies f a c
          ∷ EqMember l c w w
          ∷ []
      )
    ∷ clause
      "id"
      ("t" ∷ "a" ∷ "b" ∷ [])
      (TId t a b ∷ TRefl ∷ TRefl ∷ [])
      (EqType l (TId t a b) (TId t a b) ∷ EqMember l t a b ∷ [])
    ∷ []
  where
    a = ` "a"
    a′ = ` "a'"
    b = ` "b"
    b′ = ` "b'"
    c = ` "c"
    d = ` "d"
    f = ` "f"
    t = ` "t"
    w = ` "w"

    -- Equal arguments go to equal results in the family at the argument.
    pointwise : Fm 0
    pointwise =
      All (All (Imp (EqMember l (up2 d) (# 1F) (# 0F))
        (Ex (Ex (Ex (And (applies (up5 f) (# 4F) (# 2F))
          (And (applies (up5 a) (# 4F) (# 1F))
            (And (applies (up5 b) (# 3F) (# 0F)) (EqMember l (# 2F) (# 1F) (# 0F))))))))))

    -- Equal in the family at every argument.
    everywhere : Fm 0
    everywhere =
      All (All (Imp (EqMember l (up2 d) (# 1F) (# 0F))
        (Ex (And (applies (up3 f) (# 2F) (# 0F)) (EqMember l (# 0F) (up3 a) (up3 b))))))

universeMember : ℕ → Clause
universeMember i =
  clause
    (universe i)
    ("a" ∷ "b" ∷ [])
    (TUniverse (embed (numeral i)) ∷ ` "a" ∷ ` "b" ∷ [])
    (EqType (+ i) (` "a") (` "b") ∷ [])

lowerMembers : ℤ → List Clause
lowerMembers (+ suc l) =
  clause
    "lower"
    ("t" ∷ "a" ∷ "b" ∷ [])
    (` "t" ∷ ` "a" ∷ ` "b" ∷ [])
    (EqMember (+ l) (` "t") (` "a") (` "b") ∷ [])
    ∷ []
lowerMembers _ = []

sameMember : ℤ → List Clause
sameMember l = memberFormers l ++ applyUpTo universeMember (below l) ++ lowerMembers l

clauses : Pred → List Clause
clauses Evaluates = evaluation
clauses (SameType l) = sameType l
clauses (SameMember l) = sameMember l

-- The kernel's foldr1, which is not asked for the fold of no formulas.
fold1 : (Fm n → Fm n → Fm n) → List (Fm n) → Fm n
fold1 f [] = Bot
fold1 f (p ∷ []) = p
fold1 f (p ∷ q ∷ ps) = f p (fold1 f (q ∷ ps))

-- Each argument is the clause's pattern for it.
equations : ℕ → List (Tm 0) → List (Fm 0)
equations i [] = []
equations i (t ∷ ts) = Equal (var (free (slot i))) t ∷ equations (suc i) ts

close : String → Fm 0 → Fm 0
close x q = Ex (abstract′ (named x) q)

disjunct : Clause → Fm 0
disjunct c = foldr close (fold1 And (equations 0 (args c) ++ premises c)) (vars c)

-- The argument a slot stands for.
nth : List (Tm 0) → ℕ → Tm 0 → Tm 0
nth [] i otherwise = otherwise
nth (t ∷ ts) zero otherwise = t
nth (t ∷ ts) (suc i) otherwise = nth ts i otherwise

place : List (Tm 0) → Var 0 → Tm 0
place actual (free (slot i)) = nth actual i (var (free (slot i)))
place actual (free (named x)) = var (free (named x))

-- The disjunction of the predicate's clauses at the given arguments. The
-- predicate is a fixed point of this.
unfold : Pred → List (Tm 0) → Fm 0
unfold p actual = subst (place actual) (fold1 Or (map disjunct (clauses p)))
