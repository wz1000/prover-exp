-- | What the predicates mean: one clause per way each can come to hold.
--
-- A predicate holds exactly when one of its clauses does. For evaluation
-- this is the logic's account of "Kernel.Eval"; the two must agree. For
-- types the clauses are those of a type system built over evaluation:
-- a type is a partial equivalence relation on values.
module Kernel.Definition
  ( Clause (..)
  , clauses
  , arity
  , unfold
  ) where

import Data.Text (Text)
import Data.Text qualified as Text
import Data.Text.Read qualified as Text
import DeBruijn (absurdIdx, pattern I1, pattern I2, pattern I3, pattern I4, pattern IZ)

import Kernel.Code
import Kernel.Formula
import Kernel.Tree

-- | The predicate holds of @args@, for any values of @vars@, whenever
-- @premises@ do.
data Clause = Clause
  { name :: Text
  , vars :: [Name]
  , args :: [Tm0]
  , premises :: [Fm0]
  }

arity :: Pred -> Int
arity = \case
  Evaluates -> 4
  SameType _ -> 2
  SameMember _ -> 3

clauses :: Pred -> [Clause]
clauses = \case
  Evaluates -> evaluation
  SameType n -> sameType n
  SameMember n -> sameMember n

-- | The disjunction of the predicate's clauses at the given arguments.
-- The predicate is a fixed point of this.
unfold :: Pred -> [Tm0] -> Fm0
unfold p actual = subst place (foldr1 Or (map disjunct (clauses p)))
  where
    disjunct c = foldr close (foldr1 And (zipWith Equal placeholders c.args <> c.premises)) c.vars
    close var q = Ex (Hint var) (abstract var q)
    placeholders = [free (Text.pack ('$' : show i)) | i <- [0 :: Int ..]]
    place = \case
      Bound i -> absurdIdx i
      Free var
        | Just ('$', digits) <- Text.uncons var
        , Right (i, "") <- Text.decimal digits
        , t : _ <- drop i actual ->
            t
        | otherwise -> error ("Kernel.Definition: unbound clause variable " <> show var)

-- | @Eval depth env code value@. Only an application adds to the depth.
evaluation :: [Clause]
evaluation =
  [ Clause "var-here" ["k", "u", "r"] [k, u :. r, CVar Zero, u] []
  , Clause
      "var-there"
      ["k", "u", "r", "n", "v"]
      [k, u :. r, CVar (Succ n), v]
      [Eval k r (CVar n) v]
  , Clause "quote" ["k", "r", "v"] [k, r, CQuote v, v] []
  , Clause
      "pair"
      ["k", "r", "a", "b", "x", "y"]
      [k, r, CPair a b, x :. y]
      [Eval k r a x, Eval k r b y]
  , Clause "lam" ["k", "r", "e", "b", "s"] [k, r, CLam e b, Clo s b] [Eval k r e s]
  , Clause
      "app"
      ["k", "r", "f", "a", "s", "b", "u", "v"]
      [Succ k, r, CApp f a, v]
      [Eval k r f (Clo s b), Eval k r a u, Eval k (u :. s) b v]
  , Clause
      "let"
      ["k", "r", "a", "b", "u", "v"]
      [k, r, CLet a b, v]
      [Eval k r a u, Eval k (u :. r) b v]
  , Clause
      "split-pair"
      ["k", "r", "s", "a", "b", "x", "y", "v"]
      [k, r, CSplit s a b, v]
      [Eval k r s (x :. y), Eval k (x :. y :. r) a v]
  , Clause
      "split-atom"
      ["k", "r", "s", "a", "b", "u", "v"]
      [k, r, CSplit s a b, v]
      [Eval k r s u, instantiate u notPair, Eval k r b v]
  , Clause
      "eq-same"
      ["k", "r", "a", "b", "t", "e", "x", "v"]
      [k, r, CEq a b t e, v]
      [Eval k r a x, Eval k r b x, Eval k r t v]
  , Clause
      "eq-different"
      ["k", "r", "a", "b", "t", "e", "x", "y", "v"]
      [k, r, CEq a b t e, v]
      [Eval k r a x, Eval k r b y, Imp (Equal x y) Bot, Eval k r e v]
  ]
  where
    a = free "a"
    b = free "b"
    e = free "e"
    f = free "f"
    k = free "k"
    n = free "n"
    r = free "r"
    s = free "s"
    t = free "t"
    u = free "u"
    v = free "v"
    x = free "x"
    y = free "y"

-- | @EqType n a b@. Types are equal when built alike from equal parts;
-- a type of a lower level is a type.
sameType :: Int -> [Clause]
sameType n =
  [ Clause "nat" [] [TNat, TNat] []
  , Clause "tree" [] [TTree, TTree] []
  , binder "pi" TPi
  , binder "isect" TIsect
  , binder "sigma" TSigma
  , binder "set" TSet
  , Clause
      "id"
      ["t", "a", "b", "t'", "a'", "b'"]
      [TId t a b, TId t' a' b']
      [EqType n t t', EqMember n t a a' `Or` Equal a a', EqMember n t b b' `Or` Equal b b']
  ]
    <> [Clause (universe i) [] [TUniverse (numeral i), TUniverse (numeral i)] [] | i <- [0 .. n - 1]]
    <> [Clause "lower" ["t", "t'"] [t, t'] [EqType (n - 1) t t'] | n > 0]
  where
    binder name form =
      Clause
        name
        ["d", "f", "d'", "f'"]
        [form d f, form d' f']
        [EqType n d d', sameFamily n d f f']
    a = free "a"
    a' = free "a'"
    b = free "b"
    b' = free "b'"
    d = free "d"
    d' = free "d'"
    f = free "f"
    f' = free "f'"
    t = free "t"
    t' = free "t'"

-- | @EqMember n t a b@.
sameMember :: Int -> [Clause]
sameMember n =
  [ Clause "zero" [] [TNat, Zero, Zero] []
  , Clause "succ" ["a", "b"] [TNat, Succ a, Succ b] [EqMember n TNat a b]
  , Clause "tree" ["a"] [TTree, a, a] []
  , Clause
      "pi"
      ["d", "f", "a", "b"]
      [TPi d f, a, b]
      [EqType n (TPi d f) (TPi d f), pointwise]
  , Clause
      "isect"
      ["d", "f", "a", "b"]
      [TIsect d f, a, b]
      [EqType n (TIsect d f) (TIsect d f), everywhere]
  , Clause
      "sigma"
      ["d", "f", "a", "a'", "b", "b'", "c"]
      [TSigma d f, a :. a', b :. b']
      [EqType n (TSigma d f) (TSigma d f), EqMember n d a b, applies f a c, EqMember n c a' b']
  , Clause
      "set"
      ["d", "f", "a", "b", "c", "w"]
      [TSet d f, a, b]
      [EqType n (TSet d f) (TSet d f), EqMember n d a b, applies f a c, EqMember n c w w]
  , Clause
      "id"
      ["t", "a", "b"]
      [TId t a b, TRefl, TRefl]
      [EqType n (TId t a b) (TId t a b), EqMember n t a b]
  ]
    <> [Clause (universe i) ["a", "b"] [TUniverse (numeral i), a, b] [EqType i a b] | i <- [0 .. n - 1]]
    <> [Clause "lower" ["t", "a", "b"] [t, a, b] [EqMember (n - 1) t a b] | n > 0]
  where
    -- Equal arguments go to equal results in the family at the argument.
    pointwise =
      All "x" . All "y" . Imp (EqMember n (up2 d) (bound I1) (bound IZ)) $
        Ex "c" . Ex "u" . Ex "v" $
          applies (up5 f) (bound I4) (bound I2)
            `And` ( applies (up5 a) (bound I4) (bound I1)
                      `And` (applies (up5 b) (bound I3) (bound IZ) `And` EqMember n (bound I2) (bound I1) (bound IZ))
                  )
    -- Equal in the family at every argument.
    everywhere =
      All "x" . All "y" . Imp (EqMember n (up2 d) (bound I1) (bound IZ)) $
        Ex "c" (applies (up3 f) (bound I2) (bound IZ) `And` EqMember n (bound IZ) (up3 a) (up3 b))
    up2 = weaken . weaken
    up3 = weaken . up2
    up5 = up2 . up3
    a = free "a"
    a' = free "a'"
    b = free "b"
    b' = free "b'"
    c = free "c"
    d = free "d"
    f = free "f"
    t = free "t"
    w = free "w"

universe :: Int -> Text
universe i = "universe-" <> Text.pack (show i)

-- | Families over equal domains that are equal at equal arguments.
sameFamily :: Int -> Tm0 -> Tm0 -> Tm0 -> Fm0
sameFamily n d f f' =
  All "x" . All "y" . Imp (EqMember n (up2 d) (bound I1) (bound IZ)) $
    Ex "c" . Ex "c'" $
      applies (up4 f) (bound I3) (bound I1)
        `And` (applies (up4 f') (bound I2) (bound IZ) `And` EqType n (bound I1) (bound IZ))
  where
    up2 = weaken . weaken
    up4 = up2 . up2
