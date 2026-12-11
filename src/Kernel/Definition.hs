-- | What the predicates mean: one clause per way each can come to hold.
--
-- A predicate holds exactly when one of its clauses does. For evaluation
-- this is the logic's account of "Kernel.Eval"; the two must agree.
module Kernel.Definition
  ( Clause (..)
  , clauses
  , arity
  , unfold
  ) where

import Data.Text (Text)
import Data.Text qualified as Text
import Data.Text.Read qualified as Text
import DeBruijn (absurdIdx)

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

clauses :: Pred -> [Clause]
clauses = \case
  Evaluates -> evaluation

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
