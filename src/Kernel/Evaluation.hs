-- | What 'Eval' means: one clause per way a program can produce a value.
--
-- This is the logic's account of "Kernel.Eval"; the two must agree.
module Kernel.Evaluation
  ( Clause (..)
  , clauses
  , unfoldEval
  ) where

import Data.Text (Text)
import DeBruijn (Ctx4, EmptyCtx, absurdIdx, unIdx, pattern I1, pattern I2, pattern I3, pattern IZ)

import Kernel.Code
import Kernel.Formula
import Kernel.Tree

-- | @Eval index env code value@ holds, for any values of @vars@, whenever
-- @premises@ do.
data Clause = Clause
  { name :: Text
  , vars :: [Name]
  , index :: Tm0
  , env :: Tm0
  , code :: Tm0
  , value :: Tm0
  , premises :: [Fm0]
  }

clauses :: [Clause]
clauses =
  [ Clause "var-here" ["k", "u", "r"] k (u :. r) (CVar Zero) u []
  , Clause
      "var-there"
      ["k", "u", "r", "n", "v"]
      k
      (u :. r)
      (CVar (Succ n))
      v
      [Eval k r (CVar n) v]
  , Clause "quote" ["k", "r", "v"] k r (CQuote v) v []
  , Clause
      "pair"
      ["k", "r", "a", "b", "x", "y"]
      k
      r
      (CPair a b)
      (x :. y)
      [Eval k r a x, Eval k r b y]
  , Clause "lam" ["k", "r", "e", "b", "s"] k r (CLam e b) (Clo s b) [Eval k r e s]
  , Clause
      "app"
      ["k", "r", "f", "a", "s", "b", "u", "v"]
      (Succ k)
      r
      (CApp f a)
      v
      [Eval k r f (Clo s b), Eval k r a u, Eval k (u :. s) b v]
  , Clause
      "let"
      ["k", "r", "a", "b", "u", "v"]
      k
      r
      (CLet a b)
      v
      [Eval k r a u, Eval k (u :. r) b v]
  , Clause
      "split-pair"
      ["k", "r", "s", "a", "b", "x", "y", "v"]
      k
      r
      (CSplit s a b)
      v
      [Eval k r s (x :. y), Eval k (x :. y :. r) a v]
  , Clause
      "split-atom"
      ["k", "r", "s", "a", "b", "u", "v"]
      k
      r
      (CSplit s a b)
      v
      [Eval k r s u, instantiate u notPair, Eval k r b v]
  , Clause
      "eq-same"
      ["k", "r", "a", "b", "t", "e", "x", "v"]
      k
      r
      (CEq a b t e)
      v
      [Eval k r a x, Eval k r b x, Eval k r t v]
  , Clause
      "eq-different"
      ["k", "r", "a", "b", "t", "e", "x", "y", "v"]
      k
      r
      (CEq a b t e)
      v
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

-- | The disjunction of all clauses, as a formula in the four arguments of
-- 'Eval'. 'Eval' is a fixed point of it.
body :: Fm Ctx4
body = subst params (foldr1 Or (map disjunct clauses))
  where
    params :: V EmptyCtx -> Tm Ctx4
    params = \case
      Free "$index" -> bound I3
      Free "$env" -> bound I2
      Free "$code" -> bound I1
      Free "$value" -> bound IZ
      Free other -> error ("Kernel.Evaluation: unbound clause variable " <> show other)

disjunct :: Clause -> Fm0
disjunct c = foldr close (foldr1 And (equations <> c.premises)) c.vars
  where
    equations =
      [ Equal (free "$index") c.index
      , Equal (free "$env") c.env
      , Equal (free "$code") c.code
      , Equal (free "$value") c.value
      ]
    close var p = Ex (Hint var) (abstract var p)

-- | The clauses, specialised to the given arguments of 'Eval'.
unfoldEval :: Tm0 -> Tm0 -> Tm0 -> Tm0 -> Fm0
unfoldEval k r c v = subst args body
  where
    args = \case
      Bound i -> unIdx v (unIdx c (unIdx r (unIdx k absurdIdx))) i
      Free var -> free var
