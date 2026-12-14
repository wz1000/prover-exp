-- | The evaluator for 'Kernel.Code'.
module Kernel.Eval
  ( Stop (..)
  , eval
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, evalStateT, get, put)
import Data.Functor (($>))
import Data.Void (absurd)

import Kernel.Code
import Kernel.Tree

data Stop
  = -- | No evaluation rule applies.
    Stuck
  | -- | The step budget ran out.
    Exhausted
  deriving stock (Eq, Show)

type E = StateT Int (Either Stop)

-- | @eval budget env code@ is the value of @code@ in @env@, together with
-- the deepest nesting of applications used to reach it.
eval :: Int -> Tree -> Tree -> Either Stop (Tree, Int)
eval budget env code = evalStateT (go (bare env) (bare code)) budget

tick :: E ()
tick = do
  n <- get
  if n <= 0 then lift (Left Exhausted) else put (n - 1)

stuck :: E a
stuck = lift (Left Stuck)

-- A lazy depth retains the entire computation until the outer call returns.
result :: Tree -> Int -> E (Tree, Int)
result v !depth = pure (v, depth)

go :: Tree -> Tree -> E (Tree, Int)
go env code =
  tick *> case code of
    CVar n -> maybe stuck (\v -> result v 0) (lookupVar env n)
    CQuote v -> result v 0
    CPair a b -> do
      (x, i) <- go env a
      (y, j) <- go env b
      result (x :. y) (max i j)
    CLam captured body -> do
      (r, i) <- go env captured
      result (Clo r body) i
    CApp f a -> do
      (fun, i) <- go env f
      (arg, j) <- go env a
      case fun of
        Clo captured body -> do
          (v, d) <- go (arg :. captured) body
          result v (1 + max i (max j d))
        _ -> stuck
    CLet a b -> do
      (x, i) <- go env a
      (v, j) <- go (x :. env) b
      result v (max i j)
    CSplit scrutinee onPair onAtom -> do
      (s, i) <- go env scrutinee
      (v, j) <- case s of
        x :. y -> go (x :. y :. env) onPair
        Atom _ -> go env onAtom
        Var v -> absurd v
      result v (max i j)
    CEq a b same different -> do
      (x, i) <- go env a
      (y, j) <- go env b
      eq <- equal x y
      (v, d) <- go env (if eq then same else different)
      result v (max i (max j d))
    _ -> stuck

lookupVar :: Tree -> Tree -> Maybe Tree
lookupVar (v :. _) Zero = Just v
lookupVar (_ :. env) (Succ n) = lookupVar env n
lookupVar _ _ = Nothing

equal :: Tree -> Tree -> E Bool
equal (a :. b) (c :. d) =
  tick *> (equal a c >>= \same -> if same then equal b d else pure False)
equal (Atom a) (Atom b) = tick $> (a == b)
equal _ _ = tick $> False
