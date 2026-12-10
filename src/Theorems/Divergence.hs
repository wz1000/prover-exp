-- | Self-application never yields a value.
module Theorems.Divergence
  ( applySelf
  , selfApply
  , omega
  , selfApplicationLoops
  , omegaDiverges
  ) where

import DeBruijn (pattern I1, pattern IZ)

import Kernel.Code
import Kernel.Formula
import Kernel.Thm
import Kernel.Tree
import Tactic
import Tactic.Eval

-- | Code applying the nearest variable to itself.
applySelf :: T v
applySelf = CApp (CVar Zero) (CVar Zero)

-- | Code for the function that applies its argument to itself.
selfApply :: T v
selfApply = CLam (CQuote Nil) applySelf

omega :: T v
omega = CApp selfApply selfApply

-- | The environment 'omega' ends up in: the function, applied to itself.
looping :: T v
looping = Clo Nil applySelf :. Nil

-- | @∀k v. ¬Eval k looping applySelf v@, by induction on @k@: an
-- evaluation at one depth needs another at the depth below.
selfApplicationLoops :: Tactic Thm
selfApplicationLoops = do
  a <- fresh "a"
  x <- fresh "x"
  y <- fresh "y"
  v <- fresh "v"
  let run k = Eval k looping applySelf (free v)
      never k = instantiate k motive
      atomic = instantiate (free a) notPair
  atomCase <- do
    isAtom <- assume atomic
    evaluation <- assume (run (free a))
    symex 1 [] Bot [evaluation, isAtom] (\_ -> failWith "an atom was taken for a depth")
      >>= impI (run (free a))
      >>= allI v
      >>= impI atomic
      >>= allI a
  pairCase <- do
    below <- assume (never (free y))
    evaluation <- assume (run (free x :. free y))
    let useBelow leaf = do
          [inner] <- pure (evaluations leaf)
          allE (free v) below >>= (`mp` inner)
    symex 1 [] Bot [evaluation] useBelow
      >>= impI (run (free x :. free y))
      >>= allI v
      >>= impI (never (free y))
      >>= impI (never (free x))
      >>= allI y
      >>= allI x
  rule (Induct motive atomCase pairCase)
  where
    motive = All "v" (Imp (Eval (bound I1) looping applySelf (bound IZ)) Bot)

-- | @∀k r v. ¬Eval k r omega v@.
omegaDiverges :: Tactic Thm
omegaDiverges = do
  loops <- selfApplicationLoops
  k <- fresh "k"
  r <- fresh "r"
  v <- fresh "v"
  let run = Eval (free k) (free r) omega (free v)
  evaluation <- assume run
  let contradict leaf = do
        [inner] <- pure (evaluations leaf)
        Eval depth _ _ value <- pure inner.concl
        allE depth loops >>= allE value >>= (`mp` inner)
  symex 1 [] Bot [evaluation] contradict
    >>= impI run
    >>= allI v
    >>= allI r
    >>= allI k

evaluations :: Leaf -> [Thm]
evaluations leaf = [fact | fact <- leaf.facts, Eval{} <- [fact.concl]]
