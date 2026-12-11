-- | How evaluation depends on the depth it is allowed.
module Theorems.Depth
  ( variableAtAnyDepth
  ) where

import DeBruijn (pattern I1, pattern I2, pattern I3, pattern I4, pattern IZ)

import Kernel.Code
import Kernel.Formula
import Kernel.Thm
import Kernel.Tree
import Tactic
import Tactic.Clause
import Tactic.Eval

-- | @∀n k j r v. Eval k r (Var n) v → Eval j r (Var n) v@: looking up a
-- variable applies nothing. By induction on @n@.
variableAtAnyDepth :: Tactic Thm
variableAtAnyDepth = do
  a <- fresh "a"
  x <- fresh "x"
  y <- fresh "y"
  k <- fresh "k"
  j <- fresh "j"
  r <- fresh "r"
  v <- fresh "v"
  let at depth n = Eval (free depth) (free r) (CVar n) (free v)
      holdsFor n = instantiate n motive
      generalise thm = allI v thm >>= allI r >>= allI j >>= allI k
      -- Case analysis on how the lookup at depth k went; in each case the
      -- same lookup at depth j, given the lookups it rests on at depth j.
      transfer n extra lift = do
        evaluation <- assume (at k n)
        let rebuild leaf = do
              lifted <- traverse (lift leaf) (evaluations leaf)
              Eval depth env code _ <- pure leaf.goal
              evaluate lifted depth env code
        casesOf evaluation (at j n) (\c -> symex 0 [] (at j n) (extra <> c.equations <> c.premises) rebuild)
          >>= impI (at k n)
          >>= generalise
  atomCase <- do
    let atomic = instantiate (free a) notPair
    isAtom <- assume atomic
    transfer (free a) [isAtom] (\_ _ -> failWith "a lookup at an atom rests on no other")
      >>= impI atomic
      >>= allI a
  pairCase <- do
    below <- assume (holdsFor (free y))
    let lift leaf inner = do
          Eval depth env _ value <- pure inner.concl
          adapt leaf below
            >>= allE depth
            >>= allE (free j)
            >>= allE env
            >>= allE value
            >>= (`mp` inner)
    transfer (free x :. free y) [] lift
      >>= impI (holdsFor (free y))
      >>= impI (holdsFor (free x))
      >>= allI y
      >>= allI x
  rule (Induct motive atomCase pairCase)
  where
    motive =
      All "k" . All "j" . All "r" . All "v" $
        Imp
          (Eval (bound I3) (bound I1) (CVar (bound I4)) (bound IZ))
          (Eval (bound I2) (bound I1) (CVar (bound I4)) (bound IZ))
