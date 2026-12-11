-- | Reasoning about a predicate by its clauses in "Kernel.Definition".
module Tactic.Clause
  ( byClause
  , inject
  , Case (..)
  , casesOf
  , overClauses
  ) where

import Data.Map.Strict qualified as Map
import Data.Text (Text)
import DeBruijn (absurdIdx)

import Kernel.Definition
import Kernel.Formula
import Kernel.Thm
import Tactic

-- | Conclude a predicate by the named clause, given values for its
-- variables in order and proofs of its premises.
byClause :: Pred -> Text -> [Tm0] -> [Thm] -> Tactic Thm
byClause predicate name values premises = do
  let table = clauses predicate
  (position, c) <- case filter ((== name) . (.name) . snd) (zip [0 ..] table) of
    [found] -> pure found
    _ -> failWith ("no clause " <> name)
  if length values == length c.vars
    then pure ()
    else failWith ("wrong number of variables for clause " <> name)
  let value = Map.fromList (zip c.vars values)
      at t =
        t >>= \case
          Bound i -> absurdIdx i
          Free x -> Map.findWithDefault (free x) x value
      args = map at c.args
  unfolded <- inject position (length table) (unfold predicate args) $ \disjunct -> do
    equations <- traverse refl args
    conj (equations <> premises) >>= exI disjunct values
  rule (Fold predicate args unfolded)

-- | Prove a right-nested disjunction of @n@ parts from its @i@th.
inject :: Int -> Int -> Fm0 -> (Fm0 -> Tactic Thm) -> Tactic Thm
inject i n target prove = case target of
  _ | n == 1 -> prove target
  Or p q
    | i == 0 -> prove p >>= \thm -> rule (OrI1 thm q)
    | otherwise -> inject (i - 1) (n - 1) q prove >>= rule . OrI2 p
  _ -> failWith "inject: not a disjunction"

-- | One way a predicate can have come to hold.
data Case = Case
  { clause :: Text
  , values :: [Tm0]
  -- ^ Fresh variables standing for the clause's own, in its order.
  , premises :: [Thm]
  , equations :: [Thm]
  -- ^ Between the arguments of the predicate and the clause's patterns.
  }

-- | Reason by cases on the clause that made a predicate hold. Clauses
-- whose patterns cannot match are dismissed.
casesOf :: Thm -> Fm0 -> (Case -> Tactic Thm) -> Tactic Thm
casesOf fact goal use = case fact.concl of
  Atomic predicate _ -> rule (Unfold fact) >>= overClauses (arity predicate) (clauses predicate) goal use
  _ -> failWith "casesOf: not a defined predicate"

-- | The same, of the disjunction of some clauses of a predicate with so
-- many arguments.
overClauses :: Int -> [Clause] -> Fm0 -> (Case -> Tactic Thm) -> Thm -> Tactic Thm
overClauses n cs goal use disjunction = case cs of
  [] -> failWith "casesOf: no clauses"
  [c] -> one c disjunction
  c : rest -> orE disjunction (one c) (overClauses n rest goal use)
  where
    one c disjunct =
      exEs (length c.vars) disjunct $ \values body -> do
        parts <- conjuncts (n + length c.premises) body
        let (patterns, premises) = splitAt n parts
        decomposeAll patterns >>= \case
          Refuted bot -> exFalso goal bot
          Equations equations -> use (Case c.name values premises equations)
