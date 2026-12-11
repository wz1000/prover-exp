-- | Reasoning about a predicate by its clauses in "Kernel.Definition".
module Tactic.Clause
  ( byClause
  , inject
  , Case (..)
  , casesOf
  , overClauses
  ) where

import Control.Monad (foldM)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as Text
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
  -- The clause as a rule, from its premises to the predicate: the same
  -- whatever the values, so proved once.
  byRule <- remembered (Text.pack (show predicate) <> " by " <> name) $ do
    let own = map ("$" <>) c.vars
        value = Map.fromList (zip c.vars (map free own))
        at t =
          t >>= \case
            Bound i -> absurdIdx i
            Free x -> Map.findWithDefault (free x) x value
        args = map at c.args
        meaning = unfold predicate args
        body = open (map free own) (pick position (length table) meaning)
        wanted = drop (length args) (parts (length args + length c.premises) body)
    assumed <- traverse assume wanted
    equations <- traverse refl args
    unfolded <-
      inject position (length table) meaning $ \disjunct ->
        conj (equations <> assumed) >>= exI disjunct (map free own)
    folded <- rule (Fold predicate args unfolded)
    discharged <- foldM (flip impI) folded (reverse wanted)
    foldM (flip allI) discharged (reverse own)
  foldM (flip allE) byRule values >>= \instance' -> foldM mp instance' premises
  where
    pick :: Int -> Int -> Fm0 -> Fm0
    pick i n p = case p of
      Or first rest
        | n > 1 -> if i == 0 then first else pick (i - 1) (n - 1) rest
      _ -> p
    open ts p = case (ts, p) of
      (t : rest, Ex _ q) -> open rest (instantiate t q)
      _ -> p
    parts :: Int -> Fm0 -> [Fm0]
    parts n p = case p of
      And first rest | n > 1 -> first : parts (n - 1) rest
      _ -> [p]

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
