-- | Finding what the unknowns of a formula must be for it to be another.
--
-- An unknown is a free variable whose name begins with a question mark.
module Script.Match
  ( Found
  , isUnknown
  , unknowns
  , match
  , matchTerm
  , fill
  , fillTerm
  ) where

import Control.Monad (foldM)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text qualified as Text

import Kernel.Formula
import Kernel.Tree
import Tactic (strengthen)

-- | What unknowns have been found to be.
type Found = Map Name Tm0

isUnknown :: Name -> Bool
isUnknown = Text.isPrefixOf "?"

unknowns :: Fm ctx -> Set Name
unknowns = Set.filter isUnknown . freeVars

matchTerm :: Tm ctx -> Tm ctx -> Found -> Maybe Found
matchTerm shape actual found = case (shape, actual) of
  (Var (Free m), _) | isUnknown m -> do
    t <- strengthen actual
    case Map.lookup m found of
      Nothing -> Just (Map.insert m t found)
      Just t' | t' == t -> Just found
      Just _ -> Nothing
  (Var v, Var w) | v == w -> Just found
  (Symbol a, Symbol b) | a == b -> Just found
  (l :. r, l' :. r') -> matchTerm l l' found >>= matchTerm r r'
  _ -> Nothing

match :: Fm ctx -> Fm ctx -> Found -> Maybe Found
match shape actual found = case (shape, actual) of
  (Equal a b, Equal c d) -> matchTerm a c found >>= matchTerm b d
  (Atomic p as, Atomic q bs)
    | p == q && length as == length bs ->
        foldM (\f (a, b) -> matchTerm a b f) found (zip as bs)
  (Bot, Bot) -> Just found
  (And a b, And c d) -> match a c found >>= match b d
  (Or a b, Or c d) -> match a c found >>= match b d
  (Imp a b, Imp c d) -> match a c found >>= match b d
  (All _ a, All _ b) -> match a b found
  (Ex _ a, Ex _ b) -> match a b found
  _ -> Nothing

fillTerm :: Found -> Tm ctx -> Tm ctx
fillTerm found t =
  t >>= \case
    Free m | Just value <- Map.lookup m found -> closed value
    v -> Var v

fill :: Found -> Fm ctx -> Fm ctx
fill found = subst $ \case
  Free m | Just value <- Map.lookup m found -> closed value
  v -> Var v
