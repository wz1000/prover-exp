-- | Formulas and proofs as trees, for programs of the language to work on.
--
-- > term    ::= Const v | Pair l r | Bound i | Free x
-- > formula ::= Equal s t | Atomic p ts | Bot
-- >           | And p q | Or p q | Imp p q | All p | Ex p
--
-- A term without variables is @Const@ of the tree it stands for, so a
-- @Pair@ has a variable somewhere in it. A bound variable is the number
-- of binders between it and its own. A proof is a rule of "Kernel.Thm"
-- with its arguments in order, hints left out, and for a proof that has
-- a name the name alone.
module Encode
  ( term
  , formula
  , proof
  , bundle
  , verdict
  ) where

import Data.List (sort)
import Data.Set qualified as Set
import Data.Text qualified as Text
import DeBruijn (idxToInt)

import Kernel.Formula
import Kernel.Thm
import Kernel.Tree

node :: Tree -> [Tree] -> Tree
node name args = list (name : args)

term :: Tm ctx -> Tree
term = either constant id . go
  where
    -- A tree, if the term has no variables.
    go :: Tm ctx -> Either Tree Tree
    go = \case
      Atom a -> Left (Atom a)
      Var (Bound i) -> Right (node "Bound" [numeral (idxToInt i)])
      Var (Free x) -> Right (node "Free" [Atom x])
      l :. r -> case (go l, go r) of
        (Left a, Left b) -> Left (a :. b)
        (a, b) -> Right (node "Pair" [either constant id a, either constant id b])
    constant v = node "Const" [v]

predicate :: Pred -> Tree
predicate = \case
  Evaluates -> "Evaluates"
  SameType n -> node "SameType" [numeral n]
  SameMember n -> node "SameMember" [numeral n]

formula :: Fm ctx -> Tree
formula = \case
  Equal s t -> node "Equal" [term s, term t]
  Atomic p ts -> node "Atomic" [predicate p, list (map term ts)]
  Bot -> "Bot"
  And p q -> node "And" [formula p, formula q]
  Or p q -> node "Or" [formula p, formula q]
  Imp p q -> node "Imp" [formula p, formula q]
  All _ p -> node "All" [formula p]
  Ex _ p -> node "Ex" [formula p]

proof :: Proof -> Tree
proof (Proof rule) = case fmap proof rule of
  Assume p -> node "Assume" [formula p]
  ImpI p d -> node "ImpI" [formula p, d]
  ImpE d e -> node "ImpE" [d, e]
  AndI d e -> node "AndI" [d, e]
  AndE1 d -> node "AndE1" [d]
  AndE2 d -> node "AndE2" [d]
  OrI1 d q -> node "OrI1" [d, formula q]
  OrI2 p d -> node "OrI2" [formula p, d]
  OrE d e f -> node "OrE" [d, e, f]
  BotE p d -> node "BotE" [formula p, d]
  AllI x d -> node "AllI" [Atom x, d]
  AllE t d -> node "AllE" [term t, d]
  ExI _ q t d -> node "ExI" [formula q, term t, d]
  ExE x d e -> node "ExE" [Atom x, d, e]
  Refl t -> node "Refl" [term t]
  Subst motive d e -> node "Subst" [formula motive, d, e]
  PairInj1 d -> node "PairInj1" [d]
  PairInj2 d -> node "PairInj2" [d]
  Clash d -> node "Clash" [d]
  EqDec s t -> node "EqDec" [term s, term t]
  Induct motive d e -> node "Induct" [formula motive, d, e]
  Fold p args d -> node "Fold" [predicate p, list (map term args), d]
  Unfold d -> node "Unfold" [d]
  EvalRun budget env code -> node "EvalRun" [count budget, env, code]
  Cited name _ -> node "Cite" [Atom name]

-- | A proof as a checker takes it: the proofs it cites, each once under
-- its name and before anything that cites it, and then the proof.
bundle :: Proof -> Tree
bundle p = list [list (reverse (snd (visit (mempty, []) p))), proof p]
  where
    visit acc@(seen, _) (Proof rule) = case rule of
      Cited name sub
        | name `Set.member` seen -> acc
        | otherwise ->
            let (seen', done) = visit acc sub
             in (Set.insert name seen', (Atom name :. proof sub) : done)
      _ -> foldl' visit acc rule

-- | What checking a proof came to: @Proved hyps concl@ with the
-- hypotheses sorted as trees, or @Refused rule@.
verdict :: Either Error Sequent -> Tree
verdict = \case
  Right s -> node "Proved" [list (sort (map formula (Set.toList s.hyps))), formula s.concl]
  Left (Error rule _) -> node "Refused" [Atom (Text.takeWhile (/= ':') rule)]

-- | A number in binary, lowest bit first. Nothing below zero.
count :: Int -> Tree
count n
  | n <= 0 = Nil
  | otherwise = (if odd n then "I" else "O") :. count (n `div` 2)
