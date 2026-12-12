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
  , standalone
  , Theorem (..)
  , theorem
  , verdict
  ) where

import Control.Monad (foldM)
import Data.Bifunctor (first)
import Data.List (sort)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as Text
import DeBruijn (idxToInt)

import Kernel.Formula
import Kernel.Thm
import Kernel.Tree

node :: Tree -> [Tree] -> Tree
node name args = list (name : args)

term :: Tm ctx -> Tree
term t = case traverse (const Nothing) t of
  -- Kept as it is, so that a large tree stays shared.
  Just v -> node "Const" [v]
  Nothing -> case t of
    Var (Bound i) -> node "Bound" [numeral (idxToInt i)]
    Var (Free x) -> node "Free" [Atom x]
    l :. r -> node "Pair" [term l, term r]
    Atom a -> node "Const" [Atom a]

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
proof = citing (\name -> node "Cite" [Atom name])

-- | A proof, with a proof that has a name given as the function says.
citing :: (Name -> Tree) -> Proof -> Tree
citing cite (Proof rule) = case fmap (citing cite) rule of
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
  Cited name _ -> cite name

-- | The proofs a proof cites, directly or not, each once under its name
-- and before anything that cites it.
citations :: Proof -> [(Name, Proof)]
citations = reverse . snd . visit (mempty, [])
  where
    visit acc@(seen, _) (Proof rule) = case rule of
      Cited name sub
        | name `Set.member` seen -> acc
        | otherwise ->
            let (seen', done) = visit acc sub
             in (Set.insert name seen', (name, sub) : done)
      _ -> foldl' visit acc rule

-- | A proof as a checker takes it: the proofs it cites, each once under
-- its name and before anything that cites it, and then the proof.
bundle :: Proof -> Tree
bundle p = list [list [Atom name :. proof sub | (name, sub) <- citations p], proof p]

-- | A proof that cites nothing, for a checker given no proofs to cite.
-- Each proof it cites comes once, as in 'bundle', as the proof of a
-- hypothesis that is discharged around all that comes after it, and is
-- assumed where it was cited. What each proves is found by checking it
-- again, once, and it must rest on no hypotheses; a proof that is itself
-- named is taken as its proof.
--
-- > ImpE (ImpI p1 (ImpE (ImpI p2 (.. d ..)) d2)) d1
standalone :: Proof -> Either Error Tree
standalone whole = do
  proved <- foldM (\done (name, sub) -> (\s -> Map.insert name s done) <$> found done sub) mempty cited
  let statements = Map.map (formula . (.concl)) proved
      assumed = Map.map (\p -> node "Assume" [p]) statements
      encoded = citing (assumed Map.!)
      around (name, sub) rest = node "ImpE" [node "ImpI" [statements Map.! name, rest], encoded sub]
  pure (foldr around (encoded inner) cited)
  where
    inner = case whole of
      Proof (Cited _ sub) -> sub
      _ -> whole
    cited = citations inner
    found done sub =
      replay done sub >>= \s ->
        if null s.hyps then Right s else Left (Error "Cite: a cited proof rests on hypotheses" (Set.toList s.hyps))
    replay done (Proof rule) = case rule of
      Cited name _ -> Right (done Map.! name)
      _ -> traverse (replay done) rule >>= step

-- | A theorem as trees: its proof, citing nothing, or what kept it from
-- being made one, and its statement.
data Theorem = Theorem
  { proof :: Either Text Tree
  , statement :: Tree
  }

-- | The trees are made when they are first asked for.
theorem :: Thm -> Theorem
theorem thm = Theorem (first (\(Error rule _) -> rule) (standalone thm.proof)) (formula thm.concl)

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
