-- | The Agda transcription of the kernel says what the kernel says.
--
-- @agda/Agreement.agda@ states, of predicates unfolded and of runs of
-- the evaluator, that the Agda definitions compute what is written
-- there, which Agda checks. Here it is checked that what is written
-- there is what the kernel computes.
module AgdaSpec (tests) where

import Data.Either (isRight)
import Data.List (find)
import Data.Maybe (isJust)
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Text.IO.Utf8 qualified as Utf8
import DeBruijn (idxToInt)
import System.Environment (lookupEnv)
import Test.Tasty (TestTree)
import Test.Tasty.HUnit (assertBool, testCase)

import Kernel.Code
import Kernel.Definition (unfold)
import Kernel.Eval (eval)
import Kernel.Formula
import Kernel.Tree

path :: FilePath
path = "agda/Agreement.agda"

-- | With @ACCEPT@ set, the file is written instead.
tests :: TestTree
tests = testCase "the Agda transcription is held to the kernel" $ do
  accept <- lookupEnv "ACCEPT"
  if isJust accept
    then Utf8.writeFile path agreement
    else do
      written <- Utf8.readFile path
      assertBool
        (path <> " is not what the kernel computes; run the tests with ACCEPT set to write it")
        (written == agreement)

agreement :: Text
agreement = Text.unlines (header <> concatMap unfolding unfoldings <> concatMap run runs)

header :: [Text]
header =
  [ "{-# OPTIONS --safe #-}"
  , ""
  , "-- The definitions here, held to the kernel's."
  , "--"
  , "-- This file is written by the kernel's tests (test/AgdaSpec.hs), which"
  , "-- fail if it is not what they would write. Each statement is of what"
  , "-- the kernel computes: a predicate unfolded at some arguments, or what"
  , "-- the evaluator returns with just enough steps and with one too few."
  , "-- That the definitions here compute the same is what is checked."
  , "module Agreement where"
  , ""
  , "open import Data.Fin using (Fin)"
  , "open import Data.Fin.Patterns"
  , "open import Data.List using ([]; _∷_)"
  , "open import Data.Maybe using (just; nothing)"
  , "open import Data.Nat using (ℕ)"
  , "open import Data.Product using (_,_)"
  , "open import Data.String using (String)"
  , "open import Relation.Binary.PropositionalEquality using (_≡_; refl)"
  , ""
  , "open import Definition"
  , "open import Evaluator"
  , "open import Names"
  , "open import Syntax"
  , ""
  , "private"
  , "  variable"
  , "    n : ℕ"
  , ""
  , "  ` : String → Tm n"
  , "  ` x = var (free (named x))"
  , ""
  , "  # : Fin n → Tm n"
  , "  # i = var (bound i)"
  , ""
  ]

-- | The arguments are named as the variables of clauses are, and are of
-- the shapes the clauses match, so that nothing is left out by chance.
unfoldings :: [(Pred, [Tm0])]
unfoldings =
  [ (Evaluates, [free "k", free "u" :. free "r", CApp (free "f") "A", free "v"])
  , (SameType 0, [TPi (free "d") (free "f"), free "t'"])
  , (SameType 2, [free "a", free "b"])
  , (SameMember 0, [free "c", free "a" :. free "a'", free "w"])
  , (SameMember 2, [TUniverse (numeral 1), free "x", free "y"])
  ]

unfolding :: (Pred, [Tm0]) -> [Text]
unfolding (p, args) =
  ["_ :", "  unfold " <> predicate p <> " " <> listed (map term args), "    ≡"]
    <> formula 3 (unfold p args)
    <> ["_ = refl", ""]

runs :: [(Tree, Tree)]
runs =
  [ (Nil, CQuote "A")
  , (Nil, CPair (CQuote "A") (CQuote "B"))
  , (Nil, CApp identity (CQuote "A"))
  , (Nil, CPair (CApp identity (CQuote "A")) (CApp identity (CQuote "B")))
  , ("A" :. "B" :. Nil, CLam (CPair (var 1) (CQuote Nil)) (var 0))
  , (Nil, CApp (CApp (lam (CLam (CPair (var 0) (CQuote Nil)) (var 1))) (CQuote "A")) (CQuote "B"))
  , (Nil, CLet (CQuote "A") (CPair (var 0) (var 0)))
  , (Nil, CSplit (CQuote ("A" :. "B")) (CPair (var 1) (var 0)) (CQuote "No"))
  , (Nil, CSplit (CQuote "A") (var 0) (CQuote "No"))
  , (Nil, CEq identity identity (CQuote "Same") (CQuote "Different"))
  , (Nil, CEq identity selfApply (CQuote "Same") (CQuote "Different"))
  , (Nil, CSplit identity (var 0) (CQuote "No"))
  , (Nil, CApp selfApply selfApply)
  , (Nil, CApp (CQuote "A") (CQuote "B"))
  , (Nil, var 0)
  , (Nil, "A")
  ]
  where
    var = CVar . numeral
    lam = CLam (CQuote Nil)
    identity = lam (var 0)
    selfApply = lam (CApp (var 0) (var 0))

-- | With the fewest steps that give a value, and with one fewer; or, of
-- what gives none, with some.
run :: (Tree, Tree) -> [Text]
run (env, code) = case find (isRight . outcome) [0 .. 60] of
  Just least -> concatMap stated [budget | budget <- [least - 1, least], budget >= 0]
  Nothing -> stated 60
  where
    outcome budget = eval budget env code
    stated budget =
      [ "_ : eval " <> shown budget <> " " <> tree env <> " " <> tree code <> " ≡ " <> result (outcome budget)
      , "_ = refl"
      , ""
      ]
    result = \case
      Right (v, depth) -> "just (" <> term (embed v :: Tm0) <> " , " <> shown depth <> ")"
      Left _ -> "nothing"
    tree t = "(" <> term (embed t :: Tm0) <> ")"

formula :: Int -> Fm ctx -> [Text]
formula depth = \case
  Equal s t -> leaf ("(Equal (" <> term s <> ") (" <> term t <> "))")
  Atomic p ts -> leaf ("(Atomic " <> predicate p <> " " <> listed (map term ts) <> ")")
  Bot -> leaf "Bot"
  And p q -> node "And" [formula (depth + 1) p, formula (depth + 1) q]
  Or p q -> node "Or" [formula (depth + 1) p, formula (depth + 1) q]
  Imp p q -> node "Imp" [formula (depth + 1) p, formula (depth + 1) q]
  All _ p -> node "All" [formula (depth + 1) p]
  Ex _ p -> node "Ex" [formula (depth + 1) p]
  where
    pad = Text.replicate (2 * depth) " "
    leaf text = [pad <> text]
    node name parts = shut ((pad <> "(" <> name) : concat parts)
    shut ls = init ls <> [last ls <> ")"]

predicate :: Pred -> Text
predicate = \case
  Evaluates -> "Evaluates"
  SameType level -> "(SameType " <> shown level <> ")"
  SameMember level -> "(SameMember " <> shown level <> ")"

listed :: [Text] -> Text
listed ts = "(" <> Text.intercalate " ∷ " (ts <> ["[]"]) <> ")"

-- | A pair on the left of a pair is in brackets; the rest associate to
-- the right, as they are written.
term :: Tm ctx -> Text
term t = Text.intercalate " ∙ " (map part (spine t))
  where
    spine = \case
      l :. r -> l : spine r
      leaf -> [leaf]
    part = \case
      Atom a -> "atom " <> shown a
      Var (Free x) -> "` " <> shown x
      Var (Bound i) -> "# " <> shown (idxToInt i) <> "F"
      pair -> "(" <> term pair <> ")"

shown :: Show a => a -> Text
shown = Text.pack . show
