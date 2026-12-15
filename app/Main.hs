module Main (main) where

import Control.Applicative ((<|>))
import Control.Exception (IOException, try)
import Control.Monad (forM_)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Text.IO qualified as Text
import Prettyprinter (indent, pretty, vsep)
import System.Environment (getArgs)
import System.Exit (die)
import System.IO (stderr)

import Encode qualified
import Kernel.Eval (Stop (..))
import Kernel.Thm (Logic (..), Sequent (..), Thm, defaultLogic, share)
import Kernel.Tree
import Pretty qualified
import Recheck (answer)
import Script.Load (Loaded (..), loadAtWith)
import Script.Run (Context (..), displayFormula)

-- | Steps allowed to each definition.
budget :: Int
budget = 10000000

-- | Check a file and what it imports: name each theorem the file itself
-- proves, then show @main@ if it defines one.
--
-- With @--statements@, each theorem is stated in full under its name.
--
-- With @--at LEVEL@, the file is checked at that level, if it is written
-- for one, and its theorems are those of it there.
--
-- With @--recheck CHECKER@, each of those theorems must also be what the
-- selected checker (@checkBase@ or @checkMarkov@, falling back to @check@)
-- makes of its proof.
main :: IO ()
main = getArgs >>= go defaultLogic False
  where
    go logic full = \case
      "--markov" : rest -> go WithMarkov full rest
      "--no-markov" : rest -> go Base full rest
      "--statements" : rest -> go logic True rest
      [file] -> () <$ run logic full (\_ _ -> pure ()) Nothing file
      ["--at", level, file] | [(n, "")] <- reads level -> () <$ run logic full (\_ _ -> pure ()) (Just n) file
      [flag, checker, file] | flag == "--recheck" || flag == "--recheck-numbered" -> do
        self <- checked logic Nothing checker
        let numbered = flag == "--recheck-numbered"
            suffix = case logic of
              Base -> "Base"
              WithMarkov -> "Markov"
            entry = (if numbered then "checkNumbered" else "check") <> suffix
            lookupEntry key = Map.lookup key self.context.globals
            fallback = if numbered then Nothing else lookupEntry "check"
        case lookupEntry entry <|> fallback of
          Nothing -> die (checker <> " does not define " <> Text.unpack entry)
          Just check -> do
            proofs <- run logic full (again numbered check) Nothing file
            putStrLn (show proofs <> " proofs checked again by " <> checker)
      _ -> die "usage: prover-exp [--markov | --no-markov] [--statements] [--at LEVEL | --recheck CHECKER | --recheck-numbered CHECKER] FILE"

checked :: Logic -> Maybe Int -> FilePath -> IO Loaded
checked logic level file =
  loadAtWith logic textOf budget level file >>= either (\e -> Text.hPutStrLn stderr e >> die "failed") pure

-- | The number of theorems named. A statement shows the functions the
-- file defines by their names, and other large trees by marks.
run :: Logic -> Bool -> (Text -> Thm -> IO ()) -> Maybe Int -> FilePath -> IO Int
run logic full also level file = do
  loaded <- checked logic level file
  let !mainValue = Map.lookup "main" loaded.context.globals
      !count = length loaded.proved
      !shown = if full then Just (displayFormula loaded.context) else Nothing
  forM_ (reverse loaded.proved) $ \(name, thm) -> do
    let title = if thm.requires == WithMarkov then name <> " [MarkovNil]" else name
    put $ case shown of
      Nothing -> pretty name
      Just display -> vsep [pretty title, indent 2 (display thm.concl)]
    also name thm
  mapM_ (put . Pretty.tree) mainValue
  pure count
  where
    put = Text.putStrLn . Pretty.render

-- | Fail unless a checker written in the language proves the theorem too.
again :: Bool -> Tree -> Text -> Thm -> IO ()
again numbered check name thm = case answer maxBound check tree of
  Right actual | Just actual == expected -> pure ()
  Right (unlist -> Just ["Refused", Atom rule]) -> complain ("refuses " <> rule)
  Right _ -> complain "proves something else"
  Left Stuck -> complain "got stuck"
  Left Exhausted -> complain "ran out of steps"
  where
    outcome = Right (Sequent thm.hyps thm.concl)
    (tree, expected)
      | numbered =
          let (input, indices) = Encode.numberedBundle (share thm.proof)
           in (input, Encode.numberedVerdict indices outcome)
      | otherwise = (Encode.bundle thm.proof, Just (Encode.verdict outcome))
    complain what = die (Text.unpack (name <> ": the checker " <> what))

textOf :: FilePath -> IO (Maybe Text)
textOf path = either (\e -> const Nothing (e :: IOException)) Just <$> try (Text.readFile path)
