module Main (main) where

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
import Kernel.Thm (Sequent (..), Thm)
import Kernel.Tree
import Pretty qualified
import Recheck (recheck)
import Script.Load (Loaded (..), load)
import Script.Run (Context (..))

-- | Steps allowed to each definition.
budget :: Int
budget = 10000000

-- | Check a file and what it imports: state each theorem the file itself
-- proves, then show @main@ if it defines one.
--
-- With @--recheck CHECKER@, each of those theorems must also be what the
-- function @check@ of the file CHECKER makes of its proof.
main :: IO ()
main =
  getArgs >>= \case
    [file] -> () <$ run (\_ _ -> pure ()) file
    ["--recheck", checker, file] -> do
      self <- checked checker
      case Map.lookup "check" self.context.globals of
        Nothing -> die (checker <> " does not define check")
        Just check -> do
          proofs <- run (again check) file
          putStrLn (show proofs <> " proofs checked again by " <> checker)
    _ -> die "usage: prover-exp [--recheck CHECKER] FILE"

checked :: FilePath -> IO Loaded
checked file = load textOf budget file >>= either (\e -> Text.hPutStrLn stderr e >> die "failed") pure

-- | The number of theorems stated.
run :: (Text -> Thm -> IO ()) -> FilePath -> IO Int
run also file = do
  loaded <- checked file
  forM_ (reverse loaded.proved) $ \(name, thm) -> do
    put (vsep [pretty name, indent 2 (Pretty.formula thm.concl)])
    also name thm
  mapM_ (put . Pretty.tree) (Map.lookup "main" loaded.context.globals)
  pure (length loaded.proved)
  where
    put = Text.putStrLn . Pretty.render

-- | Fail unless a checker written in the language proves the theorem too.
again :: Tree -> Text -> Thm -> IO ()
again check name thm = case recheck maxBound check thm.proof of
  Right answer | answer == Encode.verdict (Right (Sequent thm.hyps thm.concl)) -> pure ()
  Right (unlist -> Just ["Refused", Atom rule]) -> complain ("refuses " <> rule)
  Right _ -> complain "proves something else"
  Left Stuck -> complain "got stuck"
  Left Exhausted -> complain "ran out of steps"
  where
    complain what = die (Text.unpack (name <> ": the checker " <> what))

textOf :: FilePath -> IO (Maybe Text)
textOf path = either (\e -> const Nothing (e :: IOException)) Just <$> try (Text.readFile path)
