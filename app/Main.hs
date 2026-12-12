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
import Script.Load (Loaded (..), loadAt)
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
-- function @check@ of the file CHECKER makes of its proof.
main :: IO ()
main =
  getArgs >>= \case
    "--statements" : rest -> go True rest
    rest -> go False rest
  where
    go full = \case
      [file] -> () <$ run full (\_ _ -> pure ()) Nothing file
      ["--at", level, file] | [(n, "")] <- reads level -> () <$ run full (\_ _ -> pure ()) (Just n) file
      ["--recheck", checker, file] -> do
        self <- checked Nothing checker
        case Map.lookup "check" self.context.globals of
          Nothing -> die (checker <> " does not define check")
          Just check -> do
            proofs <- run full (again check) Nothing file
            putStrLn (show proofs <> " proofs checked again by " <> checker)
      _ -> die "usage: prover-exp [--statements] [--at LEVEL | --recheck CHECKER] FILE"

checked :: Maybe Int -> FilePath -> IO Loaded
checked level file =
  loadAt textOf budget level file >>= either (\e -> Text.hPutStrLn stderr e >> die "failed") pure

-- | The number of theorems named. A statement shows the functions the
-- file defines by their names, and other large trees by marks.
run :: Bool -> (Text -> Thm -> IO ()) -> Maybe Int -> FilePath -> IO Int
run full also level file = do
  loaded <- checked level file
  let shown = displayFormula loaded.context
  forM_ (reverse loaded.proved) $ \(name, thm) -> do
    put (if full then vsep [pretty name, indent 2 (shown thm.concl)] else pretty name)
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
