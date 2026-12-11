module Main (main) where

import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text.IO qualified as Text
import Prettyprinter (indent, pretty, vsep)
import System.Environment (getArgs)
import System.Exit (die)
import System.IO (stderr)

import Pretty qualified
import Script.Load (Loaded (..), load)
import Script.Run (Context (..))
import Surface.Parser (parseProgram)

-- | Steps allowed to each definition.
budget :: Int
budget = 10000000

-- | Check a file: state each theorem it proves, then show @main@ if it
-- defines one.
main :: IO ()
main =
  getArgs >>= \case
    [file] -> do
      source <- Text.readFile file
      loaded <- orDie (parseProgram file source >>= load budget)
      mapM_ stated (reverse loaded.proved)
      mapM_ (put . Pretty.tree) (Map.lookup "main" loaded.context.globals)
    _ -> die "usage: prover-exp FILE"
  where
    put = Text.putStrLn . Pretty.render
    stated (name, thm) = put (vsep [pretty name, indent 2 (Pretty.formula thm.concl)])

orDie :: Either Text a -> IO a
orDie = either (\e -> Text.hPutStrLn stderr e >> die "failed") pure
