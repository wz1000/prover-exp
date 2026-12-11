module Main (main) where

import Control.Exception (IOException, try)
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

-- | Steps allowed to each definition.
budget :: Int
budget = 10000000

-- | Check a file and what it imports: state each theorem the file itself
-- proves, then show @main@ if it defines one.
main :: IO ()
main =
  getArgs >>= \case
    [file] ->
      load textOf budget file >>= \case
        Left e -> Text.hPutStrLn stderr e >> die "failed"
        Right loaded -> do
          mapM_ stated (reverse loaded.proved)
          mapM_ (put . Pretty.tree) (Map.lookup "main" loaded.context.globals)
    _ -> die "usage: prover-exp FILE"
  where
    put = Text.putStrLn . Pretty.render
    stated (name, thm) = put (vsep [pretty name, indent 2 (Pretty.formula thm.concl)])

textOf :: FilePath -> IO (Maybe Text)
textOf path = either (\e -> const Nothing (e :: IOException)) Just <$> try (Text.readFile path)
