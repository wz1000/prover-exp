module Main (main) where

import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text.IO qualified as Text
import System.Environment (getArgs)
import System.Exit (die)
import System.IO (stderr)

import Pretty qualified
import Surface.Compile (load)
import Surface.Parser (parseProgram)

-- | Steps allowed to each definition.
budget :: Int
budget = 10000000

main :: IO ()
main =
  getArgs >>= \case
    [file] -> do
      source <- Text.readFile file
      globals <- orDie (parseProgram file source >>= load budget)
      case Map.lookup "main" globals of
        Just value -> Text.putStrLn (Pretty.render (Pretty.tree value))
        Nothing -> die (file <> ": no definition of main")
    _ -> die "usage: prover-exp FILE"

orDie :: Either Text a -> IO a
orDie = either (\e -> Text.hPutStrLn stderr e >> die "failed") pure
