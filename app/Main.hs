module Main (main) where

import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text.IO qualified as Text
import Prettyprinter (indent, pretty, vsep)
import System.Environment (getArgs)
import System.Exit (die)
import System.IO (stderr)

import Kernel.Thm (Thm)
import Pretty qualified
import Surface.Compile (load)
import Surface.Parser (parseProgram)
import Tactic (Tactic, failure, runTactic)
import Theorems.Depth (variableAtAnyDepth)
import Theorems.Divergence (omegaDiverges, selfApplicationLoops)
import Theorems.Halting (halting)

-- | Steps allowed to each definition.
budget :: Int
budget = 10000000

theorems :: [(Text, Tactic Thm)]
theorems =
  [ ("a variable evaluates the same at every depth", variableAtAnyDepth)
  , ("self-application loops", selfApplicationLoops)
  , ("omega diverges", omegaDiverges)
  , ("halting is undecidable", halting)
  ]

main :: IO ()
main =
  getArgs >>= \case
    ["--theorems"] -> mapM_ prove theorems
    [file] -> do
      source <- Text.readFile file
      globals <- orDie (parseProgram file source >>= load budget)
      case Map.lookup "main" globals of
        Just value -> Text.putStrLn (Pretty.render (Pretty.tree value))
        Nothing -> die (file <> ": no definition of main")
    _ -> die "usage: prover-exp FILE | prover-exp --theorems"

prove :: (Text, Tactic Thm) -> IO ()
prove (name, tactic) = case runTactic tactic of
  Right thm -> put (vsep [pretty name, indent 2 (Pretty.formula thm.concl)])
  Left e -> put (vsep [pretty name <> ": not proved", indent 2 (failure e)]) >> die "failed"
  where
    put = Text.putStrLn . Pretty.render

orDie :: Either Text a -> IO a
orDie = either (\e -> Text.hPutStrLn stderr e >> die "failed") pure
