module Main (main) where

import Data.Text qualified as Text
import Data.Text.IO qualified as Text
import System.Environment (getArgs)
import System.Exit (die)
import Text.Read (readMaybe)

import Binary
import BranchClock qualified
import Climb (climb)
import Clock qualified
import Compiler
import DepthClock qualified
import Matrix qualified
import Regrowth (regrowth)
import Replay (haltTime, replay)

main :: IO ()
main = getArgs >>= \case
  ["--matrix"] -> summary Matrix.machine
  ["--matrix", "--table"] -> putStrLn (json Matrix.machine)
  ["--climb"] -> summary climb
  ["--climb", "--table"] -> putStrLn (json climb)
  ["--clock"] -> summary Clock.machine
  ["--clock", "--table"] -> putStrLn (json Clock.machine)
  ["--depth-clock"] -> summary DepthClock.machine
  ["--depth-clock", "--table"] -> putStrLn (json DepthClock.machine)
  "--branch-clock" : "4" : options -> branch BranchClock.Four options
  "--branch-clock" : "8" : options -> branch BranchClock.Eight options
  "--branch-clock" : options -> branch BranchClock.Eight options
  ["--regrowth"] -> summary regrowth
  ["--regrowth", "--table"] -> putStrLn (json regrowth)
  "--halt" : args -> dispatch Once args
  args -> dispatch Stream args
  where
    branch seed = \case
      [] -> summary (BranchClock.machine seed)
      ["--table"] -> putStrLn (json (BranchClock.machine seed))
      _ -> die branchUsage
    branchUsage = "px-machine --branch-clock [4|8] [--table]"
    dispatch driver args = case args of
      [file, entry] -> load file entry >>= summary
      ["--table", file, entry] -> load file entry >>= putStrLn . json
      ["--replay", readMaybe -> Just count, readMaybe -> Just limit, file, entry]
        | driver == Stream && count > 0 && limit > 0 ->
            load file entry >>= either die (mapM_ print) . replay limit count
      ["--replay", readMaybe -> Just limit, file, entry]
        | driver == Once && limit > 0 ->
            load file entry >>= either die print . haltTime limit
      _ -> die $ unlines
        [ "usage: px-machine [--table | --replay COUNT LIMIT] FILE STREAM"
        , "       px-machine --halt [--table | --replay LIMIT] FILE ENTRY"
        , "       px-machine --regrowth [--table]"
        , "       px-machine --climb [--table]"
        , "       px-machine --clock [--table]"
        , "       " ++ branchUsage
        , "       px-machine --depth-clock [--table]"
        , "       px-machine --matrix [--table]" ]
      where
        load file entry = do
          src <- Text.readFile file
          let prog = parseMachine driver file src (Text.pack entry)
          either (die . Text.unpack) (pure . assemble) prog
    summary m = do
      putStrLn (show (length m.table) <> " states")
      case m.output of
        Halting h -> putStrLn ("halt " <> show (slot h))
        Booping beep boop -> do
          putStrLn ("beep " <> show (slot beep))
          putStrLn ("boop " <> show (slot boop))

slot :: Slot -> [Int]
slot (q, b) = [q, fromEnum b]

json :: Machine -> String
json m = "{" <> marks <> ",\"table\":" <> show [[encode z, encode o] | (z, o) <- m.table] <> "}"
  where
    marks = case m.output of
      Halting h -> "\"halt\":" <> show (slot h)
      Booping beep boop -> "\"beep\":" <> show (slot beep) <> ",\"boop\":" <> show (slot boop)
    encode (b, dir, q) = [fromEnum b, if dir == R then 1 else -1, q]
