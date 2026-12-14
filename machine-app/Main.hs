module Main (main) where

import Data.Text qualified as Text
import Data.Text.IO qualified as Text
import System.Environment (getArgs)
import System.Exit (die)
import Text.Read (readMaybe)

import Binary
import Compiler
import Replay (replay)

main :: IO ()
main = getArgs >>= \case
  [file, entry] -> load file entry >>= summary
  ["--table", file, entry] -> load file entry >>= putStrLn . json
  ["--replay", readMaybe -> Just count, readMaybe -> Just limit, file, entry]
    | count > 0 && limit > 0 -> do
        m <- load file entry
        either die (mapM_ print) (replay limit count m)
  _ -> die "usage: px-machine [--table | --replay COUNT LIMIT] FILE STREAM"
  where
    load file entry = do
      src <- Text.readFile file
      either (die . Text.unpack) (pure . assemble) (parseStream file src (Text.pack entry))
    summary m = do
      putStrLn (show (length m.table) <> " states")
      putStrLn ("beep " <> show (slot m.beep))
      putStrLn ("boop " <> show (slot m.boop))

slot :: (Int, Bit) -> [Int]
slot (q, b) = [q, fromEnum b]

json :: Machine -> String
json m =
  "{\"beep\":" <> show (slot m.beep) <> ",\"boop\":" <> show (slot m.boop)
    <> ",\"table\":" <> show [[encode z, encode o] | (z, o) <- m.table] <> "}"
  where
    encode (b, dir, q) = [fromEnum b, if dir == R then 1 else -1, q]
