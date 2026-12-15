module Main where

import BeaverTable
import Control.Monad (forM_, guard, unless)
import Data.IntSet qualified as Tape
import Data.List (maximumBy, subsequences)
import Data.Map.Strict qualified as Map
import Data.Maybe (mapMaybe)
import Data.Ord (comparing)
import Data.Set qualified as Set
import System.Environment (getArgs)

-- Forget the trailing cell and admit both values of the new neighbour.
windows :: Table -> Map.Map Slot [Config]
windows old = Map.fromListWith (++) [(slot w, [w]) | w <- Set.toList (go Set.empty [blank])]
  where
    go seen [] = seen
    go seen (w : todo)
      | Set.member w seen = go seen todo
      | otherwise = go (Set.insert w seen) (next ++ todo)
      where
        (q, d, t) = step old w
        u = Tape.filter ((<= 1) . abs) (Tape.mapMonotonic (subtract d) t)
        next = [(q, 0, v) | q /= 'Z', v <- [u, Tape.insert d u]]

-- An intermediate step may only read cells for which the window has evidence.
duration :: Table -> Config -> Config -> Maybe Int
duration new start@(_, origin, _) target = go 0 start
  where
    go k c@(q, i, _)
      | k > 0 && c == target = Just k
      | k == 9 || abs (i - origin) > 1 || q == 'Z' = Nothing
      | otherwise = go (k + 1) (step new c)

prefix :: Int
prefix = 4096

visits :: Table -> Map.Map Slot Int
visits old = Map.fromListWith (+)
  [(slot c, 1) | c <- take prefix (takeWhile (\(q, _, _) -> q /= 'Z') (iterate (step old) blank))]

-- A lower bound on the extra steps, credited only to visits in the prefix.
certify :: Table -> Table -> Maybe Int
certify old = check
  where
    ws = windows old
    counts = visits old
    check new = do
      guard (Map.keysSet new == Map.keysSet old)
      gains <- traverse (gain new) (Map.keys (Map.differenceWith changed new old))
      guard (sum gains > 0)
      pure (sum gains)
    changed a b | a == b = Nothing
                | otherwise = Just a
    gain new s = do
      n <- Map.lookup s counts
      contexts <- Map.lookup s ws
      times <- traverse (\w -> duration new w (step old w)) contexts
      pure (n * (minimum times - 1))

search :: Table -> Table
search old = snd (maximumBy (comparing fst) (mapMaybe combine (subsequences singles)))
  where
    check = certify old
    singles = [(s, e) | s <- Map.keys (visits old), q <- take (Map.size old `div` 2) names,
                        b <- [False, True], d <- [-1, 1], let e = (q, b, d),
                        Just _ <- [check (Map.insert s e old)]]
    combine es = do
      let changes = Map.fromList es
          new = Map.union changes old
      guard (length es == Map.size changes)
      g <- check new
      pure (g, new)

replay :: Table -> Table -> Int
replay old new = go prefix blank 0
  where
    go 0 _ extra = extra
    go k c extra
      | Just t <- duration new c next = go (k - 1) next $! extra + t - 1
      | otherwise = error ("failed to rejoin at " ++ show (prefix - k))
      where next = step old c

main :: IO ()
main = do
  refs <- tables "references.tsv"
  args <- getArgs
  case args of
    ["--search"] -> forM_ refs $ \(n, old) -> putStrLn (show n ++ "\t" ++ render (search old))
    [] -> do
      candidates <- tables "candidates.tsv"
      unless (not (null refs) && map fst refs == map fst candidates) (fail "mismatched tables")
      case lookup 25 refs of
        Just m -> do
          let loop = Map.insert ('T', True) ('M', False, 1) (Map.insert ('O', False) ('P', True, 1) m)
          unless (certify m loop == Nothing) (fail "missed cyclic detour")
        Nothing -> fail "missing 25-state reference"
      forM_ (zip refs candidates) $ \((n, old), (_, new)) -> do
        let edits = [[q, if b then '1' else '0'] ++ "=" ++ move e
                    | (s@(q, b), e) <- Map.toList new, old Map.! s /= e]
            extra = replay old new
        case certify old new of
          Just g | extra >= g -> putStrLn (unwords (show n : ("+" ++ show extra) : edits))
          _ -> fail ("uncertified table for " ++ show n)
    _ -> fail "usage: runghc Detours.hs [--search]"
