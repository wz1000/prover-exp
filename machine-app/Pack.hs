module Main (main) where

import Control.Monad (unless)
import Data.List (partition, sortOn, tails)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust)
import Data.Ord (Down (..))
import Data.Set qualified as Set
import System.Environment (getArgs)
import System.Exit (die)
import System.Process (readProcessWithExitCode)
import Text.Read (readMaybe)

import Matrix (Q (Boot, Halt), row, separate)

phases :: [Q]
phases = filter (/= Halt) [minBound .. maxBound]

neighbors :: Q -> Set.Set Q
neighbors = (graph Map.!)
  where
    graph = Map.fromList [(p, Set.fromList (filter (separate p) phases)) | p <- phases]

-- Each colour contributes at most one member of a clique.
clique :: [Q]
clique = search [] [] (sortOn (Down . Set.size . neighbors) phases)
  where
    search chosen best vs = extend best (reverse (colour 1 vs))
      where
        extend acc [] = if length chosen > length acc then chosen else acc
        extend acc ((k, p) : rest)
          | k + length chosen <= length acc = acc
          | otherwise =
              let candidates = [q | (_, q) <- rest, Set.member q (neighbors p)]
               in extend (search (p : chosen) acc candidates) rest
    colour _ [] = []
    colour k vs = map (k,) group ++ colour (k+1) rest
      where
        (group, rest) = foldl' assign ([], []) vs
        assign (xs, ys) p
          | any (`Set.member` neighbors p) xs = (xs, p:ys)
          | otherwise = (p:xs, ys)

pairs :: [Q] -> [(Q,Q)]
pairs qs = [(p, q) | p : rest <- tails qs, q <- rest]

compatible :: Q -> Q -> Bool
compatible p q = Set.notMember q (neighbors p)

variables :: [(Q, Q)]
variables = [(p,q) | (p,q) <- pairs phases, compatible p q]

same :: Q -> Q -> String
same p q
  | p == q = "true"
  | not (compatible p q) = "false"
  | otherwise = "p" ++ show (fromEnum (min p q)) ++ "_" ++ show (fromEnum (max p q))

query :: Int -> String
query n = unlines $
  ["(set-logic QF_FD)"] ++ ["(declare-const " ++ k ++ " Bool)" | k <- names]
  ++ [implies (same p q) (same x y)
     | (p,q) <- variables, get <- [fst,snd]
     , Just (_,_,x) <- [get (row p)], Just (_,_,y) <- [get (row q)], x /= y]
  ++ [implies ("(and " ++ same p q ++ " " ++ same p r ++ ")") (same q r)
     | p <- phases, (q,r) <- pairs (filter (\x -> x /= p && compatible p x) phases)]
  ++ concatMap bound [fst, snd]
  ++ ["(check-sat)", "(get-value (" ++ unwords names ++ "))"]
  where
    names = map (uncurry same) variables
    implies a b = "(assert (=> " ++ a ++ " " ++ b ++ "))"
    bound get =
      let vs = [p | p <- sortOn (`notElem` clique) phases, Just _ <- [get (row p)]]
          repeated = [ "(or " ++ unwords matches ++ ")" | p : ps <- tails (reverse vs)
                     , let matches = [same p q | q <- ps, compatible p q], not (null matches) ]
       in ["(assert ((_ at-least " ++ show (length vs - n) ++ ") " ++ unwords repeated ++ "))"
          | length vs > n]

decode :: [String] -> Either String (Set.Set String)
decode [] = Right Set.empty
decode (k:"true":rest) = Set.insert k <$> decode rest
decode (_:"false":rest) = decode rest
decode _ = Left "invalid solver output"

-- Pair leftover classes that define opposite arms.
complete :: Set.Set String -> [[Q]]
complete selected = full ++ zipWith (++) zeros ones
  ++ drop (length ones) zeros ++ drop (length zeros) ones
  where
    classes [] = []
    classes (p:ps) = (p:qs) : classes rest
      where (qs, rest) = partition (\q -> Set.member (same p q) selected) ps
    has get = any (isJust . get . row)
    (withZero, ones) = partition (has fst) (classes phases)
    (full, zeros) = partition (has snd) withZero

pack :: Int -> IO ()
pack n = do
  let lower = length clique
  unless (lower <= n) $ die ("incompatible phases require at least " ++ show lower ++ " states")
  (_, out, err) <- readProcessWithExitCode "z3" ["-in"] (query n)
  result <- case words [if c == '(' || c == ')' then ' ' else c | c <- out] of
    "sat" : values -> either die pure (decode values)
    "unsat" : _ -> die "no packing at this size"
    _ -> die (out ++ err)
  let lanes = complete result
      ids = Map.fromList [(p,i) | (i,xs) <- zip [0::Int ..] lanes, p <- xs]
      addr Halt = -1
      addr p = ids Map.! p
      translate (b,d,p) = (b,d,addr p)
      valid (p,q) = addr p /= addr q || all agree [fst,snd]
        where
          agree get = case (get (row p), get (row q)) of
            (Just a, Just b) -> translate a == translate b
            _ -> True
      first xs
        | Boot `elem` xs = 0 :: Int
        | Just (_,_,p) <- fst (row Boot), p `elem` xs = 1
        | otherwise = 2
      order xs = let (rs, rest) = partition (`elem` clique) xs in rs ++ rest
  unless (all (\p -> 0 <= addr p && addr p < n) phases && all valid (pairs phases)) $
    die "invalid state assignment"
  print (map order (sortOn first lanes))

main :: IO ()
main = getArgs >>= \case
  [] -> do
    putStrLn (show (length clique) ++ " incompatible phases")
    print clique
  [readMaybe -> Just n] | n > 0 -> pack n
  _ -> die "usage: px-pack [STATES]"
