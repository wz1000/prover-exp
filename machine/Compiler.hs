module Compiler
  ( Lane (..), Sound (..), Proc (..), Op (..), Program
  , Driver (..), compile, parseMachine, parseStream
  ) where

import Control.Monad (foldM, unless)
import Data.List (elemIndex)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as Text

import Surface.Parser (parseProgram)
import Surface.Syntax (Decl (..), Exp (..), Name, Pat (..))

data Driver = Stream | Once deriving stock (Eq, Show)
data Lane = A | B | C deriving stock (Eq, Ord, Enum, Show)
data Sound = Beep | Boop deriving stock (Eq, Ord, Show)
data Proc
  = Start | Loop | Emit | User Name
  | Discard | Save | Copy | Restore Lane | Pick Int | Slide Int | Equal
  deriving stock (Eq, Ord, Show)
data Op = Call Proc | Push Lane Bool | Pop Lane [Op] [Op] | Mark Sound
  deriving stock (Eq, Ord, Show)
type Program = Map Proc [Op]

leaf, pair :: Op
leaf = Push A False
pair = Push A True

-- A tree is its preorder word, with 0 for a leaf and 1 for a fork.
runtime :: Driver -> Name -> Int -> Program
runtime driver entry depth = Map.fromList $
  [ (Start, [leaf, Call (if driver == Once then User entry else Loop)])
  , (Loop, [Mark Boop, pick 0, Call (User entry), Call Emit, leaf, pair, Call Loop])
  , (Emit, [Pop A [] [Mark Beep, discard, Call Emit]])
  , (Discard, [Pop A [] [discard, discard]])
  , (Save, transfer Save [B])
  , (Copy, transfer Copy [B, C])
  , (Restore B, restore B)
  , (Restore C, restore C)
  , (Pick 0, [Call Copy, Call (Restore B), Call (Restore C)])
  , (Equal, [Pop A [Pop A [leaf, leaf, pair] (reject 2)] [pick 2, Pop A (reject 3) both]])
  ]
  ++ [(Pick i, [Call Save, pick (i - 1)]) | i <- [1 .. depth]]
  ++ [(Slide i, [Call Save] ++ replicate i discard ++ [Call (Restore B)]) | i <- [1, 2]]
  where
    pick = Call . Pick
    discard = Call Discard
    reject n = replicate n discard ++ [leaf]
    both = [pick 2, pick 1, Call Equal, Pop A (reject 5)
      ([discard, discard, pick 3, pick 2, Call Equal] ++ slide 5)]
    transfer f lanes = [Pop A (put False) (put True ++ [Call f, Call f])]
      where put bit = concat [[Push l bit, Push l True] | l <- lanes]
    restore l = [Pop l [] [Pop l [leaf, Call (Restore l)] [pair, Call (Restore l)]]]

parseStream :: FilePath -> Text -> Name -> Either Text Program
parseStream = parseMachine Stream

parseMachine :: Driver -> FilePath -> Text -> Name -> Either Text Program
parseMachine driver path source entry = parseProgram path source >>= compile driver entry

compile :: Driver -> Name -> [Decl] -> Either Text Program
compile driver entry declarations = do
  (arities, code) <- foldM define (Map.empty, Map.empty) declarations
  unless (Map.lookup entry arities == Just 1) (Left "Expected a unary entry function")
  let depth = maximum (3 : concatMap sizes (Map.elems code))
  pure (code <> runtime driver entry depth)
  where
    define (arities, code) (Def rec name body) = do
      let (args, expr) = params body
          env = Map.insert name (length args) arities
      unless (not rec || (not (null args) && name `notElem` args))
        (Left "A recursive function must have distinct function and parameter names")
      unless (Map.notMember name arities) (Left ("Duplicate definition " <> name))
      ops <- lower (if rec then env else arities) args expr
      pure (env, Map.insert (User name) (ops ++ slide (length args)) code)
    define _ _ = Left "Only standalone PX program definitions can be compiled"
    params (ELam x e) = let (xs, body) = params e in (x : xs, body)
    params e = ([], e)
    sizes = concatMap $ \case
      Call (Pick n) -> [n]
      Pop _ l r -> sizes l ++ sizes r
      _ -> []

slide :: Int -> [Op]
slide n = replicate (n `div` 2) (Call (Slide 2)) ++ [Call (Slide 1) | odd n]

-- Each expression leaves one value above its environment.
lower :: Map Name Int -> [Name] -> Exp -> Either Text [Op]
lower globals = go
  where
    go env expr = case expr of
      EList [] -> pure [leaf]
      EList xs -> go env (foldr ECons (EList []) xs)
      ECons x y -> do
        rhs <- go env y
        lhs <- go ("" : env) x
        pure (rhs ++ lhs ++ [pair])
      EVar x | Just i <- elemIndex x env -> pure [Call (Pick i)]
      ELet name value body -> do
        bind <- go env value
        rest <- go (name : env) body
        pure (bind ++ rest ++ slide 1)
      ECase scrutinee branches -> do
        test <- go env scrutinee
        let (atoms, pairs) = unzipBranches branches
        case (atoms, pairs) of
          ([nil], [(l, r, body)]) | length branches == 2 -> do
            x <- binder l
            y <- binder r
            unless (x == "" || x /= y) (Left "Duplicate pattern binder")
            no <- go env nil
            yes <- go (x : y : env) body
            pure (test ++ [Pop A no (yes ++ slide 2)])
          _ -> Left "Expected one [] and one pair alternative"
      EIf (EEq x y) yes no -> do
        test <- arguments env [x, y]
        t <- go env yes
        f <- go env no
        pure (test ++ [Call Equal, Pop A f ([Call Discard, Call Discard] ++ t)])
      _ -> case spine expr [] of
        (EVar name, args)
          | name `notElem` env && Map.lookup name globals == Just (length args) ->
              (++ [Call (User name)]) <$> arguments env args
          | otherwise -> Left ("Unknown or unsaturated call to " <> name)
        _ -> Left ("Outside the first-order Nil and pair fragment: " <> Text.pack (show expr))
    arguments env args = concat <$> sequence
      [go (replicate i "" ++ env) x | (i, x) <- zip [0 ..] (reverse args)]
    spine (EApp f x) xs = spine f (x : xs)
    spine e xs = (e, xs)
    unzipBranches bs = ([e | (PList [], e) <- bs], [(l, r, e) | (PCons l r, e) <- bs])
    binder (PVar x) = Right x
    binder PWild = Right ""
    binder _ = Left "Expected a name or wildcard as a pair component"
