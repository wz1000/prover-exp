-- | From the language as written to code trees.
module Surface.Compile
  ( Globals
  , compileExp
  , compileIn
  , define
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, evalStateT, get, put)
import Data.List (elemIndex, nub)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as Text

import Kernel.Code
import Kernel.Eval (Stop (..), eval)
import Kernel.Tree
import Surface.Syntax (Exp (..), Name, Pat (..))

-- | The values of the definitions so far.
type Globals = Map Name Tree

-- | Code for an expression that mentions no local variables.
compileExp :: Globals -> Exp -> Either Text Tree
compileExp globals = compileIn globals []

-- | Code for an expression whose local variables are the given ones,
-- nearest first, as the environment will hold them.
compileIn :: Globals -> [Name] -> Exp -> Either Text Tree
compileIn globals scope e = evalStateT (desugar e) 0 >>= compile globals scope

-- | Evaluate a definition, within a step budget, and add its value.
define :: Int -> Globals -> Bool -> Name -> Exp -> Either Text Globals
define budget globals recursive name body = do
  code <- compileExp globals (if recursive then ELetRec name body (EVar name) else body)
  case eval budget Nil code of
    Right (value, _) -> Right (Map.insert name value globals)
    Left Stuck -> Left ("evaluating " <> name <> " got stuck")
    Left Exhausted -> Left ("evaluating " <> name <> " ran out of steps")

-- | Expressions without patterns or recursion.
data Core
  = Local Name
  | Lit Tree
  | Cons Core Core
  | Lam Name Core
  | App Core Core
  | Let Name Core Core
  | -- | Bind the halves of a pair in the first branch.
    Split Core Name Name Core Core
  | IfEq Core Core Core Core
  | -- | Where a case with no matching alternative ends up: nothing
    -- evaluates it.
    NoMatch

type Desugar = StateT Int (Either Text)

-- | A name the parser cannot produce.
fresh :: Desugar Name
fresh = do
  n <- get
  put (n + 1)
  pure ("$" <> Text.pack (show n))

desugar :: Exp -> Desugar Core
desugar = \case
  EVar x -> pure (Local x)
  EAtom a -> pure (Lit (Atom a))
  ENum n -> pure (Lit (numeral n))
  EList es -> foldr Cons (Lit Nil) <$> traverse desugar es
  ECons a b -> Cons <$> desugar a <*> desugar b
  ECon c es -> desugar (EList (EAtom c : es))
  ELam x b -> Lam x <$> desugar b
  EApp f a -> App <$> desugar f <*> desugar a
  ELet x a b -> Let x <$> desugar a <*> desugar b
  ELetRec f a b -> case a of
    ELam x body -> do
      self <- fresh
      unrolled <- fresh
      let again = EApp (EVar self) (EVar self)
          step = ELam self (ELam x (ELet f again body))
      desugar (ELet unrolled step (ELet f (EApp (EVar unrolled) (EVar unrolled)) b))
    _ -> lift (Left ("let rec " <> f <> " must bind a function"))
  ECase scrutinee alternatives -> do
    s <- fresh
    Let s <$> desugar scrutinee <*> firstMatch (Local s) alternatives
  EIf c a b -> IfEq <$> desugar c <*> pure (Lit "True") <*> desugar a <*> desugar b
  EEq a b -> IfEq <$> desugar a <*> desugar b <*> pure (Lit "True") <*> pure (Lit "False")

-- | Try each alternative in turn. What follows a failed match is bound
-- once as a function, since a pattern can fail in several places.
firstMatch :: Core -> [(Pat, Exp)] -> Desugar Core
firstMatch s = \case
  [] -> pure NoMatch
  [(p, e)] -> desugar e >>= \body -> match s p body NoMatch
  (p, e) : rest -> do
    next <- fresh
    ignored <- fresh
    others <- firstMatch s rest
    body <- desugar e
    Let next (Lam ignored others) <$> match s p body (App (Local next) (Lit Nil))

match :: Core -> Pat -> Core -> Core -> Desugar Core
match s p ok no = case p of
  PVar x -> pure (Let x s ok)
  PWild -> pure ok
  PAtom a -> pure (IfEq s (Lit (Atom a)) ok no)
  PNum n -> pure (IfEq s (Lit (numeral n)) ok no)
  PList ps -> match s (foldr PCons (PAtom "Nil") ps) ok no
  PCon c ps -> match s (PList (PAtom c : ps)) ok no
  PCons l r -> do
    x <- fresh
    y <- fresh
    inner <- match (Local y) r ok no
    outer <- match (Local x) l inner no
    pure (Split s x y outer no)

-- | Code for an expression whose local variables are in scope, nearest
-- first, as the environment will hold them.
compile :: Globals -> [Name] -> Core -> Either Text Tree
compile globals = go
  where
    go scope = \case
      Local x -> case (elemIndex x scope, Map.lookup x globals) of
        (Just i, _) -> Right (CVar (numeral i))
        (Nothing, Just value) -> Right (CQuote value)
        (Nothing, Nothing) -> Left ("unbound variable " <> x)
      Lit t -> Right (CQuote t)
      Cons a b -> CPair <$> go scope a <*> go scope b
      Lam x b -> do
        let captured = [y | y <- nub (freeIn b), y /= x, y `elem` scope]
        environment <- traverse (go scope . Local) captured
        CLam (foldr CPair (CQuote Nil) environment) <$> go (x : captured) b
      App f a -> CApp <$> go scope f <*> go scope a
      Let x a b -> CLet <$> go scope a <*> go (x : scope) b
      Split s x y a b -> CSplit <$> go scope s <*> go (x : y : scope) a <*> go scope b
      IfEq a b same different ->
        CEq <$> go scope a <*> go scope b <*> go scope same <*> go scope different
      NoMatch -> Right "NoMatch"

-- | Variables an expression uses and does not bind, in order of first use.
freeIn :: Core -> [Name]
freeIn = \case
  Local x -> [x]
  Lit _ -> []
  Cons a b -> freeIn a <> freeIn b
  Lam x b -> filter (/= x) (freeIn b)
  App f a -> freeIn f <> freeIn a
  Let x a b -> freeIn a <> filter (/= x) (freeIn b)
  Split s x y a b -> freeIn s <> filter (`notElem` [x, y]) (freeIn a) <> freeIn b
  IfEq a b same different -> concatMap freeIn [a, b, same, different]
  NoMatch -> []
