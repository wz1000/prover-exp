-- | A theory written for one level, made one of another.
module Surface.Level
  ( raise
  ) where

import Data.Text (Text)
import Data.Text qualified as Text
import Data.Text.Read qualified as Text

import Surface.Syntax

-- | A declaration with every level in it raised by the given number: the
-- levels of judgements, of the type codes and predicates written @U l@,
-- @SameType l@ and @SameMember l@, in formulas, programs and patterns,
-- and of the clauses of the universes. A numeral there is raised to a
-- numeral; anything else becomes its successor that many times over.
raise :: Int -> Decl -> Either Text Decl
raise by = \case
  Def recursive name body -> Def recursive name <$> expr body
  Notation name params body -> Notation name params <$> term body
  Define name params body -> Define name params <$> formula body
  Theorem name statement script -> Theorem name <$> formula statement <*> traverse step script
  other -> pure other
  where
    up n
      | n + by >= 0 = Right (n + by)
      | otherwise = Left ("there is no level " <> Text.pack (show (n + by)))

    levelled c = c `elem` ["U", "SameType", "SameMember"]

    -- The level, as a numeral, its predecessor, and its successor.
    level :: (Int -> a) -> (a -> Maybe Int) -> (a -> Maybe a) -> (a -> a) -> a -> Either Text a
    level numeral number predecessor successor = go by
      where
        go d l
          | Just n <- number l = numeral <$> up n
          | d >= 0 = Right (iterate successor l !! d)
          | Just l' <- predecessor l = go (d + 1) l'
          | otherwise = Left "a level that is not a numeral cannot be lowered"

    term = \case
      TCon c [l] | levelled c -> TCon c . pure <$> (term l >>= level TNum number predecessor (TCons (TAtom "S")))
        where
          number = \case TNum n -> Just n; _ -> Nothing
          predecessor = \case TCons (TAtom "S") t -> Just t; _ -> Nothing
      TList ts -> TList <$> traverse term ts
      TCons a b -> TCons <$> term a <*> term b
      TCon c ts -> TCon c <$> traverse term ts
      TCode names e -> TCode names <$> expr e
      TCall name args -> TCall name <$> traverse term args
      t -> pure t

    expr = \case
      ECon c [l] | levelled c -> ECon c . pure <$> (expr l >>= level ENum number predecessor (ECons (EAtom "S")))
        where
          number = \case ENum n -> Just n; _ -> Nothing
          predecessor = \case ECons (EAtom "S") e -> Just e; _ -> Nothing
      EList es -> EList <$> traverse expr es
      ECons a b -> ECons <$> expr a <*> expr b
      ECon c es -> ECon c <$> traverse expr es
      ELam x b -> ELam x <$> expr b
      EApp f a -> EApp <$> expr f <*> expr a
      ELet x a b -> ELet x <$> expr a <*> expr b
      ELetRec f a b -> ELetRec f <$> expr a <*> expr b
      ECase s alternatives -> ECase <$> expr s <*> traverse (\(p, e) -> (,) <$> pat p <*> expr e) alternatives
      EIf c a b -> EIf <$> expr c <*> expr a <*> expr b
      EEq a b -> EEq <$> expr a <*> expr b
      e -> pure e

    pat = \case
      PCon c [l] | levelled c -> PCon c . pure <$> (pat l >>= level PNum number predecessor (PCons (PAtom "S")))
        where
          number = \case PNum n -> Just n; _ -> Nothing
          predecessor = \case PCons (PAtom "S") p -> Just p; _ -> Nothing
      PList ps -> PList <$> traverse pat ps
      PCons a b -> PCons <$> pat a <*> pat b
      PCon c ps -> PCon c <$> traverse pat ps
      p -> pure p

    formula = \case
      FEqual a b -> FEqual <$> term a <*> term b
      FEval k r c v -> FEval <$> term k <*> term r <*> term c <*> term v
      FType n a b -> FType <$> up n <*> term a <*> term b
      FMember n t a b -> FMember <$> up n <*> term t <*> term a <*> term b
      FCall name args -> FCall name <$> traverse term args
      FFalse -> pure FFalse
      FNot p -> FNot <$> formula p
      FAnd p q -> FAnd <$> formula p <*> formula q
      FOr p q -> FOr <$> formula p <*> formula q
      FImp p q -> FImp <$> formula p <*> formula q
      FAll names p -> FAll names <$> formula p
      FEx names p -> FEx names <$> formula p

    fact = \case
      Known name -> pure (Known name)
      MarkovAxiom -> pure MarkovAxiom
      The p -> The <$> formula p
      At f ts -> At <$> fact f <*> traverse term ts
      From f g -> From <$> fact f <*> fact g

    step (Step line t blocks) = Step line <$> tactic t <*> traverse (traverse step) blocks

    tactic = \case
      Exact f -> Exact <$> fact f
      Have name p script -> Have name <$> formula p <*> traverse step script
      Note name f -> Note name <$> fact f
      Let name t -> Let name <$> term t
      Find p named -> Find <$> formula p <*> pure named
      Apply f -> Apply <$> fact f
      Exists ts -> Exists <$> traverse term ts
      Cases f naming -> Cases <$> fact f <*> pure naming
      Invert f kept -> Invert <$> fact f <*> pure kept
      Symex f depth kept opaque closed -> (\g -> Symex g depth kept opaque closed) <$> fact f
      Constructor clause bindings ->
        Constructor <$> traverse universe clause <*> traverse (\(x, t) -> (x,) <$> term t) bindings
      Rewrite backwards f within -> Rewrite backwards <$> fact f <*> pure within
      ByCases a b named -> ByCases <$> term a <*> term b <*> pure named
      t -> pure t

    universe clause = case Text.stripPrefix "universe-" clause of
      Just digits | Right (n, "") <- Text.decimal digits -> ("universe-" <>) . Text.pack . show <$> up n
      _ -> pure clause
