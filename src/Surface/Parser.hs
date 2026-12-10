module Surface.Parser
  ( parseProgram
  , parseExp
  ) where

import Control.Monad (void)
import Data.Bifunctor (first)
import Data.Char (isAlphaNum, isLower, isUpper)
import Data.Maybe (isJust)
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Void (Void)
import Text.Megaparsec
import Text.Megaparsec.Char (char, space1, string)
import Text.Megaparsec.Char.Lexer qualified as L

import Surface.Syntax

type Parser = Parsec Void Text

parseProgram :: FilePath -> Text -> Either Text [Decl]
parseProgram = run (many decl)

parseExp :: FilePath -> Text -> Either Text Exp
parseExp = run expr

run :: Parser a -> FilePath -> Text -> Either Text a
run p file = first (Text.pack . errorBundlePretty) . parse (space *> p <* eof) file

space :: Parser ()
space = L.space space1 (L.skipLineComment "--") (L.skipBlockComment "{-" "-}")

lexeme :: Parser a -> Parser a
lexeme = L.lexeme space

symbol :: Text -> Parser ()
symbol = void . L.symbol space

keywords :: [Text]
keywords = ["def", "rec", "fun", "let", "in", "case", "of", "if", "then", "else"]

keyword :: Text -> Parser ()
keyword w = lexeme (try (string w *> notFollowedBy (satisfy isIdentChar)))

isIdentChar :: Char -> Bool
isIdentChar c = isAlphaNum c || c == '_' || c == '\''

identifier :: (Char -> Bool) -> Parser Text
identifier isStart = Text.cons <$> satisfy isStart <*> takeWhileP Nothing isIdentChar

variable :: Parser Name
variable = label "variable" . lexeme . try $ do
  x <- identifier (\c -> isLower c || c == '_')
  if x `elem` keywords || x == "_" then fail ("unexpected " <> Text.unpack x) else pure x

atomName :: Parser Text
atomName = label "atom" (lexeme (identifier isUpper))

number :: Parser Int
number = lexeme L.decimal

equals :: Parser ()
equals = lexeme (try (char '=' *> notFollowedBy (char '=')))

decl :: Parser Decl
decl = do
  keyword "def"
  Decl <$> (isJust <$> optional (keyword "rec")) <*> variable <* equals <*> expr

expr :: Parser Exp
expr = choice [lambda, letIn, caseOf, ifThenElse, comparison]
  where
    lambda = do
      keyword "fun"
      flip (foldr ELam) <$> some variable <* symbol "->" <*> expr
    letIn = do
      keyword "let"
      form <- maybe ELet (const ELetRec) <$> optional (keyword "rec")
      form <$> variable <* equals <*> expr <* keyword "in" <*> expr
    caseOf = do
      keyword "case"
      ECase <$> expr <* keyword "of" <*> braces (alternative `sepBy1` symbol ";")
    alternative = (,) <$> pattern_ <* symbol "->" <*> expr
    ifThenElse = do
      keyword "if"
      EIf <$> expr <* keyword "then" <*> expr <* keyword "else" <*> expr
    comparison = do
      left <- cons
      maybe left (EEq left) <$> optional (symbol "==" *> cons)
    cons = do
      left <- application
      maybe left (ECons left) <$> optional (symbol "::" *> cons)
    application =
      some simple >>= \case
        EAtom c : args@(_ : _) -> pure (ECon c args)
        f : args -> pure (foldl EApp f args)
        [] -> empty
    simple =
      choice
        [ EVar <$> variable
        , EAtom <$> atomName
        , ENum <$> number
        , EList <$> brackets (expr `sepBy` symbol ",")
        , parens expr
        ]

pattern_ :: Parser Pat
pattern_ = do
  left <- applied
  maybe left (PCons left) <$> optional (symbol "::" *> pattern_)
  where
    applied =
      choice
        [ try (PCon <$> atomName <*> some simple)
        , simple
        ]
    simple =
      choice
        [ PWild <$ keyword "_"
        , PVar <$> variable
        , PAtom <$> atomName
        , PNum <$> number
        , PList <$> brackets (pattern_ `sepBy` symbol ",")
        , parens pattern_
        ]

parens, brackets, braces :: Parser a -> Parser a
parens = between (symbol "(") (symbol ")")
brackets = between (symbol "[") (symbol "]")
braces = between (symbol "{") (symbol "}")
