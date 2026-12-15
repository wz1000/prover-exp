module Surface.Parser
  ( parseProgram
  , parseExp
  , parseFormula
  ) where

import Control.Monad (void)
import Data.Bifunctor (first)
import Data.Char (isAlphaNum, isDigit, isLower, isUpper)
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
parseProgram = run ((<>) <$> option [] (pure <$> header) <*> many decl)

parseExp :: FilePath -> Text -> Either Text Exp
parseExp = run expr

parseFormula :: FilePath -> Text -> Either Text Formula
parseFormula = run formula

run :: Parser a -> FilePath -> Text -> Either Text a
run p file = first (Text.pack . errorBundlePretty) . parse (space *> p <* eof) file

space :: Parser ()
space = L.space space1 (L.skipLineComment "--") (L.skipBlockComment "{-" "-}")

lexeme :: Parser a -> Parser a
lexeme = L.lexeme space

symbol :: Text -> Parser ()
symbol = void . L.symbol space

-- | Words that cannot name a variable of a program.
programWords :: [Text]
programWords =
  [ "import"
  , "def"
  , "rec"
  , "fun"
  , "let"
  , "in"
  , "case"
  , "of"
  , "if"
  , "then"
  , "else"
  , "notation"
  , "define"
  , "theorem"
  ]

-- | Words that begin a tactic.
tacticWords :: [Text]
tacticWords =
  [ "intro"
  , "find"
  , "exact"
  , "assumption"
  , "have"
  , "apply"
  , "exists"
  , "split"
  , "left"
  , "right"
  , "exfalso"
  , "cases"
  , "invert"
  , "symex"
  , "constructor"
  , "evaluate"
  , "evaluate_by_cases"
  , "rewrite"
  , "induction"
  , "by_cases"
  , "contradiction"
  , "reflexivity"
  , "symmetry"
  ]

-- | Words that cannot name a variable or a hypothesis in a formula or a
-- proof.
logicWords :: [Text]
logicWords =
  programWords
    <> tacticWords
    <> ["proof", "qed", "forall", "not", "at", "type", "code", "the", "as", "keep", "opaque", "closed", "depth", "with"]
    <> ["proofOf", "bundleOf", "numberedBundleOf", "statementOf"]

keyword :: Text -> Parser ()
keyword w = lexeme (try (string w *> notFollowedBy (satisfy isIdentChar)))

isIdentChar :: Char -> Bool
isIdentChar c = isAlphaNum c || c == '_' || c == '\''

identifier :: (Char -> Bool) -> Parser Text
identifier isStart = Text.cons <$> satisfy isStart <*> takeWhileP Nothing isIdentChar

-- | A name, perhaps of a theory imported at a level: then the level
-- follows it after an @.
lowercase :: [Text] -> Parser Name
lowercase reserved = label "name" . try $ do
  x <- identifier (\c -> isLower c || c == '_')
  at <- option "" (Text.cons <$> char '@' <*> takeWhile1P (Just "level") isDigit)
  if x `elem` reserved || x == "_" then fail ("unexpected " <> Text.unpack x) else pure (x <> at)

-- | A name to declare.
plain :: Parser Name -> Parser Name
plain p = p >>= \x -> if Text.any (== '@') x then fail "a level is given by importing" else pure x

-- | A variable of a program.
variable :: Parser Name
variable = lexeme (lowercase programWords)

-- | A variable or hypothesis of the logic.
name :: Parser Name
name = lexeme (lowercase logicWords)

-- | A name applied to arguments: the parenthesis follows it directly.
call :: (Name -> [a] -> b) -> Parser a -> Parser b
call form argument =
  form
    <$> try (lowercase logicWords <* lookAhead (char '('))
    <*> parens (argument `sepBy` symbol ",")

atomName :: Parser Text
atomName = label "atom" (lexeme (identifier isUpper))

number :: Parser Int
number = lexeme L.decimal

equals :: Parser ()
equals = lexeme (try (char '=' *> notFollowedBy (char '=')))

-- | The level a file is written for: only first in it, so that it needs
-- no reserved word.
header :: Parser Decl
header = keyword "level" *> (Level <$> number <*> optional (keyword "above" *> path))

path :: Parser Text
path = lexeme (takeWhile1P (Just "path") (\c -> isIdentChar c || c `elem` ['/', '-', '.']))

decl :: Parser Decl
decl = choice [imported, definition, notation, abbreviation, theorem]
  where
    imported = do
      keyword "import"
      Import <$> path <*> optional (keyword "at" *> number)
    definition = do
      keyword "def"
      Def <$> (isJust <$> optional (keyword "rec")) <*> plain variable <* equals <*> expr
    notation = do
      keyword "notation"
      Notation <$> plain name <*> parens (name `sepBy` symbol ",") <* symbol ":=" <*> term
    abbreviation = do
      keyword "define"
      Define <$> plain name <*> parens (name `sepBy` symbol ",") <* symbol ":=" <*> formula
    theorem = do
      keyword "theorem"
      Theorem <$> plain name <* symbol ":" <*> formula <* keyword "proof" <*> many step <* keyword "qed"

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

term :: Parser Term
term = do
  left <- applied
  maybe left (TCons left) <$> optional (symbol "::" *> term)
  where
    applied = try (TCon <$> atomName <*> some simpleTerm) <|> simpleTerm

simpleTerm :: Parser Term
simpleTerm =
  choice
    [ TWild <$ keyword "_"
    , keyword "code" *> (TCode <$> option [] (brackets (variable `sepBy` symbol ",")) <*> parens expr)
    , TProofOf <$ keyword "proofOf" <*> name
    , TBundleOf <$ keyword "bundleOf" <*> name
    , TNumberedBundleOf <$ keyword "numberedBundleOf" <*> name
    , TStatementOf <$ keyword "statementOf" <*> name
    , call TCall term
    , TVar <$> name
    , TAtom <$> atomName
    , TNum <$> number
    , TList <$> brackets (term `sepBy` symbol ",")
    , parens term
    ]

formula :: Parser Formula
formula = quantified <|> implication
  where
    quantified = do
      quantifier <-
        (FAll <$ (keyword "forall" <|> symbol "∀"))
          <|> (FEx <$ (keyword "exists" <|> symbol "∃"))
      quantifier <$> some name <* symbol "." <*> formula
    implication = do
      left <- disjunction
      maybe left (FImp left) <$> optional ((symbol "->" <|> symbol "→") *> formula)
    disjunction = do
      left <- conjunction
      maybe left (FOr left) <$> optional ((symbol "\\/" <|> symbol "∨") *> disjunction)
    conjunction = do
      left <- negation
      maybe left (FAnd left) <$> optional ((symbol "/\\" <|> symbol "∧") *> conjunction)
    negation = (FNot <$ (keyword "not" <|> symbol "¬") <*> negation) <|> atomic
    atomic =
      choice
        [ FFalse <$ symbol "⊥"
        , keyword "Eval" *> (FEval <$> simpleTerm <*> simpleTerm <*> simpleTerm <*> simpleTerm)
        , try (parens formula)
        , try judgment
        , call FCall term
        , FFalse <$ keyword "False"
        ]
    judgment = do
      left <- term
      let member a b = do
            keyword "in"
            ty <- term
            keyword "at"
            level <- number
            pure (FMember level ty a b)
          typed a b = FType <$ keyword "type" <* keyword "at" <*> number <*> pure a <*> pure b
      choice
        [ equals *> term >>= \right -> choice [member left right, typed left right, pure (FEqual left right)]
        , member left left
        , typed left left
        ]

fact :: Parser Fact
fact = foldl1 From <$> some simpleFact
  where
    simpleFact = do
      base <- choice
        [ Known <$> name
        , MarkovAxiom <$ keyword "MarkovNil"
        , The <$ keyword "the" <*> parens formula
        , parens fact
        ]
      foldl At base <$> many (brackets (term `sepBy1` symbol ","))

step :: Parser Step
step = do
  line <- unPos . sourceLine <$> getSourcePos
  Step line <$> tactic <*> many (braces (many step))

tactic :: Parser Tactic
tactic =
  choice
    [ Intro <$ keyword "intro" <*> some name
    , Exact <$ keyword "exact" <*> fact
    , Assumption <$ keyword "assumption"
    , keyword "have" *> (name >>= have)
    , Apply <$ keyword "apply" <*> fact
    , Exists <$ keyword "exists" <*> some simpleTerm
    , Split <$ keyword "split"
    , Left_ <$ keyword "left"
    , Right_ <$ keyword "right"
    , Exfalso <$ keyword "exfalso"
    , Cases <$ keyword "cases" <*> fact <*> optional (keyword "as" *> naming)
    , Let <$ keyword "let" <*> name <* symbol ":=" <*> term
    , Find <$ keyword "find" <*> formula <*> optional (keyword "as" *> name)
    , Invert <$ keyword "invert" <*> fact <*> names "keep"
    , Symex
        <$ keyword "symex"
        <*> fact
        <* keyword "depth"
        <*> number
        <*> names "keep"
        <*> names "opaque"
        <*> names "closed"
    , Constructor <$ keyword "constructor" <*> optional clauseName <*> option [] bindings
    , Evaluate <$ keyword "evaluate" <*> optional (try (keyword "within") *> number)
    , EvaluateByCases <$ keyword "evaluate_by_cases" <*> names "closed"
    , Rewrite <$ keyword "rewrite" <*> (isJust <$> optional (symbol "<-")) <*> fact <*> optional (keyword "in" *> name)
    , Induction <$ keyword "induction" <*> name <*> names "as"
    , ByCases <$ keyword "by_cases" <*> term <* equals <*> term <*> option "h" (keyword "as" *> name)
    , Contradiction <$ keyword "contradiction"
    , Reflexivity <$ keyword "reflexivity"
    , Symmetry <$ keyword "symmetry"
    ]
  where
    have hypothesis =
      (Note hypothesis <$ symbol ":=" <*> fact)
        <|> (Have hypothesis <$ symbol ":" <*> formula <*> braces (many step))
    names word = option [] (keyword word *> some name)
    naming = (Whole <$> name) <|> (Parts <$> brackets (many naming))
    bindings = keyword "with" *> (((,) <$> name <* symbol ":=" <*> term) `sepBy1` symbol ",")
    clauseName = lexeme . try $ do
      clause <- takeWhile1P (Just "clause") (\c -> isAlphaNum c || c == '-')
      if clause `elem` ("with" : tacticWords) then fail "not a clause" else pure clause

parens, brackets, braces :: Parser a -> Parser a
parens = between (symbol "(") (symbol ")")
brackets = between (symbol "[") (symbol "]")
braces = between (symbol "{") (symbol "}")
