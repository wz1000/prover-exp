-- | The Agda transcription of the kernel says what the kernel says.
--
-- @agda/Agreement.agda@ states, of predicates unfolded, of runs of the
-- evaluator and of proofs checked, that the Agda definitions compute
-- what is written there, which Agda checks. Here it is checked that
-- what is written there is what the kernel computes.
module AgdaSpec (tests) where

import Data.Either (isRight)
import Data.List (find)
import Data.Maybe (isJust)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Text.IO.Utf8 qualified as Utf8
import DeBruijn (idxToInt, pattern IZ)
import System.Environment (lookupEnv)
import Test.Tasty (TestTree)
import Test.Tasty.HUnit (assertBool, testCase)

import Kernel.Code
import Kernel.Definition (unfold)
import Kernel.Eval (eval)
import Kernel.Formula
import Kernel.Thm
import Kernel.Tree

path :: FilePath
path = "agda/Agreement.agda"

-- | With @ACCEPT@ set, the file is written instead.
tests :: TestTree
tests = testCase "the Agda transcription is held to the kernel" $ do
  accept <- lookupEnv "ACCEPT"
  if isJust accept
    then Utf8.writeFile path agreement
    else do
      written <- Utf8.readFile path
      assertBool
        (path <> " is not what the kernel computes; run the tests with ACCEPT set to write it")
        (written == agreement)

agreement :: Text
agreement =
  Text.unlines $
    header
      <> concatMap unfolding unfoldings
      <> concatMap run runs
      <> concatMap (checking Base) proofs
      <> concatMap (checking WithMarkov)
           [ Proof MarkovNil
           , Proof (AllE (free "c") (Proof (Cited "mp" (Proof MarkovNil))))
           , Proof (ImpE (Proof (AllE "A" (Proof MarkovNil))) (Proof (Refl "A")))
           ]

header :: [Text]
header =
  [ "{-# OPTIONS --safe #-}"
  , ""
  , "-- The definitions here, held to the kernel's."
  , "--"
  , "-- This file is written by the kernel's tests (test/AgdaSpec.hs), which"
  , "-- fail if it is not what they would write. Each statement is of what"
  , "-- the kernel computes: a predicate unfolded at some arguments; what"
  , "-- the evaluator returns with just enough steps and with one too few;"
  , "-- or what the checker makes of a proof, one that it accepts for each"
  , "-- rule and one that it refuses for each way a rule can be misapplied."
  , "-- That the definitions here compute the same is what is checked."
  , "module Agreement where"
  , ""
  , "open import Data.Fin using (Fin)"
  , "open import Data.Fin.Patterns"
  , "open import Data.Integer using (+_; -[1+_])"
  , "open import Data.List using ([]; _∷_)"
  , "open import Data.Maybe using (just; nothing)"
  , "open import Data.Nat using (ℕ)"
  , "open import Data.Product using (_,_)"
  , "open import Data.String using (String)"
  , "open import Relation.Binary.PropositionalEquality using (_≡_; refl)"
  , ""
  , "open import Definition using (unfold)"
  , "open import Evaluator using (eval)"
  , "open import Names"
  , "open import Step"
  , "open import Syntax"
  , ""
  , "private"
  , "  variable"
  , "    n : ℕ"
  , ""
  , "  ` : String → Tm n"
  , "  ` x = var (free (named x))"
  , ""
  , "  # : Fin n → Tm n"
  , "  # i = var (bound i)"
  , ""
  ]

-- | The arguments are named as the variables of clauses are, and are of
-- the shapes the clauses match, so that nothing is left out by chance.
-- The levels are the lowest, one with levels below it, and ones under
-- the lowest.
unfoldings :: [(Pred, [Tm0])]
unfoldings =
  [ (Evaluates, [free "k", free "u" :. free "r", CApp (free "f") "A", free "v"])
  , (SameType 0, [TPi (free "d") (free "f"), free "t'"])
  , (SameType 2, [free "a", free "b"])
  , (SameType (-1), [free "a", free "b"])
  , (SameMember 0, [free "c", free "a" :. free "a'", free "w"])
  , (SameMember 2, [TUniverse (numeral 1), free "x", free "y"])
  , (SameMember (-3), [free "t", free "a", free "b"])
  ]

unfolding :: (Pred, [Tm0]) -> [Text]
unfolding (p, args) =
  ["_ :", "  unfold " <> predicate p <> " " <> listed (map term args), "    ≡"]
    <> formula 3 (unfold p args)
    <> ["_ = refl", ""]

runs :: [(Tree, Tree)]
runs =
  [ (Nil, CQuote "A")
  , (Nil, CPair (CQuote "A") (CQuote "B"))
  , (Nil, CApp identity (CQuote "A"))
  , (Nil, CPair (CApp identity (CQuote "A")) (CApp identity (CQuote "B")))
  , ("A" :. "B" :. Nil, CLam (CPair (var 1) (CQuote Nil)) (var 0))
  , (Nil, CApp (CApp (lam (CLam (CPair (var 0) (CQuote Nil)) (var 1))) (CQuote "A")) (CQuote "B"))
  , (Nil, CLet (CQuote "A") (CPair (var 0) (var 0)))
  , (Nil, CSplit (CQuote ("A" :. "B")) (CPair (var 1) (var 0)) (CQuote "No"))
  , (Nil, CSplit (CQuote "A") (var 0) (CQuote "No"))
  , (Nil, CEq identity identity (CQuote "Same") (CQuote "Different"))
  , (Nil, CEq identity selfApply (CQuote "Same") (CQuote "Different"))
  , (Nil, CSplit identity (var 0) (CQuote "No"))
  , (Nil, CApp selfApply selfApply)
  , (Nil, CApp (CQuote "A") (CQuote "B"))
  , (Nil, var 0)
  , (Nil, "A")
  ]
  where
    var = CVar . numeral
    lam = CLam (CQuote Nil)
    selfApply = lam (CApp (var 0) (var 0))

-- | A function of one argument that captures nothing, and returns it.
identity :: Tree
identity = CLam (CQuote Nil) (CVar Zero)

-- | With the fewest steps that give a value, and with one fewer; or, of
-- what gives none, with some.
run :: (Tree, Tree) -> [Text]
run (env, code) = case find (isRight . outcome) [0 .. 60] of
  Just least -> concatMap stated [budget | budget <- [least - 1, least], budget >= 0]
  Nothing -> stated 60
  where
    outcome budget = eval budget env code
    stated budget =
      [ "_ : eval " <> shown budget <> " " <> tree env <> " " <> tree code <> " ≡ " <> result (outcome budget)
      , "_ = refl"
      , ""
      ]
    result = \case
      Right (v, depth) -> "just (" <> term (embed v :: Tm0) <> " , " <> shown depth <> ")"
      Left _ -> "nothing"

-- | Proofs the kernel accepts, with every rule among them, and then
-- proofs it refuses at the last step, for every refusal there is.
proofs :: [Proof]
proofs =
  [ Proof (Induct (Equal (bound IZ) (bound IZ)) forAtoms forPairs)
  , forAll "z" (implies (everything z) (Proof (Clash (Proof (Subst (Equal (bound IZ) "B") isA isB)))))
  , implies (And p q) (Proof (AndI (Proof (AndE2 both)) (Proof (AndE1 both))))
  , implies (Or p q) (Proof (OrE (assume (Or p q)) (Proof (OrI2 q (assume p))) (Proof (OrI1 (assume q) p))))
  , implies (Imp p q) (implies p (Proof (ImpE (assume (Imp p q)) (assume p))))
  , implies some (Proof (ExE "x" (assume some) (Proof (ExI "w" isSome x (assume (Equal x "A"))))))
  , implies Bot (Proof (BotE p (assume Bot)))
  , implies pairs (Proof (AndI (Proof (PairInj1 (assume pairs))) (Proof (PairInj2 (assume pairs)))))
  , Proof (EqDec x y)
  , numbers
  , Proof (Unfold numbers)
  , Proof (Cited "numbers" numbers)
  , Proof (EvalRun 5 Nil applied)
  , assume p
  , forAll "x" (assume (Equal x x))
  , Proof (ExE "x" (assume some) (assume (Equal x "A")))
  , Proof (ExE "x" (assume p) (assume p))
  , Proof (ExI "w" isSome x (refl y))
  , Proof (Fold (SameType 0) [TNat] (refl TNat))
  , Proof (Fold (SameType 0) [TNat, TNat] (refl TNat))
  , Proof (Unfold (refl x))
  , Proof (Unfold (assume (Atomic (SameType 0) [TNat])))
  , Proof (Clash (refl "A"))
  , Proof (Clash (assume pairs))
  , Proof (Clash (assume p))
  , Proof (Subst (Equal (bound IZ) "B") (refl "A") (refl "C"))
  , Proof (Subst (Equal (bound IZ) "B") (assume p) (assume p))
  , Proof (ImpE (assume (Imp p q)) (assume q))
  , Proof (ImpE (assume p) (assume p))
  , Proof (Induct (Equal (bound IZ) (bound IZ)) forPairs forPairs)
  , Proof (Induct (Equal (bound IZ) (bound IZ)) forAtoms forAtoms)
  , Proof (AndE1 (refl x))
  , Proof (AndE2 (refl x))
  , Proof (OrE (assume (Or p q)) (assume p) (assume q))
  , Proof (OrE (assume p) (assume p) (assume p))
  , Proof (BotE p (refl x))
  , Proof (AllE x (refl x))
  , Proof (PairInj1 (refl "A"))
  , Proof (PairInj2 (refl "A"))
  , Proof (EvalRun 4 Nil applied)
  ]
  where
    assume = Proof . Assume
    refl = Proof . Refl
    implies h r = Proof (ImpI h r)
    forAll v r = Proof (AllI v r)
    w, x, y, z :: Tm ctx
    w = free "w"
    x = free "x"
    y = free "y"
    z = free "z"
    p = Equal "A" x
    q = Equal "B" y
    both = assume (And p q)
    pairs = Equal (x :. y) (z :. w)
    forAtoms = forAll "x" (implies (instantiate x notPair) (refl x))
    forPairs = forAll "x" (forAll "y" (implies (Equal x x) (implies (Equal y y) (refl (x :. y)))))
    everything t = All "w" (Equal (weaken t) (bound IZ))
    isA = Proof (AllE "A" (assume (everything z)))
    isB = Proof (AllE "B" (assume (everything z)))
    isSome = Equal (bound IZ) "A"
    some = Ex "w" isSome
    numbers = Proof (Fold (SameType 0) [TNat, TNat] (Proof (OrI1 (Proof (AndI (refl TNat) (refl TNat))) others)))
    others = case unfold (SameType 0) [TNat, TNat] of
      Or _ rest -> rest
      _ -> Bot
    applied = CApp identity (CQuote "A")

checking :: Logic -> Proof -> [Text]
checking logic stated = ["_ :", checker] <> proofLines 2 stated <> made <> ["_ = refl", ""]
  where
    checker = if logic == Base then "  check" else "  checkMarkov"
    made = case checkWith logic stated of
      Left _ -> ["    ≡ nothing"]
      Right s -> shut (("    ≡ just (" <> hypotheses s.hyps <> " ⊦") : formula 3 s.concl)
    hypotheses g = Text.intercalate " ∷ " (map inline (Set.toList g) <> ["[]"])

-- | What a rule is given: something said outright, or a premise.
data Part
  = Said Text
  | Premise Proof

proofLines :: Int -> Proof -> [Text]
proofLines depth (Proof rule) = case rule of
  MarkovNil -> [pad <> name]
  _ -> shut (shut ((pad <> "(proof (" <> name) : concatMap part parts))
  where
    (name, parts) = given rule
    pad = Text.replicate (2 * depth) " "
    part = \case
      Said text -> [pad <> "  " <> text]
      Premise premise -> proofLines (depth + 1) premise

given :: Rule Proof -> (Text, [Part])
given = \case
  Assume p -> ("Assume", [fm p])
  ImpI p a -> ("ImpI", [fm p, Premise a])
  ImpE a b -> ("ImpE", [Premise a, Premise b])
  AndI a b -> ("AndI", [Premise a, Premise b])
  AndE1 a -> ("AndE1", [Premise a])
  AndE2 a -> ("AndE2", [Premise a])
  OrI1 a q -> ("OrI1", [Premise a, fm q])
  OrI2 p a -> ("OrI2", [fm p, Premise a])
  OrE a b c -> ("OrE", [Premise a, Premise b, Premise c])
  BotE p a -> ("BotE", [fm p, Premise a])
  AllI v a -> ("AllI", [named v, Premise a])
  AllE t a -> ("AllE", [tm t, Premise a])
  ExI _ q t a -> ("ExI", [fm q, tm t, Premise a])
  ExE v a b -> ("ExE", [named v, Premise a, Premise b])
  Refl t -> ("Refl", [tm t])
  Subst motive a b -> ("Subst", [fm motive, Premise a, Premise b])
  PairInj1 a -> ("PairInj1", [Premise a])
  PairInj2 a -> ("PairInj2", [Premise a])
  Clash a -> ("Clash", [Premise a])
  EqDec s t -> ("EqDec", [tm s, tm t])
  Induct motive a b -> ("Induct", [fm motive, Premise a, Premise b])
  Fold p args a -> ("Fold", [Said (predicate p), Said (listed (map term args)), Premise a])
  Unfold a -> ("Unfold", [Premise a])
  EvalRun budget env code -> ("EvalRun", [Said (shown budget), Said (tree env), Said (tree code)])
  MarkovNil -> ("MarkovNil", [])
  Cited v a -> ("Cited", [Said (shown v), Premise a])
  where
    fm :: Fm ctx -> Part
    fm = Said . inline
    tm t = Said ("(" <> term t <> ")")
    named v = Said ("(named " <> shown v <> ")")

formula :: Int -> Fm ctx -> [Text]
formula depth = \case
  Equal s t -> leaf ("(Equal (" <> term s <> ") (" <> term t <> "))")
  Atomic p ts -> leaf ("(Atomic " <> predicate p <> " " <> listed (map term ts) <> ")")
  Bot -> leaf "Bot"
  And p q -> node "And" [formula (depth + 1) p, formula (depth + 1) q]
  Or p q -> node "Or" [formula (depth + 1) p, formula (depth + 1) q]
  Imp p q -> node "Imp" [formula (depth + 1) p, formula (depth + 1) q]
  All _ p -> node "All" [formula (depth + 1) p]
  Ex _ p -> node "Ex" [formula (depth + 1) p]
  where
    pad = Text.replicate (2 * depth) " "
    leaf text = [pad <> text]
    node name parts = shut ((pad <> "(" <> name) : concat parts)

-- | On one line.
inline :: Fm ctx -> Text
inline = Text.unwords . map Text.strip . formula 0

-- | With a bracket closed at the end.
shut :: [Text] -> [Text]
shut ls = init ls <> [last ls <> ")"]

predicate :: Pred -> Text
predicate = \case
  Evaluates -> "Evaluates"
  SameType level -> "(SameType " <> integer level <> ")"
  SameMember level -> "(SameMember " <> integer level <> ")"
  where
    integer :: Int -> Text
    integer i
      | i >= 0 = "(+ " <> shown i <> ")"
      | otherwise = "-[1+ " <> shown (negate (i + 1)) <> " ]"

listed :: [Text] -> Text
listed ts = "(" <> Text.intercalate " ∷ " (ts <> ["[]"]) <> ")"

tree :: Tree -> Text
tree t = "(" <> term (embed t :: Tm0) <> ")"

-- | A pair on the left of a pair is in brackets; the rest associate to
-- the right, as they are written.
term :: Tm ctx -> Text
term t = Text.intercalate " ∙ " (map part (spine t))
  where
    spine = \case
      l :. r -> l : spine r
      leaf -> [leaf]
    part = \case
      Atom a -> "atom " <> shown a
      Var (Free x) -> "` " <> shown x
      Var (Bound i) -> "# " <> shown (idxToInt i) <> "F"
      pair -> "(" <> term pair <> ")"

shown :: Show a => a -> Text
shown = Text.pack . show
