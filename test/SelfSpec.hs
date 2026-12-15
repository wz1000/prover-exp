module SelfSpec (tests) where

import Control.Monad (foldM, forM_)
import Data.Either (isLeft, isRight)
import Data.List (find, sort)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Text.IO qualified as Text
import DeBruijn (pattern IZ)
import Test.Tasty (TestTree, testGroup, withResource)
import Test.Tasty.HUnit (Assertion, assertBool, assertEqual, assertFailure, testCase, (@?=))

import Encode qualified
import Kernel.Code
import Kernel.Definition (arity)
import Kernel.Formula
import Kernel.Thm
import Kernel.Tree
import Recheck (answer, recheck, recheckBundle)
import Script.Load
import Script.Run (Context (..))
import Surface.Compile (Globals)

budget :: Int
budget = maxBound

loaded :: FilePath -> IO Loaded
loaded file =
  load (fmap Just . Text.readFile) 10000000 file >>= either (assertFailure . Text.unpack) pure

-- | A function of the checker.
function :: IO Globals -> Text -> IO Tree
function self name = self >>= maybe (assertFailure "not defined") pure . Map.lookup name

-- | The checker answers for the proof what the kernel does.
agrees :: IO Globals -> Proof -> Assertion
agrees self p = do
  checker <- function self "check"
  recheck budget checker p @?= Right (Encode.verdict (check p))
  numberedAgrees self WithMarkov (share p)

numberedAgrees :: IO Globals -> Logic -> Bundle -> Assertion
numberedAgrees self mode graph = do
  checker <- function self (if mode == Base then "checkNumberedBase" else "checkNumberedMarkov")
  convert <- function self "numberSyntax"
  let number names input = case foldM (answer budget) convert [names, input] of
        Right (tree :. labels) -> pure (tree, labels)
        _ -> assertFailure "numberSyntax failed"
      sorted ("Proved" :. (unlist -> Just hyps) :. rest) = "Proved" :. list (sort hyps) :. rest
      sorted other = other
  (tree, names) <- number Nil (Encode.encodeBundle graph)
  (expected, final) <- number names (Encode.verdict (checkBundleWith mode graph))
  assertEqual "a variable in the verdict was absent from the proof" names final
  answer budget checker tree @?= Right (sorted expected)

accepted, refused :: IO Globals -> String -> Proof -> TestTree
accepted self name p = testCase name $ do
  assertBool "the kernel refuses it" (isRight (check p))
  agrees self p
refused self name p = testCase name $ do
  assertBool "the kernel accepts it" (isLeft (check p))
  agrees self p

-- | The checker refuses a tree given as a proof that cites nothing,
-- naming the rule.
notAProof :: IO Globals -> String -> Tree -> Tree -> TestTree
notAProof self name rule tree = testCase name $ do
  checker <- function self "check"
  answer budget checker (list [Nil, tree]) @?= Right (list ["Refused", rule])

-- | The checker proves each theorem of a file as stated.
theory :: IO Globals -> FilePath -> TestTree
theory self file = testCase file $ do
  checker <- function self "check"
  theorems <- (.proved) <$> loaded file
  mapM_
    ( \(name, thm) ->
        assertEqual
          (Text.unpack name)
          (Right (Encode.verdict (Right (Sequent thm.hyps thm.concl))))
          (recheck budget checker thm.proof)
    )
    (reverse theorems)

-- | Made to cite nothing, a proof proves for the checker, given no proofs
-- to cite, what it proves for the kernel.
alone :: IO Globals -> String -> Proof -> TestTree
alone self name p = testCase name $ do
  checker <- function self "check"
  tree <- either (assertFailure . show) pure (Encode.standalone p)
  answer budget checker (list [Nil, tree]) @?= Right (Encode.verdict (check p))

-- | The same of each theorem of a file.
theoryAlone :: IO Globals -> FilePath -> TestTree
theoryAlone self file = testCase file $ do
  checker <- function self "check"
  theorems <- (.proved) <$> loaded file
  mapM_
    ( \(name, thm) -> do
        tree <- either (assertFailure . show) pure (Encode.standalone thm.proof)
        assertEqual
          (Text.unpack name)
          (Right (Encode.verdict (Right (Sequent thm.hyps thm.concl))))
          (answer budget checker (list [Nil, tree]))
    )
    (reverse theorems)

infixl 1 |>

(|>) :: Proof -> (Proof -> Rule Proof) -> Proof
d |> rule = Proof (rule d)

assume :: Fm0 -> Proof
assume = Proof . Assume

refl :: Tm0 -> Proof
refl = Proof . Refl

x, y :: Tm ctx
x = free "x"
y = free "y"

xIsA, xIsB, yIsB, aIsB, someIsA :: Fm0
xIsA = Equal x "A"
xIsB = Equal x "B"
yIsB = Equal y "B"
aIsB = Equal "A" "B"
someIsA = Ex "z" isA

isA, isB, selfEqual :: Fm1
isA = Equal (bound IZ) "A"
isB = Equal (bound IZ) "B"
selfEqual = Equal (bound IZ) (bound IZ)

both :: Proof
both = Proof (AndI (assume xIsA) (assume yIsB))

atomCase, pairCase :: Proof
atomCase = refl x |> ImpI (instantiate x notPair) |> AllI "x"
pairCase = refl (x :. y) |> ImpI (Equal y y) |> ImpI (Equal x x) |> AllI "y" |> AllI "x"

-- | The tree that every tree equals, if there were one.
equalsAll :: Tm ctx -> Fm ctx
equalsAll t = All "w" (Equal (weaken t) (bound IZ))

-- | @∀z. ¬(∀w. z = w)@, since @A@ and @B@ differ.
nothingEqualsAll :: Proof
nothingEqualsAll =
  Proof (Subst isB (h |> AllE "A") (h |> AllE "B"))
    |> Clash
    |> ImpI (equalsAll (free "z"))
    |> AllI "z"
  where
    h = assume (equalsAll (free "z"))

-- | A predicate unfolded and folded back.
roundTrip :: Pred -> [Tm0] -> Proof
roundTrip predicate args = assume holds |> Unfold |> Fold predicate args |> ImpI holds
  where
    holds = Atomic predicate args

citedTwice, citingAnother :: Proof
citedTwice = Proof (AndI lemma lemma)
  where
    lemma = Proof (Cited "lemma" (assume aIsB |> ImpI aIsB))
citingAnother = Proof (Cited "twice" citedTwice) |> AndE1

colliding :: Proof
colliding = Proof (AndI (named "A") (named "B"))
  where
    named t = Proof (Cited "lemma" (refl t))

identity, selfApply :: Tree
identity = CLam (CQuote Nil) (CVar Zero)
selfApply = CLam (CQuote Nil) (CApp (CVar Zero) (CVar Zero))

orbits :: TestTree
orbits = withResource ((.context.globals) <$> loaded "examples/orbits.px") (const (pure ())) $ \programs ->
  let call name args = do
        f <- function programs name
        either (assertFailure . show) pure (foldM (answer 10000000) f args)
      slot n = "Slot" :. numeral n
      some t = list ["Some", t]
      simulated checker names bundle = do
        f <- function programs checker
        packet <- call "recode" [names, bundle]
        result <- call "slotCall" [numeral 80, f, packet]
        ordinary <- either (assertFailure . show) pure (answer budget f bundle)
        expected <- call "recode" [names, ordinary]
        result @?= some expected
   in testGroup
        "proof search up to renaming"
        [ testCase "all height-two trees round-trip through both numberings" $ do
            let atoms = ["p", "q", "r", "s"]
                grow ts = atoms ++ [a :. b | a <- ts, b <- ts]
                concrete = grow (grow atoms)
                packets names = do
                  encoded <- mapM (\t -> call "recode" [names, t]) concrete
                  mapM (\t -> call "restore" [names, t]) encoded >>= (@?= concrete)
                  mapM (\t -> call "fits" [numeral 4, t]) encoded >>= (@?= map (const "True") encoded)
                  pure (Set.fromList encoded)
            forward <- packets (list atoms)
            backward <- packets (list (reverse atoms))
            Set.size forward @?= 404
            forward @?= backward
        , testCase "fixed names and the literal marker survive quotation" $ do
            let tree = CQuote (list ["Slot", "p", "q", "p"])
                expected = CQuote (list ["Slot" :. "Slot", slot 0, slot 1, slot 0])
                test = Clo (list ["Slot"]) (CQuote "target")
            call "recode" [list ["p", "q"], tree] >>= (@?= expected)
            escaped <- call "literal" [test]
            call "recode" [list ["p", "q"], test] >>= (@?= escaped)
            call "recode" [list ["p"], list ["True", "target", "p"]]
              >>= (@?= list ["True", "target", slot 0])
            call "restore" [list ["p", "q"], expected] >>= (@?= tree)
            let split = CSplit (CQuote (slot 0)) (CQuote "Pair") (CQuote "Atom")
            call "slotEval" [Zero, Nil, split] >>= (@?= some "Atom")
            call "slotEval" [Zero, slot 0, CVar Zero] >>= (@?= "None")
        , testCase "two binders must be distinct to bind the outer variable" $ do
            proofTree <- call "generalize" [slot 0, slot 1]
            call "main" [] >>= (@?= proofTree)
            test <- function programs "testTwo"
            captured <- call "generalize" [slot 0, slot 0]
            call "slotCall" [numeral 50, test, captured] >>= (@?= some "False")
            call "slotCall" [Zero, test, proofTree] >>= (@?= "None")
            call "slotCall" [numeral 50, test, proofTree] >>= (@?= some "True")
            call "checkBase" [proofTree] >>= (@?= list ["Refused", "Refl"])
        , testCase "a citation key is shared with its use" $ do
            let entry = "p" :. list ["Refl", list ["Const", "A"]]
                cite key = list [list [entry], list ["Cite", key]]
            simulated "checkBase" (list ["p"]) (cite "p")
            simulated "checkBase" (list ["p", "q"]) (cite "q")
        , testCase "bounded packets allow gaps and reject undeclared slots" $ do
            test <- function programs "testTwo"
            let candidate n = numeral n :. numeral 50 :. Nil
                      :. list ["AllI", slot 2, list ["AllI", slot 0, list ["Refl", list ["Free", slot 2]]]]
            call "packetTest" [test, candidate 3] >>= (@?= "True")
            call "packetTest" [test, candidate 2] >>= (@?= "False")
            call "fits" [Zero, "Slot"] >>= (@?= "False")
            call "fits" [Zero, "Slot" :. "Slot"] >>= (@?= "True")
        , testCase "a partial test cannot block later candidates" $ do
            let loop = CApp selfApply selfApply
                onPair = Clo Nil (CSplit (CVar Zero) (CQuote "True") loop)
            call "findInput" ["p", onPair] >>= (@?= "p" :. "p")
            call "dovetail" ["p", onPair] >>= (@?= "True")
        , testCase "EvalRun sees an atom and charges the original steps" $ do
            let code = CSplit (CQuote "p") (CQuote "wrong") (CQuote "p")
                proof steps = Proof (EvalRun steps Nil code)
            assertBool "three steps suffice" (isRight (check (proof 3)))
            assertBool "two steps do not" (isLeft (check (proof 2)))
            simulated "checkBase" (list ["p"]) (Encode.bundle (proof 3))
            simulated "checkBase" (list ["p"]) (Encode.bundle (proof 2))
        , testCase "the Markov citation retains its mode" $ do
            let bundle = Encode.bundle (Proof MarkovNil)
            simulated "checkBase" Nil bundle
            simulated "checkMarkov" Nil bundle
        , testCase "a repeated user key shadows the Markov entry in both modes" $ do
            let key = list ["MarkovNil"]
                entry value = key :. list ["Refl", list ["Const", value]]
                bundle = list [list [entry "A", entry "B"], list ["Cite", key]]
                b = list ["Const", "B"]
                expected = list ["Proved", Nil, list ["Equal", b, b]]
            call "checkBase" [bundle] >>= (@?= expected)
            call "checkMarkov" [bundle] >>= (@?= expected)
        ]

numbered :: IO Globals -> TestTree
numbered programs =
  let call name proof = do
        checker <- function programs name
        either (assertFailure . show) pure (answer budget checker (list [Nil, proof]))
      variable k = list ["Free", k]
      reflexive k = list ["Refl", variable k]
      bind k = list ["AllI", k, reflexive k]
      indices = [Nil, "I" :. Nil, "O" :. "I" :. Nil, foldr (:.) Nil (replicate 80 "I")]
      invalid = ["x", Zero, "O" :. Nil, "I" :. "O" :. Nil, "I" :. "Bad", "Bad" :. "I" :. Nil]
   in testGroup "numbered variables"
        [ testCase "relinking equals compiling with just the three guards changed" $ do
            let source path = do
                  raw <- Text.readFile path
                  pure . Just $ case path of
                    "self/formula.px" -> "import keys\n" <> Text.replace "Free x -> isAtom x" "Free x -> isIndex x" raw
                    "self/check.px" -> Text.replace "isAtom x" "isIndex x" raw
                    _ -> raw
            direct <- load source 10000000 "self/check.px" >>= either (assertFailure . Text.unpack) pure
            forM_ [("checkBase", "checkNumberedBase"), ("checkMarkov", "checkNumberedMarkov")] $ \(old, new) -> do
              actual <- function programs new
              expected <- function (pure direct.context.globals) old
              assertBool (Text.unpack new) (actual == expected)
        , testCase "binary names can be bound, including zero" $ do
            let b = list ["Bound", Zero]
            forM_ indices $ \k ->
              call "checkNumberedBase" (bind k) >>= (@?= list ["Proved", Nil, list ["All", list ["Equal", b, b]]])
        , testCase "noncanonical identifiers fail even in vacuous binders" $
            forM_ invalid $ \k -> do
              let simple = list ["Refl", list ["Const", Nil]]
              call "checkNumberedBase" (reflexive k) >>= (@?= list ["Refused", "Refl"])
              call "checkNumberedBase" (list ["AllI", k, simple]) >>= (@?= list ["Refused", "AllI"])
              call "checkNumberedBase" (list ["ExE", k, list ["Assume", list ["Ex", "Bot"]], simple])
                >>= (@?= list ["Refused", "ExE"])
        , testCase "a literal binary index is still a pair" $ do
            let value = list ["Const", "I" :. Nil]
            call "checkNumberedBase" (list ["Clash", list ["Refl", value]]) >>= (@?= list ["Refused", "Clash"])
        , testCase "variable numbering follows first use and leaves literal data untouched" $ do
            convert <- function programs "numberBundle"
            let rename a b = answer budget convert (Encode.bundle (refl (free a :. free b :. free a :. "x")))
                pair s t = list ["Pair", s, t]
                first = variable Nil
                second = variable ("I" :. Nil)
                term = pair first (pair second (pair first (list ["Const", "x"])))
            rename "x" "y" @?= Right (list [Nil, list ["Refl", term]])
            rename "x" "y" @?= rename "I" "Nil"
            assertBool "identified two variables" (rename "x" "y" /= rename "x" "x")
        , testCase "binary carries and repeated names across citations" $ do
            convert <- function programs "numberBundle"
            let graph k ks = list [list [Nil :. reflexive k], foldr bothProofs (list ["Cite", Nil]) ks]
                bothProofs i rest = list ["AndI", reflexive i, rest]
                keys = ["I" :. Nil, "O" :. "I" :. Nil, Nil, "I" :. "I" :. Nil, "O" :. "O" :. "I" :. Nil]
            answer budget convert (graph "a" ["b", "c", "a", "d", "e"]) @?= Right (graph Nil keys)
        , testCase "syntax in constants, code and environments stays opaque" $ do
            convert <- function programs "numberBundle"
            let literal = list ["AllI", "x", reflexive "x"]
                constant = list ["Refl", list ["Const", literal]]
                run = list ["EvalRun", "I" :. Nil, literal, CQuote literal]
                graph k = list [Nil, list ["AndI", run, list ["AndI", constant, bind k]]]
            answer budget convert (graph "Const") @?= Right (graph Nil)
        , testCase "free identifiers agree across table entries, motives and open conclusions" $ do
            let g = Bundle [(0, Apply (Assume xIsA)), (1, Apply (Assume yIsB))]
                  (Apply (AndI (Cite 1) (Apply (AllI "y" (Cite 0)))))
                h = Bundle [(0, Apply (Refl x))]
                  (Apply (Subst (Equal (bound IZ) x) (Cite 0) (Cite 0)))
                j = share (roundTrip Evaluates [free "$0", x, CQuote y, free "$1"])
            mapM_ (numberedAgrees programs Base) [g, h, j]
        ]

tests :: TestTree
tests = withResource ((.context.globals) <$> loaded "self/numbered.px") (const (pure ())) $ \self ->
  testGroup
    "the checker written in the language"
    [ testCase "MarkovNil is a fixed entry disjoint from theorem names" $ do
        base <- function self "checkBase"
        extended <- function self "checkMarkov"
        let leaf = Proof MarkovNil
            named = Proof (Cited "MarkovNil" (refl "A"))
            nested = Proof (AndI named (Proof (Cited "mp" leaf)))
            agreesWith checker logic p =
              recheck budget checker p @?= Right (Encode.verdict (checkWith logic p))
        agreesWith base Base named
        agreesWith extended WithMarkov leaf
        agreesWith extended WithMarkov nested
        agreesWith extended WithMarkov (assume markovNil)
        recheck budget base nested @?= Right (list ["Refused", "Cite"])
        quoted <- either (assertFailure . show) pure (Encode.standalone nested)
        answer budget extended (list [Nil, quoted]) @?= Right (Encode.verdict (checkWith WithMarkov nested))
        answer budget base (list [Nil, quoted]) @?= Right (list ["Refused", "Cite"])
        answer budget extended (list [Nil, list ["MarkovNil", "Bot"]]) @?= Right (list ["Refused", "Proof"])
    , orbits
    , numbered self
    , testCase "bundle labels are binary positions independent of source names" $ do
        let graph a b = Encode.bundle (Proof (Cited b (Proof (Cited a (refl "A")))))
            zero = Nil
            one = "I" :. Nil
            cite key = list ["Cite", key]
            table = list [zero :. Encode.proof (refl "A"), one :. cite zero]
        graph "left" "right" @?= list [table, cite one]
        graph "left" "right" @?= graph "MarkovNil" "MarkovNil"
    , testCase "the same table and root replay in both checkers" $ do
        let entry = (0, Apply (Assume aIsB))
            graphs =
              [ Bundle [] (Cite 5)
              , Bundle [(0, Cite 0)] (Cite 0)
              , Bundle [(1, Cite 0), entry] (Cite 1)
              , Bundle [entry, (1, Cite 0), (0, Apply (Refl x))] (Cite 1)
              , Bundle [entry, (0, Apply (AndE1 (Cite 0)))] (Cite 0)
              , Bundle [entry] (Apply (ImpI aIsB (Cite 0)))
              , Bundle [(42, Apply MarkovNil)] (Cite 42)
              , Bundle [(44, Cite 99), entry] (Cite 0)
              , share colliding
              ]
        forM_ [(Base, "checkBase"), (WithMarkov, "checkMarkov")] $ \(mode, name) -> do
          checker <- function self name
          forM_ graphs $ \graph -> do
            recheckBundle budget checker graph @?= Right (Encode.verdict (checkBundleWith mode graph))
            numberedAgrees self mode graph
    , theory self "examples/WithMarkov/Continuity/markovrule.px"
    , testGroup
        "accepts what the kernel accepts"
        [ accepted self "Assume" (assume aIsB)
        , accepted self "ImpI" (assume aIsB |> ImpI aIsB)
        , accepted self "ImpI, of a hypothesis not used" (assume aIsB |> ImpI xIsA)
        , accepted self "ImpE" (Proof (ImpE (assume (Imp xIsA yIsB)) (assume xIsA)))
        , accepted self "AndE1" (both |> AndE1)
        , accepted self "AndE2" (both |> AndE2)
        , accepted self "OrE" $
            Proof (OrE (assume (Or xIsA yIsB)) (assume xIsA |> OrI2 yIsB) (assume yIsB |> (`OrI1` xIsA)))
        , accepted self "BotE" (assume Bot |> BotE aIsB)
        , accepted self "AllE" (refl x |> AllI "x" |> AllE "B")
        , accepted self "AllE, at a variable named like a bound one" $
            nothingEqualsAll |> AllE (free "w")
        , accepted self "AllE, leaving a term without variables" $
            assume (All "w" (Equal (bound IZ :. "B") (bound IZ))) |> AllE "A"
        , accepted self "ExE" $
            Proof (ExE "x" (assume someIsA) (assume xIsA |> ExI "z" isA x)) |> ImpI someIsA
        , accepted self "Subst" $
            Proof (Subst (Equal (bound IZ) x) (assume (Equal x y)) (refl x))
        , accepted self "PairInj1" (assume (Equal (x :. "A") (y :. "B")) |> PairInj1)
        , accepted self "PairInj2" (assume (Equal (x :. "A") (y :. "B")) |> PairInj2)
        , accepted self "PairInj1, of a pair without variables" $
            assume (Equal ("A" :. "B") (x :. y)) |> PairInj1
        , accepted self "Clash, of atoms" (assume aIsB |> Clash)
        , accepted self "Clash, of an atom and a pair" (assume (Equal "A" (x :. y)) |> Clash)
        , accepted self "Clash, of a pair and an atom" (assume (Equal ("A" :. "B") "A") |> Clash)
        , accepted self "EqDec" (Proof (EqDec x (y :. "A")))
        , accepted self "Induct" (Proof (Induct selfEqual atomCase pairCase))
        , testGroup
            "Unfold, Fold"
            [ accepted self (show predicate) (roundTrip predicate args)
            | predicate <- [Evaluates, SameType 0, SameType 2, SameMember 0, SameMember 2]
            , let args = take (arity predicate) (map free ["k", "r", "c", "v"])
            ]
        , accepted self "Unfold, Fold, at trees" $
            roundTrip Evaluates [numeral 1, Nil, CApp (embed identity) (CQuote "A"), "A"]
        , accepted self "EvalRun" (Proof (EvalRun 100 Nil (CApp identity (CQuote "A"))))
        , accepted self "a proof cited twice" citedTwice
        , accepted self "different proofs with the same name" colliding
        , accepted self "a cited proof that cites another" citingAnother
        , testCase "the first citation is available before encoding the next" $ do
            let first = Proof (Cited "first" (refl x))
                later = Proof (Cited "later" (refl (error "later proof forced")))
            case Encode.bundle (Proof (AndI first later)) of
              (entry :. _) :. _ -> entry @?= (Nil :. Encode.proof (refl x))
              _ -> assertFailure "missing first citation"
        ]
    , testGroup
        "proves the same of a proof made to cite nothing"
        [ alone self "a proof cited twice" citedTwice
        , alone self "different proofs with the same name" colliding
        , alone self "a cited proof that cites another" citingAnother
        , alone self "a proof that has a name" (Proof (Cited "named" citedTwice))
        , testCase "but none that cites one with a hypothesis" $
            assertBool "made to cite nothing" . isLeft . Encode.standalone $
              Proof (AndI (Proof (Cited "lemma" (assume xIsA))) (assume yIsB)) |> ImpI xIsA
        , theoryAlone self "theories/Shared/Computability/computability.px"
        , testCase "PX checks the bundle before and after numbering and its standalone proof" $ do
            proved <- (.proved) <$> loaded "examples/Shared/Checking/bundle.px"
            map fst proved @?= ["accepted_numbered", "accepted_bundle", "accepted_standalone", "twice", "swap"]
        ]
    , testGroup
        "refuses what the kernel refuses, by the same rule"
        [ refused self "ImpE, of another antecedent" $
            Proof (ImpE (assume (Imp xIsA yIsB)) (assume yIsB))
        , refused self "ImpE, of what is not an implication" $
            Proof (ImpE (assume xIsA) (assume xIsA))
        , refused self "AndE1" (assume xIsA |> AndE1)
        , refused self "AndE2" (assume xIsA |> AndE2)
        , refused self "OrE, to two conclusions" $
            Proof (OrE (assume (Or xIsA yIsB)) (assume xIsA) (assume yIsB))
        , refused self "OrE, of what is not a disjunction" $
            Proof (OrE (assume xIsA) (assume xIsA) (assume xIsA))
        , refused self "BotE" (assume xIsA |> BotE aIsB)
        , refused self "AllI, of a variable a hypothesis mentions" (assume xIsA |> AllI "x")
        , refused self "AllE" (assume xIsA |> AllE "B")
        , refused self "ExI, at another witness" (refl "A" |> ExI "z" isA "B")
        , refused self "ExE, the witness in the conclusion" $
            Proof (ExE "x" (assume someIsA) (assume xIsA))
        , refused self "ExE, the witness in another hypothesis" $
            Proof . ExE "x" (assume someIsA) $
              Proof (AndI (assume xIsA) (assume xIsB |> ExI "z" isB x)) |> AndE2
        , refused self "ExE, the witness in the existential" $
            Proof . ExE "x" (assume (Ex "z" (Equal (bound IZ) x))) $
              Proof (AndI (assume (Equal x x)) (refl "A")) |> AndE2
        , refused self "ExE, of what is not an existential" $
            Proof (ExE "x" (assume xIsA) (assume aIsB))
        , refused self "Subst, by what is not an equation" $
            Proof (Subst (Equal (bound IZ) x) (assume Bot) (refl x))
        , refused self "Subst, in something else" $
            Proof (Subst (Equal (bound IZ) x) (assume (Equal x y)) (refl y))
        , refused self "PairInj1" (assume aIsB |> PairInj1)
        , refused self "PairInj2" (assume (Equal (x :. y) "A") |> PairInj2)
        , refused self "Clash, of an atom and itself" (assume (Equal "A" "A") |> Clash)
        , refused self "Clash, of a variable" (assume xIsA |> Clash)
        , refused self "Clash, of two pairs" (assume (Equal ("A" :. "B") ("B" :. "A")) |> Clash)
        , refused self "Induct, the atom case" (Proof (Induct selfEqual pairCase pairCase))
        , refused self "Induct, the pair case" (Proof (Induct selfEqual atomCase atomCase))
        , refused self "Fold, at other arguments" $
            assume (Eval (free "k") (free "r") (free "c") (free "v"))
              |> Unfold
              |> Fold Evaluates [free "k", free "r", free "c", "A"]
        , refused self "Fold, of too few arguments" $
            assume (Eval (free "k") (free "r") (free "c") (free "v"))
              |> Unfold
              |> Fold Evaluates [free "k", free "r", free "c"]
        , refused self "Unfold, of too few arguments" $
            assume (Atomic (SameType 0) [free "a"]) |> Unfold
        , refused self "Unfold, of what is no predicate" (assume aIsB |> Unfold)
        , refused self "EvalRun, of a program that loops" $
            Proof (EvalRun 100 Nil (CApp selfApply selfApply))
        , refused self "EvalRun, of a program that is stuck" $
            Proof (EvalRun 100 Nil (CApp (CQuote "A") (CQuote "B")))
        , refused self "a rule after one that is refused" $
            Proof (AndI (assume xIsA) (assume xIsA |> AndE1)) |> ImpI xIsA
        , refused self "a cited proof that is refused" $
            Proof (Cited "lemma" (assume xIsA |> AndE1)) |> ImpI xIsA
        ]
    , testCase "runs a program for exactly as many steps as the kernel" $ do
        append <- function self "append"
        let code = CApp (CApp (CQuote append) (CQuote (list ["A", "B"]))) (CQuote (list ["C"]))
            within steps = Proof (EvalRun steps Nil code)
        case find (isRight . check . within) [0 .. 10000] of
          Nothing -> assertFailure "no value"
          Just enough -> mapM_ (agrees self . within) [0, enough - 1, enough, enough + 1]
    , testGroup
        "refuses what is not a proof"
        [ testCase "what is not proofs and a proof" $ do
            checker <- function self "check"
            answer budget checker "Junk" @?= Right (list ["Refused", "Proof"])
        , notAProof self "an atom" "Proof" "Junk"
        , notAProof self "the name of no proof" "Cite" (list ["Cite", "nothing"])
        , notAProof self "a rule there is not" "Proof" $
            list ["Trust", Encode.formula aIsB]
        , notAProof self "a rule short of an argument" "Proof" $
            list ["ImpE", Encode.proof (assume aIsB)]
        , notAProof self "a formula that is not one" "Assume" $
            list ["Assume", "Junk"]
        , notAProof self "a predicate there is not" "Assume" $
            list ["Assume", list ["Atomic", "Holds", Nil]]
        , notAProof self "a variable bound by nothing" "Refl" $
            list ["Refl", list ["Bound", Zero]]
        , notAProof self "a variable bound further out than the formula reaches" "Assume" $
            list ["Assume", list ["All", list ["Equal", list ["Bound", numeral 1], list ["Bound", Zero]]]]
        , notAProof self "a pair of trees not written as a tree" "Refl" $
            list ["Refl", list ["Pair", list ["Const", "A"], list ["Const", "B"]]]
        , notAProof self "a variable that is not a name" "AllI" $
            list ["AllI", "x" :. "y", Encode.proof (refl x)]
        , notAProof self "arguments that are not a list" "Fold" $
            list ["Fold", "Evaluates", "Junk", Encode.proof (assume aIsB)]
        , notAProof self "a count that is not a number" "EvalRun" $
            list ["EvalRun", "Junk", Nil, CQuote "A"]
        ]
    , testGroup
        "proves what the theories prove"
        [ theory self "theories/Shared/Types/types.px"
        , theory self "theories/Shared/Computability/computability.px"
        , theory self "theories/Shared/Types/parametricity.px"
        , theory self "theories/Shared/Mathematics/pigeonhole.px"
        , theory self "theories/Shared/Evaluation/depth.px"
        , theory self "theories/Shared/Evaluation/determinism.px"
        , theory self "theories/Shared/Evaluation/evaluation.px"
        , theory self "theories/Shared/Evaluation/bounded.px"
        , theory self "theories/Shared/Types/members.px"
        , theory self "theories/Shared/Computability/recursion.px"
        ]
    ]
