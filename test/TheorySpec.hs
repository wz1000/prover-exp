module TheorySpec (tests, heaviest) where

import Control.Concurrent.MVar (modifyMVar, newMVar, swapMVar)
import Control.Monad (forM_, void)
import Data.Map qualified as Map
import Data.Maybe (listToMaybe)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Text.IO qualified as Text
import Data.Void (absurd)
import DeBruijn
  ( pattern I1
  , pattern I2
  , pattern I3
  , pattern I4
  , pattern I5
  , pattern I6
  , pattern I7
  , pattern IZ
  )
import Test.Tasty (TestName, TestTree, testGroup, withResource)
import Test.Tasty.HUnit (Assertion, assertEqual, assertFailure, testCase, (@?=))

import AgdaSpec qualified
import Encode qualified
import Kernel.Code
import Kernel.Formula
import Kernel.Thm
import Kernel.Tree
import Markov (citation, markovNil)
import Recheck (recheck)
import Recheck qualified
import Script.Load
import Script.Elaborate qualified as Elaborate
import Script.Run (Context (..), prove)
import Surface.Parser (parseFormula)
import Surface.Syntax qualified as Syntax

textOf :: FilePath -> IO (Maybe Text)
textOf = fmap Just . Text.readFile

budget :: Int
budget = 10000000

-- Comparing the first generated ticket already visits over 20 million forks.
ticketBudget :: Int
ticketBudget = 300000000

treeSize :: Tree -> (Int, Int, Set.Set Tree)
treeSize (Atom a) = (0, 0, Set.singleton (Atom a))
treeSize (l :. r) = (1 + max hl hr, 1 + fl + fr, al <> ar)
  where
    (!hl, !fl, !al) = treeSize l
    (!hr, !fr, !ar) = treeSize r
treeSize (Var v) = absurd v

checked :: FilePath -> IO Loaded
checked = checkedAt Nothing

-- | A file checked, at a level if given.
checkedAt :: Maybe Int -> FilePath -> IO Loaded
checkedAt level file = loadAt textOf budget level file >>= either (assertFailure . Text.unpack) pure

-- | A group of tests whose theories are each checked once for all of them,
-- and let go after the last.
sharing :: TestName -> ((FilePath -> IO Loaded) -> [TestTree]) -> TestTree
sharing name members =
  withResource (newMVar mempty) (\cache -> void (swapMVar cache mempty)) $ \theories ->
    testGroup name . members $ \file -> do
      cache <- theories
      modifyMVar cache $ \known ->
        loadMore textOf budget known file
          >>= either (assertFailure . Text.unpack) (\(loaded, now) -> pure (now, loaded))

-- | The theorems a file proves, latest first.
theory :: FilePath -> IO [(Text, Thm)]
theory file = (.proved) <$> checked file

replay :: Loaded -> Assertion
replay loaded = forM_ loaded.proved $ \(name, thm) ->
  assertEqual (Text.unpack name)
    (Right (Sequent thm.hyps thm.concl))
    (either (Left . show) Right (check thm.proof))

-- Share imported derivations once across a family of closed theorems.
replayTogether :: [Loaded] -> Assertion
replayTogether files = do
  let thms = concatMap (map snd . (.proved)) files
      goal = foldr (And . (.concl)) (Equal Nil Nil) thms
      proof = foldr (\th rest -> Proof (AndI th.proof rest)) (Proof (Refl Nil)) thms
  case check proof of
    Left err -> assertFailure (show err)
    Right result -> result @?= Sequent mempty goal

-- Reuse checked imports and rebuild local derivations in declaration order.
replayLocal :: Loaded -> Assertion
replayLocal file = go imports (reverse file.proved)
  where
    imports = foldr (Map.delete . fst) file.context.theorems file.proved
    rebuild known (Proof (Cited name _)) | Just th <- Map.lookup name known = Right th
    rebuild known (Proof rule) = traverse (rebuild known) rule >>= by
    go :: Map.Map Text Thm -> [(Text, Thm)] -> Assertion
    go _ [] = pure ()
    go known ((name, th) : rest) = case rebuild known th.proof of
      Left err -> assertFailure (show err)
      Right result -> do
        assertEqual (Text.unpack name) (Sequent mempty th.concl) (Sequent result.hyps result.concl)
        go (Map.insert name result known) rest

antecedent :: Loaded -> Text -> IO Fm0
antecedent file name = case lookup name file.proved of
  Just th | Imp p _ <- th.concl -> pure p
  _ -> assertFailure "missing comprehension premise"

-- | The file's theorems are proved, down to its last, on no hypotheses.
rests :: (FilePath -> IO Loaded) -> FilePath -> Text -> TestTree
rests = checks (const (pure ()))

conditional :: (FilePath -> IO Loaded) -> FilePath -> Text -> TestTree
conditional = checks $ \thm -> case thm.concl of
  Imp premise _ -> premise @?= markovNil
  _ -> assertFailure "missing Markov premise"

checks :: (Thm -> Assertion) -> (FilePath -> IO Loaded) -> FilePath -> Text -> TestTree
checks verify theories file lastOne = testCase file $ do
  theorems <- (.proved) <$> theories file
  fmap fst (listToMaybe theorems) @?= Just lastOne
  forM_ theorems $ \(_, thm) -> do
    thm.hyps @?= mempty
    verify thm

-- | The same of a file written for a level, at another.
restsAt :: Int -> FilePath -> Text -> TestTree
restsAt level file lastOne = testCase (file <> " at " <> show level) $ do
  theorems <- (.proved) <$> checkedAt (Just level) file
  fmap fst (listToMaybe theorems) @?= Just lastOne
  mapM_ (\(_, thm) -> thm.hyps @?= mempty) theorems

proves :: FilePath -> Text -> Fm0 -> TestTree
proves file name statement = testCase (Text.unpack name) $ do
  theorems <- theory file
  case lookup name theorems of
    Nothing -> assertFailure "not stated"
    Just thm -> do
      thm.hyps @?= mempty
      thm.concl @?= statement

halts :: Tm ctx -> Fm ctx
halts code = Ex "k" (Ex "v" (Eval (bound I1) Nil (weaken (weaken code)) (bound IZ)))

decides :: Tm ctx -> Fm ctx
decides h =
  All "c" $
    And
      (Ex "w" answer)
      (All "w" (Imp answer (And (Imp isTrue (halts code)) (Imp (halts code) isTrue))))
  where
    answer = applies (weaken (weaken h)) code (bound IZ)
    code = bound I1
    isTrue = Equal (bound IZ) "True"

-- | The first number is below the second: the second, as a list, has a
-- place for it.
below :: Tm ctx -> Tm ctx -> Fm ctx
below i n = Ex "x" (Eval Zero (weaken n) (CVar (weaken i)) (bound IZ))

-- | The code has the value in the environment, at some depth.
evaluates :: Tm ctx -> Tm ctx -> Tm ctx -> Fm ctx
evaluates r c v = Ex "k" (Eval (bound IZ) (weaken r) (weaken c) (weaken v))

-- | The function, of one argument, returns the value for it.
returns :: Tree -> Tm ctx -> Tm ctx -> Fm ctx
returns f a = evaluates Nil (CApp (CQuote (embed f)) (CQuote a))

-- | The interpreter, for some count of steps, returns the value for the
-- code in the environment.
interprets :: Tree -> Tm ctx -> Tm ctx -> Tm ctx -> Fm ctx
interprets run r c v =
  Ex "count" . Ex "d" . Ex "rest" $
    evaluates
      Nil
      (CApp (CApp (CApp (CQuote (embed run)) (CQuote (bound I2))) (CQuote (up r))) (CQuote (up c)))
      (list ["Done", up v, bound I1, bound IZ])
  where
    up = weaken . weaken . weaken

-- | What either program returns for an argument, the other returns too.
alike :: Tm ctx -> Tm ctx -> Fm ctx
alike c d = All "a" (All "v" (Imp (does c) (does d) `And` Imp (does d) (does c)))
  where
    does f = applies (weaken (weaken f)) (bound I1) (bound IZ)

-- | The program answers for every program, alike for those that are.
judges :: Tm ctx -> Fm ctx
judges p =
  All "c" (Ex "w" (applies (weaken (weaken p)) (bound I1) (bound IZ)))
    `And` (All "c" . All "d" . All "w")
      ( alike (bound I2) (bound I1)
          `Imp` (applies p' (bound I2) (bound IZ) `Imp` applies p' (bound I1) (bound IZ))
      )
  where
    p' = weaken (weaken (weaken p))

applySelf, omega :: T v
applySelf = CApp (CVar Zero) (CVar Zero)
omega = CApp (CLam (CQuote Nil) applySelf) (CLam (CQuote Nil) applySelf)

-- | The theories that take nearly all the memory there is, each checked
-- alone and best after every other test.
heaviest :: TestTree
heaviest =
  testGroup
    "the heaviest theories"
    [ testGroup
        "the step inside the logic"
        [ rests
            checked
            "theories/Base/Incompleteness/stepinside.px"
            "the_step_is_proved_by_a_proof_made_of_the_atoms_of_the_stock"
        , rests
            checked
            "theories/Base/Incompleteness/accepted.px"
            "the_consistency_sentence_is_true_and_not_proved_if_a_proof_of_the_step_theorem_is_made_of_the_stock"
        , rests
            checked
            "theories/Base/Incompleteness/stockedproof.px"
            "the_step_is_proved_of_the_stock_if_the_checker_accepts_the_proof"
        ]
    , sharing "truth at level two" $ \theories ->
        [ rests
            theories
            "theories/Base/Reflection/selectortwo.px"
            "no_proof_checked_at_a_level_selected_up_to_two_proves_what_is_false"
        , rests
            theories
            "theories/Base/Reflection/selectedbelow.px"
            "a_proof_selected_at_a_level_is_of_the_language_below_the_next"
        , rests
            theories
            "theories/Shared/Reflection/typingsuccessor.px"
            "what_a_predicate_unfolds_to_is_true_at_level_two_exactly_when_it_is"
        , rests theories "theories/Base/Reflection/firstordertwo.px" "the_language_at_level_one_is_consistent"
        , conditional theories "examples/WithMarkov/Reflection/markovreflection.px" "consistency_with_markov_at_two"
        ]
    , sharing "truth at level three" $ \theories ->
        [ rests
            theories
            "theories/Base/Reflection/selectorthree.px"
            "no_proof_checked_at_a_level_selected_up_to_three_proves_what_is_false"
        , rests theories "theories/Base/Reflection/firstorderthree.px" "the_language_at_level_two_is_consistent"
        ]
    , sharing "truth at level four" $ \theories ->
        [ rests
            theories
            "theories/Base/Reflection/selectorfour.px"
            "no_proof_checked_at_a_level_selected_up_to_four_proves_what_is_false"
        , rests theories "theories/Base/Reflection/firstorderfour.px" "the_language_at_level_three_is_consistent"
        ]
    ]

tests :: TestTree
tests =
  testGroup
    "theories"
    [ testGroup
        "computability"
        [ proves computability "self_application_loops" $
            All "k" (All "v" (Imp (Eval (bound I1) (Clo Nil applySelf :. Nil) applySelf (bound IZ)) Bot))
        , proves computability "omega_diverges" $
            All "k" (All "r" (All "v" (Imp (Eval (bound I2) (bound I1) omega (bound IZ)) Bot)))
        , proves computability "halting" $ All "h" (Imp (decides (bound IZ)) Bot)
        , proves computability "variable_at_any_depth" $
            let at depth = Eval (bound depth) (bound I1) (CVar (bound I4)) (bound IZ)
             in (All "n" . All "k" . All "j" . All "r" . All "v") (Imp (at I3) (at I2))
        , testCase "the proofs replay" (checked computability >>= replay)
        ]
    , conditional checked "examples/WithMarkov/Continuity/markovkernel.px" "prefix_continuity"
    , testGroup
        "types"
        [ proves types "nat_is_a_type" (EqType 0 TNat TNat)
        , proves types "zero_is_a_number" (EqMember 0 TNat Zero Zero)
        , proves types "successor_is_a_number" $
            All "n" (Imp (EqMember 0 TNat (bound IZ) (bound IZ)) (EqMember 0 TNat (Succ (bound IZ)) (Succ (bound IZ))))
        , proves types "equal_numbers_are_identical" $
            All "a" (All "b" (Imp (EqMember 0 TNat (bound I1) (bound IZ)) (Equal (bound I1) (bound IZ))))
        , proves types "identity_is_a_function_on_numbers" $
            EqMember 0 (TPi TNat (Clo (TNat :. Nil) (CVar (Succ Zero)))) identity identity
        , testCase "every theorem of the file is proved without hypotheses" $ do
            theorems <- theory types
            map fst (reverse theorems)
              @?= [ "nat_is_a_type"
                  , "zero_is_a_number"
                  , "successor_is_a_number"
                  , "equal_numbers_are_identical"
                  , "functions_on_numbers_form_a_type"
                  , "identity_is_a_function_on_numbers"
                  , "equal_functions_can_be_different_programs"
                  , "every_member_has_a_program"
                  ]
            mapM_ (\(_, thm) -> thm.hyps @?= mempty) theorems
        ]
    , testGroup
        "parametricity"
        [ proves parametricity "polymorphic_identity_is_identity" $
            (All "f" . All "t" . All "a")
              ( EqMember 1 polymorphicIdentity (bound I2) (bound I2)
                  `Imp` ( EqType 0 (bound I1) (bound I1)
                            `Imp` ( EqMember 0 (bound I1) (bound IZ) (bound IZ)
                                      `Imp` Ex
                                        "u"
                                        ( applies (bound I3) (bound I1) (bound IZ)
                                            `And` EqMember 1 (bound I2) (bound IZ) (bound I1)
                                        )
                                  )
                        )
              )
        , testCase "its lemmas are proved without hypotheses" $ do
            theorems <- theory parametricity
            length theorems @?= 7
            mapM_ (\(_, thm) -> thm.hyps @?= mempty) theorems
        ]
    , testGroup
        "depth"
        [ proves depths "evaluation_goes_deeper" $
            let at k = Eval k (bound I1) (bound I2) (bound IZ)
             in (All "k" . All "c" . All "r" . All "v") (at (bound I3) `Imp` at (Succ (bound I3)))
        , proves depths "two_evaluations_at_one_depth" $
            (All "k" . All "r" . All "c" . All "v" . All "j" . All "s" . All "d" . All "w")
              ( Eval (bound I7) (bound I6) (bound I5) (bound I4)
                  `Imp` ( Eval (bound I3) (bound I2) (bound I1) (bound IZ)
                            `Imp` Ex
                              "m"
                              ( Eval (bound IZ) (bound I7) (bound I6) (bound I5)
                                  `And` Eval (bound IZ) (bound I3) (bound I2) (bound I1)
                              )
                        )
              )
        ]
    , testGroup
        "determinism"
        [ proves determinism "evaluation_has_one_value" $
            (All "k" . All "j" . All "r" . All "c" . All "v" . All "w")
              ( Eval (bound I5) (bound I3) (bound I2) (bound I1)
                  `Imp` (Eval (bound I4) (bound I3) (bound I2) (bound IZ) `Imp` Equal (bound I1) (bound IZ))
              )
        , proves determinism "a_program_returns_one_value" $
            (All "f" . All "a" . All "v" . All "w")
              ( applies (bound I3) (bound I2) (bound I1)
                  `Imp` (applies (bound I3) (bound I2) (bound IZ) `Imp` Equal (bound I1) (bound IZ))
              )
        ]
    , testGroup
        "evaluation"
        [ proves evaluation "evaluates_app" $
            (All "r" . All "f" . All "a" . All "s" . All "b" . All "u" . All "v")
              ( evaluates (bound I6) (bound I5) (Clo (bound I3) (bound I2))
                  `Imp` ( evaluates (bound I6) (bound I4) (bound I1)
                            `Imp` ( evaluates (bound I1 :. bound I3) (bound I2) (bound IZ)
                                      `Imp` evaluates (bound I6) (CApp (bound I5) (bound I4)) (bound IZ)
                                  )
                        )
              )
        , proves evaluation "running_the_body_is_a_call" $
            (All "s" . All "b" . All "a" . All "v")
              ( evaluates (bound I1 :. bound I3) (bound I2) (bound IZ)
                  `Imp` applies (Clo (bound I3) (bound I2)) (bound I1) (bound IZ)
              )
        ]
    , testGroup
        "bounded"
        [ proves bounded "evaluation_within_a_depth_is_decided" $
            let some = Ex "v" (Eval (bound I3) (bound I1) (bound I2) (bound IZ))
             in (All "k" . All "c" . All "r") (some `Or` Imp some Bot)
        ]
    , testGroup
        "members"
        [ proves members "the_identity_of_two_atoms_is_empty" $
            (All "p" . All "q") (EqMember 0 (TId TTree "A" "B") (bound I1) (bound IZ) `Imp` Bot)
        , proves members "functions_on_numbers_are_transitive" $
            let equal = EqMember 0 (TPi TNat (Clo (TNat :. Nil) (CVar (Succ Zero))))
             in (All "a" . All "b" . All "c")
                  ( equal (bound I2) (bound I1)
                      `Imp` (equal (bound I1) (bound IZ) `Imp` equal (bound I2) (bound IZ))
                  )
        ]
    , testGroup
        "recursion"
        [ proves recursion "rice" $
            All "p" $
              judges (bound IZ)
                `Imp` (All "yes" . All "no")
                  (applies (bound I2) (bound I1) "True" `Imp` applies (bound I2) (bound IZ) "True")
        ]
    , sharing "class comprehension" $ \theories ->
        [ rests theories "theories/Shared/Comprehension/classes.px" "excluded_middle_for_halting"
        , rests theories "theories/Shared/Comprehension/least.px" "the_same_program_builds_every_least_fixed_point"
        , rests theories "theories/Shared/Comprehension/graphs.px" "class_induction_justifies_recursive_calls"
        , rests theories "theories/Shared/Comprehension/signed.px" "a_signed_inductive_definition_cannot_explain_the_table"
        , rests theories "theories/Shared/Comprehension/operations.px" "the_class_a_program_accepts"
        , rests theories "theories/Shared/Comprehension/wellfounded.px" "induction_on_the_accessible_part"
        , rests theories "theories/Shared/Comprehension/prefix.px" "prefixing_an_accessible_list"
        , rests theories "theories/Shared/Comprehension/principal.px" "reaching_a_principal_from_the_smaller_ones"
        , rests theories "theories/Shared/Comprehension/phi.px" "veblen_closure_preserves_well_foundedness_in_the_same_table"
        , rests theories "theories/Shared/Comprehension/climb.px" "uniform_induction_along_the_veblen_tower"
        , rests theories "theories/Shared/Comprehension/tablefamily.px" "what_the_class_family_says"
        , rests theories "theories/Shared/Comprehension/matrices.px" "only_heights_three_and_above_remain"
        , rests theories "theories/Shared/Comprehension/stairs.px"
            "the_three_row_problem_is_exactly_the_positive_staircases"
        , testCase "the matrix accessibility proofs replay" $ do
            theories "theories/Shared/Comprehension/matrices.px" >>= replay
            theories "theories/Shared/Comprehension/stairs.px" >>= replay
        , rests theories "theories/Shared/Comprehension/towers.px" "uniform_recursion_along_the_veblen_tower"
        , rests theories "theories/Shared/Comprehension/lower.px" "induction_at_all_heights_from_relative_comprehension"
        , testCase "the uniform tower argument replays" $
            mapM_ (\name -> theories ("theories/Shared/Comprehension/" ++ name ++ ".px") >>= replay)
              ["operations", "wellfounded", "prefix", "principal", "phi", "climb", "tablefamily", "towers", "lower"]
        , rests theories "theories/Shared/Comprehension/history.px" "one_class_contains_every_stage_of_the_recursion"
        , rests theories "theories/Shared/Comprehension/series.px" "the_same_program_builds_all_the_stages"
        , rests theories "theories/Shared/Comprehension/graphseries.px" "two_class_quantifiers_iterate_accessibility"
        , rests theories "theories/Shared/Comprehension/queries.px"
            "one_program_handles_all_the_graphs_with_previous_row_queries"
        , rests theories "theories/Shared/Comprehension/Grafts/stages.px"
            "all_the_graft_stages_in_one_class"
        , rests theories "theories/Shared/Comprehension/Grafts/induction.px"
            "induction_over_grafts"
        , rests theories "theories/Shared/Comprehension/Grafts/closure.px"
            "repeating_an_accessible_forest"
        , rests theories "theories/Shared/Comprehension/Grafts/root.px"
            "closing_a_forest_under_a_label"
        , rests theories "theories/Shared/Comprehension/Grafts/forests.px"
            "recursion_on_labelled_forests"
        , rests theories "theories/Shared/Comprehension/Grafts/matrices.px"
            "induction_at_the_third_seed"
        , rests theories "theories/Shared/Comprehension/Grafts/thirdseed.px"
            "recursion_through_the_third_seed"
        , rests theories "theories/Shared/Comprehension/Grafts/visits.px"
            "totality_along_every_path_from_the_third_seed"
        , rests theories "theories/Shared/Comprehension/Grafts/walks.px"
            "visits_follow_every_successful_matrix_walk"
        , rests theories "theories/Shared/Comprehension/Grafts/overlays.px"
            "naming_all_overlays"
        , rests theories "theories/Shared/Comprehension/Grafts/reduction.px"
            "the_third_row_cases_suffice"
        , rests theories "theories/Shared/Comprehension/Grafts/repaint.px"
            "induction_on_three_rows_is_exactly_one_more_copy"
        , rests theories "theories/Shared/Comprehension/Grafts/silent.px"
            "a_padded_cut_cannot_be_silent_forever"
        , rests theories "theories/Shared/Comprehension/Grafts/children.px"
            "progress_needs_only_actual_three_row_children"
        , rests theories "theories/Shared/Comprehension/Grafts/accessible.px"
            "one_accessibility_closure_suffices_for_every_class"
        , rests theories "theories/Shared/Comprehension/Grafts/fourthseed.px"
            "the_limit_after_repaint_closure"
        , rests theories "theories/Shared/Comprehension/Grafts/second.px"
            "recursion_from_the_binary_chains"
        , testCase "graft induction replays" $
            mapM (\name -> theories ("theories/Shared/Comprehension/Grafts/" ++ name ++ ".px"))
              [ "stages", "induction", "closure", "root", "forests"
              , "matrices", "thirdseed", "visits", "walks"
              , "overlays", "reduction", "repaint"
              , "silent", "children", "accessible"
              , "fourthseed", "second"
              ] >>= replayTogether
        , testCase "graph and matrix recursion use exactly the Agda premise" $ do
            queries <- theories "theories/Shared/Comprehension/queries.px"
            replay queries
            classes <- theories "theories/Shared/Comprehension/classes.px"
            expected <- antecedent classes "excluded_middle_for_halting"
            actual <- antecedent queries "one_program_handles_all_the_graphs_with_previous_row_queries"
            actual @?= expected
            third <- theories "theories/Shared/Comprehension/Grafts/thirdseed.px"
            premise <- antecedent third "recursion_through_the_third_seed"
            premise @?= expected
        , testCase "the graph series replays" $
            theories "theories/Shared/Comprehension/graphseries.px" >>= replay
        , testCase "the inductive series replays and constructs an actual class name" $ do
            series <- theories "theories/Shared/Comprehension/series.px"
            replay series
            let program name = series.context.globals Map.! name
                closed = "Objects" :. "If" :. ("Pull" :. program "rowQuery" :. "P")
                         :. "Pull" :. program "firstObject" :. "Head"
                row = "Classes" :. "If" :. closed :. "Pull" :. program "rowElement" :. "Head"
                prior = "Pull" :. program "earlierIndex" :. "If" :. "Empty" :. "Empty"
                prefix a b = "Objects" :. "If" :. prior :. "Objects" :. "Pull" :. program "earlierCell" :. "If" :. a :. b
                history = "Classes" :. "If" :. prefix "Head" row :. "If" :. prefix row "Head" :. row
            Recheck.answer budget (program "buildStages") ("D" :. "P" :. "S") @?=
              Right ("Class" :. "D" :. history :. "S")
        , testCase "the recursion on class histories replays" $
            theories "theories/Shared/Comprehension/history.px" >>= replay
        , testCase "the signed diagonal proofs replay" $
            theories "theories/Shared/Comprehension/signed.px" >>= replay
        , testCase "the fixed point and recursion proofs replay" $ do
            least <- theories "theories/Shared/Comprehension/least.px"
            graphs <- theories "theories/Shared/Comprehension/graphs.px"
            mapM_ replay [least, graphs]
            let program name = least.context.globals Map.! name
                first p = "Pull" :. program "firstObject" :. p
                closed = "Objects" :. "If" :. first "P" :. first "Head"
                fixed = "Classes" :. "If" :. closed :. "Head"
            Recheck.answer budget (program "leastClass") ("D" :. "P" :. "S") @?=
              Right ("Class" :. "D" :. fixed :. "S")
        , testCase "the comprehension premise agrees with Agda" $ do
            classes <- theories "theories/Shared/Comprehension/classes.px"
            replay classes
            case lookup "excluded_middle_for_halting" classes.proved of
              Just th | Imp premise _ <- th.concl -> AgdaSpec.comprehension premise
              _ -> assertFailure "missing comprehension premise"
        ]
    , sharing "accessibility" $ \theories ->
        [ rests theories "theories/Shared/Accessibility/accessibility.px" "children_of_accessible_nodes_are_accessible"
        , rests theories "theories/Shared/Accessibility/traps.px" "a_self_loop_is_inaccessible"
        , rests theories "theories/Shared/Accessibility/descent.px" "no_infinite_descent_from_an_accessible_node"
        , rests theories "theories/Shared/Accessibility/intersection.px" "forming_a_node_with_equal_numbers"
        , rests theories "theories/Shared/Accessibility/intersectionhigh.px" "high_accessibility_implies_accessibility"
        , rests theories "theories/Shared/Accessibility/exact.px" "accessible_nodes_have_exactly_the_members_of_Nat"
        , rests theories "theories/Shared/Accessibility/loop.px" "a_converse_would_rule_out_the_loop"
        , rests theories "theories/Shared/Accessibility/induction.px" "graph_induction_excludes_the_loop"
        , rests theories "theories/Shared/Accessibility/checker.px" "graph_markov_checks_exactly_the_implications"
        , rests theories "theories/Shared/Accessibility/termination.px" "graph_induction_justifies_recursion"
        , rests theories "theories/Shared/Accessibility/walk.px" "a_walk_requires_an_exit"
        , rests theories "theories/Shared/Accessibility/linear.px" "graph_induction_gives_linear_termination"
        , rests theories "theories/Shared/Accessibility/halting.px" "formation_and_halting_agree_under_graph_induction"
        , rests theories "theories/Shared/Accessibility/observations.px" "excluding_a_universe_is_exactly_nonhalting"
        , testCase "graph checkers discharge only closed implications from the fixed rule" $ do
            wrappers <- (.context.globals) <$> theories "self/graph.px"
            file <- theories "theories/Shared/Accessibility/induction.px"
            let base = wrappers Map.! "checkGraphBase"
                extended = wrappers Map.! "checkGraphMarkov"
                refused = Right (list ["Refused", "GraphInduction"])
                proved p = Right (Encode.verdict (Right (Sequent mempty p)))
            case lookup "graph_induction_excludes_the_loop" file.proved of
              Just thm | Imp rule result <- thm.concl -> do
                let given = Proof . ImpI rule
                    leaf = list [Nil, list ["ImpI", Encode.formula rule, citation]]
                Map.lookup "graphStatement" wrappers @?= Just (Encode.formula rule)
                recheck maxBound base thm.proof @?= proved result
                Recheck.answer budget base leaf @?= Right (list ["Refused", "Cite"])
                Recheck.answer budget extended leaf @?= proved markovNil
                forM_ [base, extended] $ \checker -> do
                  recheck budget checker (given (Proof (Assume rule))) @?= proved rule
                  recheck budget checker (given (Proof (Assume Bot))) @?= refused
                  recheck budget checker (Proof (ImpI Bot (Proof (Assume Bot)))) @?= refused
                  recheck budget checker (Proof (Refl Nil)) @?= refused
              _ -> assertFailure "missing graph induction implication"
        , testCase "the accessibility converse agrees with Agda" $ do
            loaded <- theories "theories/Shared/Accessibility/loop.px"
            rule <- theories "theories/Shared/Accessibility/induction.px"
            recursionRule <- theories "theories/Shared/Accessibility/termination.px"
            linear <- theories "theories/Shared/Accessibility/linear.px"
            let obstruction = (.concl) <$> lookup "a_converse_would_rule_out_the_loop" loaded.proved
                stronger = (.concl) <$> lookup "graph_induction_implies_the_converse" rule.proved
            case (obstruction, stronger) of
              (Just (Imp premise consequence), Just (Imp induction conclusion)) -> do
                conclusion @?= premise
                let corollary name file = case (.concl) <$> lookup name file.proved of
                      Just (Imp hypothesis result) -> do
                        hypothesis @?= induction
                        pure result
                      _ -> assertFailure "expected a consequence of graph induction"
                termination <- corollary "graph_induction_justifies_recursion" recursionRule
                walk <- corollary "graph_induction_gives_linear_termination" linear
                AgdaSpec.accessibility premise consequence induction termination walk
              _ -> assertFailure "expected implications to and from the converse"
        , rests theories "examples/Shared/Accessibility/nodes.px" "the_constant_path_rules_out_accessibility"
        ]
    , sharing "higher beavers" $ \theories ->
        [ rests theories "theories/Shared/BusyBeaver/visits.px" "a_recurring_answer_receives_every_visit"
        , rests theories "theories/Shared/BusyBeaver/composition.px" "the_composite_has_one_recurring_transcript"
        , rests theories "theories/Shared/BusyBeaver/journeys.px" "an_answer_can_choose_the_iteration_count"
        , rests theories "theories/Shared/BusyBeaver/race.px"
            "the_first_result_can_set_the_number_of_future_challenges"
        , rests theories "theories/Shared/BusyBeaver/generation.px"
            "the_diagonal_runs_even_before_the_stock_fits"
        , rests theories "theories/Shared/BusyBeaver/encoding.px" "pricing_a_nonempty_transcript"
        , rests theories "theories/Shared/BusyBeaver/scores.px" "amplification_is_closed"
        , rests theories "theories/Shared/BusyBeaver/beeps.px" "passing_a_challenge"
        , rests theories "theories/Shared/BusyBeaver/challenges.px" "a_repeated_winner_is_the_latest_final_beep"
        , rests theories "theories/Shared/BusyBeaver/last.px" "the_latest_final_beep_is_the_sole_recurring_output"
        , rests theories "theories/Shared/BusyBeaver/guests.px" "every_program_over_the_stock_has_a_permanent_slot"
        , rests theories "theories/Shared/BusyBeaver/schedule.px" "the_beeping_score_exceeds_the_budget"
        , rests theories "theories/Shared/BusyBeaver/bounds.px" "every_fixed_guest_is_eventually_bounded"
        , rests theories "theories/Shared/BusyBeaver/higher.px" "the_higher_beaver_beats_the_self_selected_iterate"
        , rests theories "theories/Shared/BusyBeaver/champion.px" "every_larger_champion_beats_the_self_selected_iterate"
        , rests
            theories
            "theories/Shared/BusyBeaver/hardybound.px"
            "the_climbing_diagonal_bounds_the_scores"
        , rests
            theories
            "theories/Shared/BusyBeaver/phibound.px"
            "the_hardy_function_at_phi_epsilon_zero_zero_bounds_the_scores"
        , rests
            theories
            "theories/Shared/BusyBeaver/fastbound.px"
            "the_scores_at_size_n_plus_5035_are_above_the_ackermann_diagonal"
        , testCase "the calls of the total diagonals have 5035, 20685, 25737 and 30713 more forks" $ do
            beaver <- theories "theories/Shared/BusyBeaver/phibound.px"
            let forksOf name = let (_, forks, _) = treeSize (beaver.context.globals Map.! name) in forks + 7
            map
              forksOf
              ["hardyAtEpsilonZero", "climbingDiagonal", "phiHardyAtPhiOmegaZero", "phiHardyAtPhiEpsilonZeroZero"]
              @?= [5035, 20685, 25737, 30713]
        , testCase "the higher entrant fits its own alphabet at height 306" $ do
            example <- theories "examples/Shared/BusyBeaver/entry.px"
            let (height, forks, alphabet) = treeSize (example.context.globals Map.! "entryProgram")
            (height, forks, Set.size alphabet) @?= (306, 25089, 20)
            Map.lookup "entryStock" example.context.globals @?= Just (list (Set.toAscList alphabet))
        , testCase "a transient zero gives way to a two-step transcript" $ do
            example <- theories "examples/Shared/BusyBeaver/amplification.px"
            let word = list [numeral 2, numeral 0]
            Map.lookup "main" example.context.globals
              @?= Just (list [list [numeral 0], word, word, numeral 1, numeral 9, numeral 9, word])
        , testCase "a scheduled guest rings once and an empty contest amplifies" $ do
            example <- theories "examples/Shared/BusyBeaver/higher.px"
            Map.lookup "main" example.context.globals
              @?= Just
                ( list
                    [ list ["Seed", "Clock", "Bell" :. numeral 0, "Clock"]
                    , list (map numeral [0, 1, 2, 1, 1, 1, 23])
                    , list (map numeral [3, 3, 3, 3])
                    ]
                )
        ]
    , sharing "ordinary beavers" $ \theories ->
        [ rests theories "theories/Shared/BusyBeaver/machines.px" "running_on_for_ever_rules_out_an_ending"
        , rests theories "theories/Shared/BusyBeaver/languages.px" "a_passed_certificate_never_halts"
        , rests theories "theories/Shared/BusyBeaver/states.px" "a_checked_state_set_keeps_the_machine_running"
        , rests theories "theories/Shared/BusyBeaver/extension.px" "a_stuck_step_has_no_action"
        , rests theories "theories/Shared/BusyBeaver/symmetry.px" "the_swapped_machine_extends_the_renamed_table"
        , rests theories "theories/Shared/BusyBeaver/grams.px" "a_passed_gram_certificate_never_halts"
        , rests theories "theories/Shared/BusyBeaver/exploration.px" "exploring_covers_the_node"
        , rests theories "theories/Shared/BusyBeaver/two.px" "the_two_state_busy_beaver"
        , rests theories "theories/Shared/BusyBeaver/three.px" "the_three_state_busy_beaver"
        ]
    , testGroup
        "difference hierarchy"
        [ sharing "forward" $ \theories ->
            [ rests theories "theories/Shared/Difference/copy.px" "one_triple_suffices_for_all_stages_at_omega"
            , rests theories "theories/Shared/Difference/matrix.px" "a_colour_wins_exactly_when_it_is_the_answer"
            , rests theories "theories/Shared/Difference/interface.px" "a_classification_depends_only_on_observations"
            , rests theories "theories/Shared/Difference/demands.px" "making_a_probe"
            , rests theories "theories/Shared/Difference/forward.px" "uniform_forward"
            , rests theories "theories/Shared/Difference/tracker.px" "tracking_preserves_index_correctness"
            , rests theories "theories/Shared/Difference/scan.px" "each_new_scan_respects_the_previous_minimum"
            , rests theories "theories/Shared/Difference/minimum.px" "a_bound_rules_out_a_lower_report"
            , rests theories "theories/Shared/Difference/omega.px" "uniform_omega_translation"
            , rests theories "theories/Shared/Difference/ranked.px" "scoring_preserves_both_outcomes"
            , rests theories "theories/Shared/Difference/score.px" "lower_cost_beats_either_vote"
            , rests theories "theories/Shared/Difference/slice.px" "no_slice_hit_gives_the_default"
            , rests theories "theories/Shared/Difference/table.px" "computing_a_table"
            , rests theories "theories/Shared/Difference/voting.px" "the_empty_vote"
            , rests theories "theories/Shared/Difference/gate.px" "two_hits_give_a_gate_hit"
            , rests theories "theories/Shared/Difference/cost.px" "an_improvement_on_the_left_lowers_the_cost"
            , rests theories "theories/Shared/Difference/cell.px" "computing_a_cell"
            , rests theories "theories/Shared/Difference/history.px" "compatibility_is_a_finite_positive_test"
            , rests theories "theories/Shared/Difference/switching.px" "the_machine_always_returns"
            , rests theories "theories/Shared/Difference/trace.px" "an_unbeaten_copy_forces_the_answer"
            , rests theories "theories/Shared/Difference/observations.px" "bounded_simulation_preserves_the_name"
            , rests theories "theories/Shared/Difference/catalog.px" "each_program_supplies_its_own_slice"
            , rests theories "theories/Shared/Difference/clock.px" "a_tick_bounds_every_depth"
            , rests theories "theories/Shared/Difference/Blocks/priority.px" "two_blocks_depend_only_on_observations"
            , rests theories "theories/Shared/Difference/Blocks/clip.px" "after_a_finite_rank"
            , rests theories "theories/Shared/Difference/Blocks/descent.px" "the_upper_projection_counts_down"
            , rests theories "theories/Shared/Difference/Blocks/stable.px" "tracking_both_blocks"
            , rests theories "theories/Shared/Difference/Blocks/records.px" "lower_tickets_have_zero_upper_charge"
            , rests theories "theories/Shared/Difference/Blocks/machine.px" "the_two_block_machine_is_total"
            , rests theories "theories/Shared/Difference/Blocks/strategy.px" "computing_one_strategy"
            , rests theories "theories/Shared/Difference/Blocks/inner.px" "empty_completions_are_covered_below"
            , rests theories "theories/Shared/Difference/Blocks/bottom.px" "computing_a_bottom_table"
            , rests theories "theories/Shared/Difference/Blocks/choice.px" "an_empty_choice_votes_vacuously"
            , rests theories "theories/Shared/Difference/Blocks/outer.px" "computing_an_upper_table"
            , rests theories "theories/Shared/Difference/Blocks/initial.px" "computing_both_choices"
            , rests theories "theories/Shared/Difference/Blocks/compiled.px" "compiling_both_trackers"
            , rests theories "theories/Shared/Difference/Blocks/forward.px" "uniform_forward_at_omega_twice"
            , rests theories "theories/Shared/Difference/Costs/gate.px" "identical_votes_agree"
            , rests theories "theories/Shared/Difference/Costs/algebra.px" "a_minimal_product_uses_two_minimal_tickets"
            , rests theories "theories/Shared/Difference/Costs/ordinal.px" "a_lower_ordinal_cost_beats_either_vote"
            , rests theories "theories/Shared/Difference/Costs/pairs.px" "a_minimal_ordinal_gate_uses_two_minimal_tickets"
            , rests theories "theories/Shared/Difference/Costs/obstruction.px" "no_strict_gate_at_omega_twice"
            , rests theories "theories/Shared/Difference/Selection/streams.px" "deciding_hits_gives_stream_lpo"
            , rests theories "theories/Shared/Difference/Selection/least.px" "selecting_a_least_rank_gives_stream_lpo"
            , rests theories "theories/Shared/Difference/Selection/blocks.px" "selecting_two_blocks_gives_stream_lpo"
            , rests theories "theories/Shared/Difference/Selection/diagonal.px" "no_program_decides_total_streams"
            , rests theories "theories/Shared/Difference/Presentation/interface.px" "changing_an_open_name"
            , rests theories "theories/Shared/Difference/Presentation/coordinates.px" "a_projected_hit_has_an_original_rank"
            , rests theories "theories/Shared/Difference/Presentation/split.px" "projecting_both_index_blocks"
            , rests theories "theories/Shared/Difference/Presentation/merge.px" "packing_preserves_the_answer"
            , rests theories "theories/Shared/Difference/Presentation/forward.px" "uniform_forward_with_coordinates"
            , rests theories "theories/Shared/Difference/Presentation/codes.px" "interleaved_codes_present_omega_twice"
            , testCase "ordinal gates add both coefficients and join demands" $ do
                example <- theories "examples/Shared/Difference/costs.px"
                Map.lookup "main" example.context.globals
                  @?= Just
                    ( list
                        [ list [numeral 2 :. numeral 5, "Odd", "First", "Second"]
                        , numeral 2 :. numeral 11
                        , "True"
                        , "False"
                        ]
                    )
            , testCase "interleaved codes use block order and offset parity" $ do
                example <- theories "examples/Shared/Difference/codes.px"
                Map.lookup "main" example.context.globals
                  @?= Just
                    ( list
                        [ list [numeral 5]
                        , list [numeral 1]
                        , list [numeral 6]
                        , "True"
                        , "False"
                        , "Odd"
                        , "Even"
                        ]
                    )
            , testCase "a delayed lower report takes priority" $ do
                example <- theories "examples/Shared/Difference/blocks.px"
                Map.lookup "main" example.context.globals
                  @?= Just (list [list [numeral 2], list [numeral 0], list [numeral 3]])
            , testCase "observations, rank changes and finite tickets" $ do
                example <- theories "examples/Shared/Difference/omega.px"
                Map.lookup "main" example.context.globals
                  @?= Just
                    ( list
                        [ list ["Found", "Found"]
                        , "Default"
                        , "Odd" :. numeral 3
                        , "Even" :. numeral 2
                        , "Odd" :. numeral 1
                        , list [numeral 3]
                        , list [numeral 4, "Necessary", "Necessary"]
                        , "True"
                        , "False"
                        , "True"
                        ]
                    )
            ]
        , sharing "general" $ \theories ->
            [ rests theories "theories/Shared/Difference/General/boundary.px" "a_projected_cost_is_eligible"
            , rests theories "theories/Shared/Difference/General/builder.px" "solving_every_finite_stack"
            , rests theories "theories/Shared/Difference/General/criterion.px" "reading_one_power"
            , rests theories "theories/Shared/Difference/General/force.px" "no_leaf_ticket_below_the_bottom"
            , rests theories "theories/Shared/Difference/General/forward.px" "uniform_forward_for_finite_blocks"
            , rests theories "theories/Shared/Difference/General/grid.px" "every_pair_has_a_code"
            , rests theories "theories/Shared/Difference/General/join.px" "boards_combine_evidence"
            , rests theories "theories/Shared/Difference/General/last.px" "uniform_forward_at_omega_plus_one"
            , rests theories "theories/Shared/Difference/General/lex.px" "the_grid_is_linearly_ordered"
            , rests theories "theories/Shared/Difference/General/machine.px" "the_ordered_machine_returns"
            , rests theories "theories/Shared/Difference/General/matrix.px" "a_table_of_panels"
            , rests theories "theories/Shared/Difference/General/order.px" "comparing_reports"
            , rests theories "theories/Shared/Difference/General/panels.px" "two_panels_agree"
            , rests theories "theories/Shared/Difference/General/policy.px" "higher_assignments_survive_a_revision"
            , rests theories "theories/Shared/Difference/General/power.px" "presenting_one_power"
            , rests theories "theories/Shared/Difference/General/publish.px" "adding_a_correct_block"
            , rests theories "theories/Shared/Difference/General/scan.px" "later_ordered_scans_respect_previous_bounds"
            , rests theories "theories/Shared/Difference/General/slice.px" "computing_a_bounded_slice"
            , rests theories "theories/Shared/Difference/General/solution.px" "one_choice_of_sources"
            , rests theories "theories/Shared/Difference/General/square.px" "uniform_forward_at_omega_squared"
            , rests theories "theories/Shared/Difference/General/stack.px" "adding_a_layer"
            , rests theories "theories/Shared/Difference/General/tickets.px" "coverage_reaches_a_leaf_board"
            , rests theories "theories/Shared/Difference/General/trace.px" "stable_rank_is_forced"
            , rests theories "theories/Shared/Difference/General/transport.px" "exact_single_power_criterion"
            , rests theories "theories/Shared/Difference/General/union.px" "taking_the_union_below_a_cut"
            , rests theories "theories/Shared/Difference/General/votes.px" "protection_survives_a_join"
            , rests theories "theories/Shared/Difference/General/descending.px" "presenting_the_reverse_naturals"
            , rests theories "theories/Shared/Difference/General/outcome.px" "a_triggered_outcome_is_exactly_nonhalting"
            , rests theories "theories/Shared/Difference/General/separation.px" "compiling_without_outcomes"
            , rests theories "theories/Shared/Difference/Reflection/partition.px" "the_partition_order_is_linear"
            , rests theories "theories/Shared/Difference/Reflection/switch.px" "halting_removes_every_minimum_of_the_order"
            , rests theories "theories/Shared/Difference/Reflection/measure.px" "a_loop_has_numerical_charges"
            , rests theories "theories/Shared/Difference/Reflection/induction.px" "induction_on_the_switched_order_is_exactly_nonhalting"
            , rests theories "theories/Shared/Difference/Reflection/certificate.px" "a_numerical_power_is_exactly_nonhalting"
            , rests theories "theories/Shared/Difference/Reflection/selection.px" "separating_induction_from_selection"
            , rests theories "theories/Shared/Difference/Reflection/diagonal.px" "every_sound_test_misses_a_standard_order"
            , testCase "an evaluation changes which rank comes first" $ do
                example <- theories "examples/Shared/Difference/orders.px"
                Map.lookup "main" example.context.globals
                  @?= Just (list ["True", "False", "False", "True"])
            , testCase "a square score carries the sum and the selected colour" $ do
                example <- theories "examples/Shared/Difference/square.px"
                Map.lookup "main" example.context.globals
                  @?= Just
                    ( list
                        [ numeral 1 :. numeral 1
                        , numeral 0 :. numeral 3
                        , "True"
                        , list [numeral 95]
                        , numeral 4 :. numeral 9
                        ]
                    )
            , testCase "a finite score beats the final singleton" $ do
                example <- theories "examples/Shared/Difference/successor.px"
                Map.lookup "main" example.context.globals
                  @?= Just (list [list [numeral 0], list [numeral 10], "True", "Even", "Odd"])
            ]
        , rests checked "theories/Base/Difference/consistency.px" "compiling_at_the_consistency_order"
        , sharing "reverse" $ \theories ->
            [ rests theories "theories/Shared/Difference/reverse.px" "uniform_reverse"
            , rests theories "theories/Shared/Difference/Blocks/backward.px" "uniform_reverse_at_omega_twice"
            , rests theories "theories/Shared/Difference/Presentation/reverse.px" "uniform_reverse_for_any_presentation"
            , rests theories "theories/Shared/Difference/Selection/opens.px" "selecting_two_open_blocks_gives_stream_lpo"
            , rests theories "theories/Shared/Difference/pullback.px" "rank_search_returns_only_on_a_hit"
            ]
        ]
    , testGroup
        "interpreter"
        [ testCase "it returns a value for code just when the code has it" $ do
            loaded <- checked "theories/Shared/Evaluation/interpreter.px"
            map fst (reverse loaded.proved)
              @?= [ "max_is_over_both"
                  , "lookup_finds_what_the_variable_is"
                  , "same_tells_whether_trees_are_the_same"
                  , "the_interpreter_returns_evaluations"
                  , "the_interpreter_agrees_with_evaluation"
                  ]
            mapM_ (\(_, thm) -> thm.hyps @?= mempty) loaded.proved
            run <- maybe (assertFailure "no interpreter") pure (Map.lookup "run" loaded.context.globals)
            let has = evaluates (bound I2) (bound I1) (bound IZ)
                found = interprets run (bound I2) (bound I1) (bound IZ)
            fmap (.concl) (lookup "the_interpreter_agrees_with_evaluation" loaded.proved)
              @?= Just (All "env" . All "c" . All "v" $ Imp has found `And` Imp found has)
        ]
    , testGroup
        "completeness"
        [ testCase "the theorems of the file are proved without hypotheses" $ do
            theorems <- theory "theories/Shared/Evaluation/completeness.px"
            map fst (reverse theorems)
              @?= [ "spending_one_more"
                  , "spending_one_fewer"
                  , "a_longer_count_spends_as_many"
                  , "some_count_pays_for_any_number"
                  , "max_always_returns"
                  , "lookup_finds_every_variable"
                  , "same_finds_whether_trees_are_the_same"
                  , "found_by_the_depth_below"
                  , "found_at_every_depth"
                  , "the_interpreter_finds_every_value"
                  ]
            mapM_ (\(_, thm) -> thm.hyps @?= mempty) theorems
        ]
    , testGroup
        "termination"
        [ testCase "the theorems of the file are proved without hypotheses" $ do
            theorems <- theory "theories/Shared/Checking/termination.px"
            map fst (reverse theorems)
              @?= [ "isNumber_always_returns"
                  , "less_always_returns"
                  , "isTerm_returns_within"
                  , "isTerm_always_returns"
                  , "areTerms_always_returns"
                  , "isPredicate_always_returns"
                  , "isFormula_returns_within"
                  , "isFormula_always_returns"
                  ]
            mapM_ (\(_, thm) -> thm.hyps @?= mempty) theorems
        ]
    , sharing "what the checker's functions return for" $ \theories ->
        [ rests theories "theories/Shared/Checking/shapes.px" "pairedWith_returns"
        , rests theories "theories/Shared/Checking/sharing.px" "any_number_of_diamonds_preserves_a_closed_result"
        , rests theories "theories/Shared/Checking/discharge.px" "a_free_variable_can_block_discharge"
        , rests theories "theories/Markov/Checking/discharge.px" "discharging_markov_preserves_any_number_of_diamonds"
        , testCase "discharge keeps shared entries, shadowing and refusals" $ do
            shared <- theories "theories/Shared/Checking/discharge.px"
            extended <- theories "theories/Markov/Checking/discharge.px"
            mapM_ replay [shared, extended]
            let globals = extended.context.globals
                run name = Recheck.answer budget (globals Map.! name)
                m = Encode.formula markovNil
                key = list ["MarkovNil"]
                seed = key :. list ["Assume", m]
                twice = list ["AndI", citation, citation]
                reflA = Encode.proof (Proof (Refl "A"))
                shadow = key :. reflA
                both = list ["And", m, m]
                proved p = Right (list ["Proved", Nil, p])
                refused = Right (list ["Refused", "Cite"])
                checkCase entries root expected = do
                  let input = list [entries, root]
                      output = list [seed :. entries, list ["ImpI", m, root]]
                  run "dischargeMarkov" input @?= Right output
                  run "checkMarkov" input @?= maybe refused proved expected
                  run "checkBase" output @?= maybe refused (\p -> proved (list ["Imp", m, p])) expected
            checkCase Nil citation (Just m)
            checkCase (list ["k" :. twice, shadow]) (list ["AndI", list ["Cite", "k"], citation])
              (Just (list ["And", both, Encode.formula (Equal "A" "A")]))
            checkCase (list [key :. list ["Cite", "missing"]]) citation Nothing
            checkCase Nil (list ["AllI", "x", twice]) (Just (list ["All", both]))
            checkCase Nil (list ["ImpI", m, citation]) (Just (list ["Imp", m, m]))
        , rests theories "theories/Shared/Search/keys.px" "a_fresh_key_preserves_every_successful_lookup"
        , testCase "the sharing and fresh key proofs replay" $ do
            theories "theories/Shared/Checking/sharing.px" >>= replay
            theories "theories/Shared/Search/keys.px" >>= replay
        , rests theories "theories/Shared/Checking/variables.px"
            "covering_the_original_generalizations_requires_every_atom"
        , rests theories "theories/Shared/Search/numbered.px"
            "a_stream_covers_all_numbered_witnesses_exactly_for_a_finite_alphabet"
        , rests theories "theories/Shared/Search/witnesses.px"
            "a_stream_misses_every_direct_spare_solution_to_its_own_request"
        , testCase "the variable numbering and stock proofs replay" $ do
            theories "theories/Shared/Checking/variables.px" >>= replay
            theories "theories/Shared/Search/numbered.px" >>= replay
            theories "theories/Shared/Search/witnesses.px" >>= replay
        , testCase "PX computes an absent binary key for every table" $ do
            loaded <- theories "theories/Shared/Search/keys.px"
            let global name = maybe (assertFailure "missing function") pure (Map.lookup name loaded.context.globals)
            fresh <- global "freshKey"
            positive <- global "positiveKey"
            paired <- global "pairedWith"
            let key = bound IZ
                table = bound I1
                look = CApp (CApp (CQuote (embed paired)) (CQuote key)) (CQuote table)
                goal = returns fresh table key `And` (returns positive key "True" `And` evaluates Nil look "None")
            case lookup "every_table_has_a_computable_fresh_binary_key" loaded.proved of
              Nothing -> assertFailure "missing fresh key theorem"
              Just thm -> thm.concl @?= All "table" (Ex "k" goal)
        , rests theories "theories/Shared/Checking/substitution.px" "avoiding_shaped_ones_returns"
        , rests theories "theories/Shared/Evaluation/running.px" "run_always_returns"
        , rests theories "theories/Shared/Checking/unfolding.px" "unfold_returns_shaped"
        , rests theories "theories/Markov/Checking/markovtermination.px" "a_level_is_selected_for_every_proof_the_markov_checker_accepts"
        ]
    , testGroup
        "the checker written in the language"
        [ testCase "returns a refusal or a shaped sequent, whatever it is given" $ do
            loaded <- checked "theories/Shared/Checking/checker.px"
            mapM_ (\(_, thm) -> thm.hyps @?= mempty) loaded.proved
            let global name =
                  maybe (assertFailure "a function is missing") pure $
                    Map.lookup name loaded.context.globals
            baseChecker <- global "checkBase"
            areShaped <- global "areShaped"
            isShaped <- global "isShaped"
            let proved =
                  Ex "g" . Ex "p" $
                    Equal (bound I2) (list ["Proved", bound I1, bound IZ])
                      `And` (returns areShaped (bound I1) "True" `And` returns isShaped (bound IZ) "True")
                refused = Ex "rule" (Equal (bound I1) (list ["Refused", bound IZ]))
            fmap (.concl) (lookup "the_checker_always_returns" loaded.proved)
              @?= Just
                ( All "given" . Ex "w" $
                    returns baseChecker (bound I1) (bound IZ) `And` (proved `Or` refused)
                )
        , testCase "accepts no proof of what is false by the rules of the connectives and of equality" $ do
            loaded <- checked "theories/Base/Reflection/consistency.px"
            mapM_ (\(_, thm) -> thm.hyps @?= mempty) loaded.proved
            let global name =
                  maybe (assertFailure "a function is missing") pure $
                    Map.lookup name loaded.context.globals
            baseChecker <- global "checkBase"
            plain <- global "plain"
            fmap (.concl) (lookup "the_plain_rules_are_consistent" loaded.proved)
              @?= Just
                ( All "proofs" . All "d" $
                    returns plain (bound IZ) "True"
                      `Imp` ( returns baseChecker (list [bound I1, bound IZ]) (list ["Proved", Nil, "Bot"])
                                `Imp` Bot
                            )
                )
        , testCase "accepts no proof of what is false by the rules of the logic of trees" $ do
            loaded <- checked "theories/Base/Reflection/firstorder.px"
            mapM_ (\(_, thm) -> thm.hyps @?= mempty) loaded.proved
            let global name =
                  maybe (assertFailure "a function is missing") pure $
                    Map.lookup name loaded.context.globals
            baseChecker <- global "checkBase"
            firstOrder <- global "firstOrder"
            areFirstOrder <- global "areFirstOrder"
            let refuted = returns baseChecker (list [bound I1, bound IZ]) (list ["Proved", Nil, "Bot"])
            fmap (.concl) (lookup "the_logic_of_trees_is_consistent" loaded.proved)
              @?= Just
                ( All "proofs" . All "d" $
                    returns areFirstOrder (bound I1) "True"
                      `Imp` (returns firstOrder (bound IZ) "True" `Imp` (refuted `Imp` Bot))
                )
        ]
    , testGroup
        "pigeonhole"
        [ proves pigeonhole "pigeonhole" $
            let sent = applies (bound I3) (bound I1) (bound IZ) `And` below (bound IZ) (bound I2)
                sameValue =
                  (All "v" . All "w")
                    ( applies (bound I5) (bound I3) (bound I1)
                        `Imp` (applies (bound I5) (bound I2) (bound IZ) `Imp` Equal (bound I1) (bound IZ))
                    )
                together =
                  below (bound I1) (Succ (bound I2))
                    `And` (below (bound IZ) (Succ (bound I2)) `And` sameValue)
             in (All "f" . All "n")
                  ( All "i" (below (bound IZ) (Succ (bound I1)) `Imp` Ex "v" sent)
                      `Imp` (Ex "i" . Ex "j") (Imp (Equal (bound I1) (bound IZ)) Bot `And` together)
                  )
        ]
    , testCase "tree equality uses only decidable atoms and pure tree rules" $ do
        loaded <- checked "theories/Shared/Mathematics/equality.px"
        let leaf i = All "l" . All "r" $ Imp (Equal (bound i) (bound I1 :. bound IZ)) Bot
            eq = Equal (bound I1) (bound IZ)
            decided = Or eq (Imp eq Bot)
            both = All "x" . All "y"
            pureTree (Proof rule) = case rule of
              EqDec {} -> False
              Clash {} -> False
              Fold {} -> False
              Unfold {} -> False
              EvalRun {} -> False
              _ -> all pureTree rule
        case lookup "decidable_atoms_suffice_for_decidable_tree_equality" loaded.proved of
          Nothing -> assertFailure "missing derivation of decidable equality"
          Just thm -> do
            thm.hyps @?= mempty
            thm.concl @?= Imp (both (Imp (leaf I3) (Imp (leaf I2) decided))) (both decided)
            pureTree thm.proof @?= True
    , testGroup "groups" [rests checked "theories/Shared/Mathematics/groups.px" "cayley"]
    , testGroup "sets" [rests checked "theories/Shared/Mathematics/cantor.px" "cantor"]
    , testGroup "numbers" [rests checked "theories/Shared/Mathematics/arithmetic.px" "addition_associates"]
    , sharing "ordinals" $ \theories ->
        [ rests theories "theories/Shared/Ordinals/ordinals.px" "of_two_ordinals_one_is_below_or_they_are_the_same"
        , rests theories "theories/Shared/Ordinals/induction.px" "transfinite_induction_up_to_epsilon_zero"
        , rests theories "theories/Shared/Ordinals/orders.px" "progressive_by_types"
        , rests theories "theories/Shared/Ordinals/exponentiation.px" "lists_over_a_linear_order_are_linear"
        , rests theories "theories/Shared/Ordinals/epsilon.px" "the_notations_over_a_linear_order_are_linear"
        , rests theories "theories/Shared/Ordinals/ladder.px" "every_rung_of_the_ladder_is_linear"
        , rests theories "theories/Shared/Ordinals/veblen.px" "notations_in_normal_form_are_connected"
        , rests theories "theories/Shared/Ordinals/sums.px" "the_order_up_to_epsilon_omega_is_linear"
        , rests
            theories
            "theories/Shared/Ordinals/fixedpoints.px"
            "transfinite_induction_up_to_the_first_fixed_point_of_epsilon"
        , rests theories "theories/Shared/Ordinals/wellordering.px" "transfinite_induction_for_a_formula"
        , rests theories "theories/Shared/Ordinals/hardy.px" "hardy_at_epsilon_zero_returns_a_numeral"
        , rests theories "theories/Shared/Ordinals/hardyvalues.px" "hardy_at_omega_squared"
        , rests theories "theories/Shared/Ordinals/hardyover.px" "the_climbing_diagonal_returns_a_numeral"
        , rests
            theories
            "theories/Shared/Ordinals/hardygrowth.px"
            "the_hardy_function_at_epsilon_zero_is_eventually_above_each_tower"
        , rests theories "theories/Shared/Ordinals/hardyfast.px" "the_fast_growing_diagonal_at_2"
        , rests
            theories
            "theories/Shared/Ordinals/hardyackermann.px"
            "hardy_at_omega_to_the_omega_is_above_the_ackermann_diagonal"
        , rests theories "theories/Shared/BusyBeaver/growth.px"
            "a_small_seed_reaches_a_fast_growing_proof_budget"
        , rests theories "theories/Shared/BusyBeaver/heights.px"
            "every_score_at_the_renewed_height_counts"
        , rests theories "theories/Shared/BusyBeaver/coupled.px"
            "the_initial_score_is_successor"
        , rests theories "theories/Shared/BusyBeaver/loops.px"
            "every_explicit_loop_terminates_and_is_monotone"
        , testCase "all five loop shapes through height two" $ do
            driver <- theories "theories/Shared/BusyBeaver/loops.px"
            let apply = Recheck.answer budget
                seed = driver.context.globals Map.! "firstScore"
                run t = do
                  task <- apply (driver.context.globals Map.! "runLoops") (seed :. t)
                  once <- apply task (numeral 1)
                  apply once Zero
                fork = Nil :. Nil
                shapes = [Nil, fork, fork :. Nil, Nil :. fork, fork :. fork]
            map (run . ("Tree" :.)) shapes @?= map (Right . numeral) [1, 3, 7, 6, 46]
            map (run . ("Height" :.) . numeral) [0 .. 2] @?= map (Right . numeral) [1, 3, 46]
        , rests theories "theories/Shared/BusyBeaver/loopcatalog.px"
            "the_complete_tree_is_an_attained_maximum"
        , rests theories "theories/Shared/BusyBeaver/looprace.px"
            "replacing_the_entire_loop_search_by_one_counter"
        , testCase "loop search and the counter agree for both alphabets" $ do
            driver <- theories "theories/Shared/BusyBeaver/looprace.px"
            let apply = Recheck.answer budget
                program name = driver.context.globals Map.! name
                seed = program "firstScore"
                compete stock n = do
                  guest <- apply (program "loopGuest") seed
                  family <- apply (program "challengeAt") guest
                  race <- apply family stock
                  apply race n
                direct n = apply (program "loopJump") seed >>= (\jump -> apply jump n)
            forM_ (zip [0 .. 2] [2, 6, 1279]) $ \(n, answer) -> do
              direct (numeral n) @?= Right (numeral answer)
              forM_ [Nil, "A" :. "B"] $ \stock ->
                compete stock (numeral n) @?= Right (numeral answer)
        , rests theories "theories/Shared/BusyBeaver/choiceorder.px"
            "taking_a_larger_right_loop_preserves_the_left_bound"
        , rests theories "theories/Shared/BusyBeaver/choicecatalog.px"
            "the_permanent_leader_wins_at_every_height_after_the_cutoff"
        , rests theories "theories/Shared/BusyBeaver/choicetrials.px"
            "the_counter_maximizes_all_late_powers"
        , rests theories "theories/Shared/BusyBeaver/choicefork.px"
            "two_separate_maxima_give_the_best_fork"
        , rests theories "theories/Shared/BusyBeaver/choicepower.px"
            "a_common_winner_on_shifted_answers_wins_every_repetition"
        , rests theories "theories/Shared/BusyBeaver/choiceschedule.px"
            "a_schedule_on_leaf_answers_justifies_greedy_evaluation"
        , rests theories "theories/Shared/BusyBeaver/choiceperiod.px"
            "adjacent_winning_scores_force_the_same_choice_after_the_first_score"
        , rests theories "theories/Shared/BusyBeaver/choicebudget.px"
            "the_full_budget_follows_the_parity_schedule"
        , rests theories "theories/Shared/BusyBeaver/choicealternating.px"
            "both_budgets_keep_winning_above_every_cutoff"
        , rests theories "theories/Shared/BusyBeaver/choicegain.px"
            "the_alternating_counter_beats_each_numerical_guest_answer"
        , testCase "competing loops alternate budgets without switching during repetition" $ do
            driver <- theories "theories/Shared/BusyBeaver/choicealternating.px"
            let program name = driver.context.globals Map.! name
                apply = Recheck.answer ticketBudget
                call name a b c = apply (program name) a >>= (\f -> apply f b) >>= (\f -> apply f c)
                label i = if even i then "Even" else "Odd"
                tree 0 a = a
                tree h a = tree (h - 1) a :. tree (h - 1) (label (h - 1))
                rows = apply (program "splitBudget") (program "firstScore")
                plan h a = call "scheduledTree" (program "parity") (numeral h) a
                counter h n = do
                  p <- apply (program "fullBudget") (program "firstScore")
                  call "runLoops" (p :. "Height" :. numeral h) (numeral 1) (numeral n)
                fixed h n = do
                  g <- rows
                  t <- plan h (label n)
                  call "runChoice" ((g :. Nil) :. "Tree" :. t) (numeral 1) (numeral n)
                exhaustive h n = do
                  g <- rows
                  family <- apply (program "powerGuest") ((g :. Nil) :. numeral 1)
                  catalogue <- apply (program "shortPrograms") ("Even" :. "Odd")
                  ts <- apply catalogue (numeral h)
                  call "trials" family ts (numeral n)
            forM_ [0 .. 5] $ \i -> do
              forM_ ["Even", "Odd"] $ \a -> do
                plan i a @?= Right (tree i a)
                let row = rows >>= (\g -> apply g (a :. numeral i))
                row @?= Right (numeral (2 * i + if a == label i then 6 else 4))
            forM_ [(0, 0, 6), (0, 1, 8), (1, 0, 763)] $ \(h, n, x) -> do
              counter h n @?= Right (numeral x)
              fixed h n @?= Right (numeral x)
              exhaustive h n @?= Right (numeral x)
        , rests theories "theories/Shared/BusyBeaver/choiceleft.px"
            "a_winning_tree_projects_to_an_optimal_label"
        , rests theories "theories/Shared/BusyBeaver/choicecover.px"
            "doubling_a_strict_winner_beats_a_whole_round"
        , rests theories "theories/Shared/BusyBeaver/choicecounter.px"
            "one_extra_level_suffices_for_two_rivals"
        , rests theories "theories/Shared/BusyBeaver/choiceshift.px"
            "one_extra_input_also_covers_the_limit_of_the_competition"
        , rests theories "theories/Shared/BusyBeaver/choicepair.px"
            "two_total_guests_suffice_even_when_the_search_calls_wrappers"
        , rests theories "theories/Shared/BusyBeaver/loopinterleave.px"
            "two_interleaved_pairs_give_interleaved_compositions"
        , rests theories "theories/Shared/BusyBeaver/choicebranch.px"
            "one_input_covers_an_arbitrary_tree_of_competitions"
        , rests theories "theories/Shared/BusyBeaver/choicedepth.px"
            "with_a_common_guest_only_depth_matters_to_exhaustive_search"
        , rests theories "theories/Shared/BusyBeaver/branchclockproof.px"
            "the_stronger_reset_lies_strictly_between_adjacent_clocks"
        , rests theories "theories/Shared/BusyBeaver/branchmaximum.px"
            "the_branch_diagonal_attains_the_maximum_up_to_its_depth"
        , rests theories "theories/Shared/BusyBeaver/branchbound.px"
            "the_stronger_reset_covers_an_extra_finite_successor"
        , rests theories "theories/Shared/BusyBeaver/reflection.px"
            "the_reflection_diagonal_escapes_every_fixed_depth_and_stage"
        , rests theories "theories/Shared/BusyBeaver/reflectionsearch.px"
            "the_reflection_diagonal_eliminates_every_catalogue"
        , rests theories "theories/Shared/BusyBeaver/reflectionbound.px"
            "the_reflection_diagonal_beats_omega_to_omega"
        , rests theories "theories/Shared/BusyBeaver/reflectionclock.px"
            "the_depth_clock_is_the_exhaustive_reflection_diagonal"
        , rests theories "theories/Shared/BusyBeaver/reflectionfeedback.px"
            "the_blank_entry_runs_both_passes"
        , rests theories "theories/Shared/BusyBeaver/reflectionlimit.px"
            "the_second_diagonal_beats_omega_to_the_double_omega"
        , rests theories "theories/Shared/BusyBeaver/reflectionorder.px"
            "promotion_is_an_operation_two_orders_up"
        , rests theories "theories/Shared/BusyBeaver/reflectiontower.px"
            "tower_promotion_can_itself_be_iterated"
        , rests theories "theories/Shared/BusyBeaver/reflectioncomparison.px"
            "the_recorded_fork_compiles_search_and_beats_the_successor"
        , rests theories "theories/Shared/BusyBeaver/reflectionepsilon.px"
            "the_nested_diagonal_compiles_and_beats_its_benchmark"
        , rests theories "theories/Shared/BusyBeaver/reflectiondirect.px"
            "the_direct_constructor_agrees_with_the_search_constructor"
        , rests theories "theories/Shared/BusyBeaver/reflectionfamily.px"
            "the_family_diagonal_compiles_and_beats_its_benchmark"
        , rests theories "theories/Shared/BusyBeaver/indexedrelations.px"
            "the_product_of_diagonal_spaces_is_a_diagonal_space"
        , rests theories "theories/Shared/BusyBeaver/familyrelation.px"
            "family_transformations_are_represented_at_level_zero"
        , rests theories "theories/Shared/BusyBeaver/diagonalspace.px"
            "promotion_works_over_any_diagonal_space"
        , rests theories "theories/Shared/BusyBeaver/towerbuilder.px"
            "the_tower_construction_builds_families_over_any_diagonal_space"
        , rests theories "theories/Shared/BusyBeaver/familychain.px"
            "a_chain_exposes_its_bottom_iterator"
        , rests theories "theories/Shared/BusyBeaver/familyjump.px"
            "the_jump_builds_another_family_construction"
        , rests theories "theories/Shared/BusyBeaver/familyextension.px"
            "choosing_the_lift"
        , rests theories "theories/Shared/BusyBeaver/familyranks.px"
            "the_rank_product_has_a_projection"
        , rests theories "theories/Shared/BusyBeaver/synchronised.px"
            "every_synchronised_row_preserves_the_product"
        , rests theories "theories/Shared/BusyBeaver/familylimit.px"
            "iterating_an_operation_on_builders"
        , rests theories "theories/Shared/BusyBeaver/builderclock.px"
            "any_valid_iterator_compiles_searches_and_beats_its_benchmark"
        , rests theories "theories/Shared/BusyBeaver/veblenclock.px"
            "the_veblen_diagonal_compiles_and_beats_its_benchmark"
        , rests theories "theories/Shared/BusyBeaver/blockclock.px"
            "the_block_diagonal_compiles_and_beats_its_benchmark"
        , rests theories "theories/Shared/BusyBeaver/rankorbit.px"
            "the_three_iterations_produce_a_reusable_extension"
        , rests theories "theories/Shared/BusyBeaver/highspace.px"
            "raising_a_predicate_and_its_diagonal"
        , rests theories "theories/Shared/BusyBeaver/hightower.px"
            "stacked_iteration_operates_on_self_maps"
        , rests theories "theories/Shared/BusyBeaver/rankpredicate.px"
            "a_level_one_predicate_recognises_exactly_the_rank_extensions"
        , rests theories "theories/Shared/BusyBeaver/ranktower.px"
            "a_tower_of_arbitrary_height_and_stage_gives_a_rank_extension"
        , rests theories "theories/Shared/BusyBeaver/ranktowerclock.px"
            "the_clock_compiles_after_the_sum_of_rank_towers"
        , rests theories "theories/Shared/BusyBeaver/rankshapes.px"
            "every_nil_tree_occurs_after_every_position"
        , rests theories "theories/Shared/BusyBeaver/rankrecursion.px"
            "induction_yields_a_rank_extension"
        , rests theories "theories/Shared/BusyBeaver/gammashapes.px"
            "each_tower_block_occurs_in_every_larger_block_after_every_position"
        , rests theories "theories/Shared/BusyBeaver/gammaranks.px"
            "the_second_veblen_tower_gives_a_rank_extension"
        , rests theories "theories/Shared/BusyBeaver/gammaclock.px"
            "compilation_after_the_sum_of_gamma_blocks"
        , rests theories "theories/Shared/BusyBeaver/gammauniform.px" "the_gamma_clock_on_all_trees"
        , testCase "the uniform gamma diagonal uses the relative comprehension premise" $ do
            driver <- theories "theories/Shared/BusyBeaver/gammauniform.px"
            replay driver
            case lookup "the_uniform_gamma_diagonal" driver.proved of
              Just th | Imp premise _ <- th.concl -> do
                AgdaSpec.relativeComprehension premise
                let f = driver.context.globals Map.! "totalGammaClock"
                    total = All "n" (Ex "y" (applies (embed f) (bound I1) (bound IZ)))
                fmap (.concl) (lookup "the_gamma_clock_on_all_trees" driver.proved) @?= Just (Imp premise total)
              _ -> assertFailure "missing relative comprehension premise"
        , testCase "gamma clocks choose exactly the rows in the order" $ do
            driver <- theories "theories/Shared/BusyBeaver/gammaclock.px"
            let call f x = either (Left . show) Right (Recheck.answer budget f x)
                program name = driver.context.globals Map.! name
                row h i = do
                  phi <- call (program "phiTowerOf") (list [program "isOrdinal", program "precedes"])
                  order <- call phi (numeral h)
                  case order of
                    m :. l :. Nil -> do
                      next <- call (program "rankRow") (program "rankRow" :. m :. l :. m)
                      (/= program "oneJump") <$> call next (numeral i)
                    _ -> Left "missing tower order"
                nest n = iterate (\t -> t :. Nil) Nil !! n
            forM_ [(0,0), (4,1), (17,2), (94,3)] $ \(i,height) ->
              call (program "rankCandidate") (numeral i) @?= Right (nest height)
            traverse (\h -> traverse (row h) [0,4,17,94]) [0..2] @?=
              Right [[True,True,True,True], [True,False,True,True], [True,False,True,False]]
        , testCase "gamma clocks run searches at each proved height and on the diagonal" $ do
            driver <- theories "theories/Shared/BusyBeaver/gammaclock.px"
            let call = Recheck.answer budget
                program name = driver.context.globals Map.! name
                run name h op = do
                  entry <- call (program name) (numeral h)
                  seed <- call (program "recordScore") (program "firstScore")
                  f <- call entry (program op :. seed)
                  call f Zero
            forM_ ["numericFork", "numericSearch"] $ \op -> do
              forM_ [0..2] $ \h -> run "runGamma" h op @?= Right (numeral 14)
              forM_ [0,1] $ \j -> run "afterGamma" j op @?= Right (numeral 14)
            call (program "gammaClock") Zero @?= Right (numeral 14)
            call (program "gammaSearch") Zero @?= Right (numeral 14)
            call (program "gammaBound") (numeral 1) @?= Right (numeral 3)
        , testCase "rank tower representation replays" $
            theories "theories/Shared/BusyBeaver/rankpredicate.px" >>= replay
        , rests theories "theories/Shared/BusyBeaver/powerclock.px"
            "the_power_diagonal_compiles_and_beats_its_benchmark"
        , rests theories "theories/Shared/BusyBeaver/powerlimit.px"
            "compilation_continues_after_the_diagonal"
        , testCase "Veblen clock compilation at several ranks" $ do
            driver <- theories "theories/Shared/BusyBeaver/veblenclock.px"
            let call = Recheck.answer budget
                program name = driver.context.globals Map.! name
                run k op = do
                  entry <- call (program "runVeblen") (numeral k)
                  seed <- call (program "recordScore") (program "firstScore")
                  f <- call entry (program op :. seed)
                  call f Zero
            forM_ [0..3] $ \k -> do
              run k "numericFork" @?= Right (numeral 14)
              run k "numericSearch" @?= Right (numeral 14)
            call (program "veblenBound") (numeral 1) @?= Right (numeral 3)
            call (program "veblenClock") Zero @?= Right (numeral 14)
            call (program "veblenSearch") Zero @?= Right (numeral 14)
        , testCase "Veblen builders count nested limit choices" $ do
            driver <- theories "theories/Shared/BusyBeaver/veblenclock.px"
            blocks <- theories "theories/Shared/BusyBeaver/blockclock.px"
            powers <- theories "theories/Shared/BusyBeaver/powerlimit.px"
            stacks <- theories "theories/Shared/BusyBeaver/ranktowerclock.px"
            gamma <- theories "theories/Shared/BusyBeaver/gammaclock.px"
            let call = Recheck.answer budget
                program name = driver.context.globals Map.! name
                block = blocks.context.globals Map.! "blockBuilder"
                power name = powers.context.globals Map.! name
                tower name = stacks.context.globals Map.! name
                var = CVar . numeral
                choose = CSplit (var 0) (CApp (CApp (var 3) (var 0)) (var 1))
                  (CApp (CApp (var 1) (CQuote (numeral 1))) (CQuote Zero))
                countLimit = Clo Nil $ CLam (CPair (CVar Zero) (CQuote Nil)) $
                  CApp (CQuote (program "firstScore")) choose
                count path project family = do
                  iterateAt <- call project family
                  op <- call iterateAt identity
                  f <- call op identity
                  call f (foldr ((:.) . numeral) Zero path)
                withFamily make index check = case call make index of
                  Right (kit :. project) -> case call kit countLimit of
                    Right (_ :. seed :. jump) -> case call jump seed of
                      Right family -> check project family
                      Left err -> assertFailure (show err)
                    _ -> assertFailure "missing diagonal, seed or jump"
                  _ -> assertFailure "missing family builder or projection"
                expect label expected project family =
                  assertEqual label (Right (numeral expected)) (count [] project family)
                components path expected family =
                  forM_ [0..3] $ \k -> case call (program "veblenBuilder") (numeral k) of
                    Right (_ :. project) -> assertEqual (show (path,k)) (Right (numeral expected))
                      (call family (numeral k) >>= count path project)
                    _ -> assertFailure "missing component projection"
            forM_ (zip [0..] [2, 5, 11, 23]) $ \(k, expected) ->
              withFamily (program "veblenBuilder") (numeral k) (expect (show k) expected)
            forM_ [(1, 0, 6), (1, 1, 13), (2, 0, 14)] $ \(m, k, expected) ->
              withFamily block (numeral m :. numeral k) (expect (show (m,k)) expected)
            withFamily block (numeral 1 :. Zero) $ \_ -> components [] 6
            let withPower j m k extra check =
                  case call (power "powerRanks") (numeral j :. numeral m :. numeral k) of
                    Right v -> withFamily (power "extensionBuilder") (v :. numeral extra) check
                    Left err -> assertFailure (show err)
            forM_ [0..4] $ \k -> withPower 0 0 k 0 (expect (show k) (5 + k))
            withPower 0 0 1 1 (expect "jump after a limit" 13)
            withPower 0 1 1 0 $ \_ -> components [2] 13
            forM_ [(0, 0, [2], 12), (1, 1, [2], 15), (2, 1, [2], 16),
                   (1, 1, [2,2], 30), (2, 1, [2,2], 32), (3, 1, [2,2], 33)] $ \(j,m,path,expected) ->
              withPower j m 1 0 $ \project family ->
                assertEqual (show (j,m,path)) (Right (numeral expected)) (count path project family)
            case call (power "sumRanks") (power "powerSeries") of
              Right v -> do
                withFamily (power "extensionBuilder") (v :. Zero) $ \project family -> do
                  expect "sum of powers" 7 project family
                  components [2] 16 family
                withFamily (power "extensionBuilder") (v :. numeral 1) (expect "next jump" 15)
              Left err -> assertFailure (show err)
            let paths = [[], [2], [2,2], [2,2,2]]
                rows = [(0,0,[6,12,17,19]), (0,1,[6,13,25,36]), (0,2,[7,15,30,58]),
                        (0,3,[7,16,32,63]), (0,4,[8,18,37,73]), (1,1,[7,15,30,58]),
                        (1,2,[8,18,37,73]), (2,2,[8,19,39,78]), (2,3,[9,22,46,93])]
                withTower m k use = case call (tower "towerRanks") (numeral m :. numeral k) of
                  Right v -> withFamily (power "extensionBuilder") (v :. Zero) use
                  Left err -> assertFailure (show err)
            forM_ rows $ \(m,k,expected) -> withTower m k $ \project family ->
              assertEqual (show (m,k)) (Right (map numeral expected))
                (traverse (\path -> count path project family) paths)
            withTower 0 2 $ \_ -> components [3] 31
            withTower 1 1 $ \_ -> components [3] 32
            case call (tower "sumRanks") (tower "towerSeries") of
              Right v -> withFamily (power "extensionBuilder") (v :. Zero) $ \project family -> do
                expect "sum of towers" 7 project family
                components [2] 16 family
              Left err -> assertFailure (show err)
            forM_ [(0,128), (1,126), (2,126)] $ \(h,expected) ->
              case call (gamma.context.globals Map.! "gammaRanks") (numeral h) of
                Right v -> withFamily (power "extensionBuilder") (v :. Zero) $ \project family -> do
                  expect (show h) 7 project family
                  assertEqual (show (h,expected)) (Right (numeral expected)) (count [5] project family)
                Left err -> assertFailure (show err)
        , testCase "rank tower searches and further jumps" $ do
            driver <- theories "theories/Shared/BusyBeaver/ranktowerclock.px"
            let call = Recheck.answer budget
                program name = driver.context.globals Map.! name
                search extra op = do
                  entry <- call (program "afterRankTowers") (numeral extra)
                  seed <- call (program "recordScore") (program "firstScore")
                  f <- call entry (program op :. seed)
                  call f Zero
            forM_ [0,1] $ \extra -> forM_ ["numericFork", "numericSearch"] $ \op ->
              search extra op @?= Right (numeral 14)
            call (program "rankTowerClock") Zero @?= Right (numeral 14)
            call (program "rankTowerSearch") Zero @?= Right (numeral 14)
            call (program "rankTowerBound") (numeral 1) @?= Right (numeral 3)
        , testCase "Veblen searches after limits and jumps" $ do
            driver <- theories "theories/Shared/BusyBeaver/blockclock.px"
            let call = Recheck.answer budget
                program name = driver.context.globals Map.! name
                run m k op = do
                  entry <- call (program "runBlocks") (numeral m :. numeral k)
                  seed <- call (program "recordScore") (program "firstScore")
                  f <- call entry (program op :. seed)
                  call f Zero
            forM_ [(1,0), (1,1), (2,0)] $ \(m,k) -> do
              run m k "numericFork" @?= Right (numeral 14)
              run m k "numericSearch" @?= Right (numeral 14)
            call (program "blockBound") (numeral 1) @?= Right (numeral 3)
            call (program "blockClock") Zero @?= Right (numeral 14)
            call (program "blockSearch") Zero @?= Right (numeral 14)
        , testCase "Veblen searches after sums of varying blocks" $ do
            driver <- theories "theories/Shared/BusyBeaver/powerlimit.px"
            let call = Recheck.answer budget
                program name = driver.context.globals Map.! name
                search name index op = do
                  entry <- call (program name) index
                  seed <- call (program "recordScore") (program "firstScore")
                  f <- call entry (program op :. seed)
                  call f Zero
                run j m k extra op = do
                  ext <- call (program "powerRanks") (numeral j :. numeral m :. numeral k)
                  search "runExtension" (ext :. numeral extra) op
            forM_ [(0,0,2,0), (0,1,1,1), (2,1,1,0)] $ \(j,m,k,extra) -> do
              run j m k extra "numericFork" @?= Right (numeral 14)
              run j m k extra "numericSearch" @?= Right (numeral 14)
            forM_ [0,1,2] $ \extra -> do
              search "afterPowers" (numeral extra) "numericFork" @?= Right (numeral 14)
              search "afterPowers" (numeral extra) "numericSearch" @?= Right (numeral 14)
            call (program "powerBound") (numeral 1) @?= Right (numeral 3)
            call (program "powerClock") Zero @?= Right (numeral 14)
            call (program "powerSearch") Zero @?= Right (numeral 14)
        , testCase "variable order towers choose their row at the final numeral" $ do
            driver <- theories "theories/Shared/BusyBeaver/reflectiondirect.px"
            let call = Recheck.answer budget
                run name = call (driver.context.globals Map.! name)
                tower name m k n = do
                  family <- run name (numeral m)
                  row <- call family (numeral k)
                  call row (numeral n)
            forM_ [0..4] $ \k -> do
              tower "towerBound" 0 k 1 @?= Right (numeral 3)
              let value = if even k then 14 else 2
              tower "towerClock" 0 k 0 @?= Right (numeral value)
              tower "towerSearch" 0 k 0 @?= Right (numeral value)
              tower "directTower" 0 k 0 @?= Right (numeral value)
            tower "towerBound" 0 0 2 @?= Right (numeral 5)
            tower "towerBound" 0 1 2 @?= Right (numeral 23)
            forM_ [1,2] $ \m -> do
              tower "towerBound" m 2 1 @?= Right (numeral 3)
              tower "towerClock" m 1 0 @?= Right (numeral 14)
              tower "towerSearch" m 1 0 @?= Right (numeral 14)
              tower "directTower" m 1 0 @?= Right (numeral 14)
            forM_ ["epsilonBound", "nestedBound"] $ \name -> run name (numeral 1) @?= Right (numeral 3)
            forM_ ["epsilonClock", "epsilonSearch", "nestedClock", "nestedSearch", "directNested"] $ \name ->
              run name Zero @?= Right (numeral 14)
            let seed = driver.context.globals Map.! "addTwoToInput"
            forM_ [0, 1, 5, 17] $ \n -> do
              let with name = run name seed >>= (\f -> call f (numeral n))
              with "addOneToCall" @?= Right (numeral (n + 3))
              with "recordScore" @?= with "addOneToCall"
        , testCase "counting promotions gives finite power towers" $ do
            driver <- theories "theories/Shared/BusyBeaver/reflectionfamily.px"
            let call = Recheck.answer budget
                program name = driver.context.globals Map.! name
                bump = Clo Nil $ CLam (CPair (CVar Zero) (CQuote Nil)) $
                  CApp (CQuote (program "firstScore")) (CApp (CVar (Succ Zero)) (CVar Zero))
                count m k n = do
                  run <- call (program "runTower") (numeral m :. numeral k)
                  f <- call run (bump :. identity)
                  call f (numeral n)
                countFamily d n = do
                  run <- call (program "runFamily") (numeral d)
                  f <- call run (bump :. identity)
                  call f (numeral n)
                examples =
                  [ (0, 0, 2, 1), (0, 1, 2, 2), (0, 2, 2, 4), (0, 3, 2, 16)
                  , (0, 2, 3, 27), (1, 1, 2, 4), (1, 2, 2, 256), (2, 1, 2, 256)
                  ]
            forM_ examples $ \(m, k, n, calls) ->
              assertEqual (show (m, k, n)) (Right (numeral (n + calls))) (count m k n)
            countFamily 0 2 @?= Right (numeral 6)
            countFamily 1 2 @?= Right (numeral 258)
            countFamily 3 1 @?= Right (numeral 2)
            call (program "familyBound") (numeral 1) @?= Right (numeral 3)
            call (program "familyClock") Zero @?= Right (numeral 14)
            call (program "familySearch") Zero @?= Right (numeral 14)
        , testCase "the diagonal can itself start a progression" $ do
            driver <- theories "theories/Shared/BusyBeaver/reflectionlimit.px"
            let call = Recheck.answer budget
                program name = driver.context.globals Map.! name
                run name = call (program name)
                row name k = do
                  make <- run name (numeral k)
                  seed <- run "recordScore" (program "firstScore")
                  leaf <- call make seed
                  call leaf Zero
            forM_ [0..4] $ \k -> do
              row "beyondReflection" k @?= Right (numeral (9+k))
              row "beyondSearch" k @?= Right (numeral (9+k))
            forM_ [0,1] $ \n -> run "omegaDouble" (numeral n) @?= Right (numeral (2*n+1))
        , testCase "omega powers agree with the two-rank hierarchy" $ do
            driver <- theories "theories/Shared/BusyBeaver/reflectionbound.px"
            let call = Recheck.answer budget
                run name = call (driver.context.globals Map.! name)
                power k n = run "omegaPower" (numeral k) >>= (\f -> call f (numeral n))
                block i h n = do
                  row <- run "blockCalls" (numeral i :. numeral h)
                  once <- call row (numeral 1)
                  call once (numeral n)
            forM_ [0..2] $ \n -> do
              power 0 n @?= Right (numeral (2*n + 1))
              power 1 n @?= block 1 0 n
            power 1 2 @?= Right (numeral 23)
            forM_ [0,1] $ \n -> do
              power 2 n @?= run "atOmegaSquared" (numeral n)
              run "omegaToOmega" (numeral n) @?= power n n
            forM_ [1..5] $ \k -> power k 1 @?= Right (numeral 3)
        , testCase "lifting a loop progression builds new operations" $ do
            driver <- theories "theories/Shared/BusyBeaver/reflectionclock.px"
            let call = Recheck.answer budget
                program name = driver.context.globals Map.! name
                seed = program "recordScore"
                layers k = do
                  make <- call (program "buildStages") (program "liftStages")
                  start <- call make (program "forkMaker")
                  op <- call start (numeral k)
                  guest <- call seed (program "firstScore")
                  leaf <- call op guest
                  call leaf Zero
            forM_ [0..8] $ \k -> layers k @?= Right (numeral (k + 7))
            let diagonal name = do
                  guest <- call seed (program "firstScore")
                  run <- call (program name) guest
                  call run Zero
            diagonal "reflectionDiagonal" @?= Right (numeral 9)
            diagonal "exhaustiveReflection" @?= Right (numeral 9)
            call (program "depthClock") Zero @?= Right (numeral 9)
            call (program "depthFeedback") Zero @?= Right (numeral 25)
        , testCase "the stronger reset runs the complete branching counter" $ do
            driver <- theories "theories/Shared/BusyBeaver/branchclockproof.px"
            let call = Recheck.answer budget
                program name = driver.context.globals Map.! name
                run name = call (program name)
                atZero name t = do
                  library <- run "repeatGuest" (program "firstScore")
                  build <- run name library
                  counter <- call build t
                  call counter Zero
                pair = "A" :. "A"
            run "fullCompetition" (numeral 1) @?= Right pair
            run "fullCompetition" (numeral 2) @?= Right (pair :. pair)
            forM_ [pair :. "B", "B" :. pair, pair :. pair] $ \t -> do
              run "competitionDepth" t @?= Right (numeral 2)
              atZero "branchingSearch" t @?= Right (numeral 4)
            atZero "branchingSearch" pair @?= run "clockDiagonal" Zero
            atZero "branchingCounter" pair @?= Right (numeral 8)
            run "branchDiagonal" Zero @?= Right (numeral 8)
        , testCase "nested mixed competitions share one input gap" $ do
            driver <- theories "theories/Shared/BusyBeaver/choicebranch.px"
            let call = Recheck.answer ticketBudget
                library = Clo Nil (CQuote identity)
                run name t n = do
                  build <- call (driver.context.globals Map.! name) library
                  entry <- call build t
                  call entry (numeral n)
                pair = "A" :. "B"
                examples =
                  [ ("A", 1, 1), (pair, 2, 4), (pair :. "C", 3, 10)
                  , ((pair :. "C") :. "D", 4, 22) ]
            forM_ examples $ \(t,x,y) -> do
              run "branchingSearch" t 0 @?= Right (numeral x)
              run "branchingCounter" t 0 @?= Right (numeral y)
            run "branchingSearch" pair 1 @?= Right (numeral 6)
        , testCase "two recorded guests stay within one input across stages" $ do
            driver <- theories "theories/Shared/BusyBeaver/choicepair.px"
            let call = Recheck.answer ticketBudget
                run name = call (driver.context.globals Map.! name)
                succGuest = driver.context.globals Map.! "firstScore"
                mixed name = do
                  rows <- run "twoRecords" (identity :. succGuest)
                  run name ((rows :. Nil) :. "A" :. "B")
                pair = do
                  a <- run "recordScore" identity
                  b <- run "recordScore" succGuest
                  run "pairedLeaf" (a :. b)
                score h n = mixed "mixedScore" >>= (\f -> call f (numeral h)) >>= (\f -> call f (numeral n))
                searched i = do
                  start <- mixed "mixedJump"
                  tower <- run "searchStage" (Nil :. start)
                  stage <- call tower (numeral i)
                  call stage Zero
                fast i = do
                  start <- pair >>= run "loopJump"
                  tower <- run "loopStage" start
                  stage <- call tower (numeral i)
                  call stage Zero
            forM_ [0 .. 3] $ \n -> do
              score 0 n @?= Right (numeral (n+2))
              (pair >>= (\f -> call f (numeral n))) @?= Right (numeral (3*n+4))
              score 1 n @?= Right (numeral (3*n+7))
              searched n @?= Right (numeral (n+3))
              fast n @?= Right (numeral (n+5))
            (mixed "mixedJump" >>= (\f -> call f (numeral 1))) @?= Right (numeral 11)
        , rests theories "theories/Shared/BusyBeaver/choicelift.px"
            "the_schedule_extends_even_the_tied_winning_leaves"
        , rests theories "theories/Shared/BusyBeaver/choiceminimum.px"
            "two_trees_remain_necessary_above_every_cutoff_at_every_height"
        , testCase "competing loops have disjoint winning trees on adjacent inputs" $ do
            driver <- theories "theories/Shared/BusyBeaver/choiceminimum.px"
            let program name = driver.context.globals Map.! name
                apply = Recheck.answer ticketBudget
            case apply (program "splitBudget") identity of
              Left err -> assertFailure (show err)
              Right rows -> do
                checkLoopWinner driver rows ("Even", "Odd") 0 ("Even" :. "Even") 125
                checkLoopWinner driver rows ("Even", "Odd") 1 ("Odd" :. "Even") 637
        , rests theories "theories/Shared/BusyBeaver/choicesearch.px"
            "bounded_search_agrees_with_exhaustive_search"
        , rests theories "theories/Shared/BusyBeaver/choiceprefix.px"
            "a_winning_prefix_uses_one_of_k_plus_one_slots"
        , rests theories "theories/Shared/BusyBeaver/choiceextend.px"
            "k_plus_one_prefixes_suffice_for_all_heights_from_k_on"
        , rests theories "theories/Shared/BusyBeaver/choiceexample.px"
            "the_crossing_library_needs_only_height_one_prefixes"
        , testCase "competing loops select fixed trees and reuse their prefixes" $ do
            driver <- theories "theories/Shared/BusyBeaver/choiceexample.px"
            let apply = Recheck.answer budget
                program name = driver.context.globals Map.! name
                call name a b c = apply (program name) a >>= (\f -> apply f b) >>= (\f -> apply f c)
                cfg = program "crossingLibrary"
                guest = program "crossing" :. "B"
                one = numeral 1
                aa = "Tree" :. "A" :. "A"
                ab = "Tree" :. "A" :. "B"
                bb = "Height" :. one
                full n = do
                  family <- apply (program "powerGuest") (guest :. one)
                  stock <- apply (program "shortPrograms") ("A" :. "B")
                  ts <- apply stock one
                  call "trials" family ts n
            forM_ (zip3 [0 ..] [aa, ab, ab, ab, bb, bb] [7, 11, 17, 21, 29, 33]) $ \(i, tree, x) -> do
              let n = numeral i
                  compiled = do
                    slot <- apply (program "choiceSlot") (numeral 4) >>= (\f -> apply f n)
                    call "prefixChoice" cfg one slot
              compiled @?= Right tree
              call "extendChoice" ((guest :. one) :. tree) one n @?= Right (numeral x)
              call "choiceSearch" cfg one n @?= full n
              full n @?= Right (numeral x)
            let onlyB = (guest :. Zero) :. "B"
            call "choiceSearch" onlyB (numeral 2) Zero @?= Right (numeral 338)
            call "extendChoice" ((guest :. Zero) :. "Height" :. Zero) (numeral 2) Zero @?= Right (numeral 338)
        , rests theories "theories/Shared/BusyBeaver/choicepaint.px"
            "both_painted_leaves_are_total_advancing_and_monotone"
        , testCase "competing loops can force all four height one winners" $ do
            driver <- theories "theories/Shared/BusyBeaver/choicepaint.px"
            let painted = driver.context.globals Map.! "painted"
                pairs = [a :. b | a <- ["A", "B"], b <- ["A", "B"]]
            forM_ (zip [4, 19, 64, 199] pairs) $ \(n, winner) ->
              checkLoopWinner driver painted ("A", "B") n winner (3 * n + 7)
        , rests theories "theories/Shared/BusyBeaver/looptower.px"
            "one_rising_map_escapes_all_finite_loop_languages"
        , testCase "successive loop stages at zero" $ do
            driver <- theories "theories/Shared/BusyBeaver/looptower.px"
            let apply = Recheck.answer budget
                program name = driver.context.globals Map.! name
                seed = program "firstScore"
                run i = do
                  stages <- apply (program "loopStage") seed
                  stage <- apply stages (numeral i)
                  apply stage Zero
            map run [0 .. 6] @?= map (Right . numeral) [1 .. 7]
            (apply (program "loopLimit") seed >>= (\f -> apply f Zero)) @?= Right (numeral 2)
        , rests theories "theories/Shared/BusyBeaver/choicestages.px"
            "the_stage_and_diagonal_form_a_stable_library"
        , rests theories "theories/Shared/BusyBeaver/choicetwo.px"
            "two_shapes_compute_the_full_stage_and_limit_competition"
        , testCase "competing loops choose between the fixed stage and the limit" $ do
            driver <- theories "theories/Shared/BusyBeaver/choicetwo.px"
            let apply = Recheck.answer budget
                program name = driver.context.globals Map.! name
                evaluateAtZero f = apply f Zero >>= (\g -> apply g Zero)
            forM_ [0 .. 5] $ \k -> do
              let pk = program "firstScore" :. numeral k
                  fast = apply (program "twoShapes") pk >>= evaluateAtZero
                  full = do
                    guest <- apply (program "stageOrLimit") pk
                    family <- apply (program "powerGuest") ((guest :. "Limit") :. numeral 1)
                    trials <- apply (program "trials") family
                    run <- apply trials ("Fixed" :. "Limit" :. Nil)
                    apply run Zero
                  choose n = apply (program "firstChoice") (numeral k) >>= (\f -> apply f (numeral n))
              fast @?= Right (numeral (k + 2))
              full @?= fast
              forM_ [0 .. 5] $ \n ->
                choose n @?= Right (if n < k then "Tree" :. "Fixed" else "Height" :. Zero)
        , rests theories "theories/Shared/BusyBeaver/loopcompiler.px"
            "the_compiled_limit_matches_the_fully_exhaustive_one"
        , rests theories "theories/Shared/BusyBeaver/loopshift.px"
            "the_exhaustive_limit_is_within_one_input_of_the_counter"
        , testCase "loop stages agree with nested catalogue searches" $ do
            driver <- theories "theories/Shared/BusyBeaver/loopcompiler.px"
            let apply = Recheck.answer budget
                program name = driver.context.globals Map.! name
                seed = program "firstScore"
                at name p i n = do
                  stages <- apply (program name) p
                  stage <- apply stages (numeral i)
                  apply stage (numeral n)
            forM_ [(0, 5, 6), (1, 1, 6), (2, 0, 3), (3, 0, 4)] $ \(i, n, answer) -> do
              at "loopStage" seed i n @?= Right (numeral answer)
              at "searchStage" (Nil :. seed) i n @?= Right (numeral answer)
        , rests theories "theories/Shared/BusyBeaver/loopseed.px"
            "a_row_running_a_program_agrees_on_numbers"
        , rests theories "theories/Shared/BusyBeaver/choiceseed.px"
            "the_two_shape_program_beats_the_recorded_guest"
        , rests theories "theories/Shared/BusyBeaver/loopclockproof.px"
            "the_first_order_clock_matches_every_search_and_escapes_every_stage"
        , rests theories "theories/Shared/BusyBeaver/loopgain.px"
            "the_clock_at_four_beats_the_previous_entry"
        , testCase "loop clock runs both counter reductions" $ do
            driver <- theories "theories/Shared/BusyBeaver/loopgain.px"
            let run name = Recheck.answer budget (driver.context.globals Map.! name)
                clock i h c n = do
                  f <- run "loopClock" (numeral i :. numeral h)
                  g <- Recheck.answer budget f (numeral c)
                  Recheck.answer budget g (numeral n)
            clock 2 3 0 4 @?= Right (numeral 4)
            clock 0 0 3 4 @?= Right (numeral 10)
            clock 0 1 1 4 @?= Right (numeral 19)
            clock 1 0 1 1 @?= Right (numeral 11)
            run "clockDiagonal" Zero @?= Right (numeral 3)
        , rests theories "theories/Shared/BusyBeaver/loopbound.px"
            "the_first_order_clock_beats_omega_squared"
        , testCase "loop hierarchy successor and limit conventions" $ do
            driver <- theories "theories/Shared/BusyBeaver/loopbound.px"
            let run name = Recheck.answer budget (driver.context.globals Map.! name)
                block i h n = do
                  f <- run "blockCalls" (numeral i :. numeral h)
                  g <- Recheck.answer budget f (numeral 1)
                  Recheck.answer budget g (numeral n)
            block 0 1 2 @?= Right (numeral 5)
            block 0 2 2 @?= Right (numeral 23)
            block 1 0 2 @?= Right (numeral 23)
            run "atOmegaSquared" Zero @?= Right (numeral 1)
            run "atOmegaSquared" (numeral 1) @?= Right (numeral 3)
        , rests theories "theories/Shared/BusyBeaver/erasure.px"
            "a_faster_program_simulates_every_lower_index"
        , rests theories "theories/Shared/BusyBeaver/coregrowth.px"
            "the_erased_entry_beats_its_seed_many_fast_diagonals"
        , rests theories "theories/Shared/Ordinals/allinputs.px"
            "induction_for_totality_on_arbitrary_trees"
        , rests theories "theories/Shared/Ordinals/forest.px"
            "the_two_row_seed_at_two_produces_omega_to_the_omega"
        , rests theories "theories/Shared/Ordinals/forestlimit.px"
            "forest_cut_descends_including_at_the_limit"
        , rests theories "theories/Shared/Ordinals/matrices.px"
            "ascent_is_checked_separately_at_each_row"
        , rests theories "theories/Shared/Ordinals/matrixseed.px"
            "the_raw_and_forest_seed_agree_up_to_zero_padding"
        , rests theories "theories/Shared/Ordinals/oneprofile.px" "a_deeper_column_is_skipped"
        , rests theories "theories/Shared/Ordinals/oneblock.px" "locating_the_parent_of_the_final_leaf"
        , rests theories "theories/Shared/Ordinals/onecopies.px" "cutting_a_leaf_with_a_parent"
        , rests theories "theories/Shared/Ordinals/onecut.px" "the_last_leaf_determines_the_whole_cut"
        , rests theories "theories/Shared/Ordinals/onetrim.px" "deleting_a_root_after_normalization"
        , rests theories "theories/Shared/Ordinals/onedescent.px" "the_one_row_matrix_expansion_strictly_descends"
        , rests theories "theories/Shared/Ordinals/twoseed.px" "matrix_descent_through_the_two_row_seed"
        , rests theories "theories/Shared/Ordinals/threeseed.px"
            "every_positive_branch_of_the_three_row_seed_is_a_staircase"
        , rests theories "theories/Shared/Ordinals/stairrank.px" "the_second_row_forest_can_also_grow"
        , rests theories "theories/Shared/Ordinals/fourlabels.px"
            "a_reachable_copy_cannot_be_relabelled_pointwise"
        , rests theories "theories/Shared/Ordinals/rise.px"
            "the_bit_decides_whether_the_second_entry_changes"
        , rests theories "theories/Shared/Ordinals/copysearch.px"
            "one_profile_copies_the_value_and_preserves_the_parent_search"
        , rests theories "theories/Shared/Ordinals/copytops.px"
            "copied_parent_chains_agree_through_the_selected_root"
        , rests theories "theories/Shared/Ordinals/fourpaths.px"
            "the_matched_chains_have_different_lengths"
        , testCase "fourth seed ancestry proofs replay" $
            mapM (\name -> theories ("theories/Shared/Ordinals/" ++ name ++ ".px"))
              ["fourlabels", "rise", "copysearch", "copytops", "fourpaths"] >>= replayTogether
        , rests theories "theories/Shared/Ordinals/Triple/profiles.px"
            "retaining_a_three_row_path"
        , rests theories "theories/Shared/Ordinals/Triple/paint.px"
            "the_paint_program_matches_the_row_update"
        , rests theories "theories/Shared/Ordinals/Triple/forests.px"
            "crossing_a_sibling_restores_the_bit"
        , rests theories "theories/Shared/Ordinals/Triple/exits.px"
            "extending_both_branches"
        , rests theories "theories/Shared/Ordinals/Triple/lookup.px"
            "the_two_depth_searches_stay_linked"
        , rests theories "theories/Shared/Ordinals/Triple/block.px"
            "copying_a_three_row_descendant"
        , rests theories "theories/Shared/Ordinals/Triple/advance.px"
            "the_next_two_columns"
        , rests theories "theories/Shared/Ordinals/Triple/sweep.px"
            "matching_searches_across_a_whole_forest"
        , rests theories "theories/Shared/Ordinals/Triple/root.px"
            "copying_an_entire_three_row_subtree"
        , rests theories "theories/Shared/Ordinals/Triple/site.px"
            "the_distance_to_the_tip"
        , rests theories "theories/Shared/Ordinals/Triple/repeat.px"
            "copying_any_number_of_whole_blocks"
        , rests theories "theories/Shared/Ordinals/Triple/example.px"
            "the_unequal_rise_cut_for_every_copy_count"
        , rests theories "theories/Shared/Ordinals/Triple/space.px"
            "room_after_a_sibling"
        , rests theories "theories/Shared/Ordinals/Triple/rooms.px"
            "space_after_copying_the_root"
        , rests theories "theories/Shared/Ordinals/Triple/fill.px"
            "expanding_a_selected_subtree_returns_a_forest"
        , rests theories "theories/Shared/Ordinals/Triple/locate.px"
            "finding_the_last_three_row_column"
        , rests theories "theories/Shared/Ordinals/Triple/select.px"
            "every_third_row_cut_is_a_sequence_of_repainted_subtrees"
        , rests theories "theories/Shared/Ordinals/Triple/trim.px"
            "a_third_row_cut_repaints_then_trims"
        , rests theories "theories/Shared/Ordinals/Triple/shadow.px"
            "a_labelled_shadow_lifts_to_a_three_row_forest"
        , rests theories "theories/Shared/Ordinals/Triple/anchors.px"
            "repeating_lower_blocks_preserves_the_shadow"
        , rests theories "theories/Shared/Ordinals/Triple/mirrors.px"
            "the_two_lower_searches_agree"
        , rests theories "theories/Shared/Ordinals/Triple/projection.px"
            "every_cut_either_projects_or_selects_the_third_row"
        , rests theories "theories/Shared/Ordinals/Triple/erase.px"
            "even_the_high_cut_projects_at_zero"
        , rests theories "theories/Shared/Ordinals/Triple/stairs.px"
            "every_positive_branch_of_the_fourth_seed_is_a_three_row_forest"
        , rests theories "theories/Shared/Ordinals/Triple/zero.px"
            "the_first_two_rows_cannot_see_the_diagonal_cut_at_one"
        , rests theories "theories/Shared/Ordinals/Triple/binary.px"
            "every_child_of_the_second_diagonal_is_a_binary_chain"
        , testCase "three-row subtree proofs replay" $
            mapM (\name -> theories ("theories/Shared/Ordinals/Triple/" ++ name ++ ".px"))
              [ "profiles", "paint", "forests", "exits", "lookup", "block"
              , "advance", "sweep", "root", "site", "repeat", "example"
              , "space", "rooms", "fill", "locate", "select", "trim"
              , "shadow", "anchors", "mirrors", "projection", "erase", "stairs"
              , "zero", "binary" ] >>= replayTogether
        , rests theories "theories/Shared/Ordinals/Labelled/grafts.px" "moving_at_a_root"
        , rests theories "theories/Shared/Ordinals/Labelled/syntax.px" "decomposing_a_labelled_forest"
        , rests theories "theories/Shared/Ordinals/Labelled/print.px" "each_staircase_is_a_labelled_chain"
        , rests theories "theories/Shared/Ordinals/Labelled/trim.px" "all_trimming_outcomes"
        , rests theories "theories/Shared/Ordinals/Labelled/bounds.px"
            "outer_bounds_limit_every_grant_and_survive_every_move"
        , rests theories "theories/Shared/Ordinals/Labelled/shifts.px"
            "starting_the_shift_one_copy_later"
        , rests theories "theories/Shared/Ordinals/Labelled/holes.px"
            "nesting_produces_the_shifted_copies"
        , rests theories "theories/Shared/Ordinals/Labelled/paths.px"
            "retaining_the_path_after_a_subtree"
        , rests theories "theories/Shared/Ordinals/Labelled/block.px"
            "scanning_a_printed_forest"
        , rests theories "theories/Shared/Ordinals/Labelled/copies.px"
            "row_one_repeats_with_the_depth_shift"
        , rests theories "theories/Shared/Ordinals/Labelled/tip.px" "copying_at_the_higher_parent"
        , rests theories "theories/Shared/Ordinals/Labelled/parent.px"
            "discharging_the_higher_tip_or_passing_it_up"
        , rests theories "theories/Shared/Ordinals/Labelled/cut.px"
            "every_padded_cut_is_simulated_by_a_graft"
        , rests theories "theories/Shared/Ordinals/Labelled/examples.px"
            "the_cut_which_grows_the_second_row_is_parallel"
        , testCase "labelled forest moves replay" $
            mapM (\name -> theories ("theories/Shared/Ordinals/Labelled/" ++ name ++ ".px"))
              [ "grafts", "syntax", "bounds", "examples", "print", "trim", "shifts", "holes"
              , "paths", "block", "copies", "tip", "parent", "cut"
              ] >>= replayTogether
        , rests theories "theories/Shared/Ordinals/forestmatrix.px" "matching_a_specific_forest_child"
        , testCase "raw matrix descent replays" $
            mapM_ (\name -> theories ("theories/Shared/Ordinals/" ++ name ++ ".px") >>= replay)
              [ "oneprofile", "oneblock", "onecopies", "onecut", "onetrim", "onedescent"
              , "twoseed", "threeseed", "stairrank", "forestmatrix"
              ]
        , testCase "raw BM4 and forest cuts agree through six nodes" $ do
            driver <- theories "theories/Shared/Ordinals/forestmatrix.px"
            let cut name a n = Recheck.answer budget (driver.context.globals Map.! name) (a :. numeral n)
                forests :: Int -> [Tree]
                forests 0 = [Nil]
                forests n = [a :. b | k <- [0 .. n - 1], a <- forests k, b <- forests (n - 1 - k)]
                preorder d (a :. b) = d : (preorder (d + 1) a ++ preorder d b)
                preorder _ _ = []
                columns a =
                  let ds = reverse (preorder 0 a)
                   in if all (== 0) ds then list (map (const Nil) ds) else list [list [numeral d] | d <- ds]
            forM_ (concatMap forests [0 .. 6]) $ \a -> do
              Recheck.answer budget (driver.context.globals Map.! "forestMatrix") a @?= Right (columns a)
              forM_ [0 .. 3] $ \n -> do
                expected <- case cut "forestCut" a n of
                  Right Nil -> pure Nil
                  Right (b :. Nil) -> pure (list [columns b])
                  other -> assertFailure (show other)
                assertEqual (show (a, n)) (Right expected) (cut "matrixCut" (columns a) n)
                assertEqual (show (a, n)) (Right expected) (cut "matrixStep" (columns a) n)
        , rests theories "theories/Shared/Ordinals/matrixlimit.px"
            "the_matrix_limit_at_seven_is_the_eight_row_seed"
        , testCase "Agda profile cuts match PX" $ do
            driver <- theories "theories/Shared/Ordinals/matrixlimit.px"
            AgdaSpec.matrixCuts (driver.context.globals Map.! "matrixStep")
        , testCase "matrix seed cuts through eight rows" $ do
            driver <- theories "theories/Shared/Ordinals/matrixlimit.px"
            let call name = Recheck.answer budget (driver.context.globals Map.! name)
                column h v = list (replicate h (numeral v))
            forM_ [1 .. 8] $ \h -> do
              let seed = list [column h 1, column h 0]
              call "matrixStep" ("MatrixLimit" :. numeral (h - 1)) @?= Right (list [seed])
              forM_ [0 .. 7] $ \n -> do
                let rows = if n == 0 then 0 else h - 1
                    expected = list (map (column rows) (reverse [0 .. n]))
                assertEqual (show (h, n)) (Right (list [expected])) (call "matrixStep" (seed :. numeral n))
        , rests theories "theories/Shared/BusyBeaver/matrixcore.px"
            "entering_the_diagonal_saves_a_return_to_the_limit"
        , testCase "a level-zero ticket beats the terminal matrix call" $ do
            example <- theories "examples/Shared/BusyBeaver/twosteps.px"
            checker <- theories "self/check.px"
            selector <- theories "self/firstorder.px"
            let f = example.context.globals Map.! "twoSteps"
                accepted = Recheck.answer budget (checker.context.globals Map.! "checkBase")
                level = Recheck.answer budget (selector.context.globals Map.! "selectLevel")
                claim = Imp (Equal Nil Nil) (All "x" (halts (CApp (CQuote (embed f)) (CQuote (bound IZ)))))
            case lookup "two_steps_under_the_empty_plan" example.proved of
              Just thm | Just [ps, d] <- unlist (Encode.bundle thm.proof) -> do
                let bundle = list [ps, d]
                    ticket = Nil :. Nil :. f :. ps :. d
                    (h, _, _) = treeSize ticket
                accepted bundle @?= Right (Encode.verdict (Right (Sequent mempty claim)))
                level bundle @?= Right (list ["Some", Zero])
                h @?= 126
                Recheck.answer budget f (numeral h) @?= Right (numeral (h + 2))
              _ -> assertFailure "missing two-step proof"
        , rests theories "theories/Shared/BusyBeaver/forestgrowth.px"
            "the_two_row_diagonal_beats_hardy_at_epsilon_zero"
        , rests theories "theories/Shared/BusyBeaver/balanced.px"
            "a_balanced_description_doubles_the_number_of_leaves_at_each_height"
        , rests
            theories
            "theories/Shared/Ordinals/hardyreach.px"
            "the_hardy_function_at_epsilon_zero_eventually_dominates_below_epsilon_zero"
        , rests theories "theories/Shared/Ordinals/phihardy.px" "phi_hardy_at_phi_omega_zero_returns_a_numeral"
        , rests theories "theories/Shared/Ordinals/rankdescent.px" "phi_preserves_ranking"
        , rests theories "theories/Shared/Ordinals/rankgrowth.px" "induction_over_a_ranking_gives_totality"
        , rests theories "theories/Shared/Ordinals/ranktower.px" "the_diagonal_at_an_inductive_height"
        , rests theories "theories/Shared/Ordinals/rankvalues.px" "a_counter_has_a_value"
        , rests theories "theories/Shared/Ordinals/rankfast.px" "the_bottom_diagonal_beats_ackermann"
        , rests theories "theories/Shared/Ordinals/ranklength.px" "a_rank_loses_at_most_one_place"
        , rests theories "theories/Shared/Ordinals/rankcompare.px" "two_more_indices_beat_ackermann"
        , rests theories "theories/Shared/BusyBeaver/rankbound.px" "fourfold_growth_bounds_the_scores"
        , rests theories "theories/Shared/BusyBeaver/ranklower.px" "fourfold_growth_scores_above_ackermann"
        , rests theories "theories/Shared/BusyBeaver/rankmeta.px" "the_iterated_entry_returns_given_induction_on_all_towers"
        , rests theories "theories/Shared/BusyBeaver/regrowth.px" "the_regrowth_entry_returns"
        , rests
            theories
            "theories/Shared/Ordinals/phihardyhigh.px"
            "phi_hardy_at_phi_epsilon_zero_zero_returns_a_numeral"
        , rests theories "theories/Shared/Ordinals/goodstein.px" "goodsteins_theorem"
        , rests
            theories
            "theories/Shared/Mathematics/hereditary.px"
            "the_goodstein_sequence_is_goodsteins"
        , rests
            theories
            "theories/Shared/Mathematics/hereditaryorder.px"
            "the_goodstein_function_counts_the_steps_to_zero"
        , rests theories "theories/Shared/Ordinals/hydra.px" "hercules_wins_with_every_strategy"
        , rests
            theories
            "theories/Shared/Reflection/liftedzero.px"
            "what_an_identity_of_low_lying_types_says_at_level_zero"
        , rests theories "theories/Shared/Reflection/lifted.px" "holdsLowAt_returns"
        , rests
            theories
            "theories/Shared/Ordinals/inductionhigh.px"
            "induction_along_the_notations_below_epsilon_zero_at_level_one"
        , rests
            theories
            "theories/Shared/Ordinals/orderhigh.px"
            "induction_at_level_one_gives_induction_at_level_zero"
        , rests
            theories
            "theories/Shared/Ordinals/sumsalong.px"
            "a_sum_along_a_linear_order_of_linear_orders_is_linear"
        , rests theories "theories/Shared/Ordinals/towers.px" "the_tower_of_height_two_over_omega_is_inductive"
        , rests theories "theories/Shared/Ordinals/towerinduction.px" "the_empty_tower_has_induction"
        , rests theories "theories/Shared/Ordinals/towerstep.px" "trading_one_level_for_one_more_tower_step"
        , rests theories "theories/Shared/Types/typeshigh.px" "what_says_the_everywhere_type_at_level_one"
        , rests theories "theories/Shared/Ordinals/phihigher.px" "induction_gives_induction_a_level_down"
        , restsAt 3 "theories/Shared/Ordinals/phihigher.px" "induction_gives_induction_a_level_down@3"
        , rests theories "theories/Shared/Ordinals/phitwo.px" "the_tower_of_height_three_over_omega_is_inductive"
        , rests theories "theories/Shared/Ordinals/phithree.px" "the_tower_of_height_four_over_omega_is_inductive"
        , rests
            theories
            "theories/Shared/Ordinals/iterated.px"
            "transfinite_induction_up_to_phi_two_of_epsilon_zero"
        , rests theories "theories/Shared/Ordinals/phi.px" "the_terms_are_linearly_ordered"
        , rests
            theories
            "theories/Shared/Ordinals/phijumps.px"
            "induction_along_the_terms_if_every_jump_keeps_progress"
        , rests
            theories
            "theories/Shared/Ordinals/phiinduction.px"
            "transfinite_induction_up_to_phi_of_every_number"
        , rests theories "theories/Shared/Ordinals/phihigh.px" "transfinite_induction_up_to_phi_epsilon_zero_zero"
        , rests
            theories
            "theories/Shared/Ordinals/phibeyond.px"
            "transfinite_induction_up_to_phi_of_epsilon_zero_times_two"
        , rests
            theories
            "theories/Shared/Ordinals/jumpshigh.px"
            "holding_below_goes_on_through_its_members_at_level_one"
        , rests
            theories
            "theories/Shared/Ordinals/phijumpshigh.px"
            "induction_at_level_one_along_the_terms_over_numbers"
        ]
    , sharing "truth" $ \theories ->
        [ rests theories "theories/Shared/Types/propositions.px" "an_identity_with_a_member_stands"
        , rests theories "theories/Shared/Types/relations.px" "programs_preserving_related_inputs_are_related"
        , rests theories "theories/Shared/Types/meaning.px" "a_body_makes_a_family"
        , rests theories "theories/Shared/Truth/tarski.px" "what_is_true_of_one_is_a_true_existential"
        , rests theories "theories/Shared/Mathematics/among.px" "what_is_in_a_union_is_in_one"
        , rests theories "theories/Shared/Truth/environments.px" "binding_keeps_the_value_in"
        , rests theories "theories/Shared/Truth/alike.px" "existentials_are_true_alike"
        , rests theories "theories/Shared/Truth/filling.px" "an_abstraction_is_true_alike"
        , rests theories "theories/Shared/Truth/scopes.px" "an_abstraction_is_scoped"
        , rests theories "theories/Shared/Truth/independence.px" "a_formula_without_a_variable_is_unmoved"
        , rests theories "theories/Shared/Truth/good.px" "clashing_terms_are_not_equal_in"
        , rests theories "theories/Shared/Reflection/sequents.px" "induction_is_sound"
        , rests theories "theories/Shared/Evaluation/deciding.px" "what_the_evaluator_finds_is_an_evaluation"
        , rests theories "theories/Shared/Reflection/clauses.px" "unfold_returns_scoped"
        , rests theories "theories/Shared/Reflection/folding.px" "running_is_sound"
        , rests theories "theories/Conditional/Reflection/markovchecker.px" "markov_checker_is_consistent_with_evaluation"
        , conditional theories "examples/WithMarkov/Reflection/markovevaluation.px" "reflection_with_markov_for_evaluation"
        , conditional theories "examples/WithMarkov/Incompleteness/markovincomplete.px" "conditional_second_incompleteness_with_markov"
        , conditional theories "examples/WithMarkov/Incompleteness/unrestricted.px" "the_markov_diagonal_sentence_is_true_and_undecided"
        , conditional theories "examples/WithMarkov/Incompleteness/packetresult.px" "one_fixed_diagonal_for_both_fragments"
        , rests
            theories
            "theories/Base/Reflection/levels.px"
            "a_level_is_selected_for_every_proof_the_checker_accepts"
        , rests
            theories
            "theories/Base/Reflection/selectorzero.px"
            "a_proof_selected_at_level_zero_proves_what_is_true_at_level_zero"
        , rests theories "theories/Base/BusyBeaver/selected.px"
            "level_zero_challenges_execute_their_own_answer_many_more_times"
        , rests theories "theories/Base/BusyBeaver/progression.px"
            "the_next_stage_executes_the_new_program"
        , rests theories "theories/Base/BusyBeaver/certifiedloops.px"
            "compiling_a_certified_guest_removes_the_checker_and_all_loop_searches"
        , rests theories "theories/Base/BusyBeaver/certifiedreflection.px"
            "a_successor_license_eliminates_the_checker_at_both_generated_depths"
        , testCase "a successor ticket runs both reflection passes" $ do
            driver <- theories "theories/Base/BusyBeaver/certifiedreflection.px"
            let call = Recheck.answer ticketBudget
                run name = call (driver.context.globals Map.! name)
                trial ps d = do
                  h <- run "axiomAt" Zero
                  entry <- run "checkedDepth" (h :. ps :. d)
                  call entry Zero
            case lookup "successor_under_the_empty_plan" driver.proved of
              Just thm | Just [ps, d] <- unlist (Encode.bundle thm.proof) -> do
                trial ps d @?= Right (numeral 25)
                trial ps Nil @?= Right (numeral 13)
                run "depthFeedback" Zero @?= Right (numeral 25)
              _ -> assertFailure "missing successor certificate"
        , rests theories "theories/Base/BusyBeaver/certifiedtower.px"
            "one_license_eliminates_checking_at_every_order"
        , rests theories "theories/Base/BusyBeaver/certifiedveblen.px"
            "the_power_diagonal_erases_every_license_check"
        , testCase "a successor ticket survives promotion of the whole family" $ do
            tickets <- theories "theories/Base/BusyBeaver/certifiedreflection.px"
            driver <- theories "theories/Base/BusyBeaver/certifiedveblen.px"
            let call = Recheck.answer ticketBudget
                run name = call (driver.context.globals Map.! name)
                trial name index ps d = do
                  h <- run "axiomAt" Zero
                  entry <- run name (h :. ps :. d)
                  row <- call entry index
                  call row Zero
            case (lookup "successor_under_the_empty_plan" tickets.proved, run "powerRanks" (Zero :. numeral 1 :. numeral 1)) of
              (Just thm, Right v) | Just [ps, d] <- unlist (Encode.bundle thm.proof) ->
                forM_ [ ("checkedTower", numeral 1 :. numeral 1)
                      , ("checkedVeblen", numeral 2)
                      , ("checkedBlocks", numeral 1 :. numeral 1)
                      , ("checkedExtension", v :. numeral 1)
                      ] $ \(name, index) -> do
                  trial name index ps d @?= Right (numeral 14)
                  trial name index ps Nil @?= Right (numeral 8)
              (_, Left err) -> assertFailure (show err)
              _ -> assertFailure "missing successor certificate"
        , rests theories "theories/Base/BusyBeaver/certifiedpair.px"
            "one_extra_input_covers_both_certified_guests_through_the_limit"
        , testCase "a checked loop guest changes the answer" $ do
            driver <- theories "theories/Base/BusyBeaver/certifiedloops.px"
            example <- theories "examples/Shared/BusyBeaver/twosteps.px"
            let call = Recheck.answer ticketBudget
                run name = call (driver.context.globals Map.! name)
                f = example.context.globals Map.! "twoSteps"
                checkTicket ps d = do
                  hyp <- run "axiomAt" Zero
                  eval <- run "checkedLoops" (Nil :. hyp :. f :. ps :. d)
                  call eval Zero
            case lookup "two_steps_under_the_empty_plan" example.proved of
              Just thm | Just [ps, d] <- unlist (Encode.bundle thm.proof) -> do
                checkTicket ps d @?= Right (numeral 4)
                checkTicket ps Nil @?= Right (numeral 2)
                (run "compiledLoops" f >>= (\g -> call g Zero)) @?= Right (numeral 4)
              _ -> assertFailure "missing two-step certificate"
        , testCase "a generated certificate crosses one stage" $ do
            driver <- theories "theories/Base/BusyBeaver/progression.px"
            let global name = maybe (assertFailure "missing program") pure $
                  Map.lookup name driver.context.globals
                call = Recheck.answer ticketBudget
            axiom <- global "axiomAt"
            packet <- global "newPacket"
            stage <- global "makeStage"
            let trial i = do
                  first <- call axiom Zero
                  entry <- call packet first
                  hypothesis <- call axiom (numeral i)
                  runner <- call stage hypothesis
                  call runner (entry :. numeral 3)
            trial 0 @?= Right Zero
            trial 1 @?= Right (numeral 4)
        , rests theories "theories/Base/BusyBeaver/limit.px"
            "the_limit_program_outgrows_every_program_licensed_at_any_finite_stage"
        , rests theories "theories/Base/BusyBeaver/boost.px"
            "the_old_stage_cannot_certify_the_jump"
        , rests theories "theories/Base/BusyBeaver/ladder.px"
            "the_new_theorem_beats_the_programs_of_the_previous_theory"
        , rests theories "theories/Base/BusyBeaver/alternatingladder.px"
            "alternating_proof_budgets_keep_the_gain_at_each_input"
        , rests theories "theories/Base/BusyBeaver/certifiedchoices.px"
            "two_shapes_keep_the_gain_of_every_proof_stage"
        , rests theories "theories/Base/BusyBeaver/loopladder.px"
            "compiling_each_new_px_theorem_preserves_its_numerical_advantage"
        , rests theories "theories/Base/BusyBeaver/feedback.px"
            "both_entries_halt_and_the_reflective_one_scores_at_least_as_high"
        , rests theories "theories/Base/BusyBeaver/earlier.px"
            "the_full_diagonal_eventually_beats_each_certified_numerical_result"
        , rests theories "theories/Base/BusyBeaver/packed.px"
            "the_short_leader_is_available_to_the_proof_race"
        , rests theories "theories/Base/BusyBeaver/powers.px"
            "two_more_levels_of_pairing_reach_an_exponential_fast_index"
        , rests theories "theories/Base/BusyBeaver/nodetrials.px"
            "all_trials_at_a_node_return"
        , rests theories "theories/Base/BusyBeaver/nodetotal.px"
            "every_stage_has_sound_claims_and_total_trials"
        , rests theories "theories/Base/BusyBeaver/forest.px"
            "the_reflective_program_beats_hardy_at_epsilon_zero"
        , rests theories "theories/Base/BusyBeaver/forestchain.px"
            "the_two_row_seed_strictly_extends_every_cantor_stage"
        , rests theories "theories/Base/BusyBeaver/matrix.px"
            "soundness_of_all_seeds_suffices_for_the_limit"
        , rests theories "theories/Base/BusyBeaver/matrixsound.px"
            "the_first_two_raw_matrix_seeds_are_sound"
        , rests theories "theories/Base/BusyBeaver/matrixgrowth.px"
            "the_raw_two_row_program_beats_hardy_at_epsilon_zero"
        , rests theories "theories/Base/BusyBeaver/matrixchain.px"
            "the_limit_strictly_extends_every_represented_matrix"
        , rests theories "theories/Base/BusyBeaver/matrixremaining.px"
            "soundness_at_the_limit_from_the_remaining_cases"
        , rests theories "theories/Base/BusyBeaver/thirdmatrix.px"
            "the_limit_needs_only_heights_four_and_above"
        , rests theories "theories/Shared/Ordinals/stairzero.px"
            "cutting_a_positive_staircase_at_zero"
        , rests theories "theories/Shared/BusyBeaver/stairpath.px"
            "successive_staircases_give_an_infinite_strict_chain"
        , rests theories "theories/Base/BusyBeaver/thirdchain.px"
            "the_limit_strictly_extends_the_third_seed"
        , testCase "third seed nodes replay over checked imports with the comprehension premise" $ do
            nodes <- theories "theories/Base/BusyBeaver/thirdmatrix.px"
            classes <- theories "theories/Shared/Comprehension/classes.px"
            expected <- antecedent classes "excluded_middle_for_halting"
            actual <- antecedent nodes "soundness_on_every_path_from_the_third_seed"
            actual @?= expected
            comparisons <- theories "theories/Base/BusyBeaver/thirdchain.px"
            mapM_ replayLocal [nodes, comparisons]
        , rests theories "theories/Shared/BusyBeaver/walktransport.px"
            "lifting_from_a_single_endpoint"
        , rests theories "theories/Base/BusyBeaver/walkproofs.px"
            "every_nonempty_walk_strictly_extends_a_sound_endpoint"
        , testCase "matrix walk certificates replay with scoped weakening" $ do
            stages <- theories "theories/Base/BusyBeaver/progression.px"
            paths <- theories "theories/Base/BusyBeaver/walkproofs.px"
            transport <- theories "theories/Shared/BusyBeaver/walktransport.px"
            mapM_ replayLocal [stages, transport, paths]
        , rests theories "theories/Base/BusyBeaver/selfticket.px"
            "a_self_loop_issues_a_false_totality_certificate"
        , testCase "the self-loop ticket projects its own totality hypothesis" $ do
            driver <- theories "theories/Base/BusyBeaver/selfticket.px"
            replayLocal driver
            let program name = driver.context.globals Map.! name
                call = Recheck.answer ticketBudget
                system = program "makeNode" :. program "sameNode" :. Nil
                verdict = do
                  p <- call (program "nodeProgram") system >>= (\g -> call g Nil)
                  h <- call (program "assembleClaims") system >>= (\g -> call g Nil) >>= (\g -> call g (list [Zero]))
                  let ticket = list [Nil, list ["ImpI", h, list ["AndE2", list ["Assume", h]]]]
                  claim <- call (program "totalFormula") p
                  result <- call (program "checkBase") ticket
                  level <- call (program "selectLevel") ticket
                  pure (result == list ["Proved", Nil, list ["Imp", h, claim]], level)
            verdict @?= Right (True, list ["Some", Zero])
        , rests theories "theories/Base/BusyBeaver/fourthmatrix.px"
            "the_fourth_seed_beats_its_selected_diagonal"
        , rests theories "theories/Base/BusyBeaver/fourthchain.px"
            "a_single_accessible_diagonal_is_strictly_below_all_longer_ones"
        , rests theories "theories/Base/BusyBeaver/secondmatrix.px"
            "the_second_diagonal_beats_each_binary_chain"
        , testCase "second diagonal comparisons replay" $
            theories "theories/Base/BusyBeaver/secondmatrix.px" >>= replayLocal
        , testCase "fourth seed comparisons with the third use only comprehension" $ do
            classes <- theories "theories/Shared/Comprehension/classes.px"
            expected <- antecedent classes "excluded_middle_for_halting"
            nodes <- theories "theories/Base/BusyBeaver/fourthmatrix.px"
            stairs <- theories "theories/Base/BusyBeaver/fourthchain.px"
            seed <- antecedent nodes "the_fourth_seed_strictly_extends_the_third"
            longer <- antecedent stairs "longer_diagonals_already_extend_the_third_seed"
            seed @?= expected
            longer @?= expected
            mapM_ replayLocal [nodes, stairs]
        , rests theories "theories/Base/BusyBeaver/nodeclaims.px"
            "every_expansion_gives_a_strict_extension"
        , testCase "the two-row seed certifies its first child" $ do
            driver <- theories "theories/Base/BusyBeaver/forest.px"
            let program name = driver.context.globals Map.! name
                call = Recheck.answer ticketBudget
                system = program "makeNode" :. program "forestCut" :. Nil
                root = "ForestLimit"
                child = list [Nil]
                plan = Zero :. Nil
                ticket = do
                  family <- call (program "nodeProgram") system
                  p <- call family child
                  h <- call (program "assembleClaims") system >>= (\f -> call f root) >>= (\f -> call f plan)
                  let proof = list ["ImpI", h, list ["AndE2", list ["Assume", h]]]
                  pure (Nil :. plan :. p :. Nil :. proof)
                trial a t = call (program "tryAt") (system :. a) >>= (\g -> call g (t :. Nil))
            call (program "forestCut") (root :. Zero) @?= Right (list [child])
            (ticket >>= trial root) @?= Right (numeral 1)
            (ticket >>= trial child) @?= Right Zero
        , testCase "a two-fork shortcut runs its full certificate" $ do
            driver <- theories "theories/Base/BusyBeaver/packed.px"
            let call name = Recheck.answer ticketBudget (driver.context.globals Map.! name)
                dimensions t = let (h, f, a) = treeSize t in (h, f, Set.size a)
                shortcut = (Nil :. Nil) :. Nil
            dimensions shortcut @?= (2, 2, 1)
            call "packedTrial" (shortcut :. Zero) @?= Right (numeral 6)
            case call "climbFrom" (Nil :. numeral 1) of
              Right (Nil :. h :. p) -> do
                let proof = list ["ImpI", h, list ["AndE2", list ["Assume", h]]]
                    raw = (Nil :. numeral 1) :. p :. Nil :. proof
                dimensions raw @?= (859, 61060130, 86)
                call "packedTrial" (raw :. Zero) @?= Right (numeral 6)
              _ -> assertFailure "missing first stage"
        , testCase "the limit runs a later certificate and builds a generation" $ do
            driver <- theories "theories/Base/BusyBeaver/limit.px"
            let global name = maybe (assertFailure "missing program") pure $
                  Map.lookup name driver.context.globals
                call = Recheck.answer ticketBudget
            axiom <- global "axiomAt"
            packet <- global "newPacket"
            trial <- global "omegaTrial"
            beaver <- global "omegaBeaver"
            let entry = call axiom Zero >>= call packet
            (entry >>= \p -> call trial ((Nil :. numeral 1 :. p) :. numeral 3))
              @?= Right (numeral 4)
            (call beaver Nil >>= \f -> call f Zero) @?= Right (numeral 2)
        , testCase "the height cost of one more stage" $ do
            driver <- theories "theories/Base/BusyBeaver/progression.px"
            let call name = Recheck.answer ticketBudget (driver.context.globals Map.! name)
                measure :: Tree -> (Int, Maybe Int)
                measure (Atom a) = (0, if a == "StageHole" then Just 0 else Nothing)
                measure (l :. r) =
                  let (!a, !left) = measure l
                      (!b, !right) = measure r
                   in (1 + max a b, (+ 1) <$> max left right)
                measure (Var v) = absurd v
            (measure <$> call "extend" "StageHole") @?= Right (736, Just 30)
            (measure <$> call "newPacket" "StageHole") @?= Right (745, Just 39)
            let stock = do
                  h <- call "axiomAt" Zero
                  p <- call "newPacket" h
                  pure (Nil :. numeral 1 :. p)
                dimensions t = let (h, f, a) = treeSize t in (h, f, Set.size a)
            (dimensions <$> stock) @?= Right (747, 20277344, 86)
        , testCase "accepts no proof of what is false by the logic of trees with evaluation" $ do
            loaded <- theories "theories/Base/Reflection/firstorder.px"
            mapM_ (\(_, thm) -> thm.hyps @?= mempty) loaded.proved
            let global name =
                  maybe (assertFailure "a function is missing") pure $
                    Map.lookup name loaded.context.globals
            baseChecker <- global "checkBase"
            withEvaluation <- global "withEvaluation"
            areWithEvaluation <- global "areWithEvaluation"
            let refuted = returns baseChecker (list [bound I1, bound IZ]) (list ["Proved", Nil, "Bot"])
            fmap (.concl) (lookup "the_logic_of_trees_with_evaluation_is_consistent" loaded.proved)
              @?= Just
                ( All "proofs" . All "d" $
                    returns areWithEvaluation (bound I1) "True"
                      `Imp` (returns withEvaluation (bound IZ) "True" `Imp` (refuted `Imp` Bot))
                )
        ]
    , sharing "truth at level one" $ \theories ->
        [ rests theories "theories/Shared/Truth/disquote.px" "a_formula_represents_a_predicate"
        , rests theories "theories/Shared/Types/highmaps.px" "passing_the_self_map_test_preserves_the_predicate"
        , testCase "disquote replays under binders and rejects higher atoms and mismatched directions" $ do
            library <- theories "theories/Shared/Truth/disquote.px"
            let c = library.context
                scope = Elaborate.Scope c.globals c.notations c.abbreviations c.encoded mempty mempty
                goal a b = either (assertFailure . Text.unpack) pure $ do
                  parsed <- parseFormula "predicate" $
                    "exists p. shaped(p) /\\ (forall x. (trueHigh([x], Nil, p) -> (" <> a
                    <> ")) /\\ ((" <> b <> ") -> trueHigh([x], Nil, p)))"
                  Elaborate.formula scope parsed
                run statement = prove c statement [Syntax.Step 1 Syntax.Disquote []]
                sample = "forall y. exists z. (x :: y = z \\/ not (x type at 0)) -> (y in x at 0 /\\ Eval z Nil y x)"
            statement <- goal sample sample
            th <- either (assertFailure . Text.unpack) pure (run statement)
            assertEqual "replay" (Right (Sequent mempty statement)) (either (Left . show) Right (check th.proof))
            high <- goal "x in Nat at 1" "x in Nat at 1"
            case run high of
              Left message | "level-zero" `Text.isInfixOf` message -> pure ()
              _ -> assertFailure "interpreted level one"
            mismatch <- goal "False" "x = x"
            case run mismatch of
              Left _ -> pure ()
              Right _ -> assertFailure "accepted different predicates"
        , rests
            theories
            "theories/Base/Reflection/selector.px"
            "no_proof_checked_at_a_level_selected_below_two_proves_what_is_false"
        , rests
            theories
            "theories/Shared/Truth/truthzero.px"
            "a_true_equality_of_members_of_the_level_below_holds_at_level_zero"
        , rests
            theories
            "theories/Shared/Reflection/levelsbelow.px"
            "what_says_only_what_is_folded_does_so_at_the_next_level"
        , rests
            theories
            "theories/Shared/Reflection/lowering.px"
            "a_true_equality_of_members_of_the_level_below_holds_at_level_one"
        , rests theories "theories/Shared/Reflection/typinghigh.px" "unfolding_is_sound_at_level_one_when_it_is_true"
        , rests theories "theories/Base/Reflection/soundhigh.px" "the_language_below_is_consistent_at_level_one"
        , rests
            theories
            "theories/Shared/Reflection/typingone.px"
            "what_a_predicate_unfolds_to_is_true_at_level_one_exactly_when_it_is"
        , rests
            theories
            "theories/Shared/Reflection/universeclauses.px"
            "a_clause_of_members_past_those_built_alike_is_for_a_universe_or_from_below"
        , rests
            theories
            "theories/Base/Reflection/selectorhigh.px"
            "no_proof_selected_at_level_one_or_below_proves_what_is_false_if_unfolding_is_true"
        , testCase "accepts no proof of what is false by the language at level 0" $ do
            loaded <- theories "theories/Base/Reflection/firstorderhigh.px"
            mapM_ (\(_, thm) -> thm.hyps @?= mempty) loaded.proved
            let global name =
                  maybe (assertFailure "a function is missing") pure $
                    Map.lookup name loaded.context.globals
            baseChecker <- global "checkBase"
            atLevelZero <- global "atLevelZero"
            areAtLevelZero <- global "areAtLevelZero"
            let refuted = returns baseChecker (list [bound I1, bound IZ]) (list ["Proved", Nil, "Bot"])
            fmap (.concl) (lookup "the_language_at_level_zero_is_consistent" loaded.proved)
              @?= Just
                ( All "proofs" . All "d" $
                    returns areAtLevelZero (bound I1) "True"
                      `Imp` (returns atLevelZero (bound IZ) "True" `Imp` (refuted `Imp` Bot))
                )
        ]
    , sharing "classical truth" $ \theories ->
        [ rests theories "theories/Shared/Truth/negative.px" "the_negative_of_an_abstraction"
        , rests theories "theories/Shared/Truth/classical.px" "a_scoped_formula_coincides_classically"
        , rests theories "theories/Shared/Reflection/classicalsequents.px" "induction_is_classically_sound"
        , rests theories "theories/Shared/Reflection/classicalfolding.px" "running_is_classically_sound"
        , rests theories "theories/Base/Reflection/classical.px" "the_classical_logic_of_trees_is_consistent"
        , rests theories "theories/Base/Reflection/peano.px" "the_checker_proves_each_by_name"
        , rests
            theories
            "theories/Base/Reflection/classicalarithmetic.px"
            "classical_arithmetic_is_consistent"
        , rests theories "theories/Shared/Truth/standard.px" "existentials_are_alike_of_numbers"
        , rests
            theories
            "theories/Shared/Truth/standardsubstitution.px"
            "a_formula_moved_up_past_one_is_true_alike"
        , rests
            theories
            "theories/Base/Reflection/peanoarithmetic.px"
            "what_peano_arithmetic_proves_solvable_is_not_unsolvable"
        , testCase "accepts no proof of falsity in Peano arithmetic" $ do
            loaded <- theories "theories/Base/Reflection/peanoarithmetic.px"
            checkPeano <-
              maybe (assertFailure "a function is missing") pure $
                Map.lookup "checkPeano" loaded.context.globals
            fmap (.concl) (lookup "peano_arithmetic_is_consistent" loaded.proved)
              @?= Just (All "d" (returns checkPeano (bound IZ) (list ["Some", "Bot"]) `Imp` Bot))
        , testCase "accepts no proof of what is false from excluded middle with evaluation" $ do
            loaded <- theories "theories/Base/Reflection/classical.px"
            mapM_ (\(_, thm) -> thm.hyps @?= mempty) loaded.proved
            let global name =
                  maybe (assertFailure "a function is missing") pure $
                    Map.lookup name loaded.context.globals
            baseChecker <- global "checkBase"
            withEvaluation <- global "withEvaluation"
            areWithEvaluation <- global "areWithEvaluation"
            areExcludedMiddle <- global "areExcludedMiddle"
            let refuted =
                  returns baseChecker (list [bound I2, bound I1]) (list ["Proved", bound IZ, "Bot"])
            fmap (.concl) (lookup "the_classical_logic_of_trees_with_evaluation_is_consistent" loaded.proved)
              @?= Just
                ( All "proofs" . All "d" . All "g" $
                    returns areWithEvaluation (bound I2) "True"
                      `Imp` ( returns withEvaluation (bound I1) "True"
                                `Imp` (returns areExcludedMiddle (bound IZ) "True" `Imp` (refuted `Imp` Bot))
                            )
                )
        ]
    , sharing "incompleteness" $ \theories ->
        [ rests theories "theories/Shared/Search/search.px" "the_search_finds_a_tree_made_of_the_atoms"
        , rests theories "theories/Shared/Search/dovetail.px" "dovetail_only_returns_on_success"
        , rests theories "theories/Shared/Search/packets.px" "the_stock_includes_the_coding_symbols"
        , rests theories "theories/Shared/Search/packetsearch.px" "the_packet_search_returns_only_on_a_hit"
        , rests theories "theories/Shared/Search/packetdiagonal.px" "no_proof_over_any_names_proves_the_packet_diagonal_loops"
        , rests theories "theories/Shared/Search/realize.px" "two_fitting_packets_share_one_supply"
        , testCase "the spare atom premise agrees with Agda" $ do
            loaded <- theories "theories/Shared/Search/realize.px"
            case (.concl) <$> lookup "two_fitting_packets_share_one_supply" loaded.proved of
              Just (Imp premise _) -> AgdaSpec.spareAtoms premise
              _ -> assertFailure "expected the realization theorem with its premise"
        , rests theories "theories/Shared/Search/packetcorrect.px" "the_fixed_diagonal"
        , rests
            theories
            "theories/Shared/Search/demand.px"
            "the_packet_diagonal_loops_unless_there_is_a_finite_cover"
        , rests theories "theories/Conditional/Incompleteness/packetresult.px" "a_fixed_diagonal_under_markov"
        , rests theories "theories/Shared/Search/orbits.px" "recoding_preserves_the_proof_test"
        , rests theories "theories/Shared/Search/orbitproof.px" "recoding_preserves_both_proof_tests"
        , rests theories "theories/Shared/Search/orbitdiagonal.px" "running_the_orbit_diagonal_runs_its_search"
        , rests theories "theories/Base/Incompleteness/proving.px" "every_halting_program_is_proved_to_halt"
        , rests theories "theories/Base/Incompleteness/settling.px" "no_program_finds_proofs_that_settle_halting"
        , rests theories "theories/Base/Incompleteness/unprovable.px" "the_program_is_not_settled_by_its_atoms"
        , rests
            theories
            "theories/Base/Incompleteness/reflecting.px"
            "no_program_finds_for_every_program_a_proof_of_whether_it_halts"
        , rests theories "theories/Base/Incompleteness/sentence.px" "a_true_sentence_is_not_proved_by_its_atoms"
        , rests theories "theories/Base/Incompleteness/unrestricted.px" "the_diagonal_sentence_is_true_and_undecided"
        , rests theories "theories/Base/Incompleteness/found.px" "halting_exhibits_a_stock_contradiction"
        , rests
            theories
            "theories/Base/Incompleteness/inconsistency.px"
            "the_logic_of_trees_with_evaluation_does_not_prove_itself_inconsistent"
        , rests theories "theories/Shared/Search/atoms.px" "a_tree_is_made_of_its_atoms"
        , rests theories "theories/Shared/Search/support.px" "no_program_chooses_a_spare_atom"
        , rests
            theories
            "theories/Shared/Search/enumeration.px"
            "spare_atoms_are_exactly_the_obstruction_to_listing"
        , testCase "the enumeration proofs replay" $
            theories "theories/Shared/Search/enumeration.px" >>= replay
        , rests theories "theories/Base/Incompleteness/citing.px" "every_table_extends_the_empty_one"
        , rests theories "theories/Base/Incompleteness/tableextension.px" "a_base_proof_survives_an_initial_table"
        , rests
            theories
            "theories/Base/Incompleteness/derivability.px"
            "a_refutation_and_a_proof_made_of_some_atoms_make_a_contradiction_made_of_them"
        , rests theories "theories/Conditional/Incompleteness/markovincomplete.px" "no_program_finds_markov_proofs_settling_halting"
        , rests theories "theories/Markov/Checking/markovextension.px" "what_neither_fragment_can_prove"
        , rests theories "theories/Conditional/Incompleteness/markovstock.px" "a_true_sentence_has_no_markov_refutation"
        , rests theories "theories/Conditional/Incompleteness/markovsecond.px" "the_markov_consistency_sentence_is_not_proved_if_the_step_is"
        , rests theories "theories/Shared/Search/finding.px" "what_the_search_finds_is_made_of_the_atoms"
        , rests
            theories
            "theories/Base/Incompleteness/contradicting.px"
            "a_proof_of_what_is_false_made_of_the_atoms_is_found"
        , rests theories "theories/Base/Incompleteness/counting.px" "some_count_of_ones_pays_for_any_number"
        , rests
            theories
            "theories/Base/Incompleteness/secondincompleteness.px"
            "the_search_is_not_proved_to_loop_if_the_steps_are_proved"
        , rests
            theories
            "theories/Base/Incompleteness/steps.px"
            "goedel_halting_makes_the_search_for_a_contradiction_halt"
        , rests
            theories
            "theories/Base/Incompleteness/unprovedconsistency.px"
            "the_consistency_sentence_is_true_and_not_proved_if_the_steps_are"
        ]
    , sharing "reflected beavers" $ \theories ->
        [ rests theories "theories/Base/BusyBeaver/reflected.px" "no_totality_certificate_for_the_diagonal"
        , rests theories "theories/Base/BusyBeaver/unbounded.px" "uniform_reflection_exhibits_its_own_limit"
        , rests theories "theories/Base/BusyBeaver/generator.px" "a_short_description_can_replace_the_whole_certificate"
        , rests theories "theories/Base/BusyBeaver/climb.px"
            "the_climb_eventually_outgrows_every_certified_numeric_program"
        , testCase "a certificate authorizes only its own program" $ do
            driver <- theories "theories/Base/BusyBeaver/climb.px"
            example <- theories "examples/Shared/BusyBeaver/trial.px"
            let global loaded name = maybe (assertFailure "missing program") pure $
                  Map.lookup name loaded.context.globals
            guest <- global driver "openTrial"
            rising <- global driver "climbTrial"
            climb <- global driver "climb"
            race <- global driver "race"
            f <- global example "entrant"
            loop <- global example "diverges"
            case lookup "entrant_returns" example.proved of
              Just thm | Just [ps, d] <- unlist (Encode.bundle thm.proof) -> do
                let packet p = p :. ps :. d
                    run p = Recheck.answer budget guest (packet p :. numeral 3)
                run f @?= Right (numeral 4)
                run loop @?= Right Zero
                Recheck.answer budget rising (packet f :. numeral 3) @?= Right (numeral 4)
                Recheck.answer budget rising (packet loop :. numeral 3) @?= Right Zero
                (Recheck.answer budget climb Nil >>= \start -> Recheck.answer budget start (numeral 1))
                  @?= Right (numeral 4)
                let entries = list [packet loop, Nil, packet f]
                case Recheck.answer budget race guest >>= \r -> Recheck.answer budget r entries of
                  Right ready -> Recheck.answer budget ready (numeral 3) @?= Right (numeral 5)
                  Left err -> assertFailure (show err)
              _ -> assertFailure "missing proof bundle"
        ]
    , sharing "busy beaver thresholds" $ \theories ->
        [ rests theories "theories/Base/BusyBeaver/bound.px" "the_bound_at_a_program"
        , rests
            theories
            "theories/Base/BusyBeaver/truebound.px"
            "the_bound_formula_is_true_exactly_when_the_bound_holds"
        , rests
            theories
            "theories/Base/BusyBeaver/threshold.px"
            "no_bound_is_proved_from_the_stock_at_the_size_of_its_diagonal"
        , rests
            theories
            "theories/Base/BusyBeaver/least.px"
            "no_bound_is_proved_by_the_atoms_of_the_least_diagonal_from_its_size_on"
        , rests
            theories
            "theories/Base/Incompleteness/alphabet.px"
            "the_evaluation_fragment_cannot_settle_halting_even_with_arbitrary_names"
        , rests
            theories
            "theories/Base/BusyBeaver/ceiling.px"
            "the_evaluation_fragment_cannot_prove_bounds_at_arbitrarily_large_sizes"
        , rests theories "theories/Base/BusyBeaver/names.px" "no_bound_over_any_names_from_13508462_atoms_on"
        , rests
            theories
            "theories/Base/BusyBeaver/levelzero.px"
            "a_bound_at_level_zero_makes_a_proof_of_its_consistency"
        , rests
            theories
            "theories/Base/BusyBeaver/leastatzero.px"
            "no_bound_is_proved_at_level_zero_by_the_atoms_of_its_least_diagonal_from_its_size_on"
        ]
    ]
  where
    computability = "theories/Shared/Computability/computability.px"
    types = "theories/Shared/Types/types.px"
    parametricity = "theories/Shared/Types/parametricity.px"
    pigeonhole = "theories/Shared/Mathematics/pigeonhole.px"
    depths = "theories/Shared/Evaluation/depth.px"
    determinism = "theories/Shared/Evaluation/determinism.px"
    evaluation = "theories/Shared/Evaluation/evaluation.px"
    bounded = "theories/Shared/Evaluation/bounded.px"
    members = "theories/Shared/Types/members.px"
    recursion = "theories/Shared/Computability/recursion.px"
    identity = Clo Nil (CVar Zero)
    -- Isect (U 0) (fun x -> Pi x (fun y -> x))
    polymorphicIdentity = TIsect (TUniverse Zero) (Clo Nil (listOf [CQuote "Pi", CVar Zero, constant]))
    constant = CLam (listOf [CVar Zero]) (CVar (Succ Zero))
    listOf = foldr CPair (CQuote Nil)

checkLoopWinner :: Loaded -> Tree -> (Tree, Tree) -> Int -> Tree -> Int -> Assertion
checkLoopWinner driver rows (a, b) n winner best = do
  let apply = Recheck.answer ticketBudget
      trees = [a, b] ++ [l :. r | l <- [a, b], r <- [a, b]]
      run t = do
        task <- apply (driver.context.globals Map.! "runChoice") ((rows :. Nil) :. "Tree" :. t)
        once <- apply task (numeral 1)
        apply once (numeral n)
  case traverse run trees of
    Left err -> assertFailure (show err)
    Right values -> case traverse unNumeral values of
      Nothing -> assertFailure "expected numerical scores"
      Just scores -> do
        maximum scores @?= best
        [t | (t, x) <- zip trees scores, x == best] @?= [winner]
