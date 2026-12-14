{-# OPTIONS --safe #-}

-- The transcriptions, held to the programs they transcribe.
--
-- The trees precedesCode, isOrdinalCode, isNumberCode, numberBelowCode,
-- epsilonTower₁, omegaTower₁, epsilonTower₂, epsilonLadder₁, sumInCode
-- and sumBelowCode are what the kernel computes for
--
--   [ precedes, isOrdinal, isNumber, numberBelow
--   , phiTowerOf [isOrdinal, precedes] [S]
--   , phiTowerOf [isNumber, numberBelow] [S]
--   , phiTowerOf [isOrdinal, precedes] [S, S]
--   , epsilonLadder [S], sumIn epsilonLadder, sumBelow epsilonLadder ]
--
-- in a file that imports theories/Shared/Ordinals/towers.px and theories/Shared/Ordinals/sums.px:
-- prover-exp prints it when a file defines it as main. Among them are the
-- orders of transfinite_induction_up_to_phi_epsilon_zero_zero
-- (phihigh.px), transfinite_induction_up_to_phi_omega_zero
-- (phiinduction.px), the_tower_of_height_two_over_epsilon_zero_is_inductive
-- (phitwo.px), the first rung of
-- transfinite_induction_up_to_every_epsilon_with_a_finite_index
-- (ladder.px) and the programs of the order of
-- transfinite_induction_up_to_epsilon_omega (sums.px). Subtrees that occur
-- more than once are written once, as sharedN. On the trees tried here,
-- the evaluator (Evaluator) run on each of these values gives the answer
-- of its transcription.
module Shared.Denotation.DenoteAgreement where

open import Data.Bool using (Bool; true; false)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (Maybe; just; map)
open import Data.Product using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Shared.Denotation.DenoteCantor as DenoteCantor using (precedes; isOrdinal)
open import Shared.Denotation.DenoteEpsilon as DenoteEpsilon using (epsilonLadder)
open import Shared.Denotation.DenoteSums as DenoteSums using (sumIn; sumBelow; epsilonLadderOf)
open import Shared.Denotation.DenoteTowers as DenoteTowers using (isNumber; numberBelow; phiTowerOf)
open import Shared.Evaluation.Evaluator as Evaluator using (eval)
open import Shared.Kernel.Syntax as Syntax

-- An answer as a tree.
truth : Bool → Tree
truth true = atom "True"
truth false = atom "False"

-- The value f applied to arguments, evaluated with steps to spare.
run₁ : Tree → Tree → Maybe Tree
run₁ f a = map proj₁ (eval 1000000 Nil (CApp (CQuote f) (CQuote a)))

run₂ : Tree → Tree → Tree → Maybe Tree
run₂ f a b = map proj₁ (eval 1000000 Nil (CApp (CApp (CQuote f) (CQuote a)) (CQuote b)))

-- The test and the comparison of an order [m, l].
membership comparison : Tree → Tree
membership (m ∙ _) = m
membership t = t
comparison (_ ∙ l ∙ _) = l
comparison t = t

-- The values.

shared0 : Tree
shared0 = CApp (CVar (numeral 14)) (CVar (numeral 1))

shared1 : Tree
shared1 = CApp shared0 (CVar (numeral 7))

shared2 : Tree
shared2 = CEq (CVar (numeral 1)) (CVar (numeral 7)) (CQuote (atom "True")) (CQuote (atom "False"))

shared3 : Tree
shared3 = CApp (CVar (numeral 14)) (CVar Zero)

shared4 : Tree
shared4 = CApp shared3 (CVar (numeral 6))

shared5 : Tree
shared5 = CEq shared2 (CQuote (atom "True")) shared4 (CQuote (atom "False"))

shared6 : Tree
shared6 = CEq shared1 (CQuote (atom "True")) (CQuote (atom "True")) shared5

shared7 : Tree
shared7 = CLet (CVar (numeral 2)) shared6

shared8 : Tree
shared8 = CLet (CVar Zero) shared7

shared9 : Tree
shared9 = CSplit (CVar (numeral 1)) shared8 (CApp (CVar Zero) (CQuote Nil))

shared10 : Tree
shared10 = CLet (CLam (CQuote Nil) (CQuote (atom "True"))) shared9

shared11 : Tree
shared11 = CLet (CVar (numeral 7)) shared10

shared12 : Tree
shared12 = CLet (CVar (numeral 2)) shared11

shared13 : Tree
shared13 = CLet (CVar Zero) shared12

shared14 : Tree
shared14 = CSplit (CVar (numeral 1)) shared13 (CApp (CVar Zero) (CQuote Nil))

shared15 : Tree
shared15 = CLet (CLam (CQuote Nil) (CQuote (atom "False"))) shared14

shared16 : Tree
shared16 = CLet (CVar Zero) shared15

shared17 : Tree
shared17 = CLam (CPair (CVar (numeral 1)) (CPair (CVar Zero) (CQuote Nil))) shared16

shared18 : Tree
shared18 = CLet (CApp (CVar (numeral 1)) (CVar (numeral 1))) shared17

shared19 : Tree
shared19 = CLam (CPair (CVar Zero) (CQuote Nil)) shared18

shared20 : Tree
shared20 = Clo Nil shared19

precedesCode : Tree
precedesCode = Clo (shared20 ∙ Nil) shared18

shared21 : Tree
shared21 = CLam (CPair (CVar Zero) (CQuote Nil)) (CEq (CVar (numeral 1)) (CQuote (atom "True")) (CVar Zero) (CQuote (atom "False")))

shared22 : Tree
shared22 = Clo Nil shared21

shared23 : Tree
shared23 = CQuote shared22

shared24 : Tree
shared24 = CApp shared23 (CApp (CVar (numeral 7)) (CVar (numeral 1)))

shared25 : Tree
shared25 = CQuote precedesCode

shared26 : Tree
shared26 = CApp shared25 (CVar (numeral 1))

shared27 : Tree
shared27 = CApp shared26 (CVar Zero)

shared28 : Tree
shared28 = CEq (CEq (CVar (numeral 1)) (CVar Zero) (CQuote (atom "True")) (CQuote (atom "False"))) (CQuote (atom "True")) (CQuote (atom "True")) shared27

shared29 : Tree
shared29 = CLam (CPair (CVar Zero) (CQuote Nil)) shared28

shared30 : Tree
shared30 = Clo Nil shared29

shared31 : Tree
shared31 = CQuote shared30

shared32 : Tree
shared32 = CApp shared31 (CVar (numeral 1))

shared33 : Tree
shared33 = CApp shared32 (CVar (numeral 7))

shared34 : Tree
shared34 = CLet (CVar (numeral 2)) shared33

shared35 : Tree
shared35 = CLet (CVar Zero) shared34

shared36 : Tree
shared36 = CSplit (CVar (numeral 1)) shared35 (CApp (CVar Zero) (CQuote Nil))

shared37 : Tree
shared37 = CLet (CLam (CQuote Nil) (CQuote (atom "True"))) shared36

shared38 : Tree
shared38 = CLet (CVar Zero) shared37

shared39 : Tree
shared39 = CLam (CPair (CVar Zero) (CQuote Nil)) shared38

shared40 : Tree
shared40 = Clo Nil shared39

shared41 : Tree
shared41 = CQuote shared40

shared42 : Tree
shared42 = CApp shared41 (CVar (numeral 1))

shared43 : Tree
shared43 = CApp shared42 (CVar Zero)

shared44 : Tree
shared44 = CApp shared23 shared43

shared45 : Tree
shared45 = CApp shared44 (CApp (CVar (numeral 7)) (CVar Zero))

shared46 : Tree
shared46 = CApp shared24 shared45

shared47 : Tree
shared47 = CLet (CVar (numeral 2)) shared46

shared48 : Tree
shared48 = CLet (CVar Zero) shared47

shared49 : Tree
shared49 = CSplit (CVar (numeral 2)) shared48 (CApp (CVar Zero) (CQuote Nil))

shared50 : Tree
shared50 = CLet (CLam (CQuote Nil) (CQuote (atom "False"))) shared49

shared51 : Tree
shared51 = CLam (CPair (CVar Zero) (CPair (CVar (numeral 1)) (CQuote Nil))) shared50

shared52 : Tree
shared52 = CLet shared51 (CEq (CVar (numeral 1)) (CQuote Nil) (CQuote (atom "True")) (CApp (CVar Zero) (CQuote Nil)))

shared53 : Tree
shared53 = CLet (CVar (numeral 1)) shared52

shared54 : Tree
shared54 = CLet (CApp (CVar (numeral 1)) (CVar (numeral 1))) shared53

shared55 : Tree
shared55 = CLam (CPair (CVar Zero) (CQuote Nil)) shared54

shared56 : Tree
shared56 = Clo Nil shared55

isOrdinalCode : Tree
isOrdinalCode = Clo (shared56 ∙ Nil) shared54

shared57 : Tree
shared57 = CEq (CVar Zero) (CQuote (atom "S")) (CLet (CVar (numeral 1)) (CApp (CVar (numeral 6)) (CVar Zero))) (CApp (CVar (numeral 2)) (CQuote Nil))

shared58 : Tree
shared58 = CSplit (CVar (numeral 2)) shared57 (CApp (CVar Zero) (CQuote Nil))

shared59 : Tree
shared59 = CLet (CLam (CQuote Nil) (CQuote (atom "False"))) shared58

shared60 : Tree
shared60 = CLam (CPair (CVar Zero) (CPair (CVar (numeral 1)) (CQuote Nil))) shared59

shared61 : Tree
shared61 = CLet shared60 (CEq (CVar (numeral 1)) (CQuote Zero) (CQuote (atom "True")) (CApp (CVar Zero) (CQuote Nil)))

shared62 : Tree
shared62 = CLet (CVar (numeral 1)) shared61

shared63 : Tree
shared63 = CLet (CApp (CVar (numeral 1)) (CVar (numeral 1))) shared62

shared64 : Tree
shared64 = CLam (CPair (CVar Zero) (CQuote Nil)) shared63

shared65 : Tree
shared65 = Clo Nil shared64

isNumberCode : Tree
isNumberCode = Clo (shared65 ∙ Nil) shared63

shared66 : Tree
shared66 = CApp (CVar (numeral 7)) (CVar (numeral 6))

shared67 : Tree
shared67 = CApp shared66 (CVar Zero)

shared68 : Tree
shared68 = CEq (CEq (CVar (numeral 6)) (CVar Zero) (CQuote (atom "True")) (CQuote (atom "False"))) (CQuote (atom "True")) (CQuote (atom "True")) shared67

shared69 : Tree
shared69 = CLet (CVar (numeral 1)) shared68

shared70 : Tree
shared70 = CEq (CVar Zero) (CQuote (atom "S")) shared69 (CApp (CVar (numeral 2)) (CQuote Nil))

shared71 : Tree
shared71 = CSplit (CVar (numeral 1)) shared70 (CApp (CVar Zero) (CQuote Nil))

shared72 : Tree
shared72 = CLet (CLam (CQuote Nil) (CQuote (atom "False"))) shared71

shared73 : Tree
shared73 = CLet (CVar Zero) shared72

shared74 : Tree
shared74 = CLam (CPair (CVar (numeral 1)) (CPair (CVar Zero) (CQuote Nil))) shared73

shared75 : Tree
shared75 = CLet (CApp (CVar (numeral 1)) (CVar (numeral 1))) shared74

shared76 : Tree
shared76 = CLam (CPair (CVar Zero) (CQuote Nil)) shared75

shared77 : Tree
shared77 = Clo Nil shared76

numberBelowCode : Tree
numberBelowCode = Clo (shared77 ∙ Nil) shared75

shared78 : Tree
shared78 = CPair (CVar (numeral 1)) (CPair (CVar (numeral 2)) (CPair (CVar Zero) (CQuote Nil)))

shared79 : Tree
shared79 = CPair (CVar (numeral 1)) (CPair (CVar Zero) (CPair (CVar (numeral 2)) (CQuote Nil)))

shared80 : Tree
shared80 = CPair (CVar (numeral 2)) (CPair (CVar (numeral 3)) (CPair (CVar (numeral 4)) (CQuote Nil)))

shared81 : Tree
shared81 = CPair (CVar Zero) shared80

shared82 : Tree
shared82 = CEq (CEq (CVar (numeral 1)) (CVar Zero) (CQuote (atom "True")) (CQuote (atom "False"))) (CQuote (atom "True")) (CQuote (atom "True")) (CApp (CApp (CVar (numeral 2)) (CVar (numeral 1))) (CVar Zero))

shared83 : Tree
shared83 = CLam (CPair (CVar Zero) (CPair (CVar (numeral 1)) (CQuote Nil))) shared82

shared84 : Tree
shared84 = CLam (CPair (CVar Zero) (CQuote Nil)) shared83

shared85 : Tree
shared85 = Clo Nil shared84

shared86 : Tree
shared86 = CQuote shared85

shared87 : Tree
shared87 = CApp shared86 (CVar (numeral 7))

shared88 : Tree
shared88 = CApp shared87 (CVar (numeral 1))

shared89 : Tree
shared89 = CApp shared88 (CVar (numeral 8))

shared90 : Tree
shared90 = CLet (CVar (numeral 2)) shared89

shared91 : Tree
shared91 = CLet (CVar Zero) shared90

shared92 : Tree
shared92 = CSplit (CVar (numeral 1)) shared91 (CApp (CVar Zero) (CQuote Nil))

shared93 : Tree
shared93 = CLet (CLam (CQuote Nil) (CQuote (atom "True"))) shared92

shared94 : Tree
shared94 = CLet (CVar Zero) shared93

shared95 : Tree
shared95 = CLam (CPair (CVar (numeral 1)) (CPair (CVar Zero) (CQuote Nil))) shared94

shared96 : Tree
shared96 = CLam (CPair (CVar Zero) (CQuote Nil)) shared95

shared97 : Tree
shared97 = Clo Nil shared96

shared98 : Tree
shared98 = CQuote shared97

shared99 : Tree
shared99 = CApp shared98 (CVar (numeral 8))

shared100 : Tree
shared100 = CApp shared99 (CVar (numeral 1))

shared101 : Tree
shared101 = CApp shared100 (CVar Zero)

shared102 : Tree
shared102 = CApp shared23 shared101

shared103 : Tree
shared103 = CApp (CVar (numeral 9)) (CVar (numeral 7))

shared104 : Tree
shared104 = CApp shared103 (CVar (numeral 8))

shared105 : Tree
shared105 = CApp shared104 (CVar Zero)

shared106 : Tree
shared106 = CApp shared102 shared105

shared107 : Tree
shared107 = CApp shared24 shared106

shared108 : Tree
shared108 = CLet (CVar (numeral 2)) shared107

shared109 : Tree
shared109 = CLet (CVar Zero) shared108

shared110 : Tree
shared110 = CSplit (CVar (numeral 2)) shared109 (CApp (CVar Zero) (CQuote Nil))

shared111 : Tree
shared111 = CLet (CLam (CQuote Nil) (CQuote (atom "False"))) shared110

shared112 : Tree
shared112 = CLam shared81 shared111

shared113 : Tree
shared113 = CLet shared112 (CEq (CVar (numeral 1)) (CQuote Nil) (CQuote (atom "True")) (CApp (CVar Zero) (CQuote Nil)))

shared114 : Tree
shared114 = CLet (CVar Zero) shared113

shared115 : Tree
shared115 = CLam shared79 shared114

shared116 : Tree
shared116 = CLam (CPair (CVar (numeral 1)) (CPair (CVar Zero) (CQuote Nil))) shared115

shared117 : Tree
shared117 = CLet (CApp (CVar (numeral 1)) (CVar (numeral 1))) shared116

shared118 : Tree
shared118 = CLam (CPair (CVar Zero) (CQuote Nil)) shared117

shared119 : Tree
shared119 = Clo Nil shared118

shared120 : Tree
shared120 = Clo (shared119 ∙ Nil) shared117

shared121 : Tree
shared121 = CQuote shared120

shared122 : Tree
shared122 = CPair (CVar (numeral 7)) (CPair (CVar (numeral 9)) (CQuote Nil))

shared123 : Tree
shared123 = CPair (CVar (numeral 8)) shared122

shared124 : Tree
shared124 = CPair (CPair (CQuote (atom "Var")) (CPair (CQuote (numeral 1)) (CQuote Nil))) (CPair (CPair (CQuote (atom "Var")) (CPair (CQuote (numeral 2)) (CQuote Nil))) (CQuote Nil))

shared125 : Tree
shared125 = CPair (CQuote (atom "App")) shared124

shared126 : Tree
shared126 = CPair (CPair (CQuote (atom "Var")) (CPair (CQuote (numeral 3)) (CQuote Nil))) (CQuote Nil)

shared127 : Tree
shared127 = CPair shared125 shared126

shared128 : Tree
shared128 = CPair (CQuote (atom "App")) shared127

shared129 : Tree
shared129 = CPair shared128 (CPair (CPair (CQuote (atom "Var")) (CPair (CQuote Zero) (CQuote Nil))) (CQuote Nil))

shared130 : Tree
shared130 = CPair (CQuote (atom "App")) shared129

shared131 : Tree
shared131 = CPair shared130 (CQuote Nil)

shared132 : Tree
shared132 = CPair shared123 shared131

shared133 : Tree
shared133 = CPair (CQuote (atom "Clo")) shared132

shared134 : Tree
shared134 = CApp shared121 shared133

shared135 : Tree
shared135 = CPair (CVar (numeral 1)) (CPair (CVar (numeral 2)) (CPair (CVar (numeral 3)) (CQuote Nil)))

shared136 : Tree
shared136 = CPair (CVar Zero) shared135

shared137 : Tree
shared137 = CPair (CVar (numeral 16)) (CQuote Nil)

shared138 : Tree
shared138 = CPair (CVar (numeral 15)) shared137

shared139 : Tree
shared139 = CPair (CVar (numeral 14)) shared138

shared140 : Tree
shared140 = CPair shared139 shared131

shared141 : Tree
shared141 = CPair (CQuote (atom "Clo")) shared140

shared142 : Tree
shared142 = CApp (CVar (numeral 16)) (CVar (numeral 8))

shared143 : Tree
shared143 = CApp shared23 shared142

shared144 : Tree
shared144 = CApp (CVar (numeral 16)) (CVar (numeral 2))

shared145 : Tree
shared145 = CApp shared143 shared144

shared146 : Tree
shared146 = CApp (CVar (numeral 17)) (CVar (numeral 8))

shared147 : Tree
shared147 = CApp shared146 (CVar (numeral 2))

shared148 : Tree
shared148 = CPair (CVar Zero) (CPair (CVar (numeral 1)) (CPair (CVar (numeral 2)) (CQuote Nil)))

shared149 : Tree
shared149 = CApp (CVar (numeral 15)) (CVar (numeral 14))

shared150 : Tree
shared150 = CApp shared149 (CVar Zero)

shared151 : Tree
shared151 = CApp shared150 (CVar (numeral 6))

shared152 : Tree
shared152 = CEq shared2 (CQuote (atom "True")) shared151 (CQuote (atom "False"))

shared153 : Tree
shared153 = CEq shared1 (CQuote (atom "True")) (CQuote (atom "True")) shared152

shared154 : Tree
shared154 = CLet (CVar (numeral 2)) shared153

shared155 : Tree
shared155 = CLet (CVar Zero) shared154

shared156 : Tree
shared156 = CSplit (CVar (numeral 1)) shared155 (CApp (CVar Zero) (CQuote Nil))

shared157 : Tree
shared157 = CLet (CLam (CQuote Nil) (CQuote (atom "True"))) shared156

shared158 : Tree
shared158 = CLet (CVar (numeral 7)) shared157

shared159 : Tree
shared159 = CLet (CVar (numeral 2)) shared158

shared160 : Tree
shared160 = CLet (CVar Zero) shared159

shared161 : Tree
shared161 = CSplit (CVar (numeral 1)) shared160 (CApp (CVar Zero) (CQuote Nil))

shared162 : Tree
shared162 = CLet (CLam (CQuote Nil) (CQuote (atom "False"))) shared161

shared163 : Tree
shared163 = CLet (CVar Zero) shared162

shared164 : Tree
shared164 = CLam shared148 shared163

shared165 : Tree
shared165 = CLam (CPair (CVar (numeral 1)) (CPair (CVar Zero) (CQuote Nil))) shared164

shared166 : Tree
shared166 = CLet (CApp (CVar (numeral 1)) (CVar (numeral 1))) shared165

shared167 : Tree
shared167 = CLam (CPair (CVar Zero) (CQuote Nil)) shared166

shared168 : Tree
shared168 = Clo Nil shared167

shared169 : Tree
shared169 = Clo (shared168 ∙ Nil) shared166

shared170 : Tree
shared170 = CQuote shared169

shared171 : Tree
shared171 = CApp shared170 (CVar Zero)

shared172 : Tree
shared172 = CApp shared171 (CVar (numeral 7))

shared173 : Tree
shared173 = CPair (CVar (numeral 13)) (CQuote Nil)

shared174 : Tree
shared174 = CApp shared172 shared173

shared175 : Tree
shared175 = CEq (CVar (numeral 8)) (CVar (numeral 2)) (CQuote (atom "True")) (CQuote (atom "False"))

shared176 : Tree
shared176 = CApp shared172 (CVar (numeral 1))

shared177 : Tree
shared177 = CApp (CVar (numeral 17)) (CVar (numeral 2))

shared178 : Tree
shared178 = CApp shared177 (CVar (numeral 8))

shared179 : Tree
shared179 = CPair (CVar (numeral 14)) (CQuote Nil)

shared180 : Tree
shared180 = CApp shared171 shared179

shared181 : Tree
shared181 = CApp shared180 (CVar (numeral 1))

shared182 : Tree
shared182 = CEq shared178 (CQuote (atom "True")) shared181 (CQuote (atom "False"))

shared183 : Tree
shared183 = CEq shared175 (CQuote (atom "True")) shared176 shared182

shared184 : Tree
shared184 = CEq shared147 (CQuote (atom "True")) shared174 shared183

shared185 : Tree
shared185 = CEq shared145 (CQuote (atom "True")) shared184 (CQuote (atom "False"))

shared186 : Tree
shared186 = CLet shared141 shared185

shared187 : Tree
shared187 = CLet (CVar (numeral 2)) shared186

shared188 : Tree
shared188 = CLet (CVar Zero) shared187

shared189 : Tree
shared189 = CSplit (CVar (numeral 1)) shared188 (CApp (CVar Zero) (CQuote Nil))

shared190 : Tree
shared190 = CLet (CLam (CQuote Nil) (CQuote (atom "False"))) shared189

shared191 : Tree
shared191 = CLet (CVar (numeral 6)) shared190

shared192 : Tree
shared192 = CLet (CVar (numeral 2)) shared191

shared193 : Tree
shared193 = CLet (CVar Zero) shared192

shared194 : Tree
shared194 = CSplit (CVar (numeral 1)) shared193 (CApp (CVar Zero) (CQuote Nil))

shared195 : Tree
shared195 = CLet (CLam (CQuote Nil) (CQuote (atom "False"))) shared194

shared196 : Tree
shared196 = CLet (CVar (numeral 1)) shared195

shared197 : Tree
shared197 = CLam shared136 shared196

shared198 : Tree
shared198 = CLam shared78 shared197

shared199 : Tree
shared199 = CLam (CPair (CVar Zero) (CPair (CVar (numeral 1)) (CQuote Nil))) shared198

shared200 : Tree
shared200 = CLet (CApp (CVar (numeral 1)) (CVar (numeral 1))) shared199

shared201 : Tree
shared201 = CLam (CPair (CVar Zero) (CQuote Nil)) shared200

shared202 : Tree
shared202 = Clo Nil shared201

shared203 : Tree
shared203 = Clo (shared202 ∙ Nil) shared200

shared204 : Tree
shared204 = CQuote shared203

shared205 : Tree
shared205 = CPair shared204 shared122

shared206 : Tree
shared206 = CPair shared205 shared131

shared207 : Tree
shared207 = CPair (CQuote (atom "Clo")) shared206

shared208 : Tree
shared208 = CApp shared134 shared207

shared209 : Tree
shared209 = CApp shared208 (CVar Zero)

shared210 : Tree
shared210 = CApp shared23 shared209

shared211 : Tree
shared211 = CApp (CVar (numeral 15)) (CVar (numeral 16))

shared212 : Tree
shared212 = CApp shared211 (CVar (numeral 1))

shared213 : Tree
shared213 = CEq shared212 (CQuote (atom "True")) (CQuote (atom "False")) (CQuote (atom "True"))

shared214 : Tree
shared214 = CLet (CVar (numeral 2)) shared213

shared215 : Tree
shared215 = CLet (CVar Zero) shared214

shared216 : Tree
shared216 = CSplit (CVar (numeral 1)) shared215 (CApp (CVar Zero) (CQuote Nil))

shared217 : Tree
shared217 = CLet (CLam (CQuote Nil) (CQuote (atom "True"))) shared216

shared218 : Tree
shared218 = CLet (CVar (numeral 3)) shared217

shared219 : Tree
shared219 = CEq (CVar (numeral 1)) (CQuote Nil) shared218 (CApp (CVar Zero) (CQuote Nil))

shared220 : Tree
shared220 = CLet (CLam (CQuote Nil) (CQuote (atom "True"))) shared219

shared221 : Tree
shared221 = CLet (CVar Zero) shared220

shared222 : Tree
shared222 = CLet (CVar (numeral 2)) shared221

shared223 : Tree
shared223 = CLet (CVar Zero) shared222

shared224 : Tree
shared224 = CSplit (CVar (numeral 1)) shared223 (CApp (CVar Zero) (CQuote Nil))

shared225 : Tree
shared225 = CLet (CLam (CQuote Nil) (CQuote (atom "True"))) shared224

shared226 : Tree
shared226 = CLet (CVar Zero) shared225

shared227 : Tree
shared227 = CLam (CPair (CVar (numeral 1)) (CPair (CVar Zero) (CQuote Nil))) shared226

shared228 : Tree
shared228 = CLam (CPair (CVar Zero) (CQuote Nil)) shared227

shared229 : Tree
shared229 = Clo Nil shared228

shared230 : Tree
shared230 = CQuote shared229

shared231 : Tree
shared231 = CApp shared230 (CVar (numeral 9))

shared232 : Tree
shared232 = CApp shared231 (CVar (numeral 1))

shared233 : Tree
shared233 = CApp shared232 (CVar Zero)

shared234 : Tree
shared234 = CApp shared210 shared233

shared235 : Tree
shared235 = CApp shared24 shared234

shared236 : Tree
shared236 = CLet (CVar (numeral 2)) shared235

shared237 : Tree
shared237 = CLet (CVar Zero) shared236

shared238 : Tree
shared238 = CSplit (CVar (numeral 1)) shared237 (CApp (CVar Zero) (CQuote Nil))

shared239 : Tree
shared239 = CLet (CLam (CQuote Nil) (CQuote (atom "False"))) shared238

shared240 : Tree
shared240 = CLet (CVar Zero) shared239

shared241 : Tree
shared241 = CLam shared78 shared240

shared242 : Tree
shared242 = CLam (CPair (CVar (numeral 1)) (CPair (CVar Zero) (CQuote Nil))) shared241

shared243 : Tree
shared243 = CLet (CApp (CVar (numeral 1)) (CVar (numeral 1))) shared242

shared244 : Tree
shared244 = CLam (CPair (CVar Zero) (CQuote Nil)) shared243

shared245 : Tree
shared245 = Clo Nil shared244

shared246 : Tree
shared246 = Clo (shared245 ∙ Nil) shared243

shared247 : Tree
shared247 = CApp (CApp (CApp (CVar (numeral 1)) (CVar (numeral 2))) (CVar (numeral 3))) (CVar Zero)

shared248 : Tree
shared248 = Clo (shared246 ∙ isOrdinalCode ∙ precedesCode ∙ Nil) shared247

shared249 : Tree
shared249 = Clo (shared203 ∙ isOrdinalCode ∙ precedesCode ∙ Nil) shared247

shared250 : Tree
shared250 = CApp shared121 (CVar (numeral 1))

shared251 : Tree
shared251 = CApp shared250 (CVar (numeral 2))

shared252 : Tree
shared252 = CApp shared251 (CVar Zero)

shared253 : Tree
shared253 = Clo (shared248 ∙ shared249 ∙ Nil) shared252

shared254 : Tree
shared254 = CApp shared170 (CVar (numeral 1))

shared255 : Tree
shared255 = CApp shared254 (CVar Zero)

shared256 : Tree
shared256 = Clo (shared249 ∙ Nil) shared255

epsilonTower₁ : Tree
epsilonTower₁ = shared253 ∙ shared256 ∙ Nil

shared257 : Tree
shared257 = Clo (shared203 ∙ isNumberCode ∙ numberBelowCode ∙ Nil) shared247

omegaTower₁ : Tree
omegaTower₁ = (Clo ((Clo (shared246 ∙ isNumberCode ∙ numberBelowCode ∙ Nil) shared247) ∙ shared257 ∙ Nil) shared252) ∙ (Clo (shared257 ∙ Nil) shared255) ∙ Nil

shared258 : Tree
shared258 = Clo (shared203 ∙ epsilonTower₁) shared247

epsilonTower₂ : Tree
epsilonTower₂ = (Clo ((Clo (shared246 ∙ epsilonTower₁) shared247) ∙ shared258 ∙ Nil) shared252) ∙ (Clo (shared258 ∙ Nil) shared255) ∙ Nil

shared259 : Tree
shared259 = CEq (CVar Zero) (CQuote (atom "Base")) (CLet (CVar (numeral 1)) (CQuote (atom "True"))) (CApp (CVar (numeral 2)) (CQuote Nil))

shared260 : Tree
shared260 = CSplit (CVar (numeral 1)) shared259 (CApp (CVar Zero) (CQuote Nil))

shared261 : Tree
shared261 = CLet (CLam (CQuote Nil) (CQuote (atom "False"))) shared260

shared262 : Tree
shared262 = CLet (CVar Zero) shared261

shared263 : Tree
shared263 = Clo Nil shared262

shared264 : Tree
shared264 = CQuote shared263

shared265 : Tree
shared265 = CApp shared264 (CVar Zero)

shared266 : Tree
shared266 = CSplit (CVar (numeral 1)) (CLet (CVar Zero) (CLet (CVar (numeral 2)) (CVar Zero))) (CApp (CVar Zero) (CQuote Nil))

shared267 : Tree
shared267 = CLet (CLam (CPair (CVar (numeral 1)) (CQuote Nil)) (CVar (numeral 1))) shared266

shared268 : Tree
shared268 = CLet (CVar Zero) shared267

shared269 : Tree
shared269 = Clo Nil shared268

shared270 : Tree
shared270 = CQuote shared269

shared271 : Tree
shared271 = CApp shared270 (CVar Zero)

shared272 : Tree
shared272 = CApp (CVar (numeral 1)) shared271

shared273 : Tree
shared273 = CPair (CVar (numeral 2)) (CPair (CVar (numeral 1)) (CPair (CVar (numeral 3)) (CQuote Nil)))

shared274 : Tree
shared274 = CPair shared273 shared131

shared275 : Tree
shared275 = CPair (CQuote (atom "Clo")) shared274

shared276 : Tree
shared276 = CApp shared121 shared275

shared277 : Tree
shared277 = CApp shared264 (CVar (numeral 1))

shared278 : Tree
shared278 = CApp shared270 (CVar (numeral 1))

shared279 : Tree
shared279 = CApp (CVar (numeral 2)) shared278

shared280 : Tree
shared280 = CApp shared279 shared271

shared281 : Tree
shared281 = CEq shared265 (CQuote (atom "True")) shared280 (CQuote (atom "True"))

shared282 : Tree
shared282 = CPair shared125 (CPair (CPair (CQuote (atom "Var")) (CPair (CQuote Zero) (CQuote Nil))) (CQuote Nil))

shared283 : Tree
shared283 = CPair (CQuote (atom "App")) shared282

shared284 : Tree
shared284 = CPair shared283 (CQuote Nil)

shared285 : Tree
shared285 = CPair (CPair (CVar (numeral 3)) (CPair (CVar (numeral 2)) (CQuote Nil))) shared284

shared286 : Tree
shared286 = CPair (CQuote (atom "Clo")) shared285

shared287 : Tree
shared287 = CApp shared170 shared286

shared288 : Tree
shared288 = CApp shared287 (CVar (numeral 1))

shared289 : Tree
shared289 = CApp shared288 (CVar Zero)

shared290 : Tree
shared290 = CEq shared265 (CQuote (atom "True")) (CQuote (atom "False")) shared289

shared291 : Tree
shared291 = CEq shared277 (CQuote (atom "True")) shared281 shared290

shared292 : Tree
shared292 = CLam shared148 shared291

shared293 : Tree
shared293 = CLam (CPair (CVar (numeral 1)) (CPair (CVar Zero) (CQuote Nil))) shared292

shared294 : Tree
shared294 = CLet (CApp (CVar (numeral 1)) (CVar (numeral 1))) shared293

shared295 : Tree
shared295 = CLam (CPair (CVar Zero) (CQuote Nil)) shared294

shared296 : Tree
shared296 = Clo Nil shared295

shared297 : Tree
shared297 = Clo (shared296 ∙ Nil) shared294

shared298 : Tree
shared298 = CQuote shared297

shared299 : Tree
shared299 = CPair shared298 (CPair (CVar (numeral 3)) (CQuote Nil))

shared300 : Tree
shared300 = CPair shared299 shared284

shared301 : Tree
shared301 = CPair (CQuote (atom "Clo")) shared300

shared302 : Tree
shared302 = CApp shared276 shared301

shared303 : Tree
shared303 = CApp shared302 (CVar Zero)

shared304 : Tree
shared304 = CEq shared265 (CQuote (atom "True")) shared272 shared303

shared305 : Tree
shared305 = CLam shared78 shared304

shared306 : Tree
shared306 = CLam (CPair (CVar (numeral 1)) (CPair (CVar Zero) (CQuote Nil))) shared305

shared307 : Tree
shared307 = CLet (CApp (CVar (numeral 1)) (CVar (numeral 1))) shared306

shared308 : Tree
shared308 = CLam (CPair (CVar Zero) (CQuote Nil)) shared307

shared309 : Tree
shared309 = Clo Nil shared308

shared310 : Tree
shared310 = Clo (shared309 ∙ Nil) shared307

shared311 : Tree
shared311 = Clo (shared297 ∙ precedesCode ∙ Nil) (CApp (CApp (CVar (numeral 1)) (CVar (numeral 2))) (CVar Zero))

epsilonLadder₁ : Tree
epsilonLadder₁ = (Clo ((Clo (shared310 ∙ isOrdinalCode ∙ precedesCode ∙ Nil) shared247) ∙ shared311 ∙ Nil) shared252) ∙ (Clo (shared311 ∙ Nil) shared255) ∙ Nil

shared312 : Tree
shared312 = CQuote isOrdinalCode

shared313 : Tree
shared313 = CPair shared25 (CQuote Nil)

shared314 : Tree
shared314 = CPair shared312 shared313

shared315 : Tree
shared315 = CLam (CQuote Nil) shared314

shared316 : Tree
shared316 = CPair shared121 (CQuote Nil)

shared317 : Tree
shared317 = CPair (CQuote (atom "Quote")) shared316

shared318 : Tree
shared318 = CPair shared317 (CPair (CPair (CQuote (atom "Var")) (CPair (CQuote (numeral 1)) (CQuote Nil))) (CQuote Nil))

shared319 : Tree
shared319 = CPair (CQuote (atom "App")) shared318

shared320 : Tree
shared320 = CPair shared319 (CPair (CPair (CQuote (atom "Var")) (CPair (CQuote (numeral 2)) (CQuote Nil))) (CQuote Nil))

shared321 : Tree
shared321 = CPair (CQuote (atom "App")) shared320

shared322 : Tree
shared322 = CPair shared321 (CPair (CPair (CQuote (atom "Var")) (CPair (CQuote Zero) (CQuote Nil))) (CQuote Nil))

shared323 : Tree
shared323 = CPair (CQuote (atom "App")) shared322

shared324 : Tree
shared324 = CPair shared323 (CQuote Nil)

shared325 : Tree
shared325 = CPair (CPair (CVar (numeral 1)) (CPair (CVar Zero) (CQuote Nil))) shared324

shared326 : Tree
shared326 = CPair (CQuote (atom "Clo")) shared325

shared327 : Tree
shared327 = CLam (CPair (CVar Zero) (CQuote Nil)) shared326

shared328 : Tree
shared328 = Clo Nil shared327

shared329 : Tree
shared329 = CQuote shared328

shared330 : Tree
shared330 = CQuote shared310

shared331 : Tree
shared331 = CPair shared330 (CPair (CVar (numeral 1)) (CPair (CVar Zero) (CQuote Nil)))

shared332 : Tree
shared332 = CPair shared331 shared131

shared333 : Tree
shared333 = CPair (CQuote (atom "Clo")) shared332

shared334 : Tree
shared334 = CLam (CPair (CVar Zero) (CQuote Nil)) shared333

shared335 : Tree
shared335 = Clo Nil shared334

shared336 : Tree
shared336 = CQuote shared335

shared337 : Tree
shared337 = CApp shared336 (CVar (numeral 3))

shared338 : Tree
shared338 = CApp shared337 (CVar Zero)

shared339 : Tree
shared339 = CApp shared329 shared338

shared340 : Tree
shared340 = CPair shared298 (CPair (CVar Zero) (CQuote Nil))

shared341 : Tree
shared341 = CPair shared340 shared284

shared342 : Tree
shared342 = CPair (CQuote (atom "Clo")) shared341

shared343 : Tree
shared343 = Clo Nil shared342

shared344 : Tree
shared344 = CQuote shared343

shared345 : Tree
shared345 = CApp shared344 (CVar Zero)

shared346 : Tree
shared346 = CApp shared339 shared345

shared347 : Tree
shared347 = CPair shared170 (CQuote Nil)

shared348 : Tree
shared348 = CPair (CQuote (atom "Quote")) shared347

shared349 : Tree
shared349 = CPair shared348 (CPair (CPair (CQuote (atom "Var")) (CPair (CQuote (numeral 1)) (CQuote Nil))) (CQuote Nil))

shared350 : Tree
shared350 = CPair (CQuote (atom "App")) shared349

shared351 : Tree
shared351 = CPair shared350 (CPair (CPair (CQuote (atom "Var")) (CPair (CQuote Zero) (CQuote Nil))) (CQuote Nil))

shared352 : Tree
shared352 = CPair (CQuote (atom "App")) shared351

shared353 : Tree
shared353 = CPair shared352 (CQuote Nil)

shared354 : Tree
shared354 = CPair (CPair (CVar Zero) (CQuote Nil)) shared353

shared355 : Tree
shared355 = CPair (CQuote (atom "Clo")) shared354

shared356 : Tree
shared356 = Clo Nil shared355

shared357 : Tree
shared357 = CQuote shared356

shared358 : Tree
shared358 = CApp shared357 shared345

shared359 : Tree
shared359 = CPair shared358 (CQuote Nil)

shared360 : Tree
shared360 = CPair shared346 shared359

shared361 : Tree
shared361 = CEq (CVar (numeral 2)) (CQuote Nil) shared360 (CApp (CVar (numeral 6)) (CQuote Nil))

shared362 : Tree
shared362 = CLet (CVar Zero) shared361

shared363 : Tree
shared363 = CSplit (CVar (numeral 2)) shared362 (CApp (CVar (numeral 3)) (CQuote Nil))

shared364 : Tree
shared364 = CLet (CVar Zero) shared363

shared365 : Tree
shared365 = CSplit (CVar (numeral 1)) shared364 (CApp (CVar Zero) (CQuote Nil))

shared366 : Tree
shared366 = CLet (CLam (CPair (CVar (numeral 1)) (CQuote Nil)) (CVar (numeral 1))) shared365

shared367 : Tree
shared367 = CLet (CVar Zero) shared366

shared368 : Tree
shared368 = Clo Nil shared367

shared369 : Tree
shared369 = CQuote shared368

shared370 : Tree
shared370 = CApp shared369 (CApp (CVar (numeral 5)) (CVar Zero))

shared371 : Tree
shared371 = CLet (CVar (numeral 1)) shared370

shared372 : Tree
shared372 = CEq (CVar Zero) (CQuote (atom "S")) shared371 (CApp (CVar (numeral 2)) (CQuote Nil))

shared373 : Tree
shared373 = CSplit (CVar (numeral 1)) shared372 (CApp (CVar Zero) (CQuote Nil))

shared374 : Tree
shared374 = CLet shared315 shared373

shared375 : Tree
shared375 = CLet (CVar (numeral 1)) shared374

shared376 : Tree
shared376 = CLet (CApp (CVar (numeral 1)) (CVar (numeral 1))) shared375

shared377 : Tree
shared377 = CLam (CPair (CVar Zero) (CQuote Nil)) shared376

shared378 : Tree
shared378 = Clo Nil shared377

shared379 : Tree
shared379 = Clo (shared378 ∙ Nil) shared376

sumInCode : Tree
sumInCode = Clo (shared379 ∙ Nil) (CLet (CVar Zero) (CLet (CLam (CQuote Nil) (CQuote (atom "False"))) (CSplit (CVar (numeral 1)) (CLet (CVar Zero) (CLet (CVar (numeral 2)) (CLet (CApp (CVar (numeral 7)) (CVar (numeral 1))) (CLet (CLam (CQuote Nil) (CQuote (atom "False"))) (CSplit (CVar (numeral 1)) (CLet (CVar Zero) (CSplit (CVar (numeral 2)) (CLet (CVar Zero) (CEq (CVar (numeral 2)) (CQuote Nil) (CApp (CApp shared23 (CApp (CQuote isNumberCode) (CVar (numeral 9)))) (CApp (CVar (numeral 3)) (CVar (numeral 8)))) (CApp (CVar (numeral 6)) (CQuote Nil)))) (CApp (CVar (numeral 3)) (CQuote Nil)))) (CApp (CVar Zero) (CQuote Nil))))))) (CApp (CVar Zero) (CQuote Nil)))))

sumBelowCode : Tree
sumBelowCode = Clo (shared379 ∙ Nil) (CLam (CPair (CVar Zero) (CPair (CVar (numeral 1)) (CQuote Nil))) (CLet (CVar (numeral 1)) (CLet (CLam (CQuote Nil) (CQuote (atom "False"))) (CSplit (CVar (numeral 1)) (CLet (CVar Zero) (CLet (CVar (numeral 2)) (CLet (CVar (numeral 6)) (CLet (CLam (CQuote Nil) (CQuote (atom "False"))) (CSplit (CVar (numeral 1)) (CLet (CVar Zero) (CLet (CVar (numeral 2)) (CEq (CApp (CApp (CQuote numberBelowCode) (CVar (numeral 7))) (CVar (numeral 1))) (CQuote (atom "True")) (CQuote (atom "True")) (CEq (CEq (CVar (numeral 7)) (CVar (numeral 1)) (CQuote (atom "True")) (CQuote (atom "False"))) (CQuote (atom "True")) (CLet (CApp (CVar (numeral 14)) (CVar (numeral 7))) (CLet (CLam (CQuote Nil) (CQuote (atom "False"))) (CSplit (CVar (numeral 1)) (CLet (CVar Zero) (CSplit (CVar (numeral 2)) (CLet (CVar Zero) (CEq (CVar (numeral 2)) (CQuote Nil) (CApp (CApp (CVar Zero) (CVar (numeral 14))) (CVar (numeral 8))) (CApp (CVar (numeral 6)) (CQuote Nil)))) (CApp (CVar (numeral 3)) (CQuote Nil)))) (CApp (CVar Zero) (CQuote Nil))))) (CQuote (atom "False")))))) (CApp (CVar Zero) (CQuote Nil))))))) (CApp (CVar Zero) (CQuote Nil))))))


-- The trees tried.

private
  -- Notations below ε₀: 0, 1, 2, ω, ω + 1, ω^ω.
  n0 n1 n2 nω nω+1 nωω : Tree
  n0 = Nil
  n1 = Nil ∙ Nil
  n2 = Nil ∙ Nil ∙ Nil
  nω = (Nil ∙ Nil) ∙ Nil
  nω+1 = (Nil ∙ Nil) ∙ Nil ∙ Nil
  nωω = ((Nil ∙ Nil) ∙ Nil) ∙ Nil

  -- Terms over them: φ(0, 0) = 1, φ(1, 0) = ε₀, ε₀ + 1, ε₀ + ε₀,
  -- φ(1, 1) = ε₁, φ(ω, 0); and φ(0, ε₀), φ(1, φ(ω, 0)), 1 + ε₀, written
  -- so, but not in normal form.
  t1 tε tε+1 tε+ε tε₁ tφω tfixed tfixed′ tup : Tree
  t1 = (n0 ∙ Nil) ∙ Nil
  tε = (n1 ∙ Nil) ∙ Nil
  tε+1 = (n1 ∙ Nil) ∙ (n0 ∙ Nil) ∙ Nil
  tε+ε = (n1 ∙ Nil) ∙ (n1 ∙ Nil) ∙ Nil
  tε₁ = (n1 ∙ t1) ∙ Nil
  tφω = (nω ∙ Nil) ∙ Nil
  tfixed = (n0 ∙ tε) ∙ Nil
  tfixed′ = (n1 ∙ tφω) ∙ Nil
  tup = (n0 ∙ Nil) ∙ (n1 ∙ Nil) ∙ Nil

  -- Terms over the numbers: 1, φ(1, 0), φ(2, 0), φ(1, 0) + 1.
  u1 uε uφ2 uε+1 : Tree
  u1 = (Zero ∙ Nil) ∙ Nil
  uε = (numeral 1 ∙ Nil) ∙ Nil
  uφ2 = (numeral 2 ∙ Nil) ∙ Nil
  uε+1 = (numeral 1 ∙ Nil) ∙ (Zero ∙ Nil) ∙ Nil

  -- Terms over the terms over ε₀: φ(ε₀, 0) and φ(1, 0) = ε₀.
  v1 vε vφε : Tree
  v1 = (t1 ∙ Nil) ∙ Nil
  vε = (tε ∙ Nil) ∙ Nil
  vφε = (tε ∙ Nil) ∙ (t1 ∙ Nil) ∙ Nil

-- ordinals.px

_ : run₂ precedesCode n1 nω ≡ just (truth (precedes n1 nω))
_ = refl

_ : run₂ precedesCode nω n2 ≡ just (truth (precedes nω n2))
_ = refl

_ : run₂ precedesCode nω+1 nωω ≡ just (truth (precedes nω+1 nωω))
_ = refl

_ : run₂ precedesCode nω nω ≡ just (truth (precedes nω nω))
_ = refl

_ : run₁ isOrdinalCode nω+1 ≡ just (truth (isOrdinal nω+1))
_ = refl

_ : run₁ isOrdinalCode (Nil ∙ nω) ≡ just (truth (isOrdinal (Nil ∙ nω)))
_ = refl

_ : run₁ isOrdinalCode (atom "A" ∙ Nil) ≡ just (truth (isOrdinal (atom "A" ∙ Nil)))
_ = refl

-- The numbers.

_ : run₁ isNumberCode (numeral 3) ≡ just (truth (isNumber (numeral 3)))
_ = refl

_ : run₁ isNumberCode (atom "S" ∙ Nil) ≡ just (truth (isNumber (atom "S" ∙ Nil)))
_ = refl

_ : run₂ numberBelowCode (numeral 1) (numeral 3) ≡ just (truth (numberBelow (numeral 1) (numeral 3)))
_ = refl

_ : run₂ numberBelowCode (numeral 3) (numeral 1) ≡ just (truth (numberBelow (numeral 3) (numeral 1)))
_ = refl

-- phi.px over the notations below ε₀: the order of
-- transfinite_induction_up_to_phi_epsilon_zero_zero.

private
  m₁ : Tree → Bool
  m₁ = proj₁ (phiTowerOf (isOrdinal , precedes) 1)

  l₁ : Tree → Tree → Bool
  l₁ = proj₂ (phiTowerOf (isOrdinal , precedes) 1)

_ : run₁ (membership epsilonTower₁) tε+1 ≡ just (truth (m₁ tε+1))
_ = refl

_ : run₁ (membership epsilonTower₁) tε+ε ≡ just (truth (m₁ tε+ε))
_ = refl

_ : run₁ (membership epsilonTower₁) tε₁ ≡ just (truth (m₁ tε₁))
_ = refl

_ : run₁ (membership epsilonTower₁) tfixed ≡ just (truth (m₁ tfixed))
_ = refl

_ : run₁ (membership epsilonTower₁) tfixed′ ≡ just (truth (m₁ tfixed′))
_ = refl

_ : run₁ (membership epsilonTower₁) tup ≡ just (truth (m₁ tup))
_ = refl

_ : run₂ (comparison epsilonTower₁) t1 tε ≡ just (truth (l₁ t1 tε))
_ = refl

_ : run₂ (comparison epsilonTower₁) tε t1 ≡ just (truth (l₁ tε t1))
_ = refl

_ : run₂ (comparison epsilonTower₁) tε+ε tε₁ ≡ just (truth (l₁ tε+ε tε₁))
_ = refl

_ : run₂ (comparison epsilonTower₁) tε₁ tφω ≡ just (truth (l₁ tε₁ tφω))
_ = refl

_ : run₂ (comparison epsilonTower₁) tφω tε+1 ≡ just (truth (l₁ tφω tε+1))
_ = refl

-- phi.px over the numbers: the order of
-- transfinite_induction_up_to_phi_omega_zero.

private
  mω : Tree → Bool
  mω = proj₁ (phiTowerOf (isNumber , numberBelow) 1)

  lω : Tree → Tree → Bool
  lω = proj₂ (phiTowerOf (isNumber , numberBelow) 1)

_ : run₁ (membership omegaTower₁) uε+1 ≡ just (truth (mω uε+1))
_ = refl

_ : run₁ (membership omegaTower₁) ((Zero ∙ uε) ∙ Nil) ≡ just (truth (mω ((Zero ∙ uε) ∙ Nil)))
_ = refl

_ : run₂ (comparison omegaTower₁) uε+1 uφ2 ≡ just (truth (lω uε+1 uφ2))
_ = refl

_ : run₂ (comparison omegaTower₁) uφ2 uε ≡ just (truth (lω uφ2 uε))
_ = refl

-- The tower of height 2 over the notations below ε₀.

private
  m₂ : Tree → Bool
  m₂ = proj₁ (phiTowerOf (isOrdinal , precedes) 2)

  l₂ : Tree → Tree → Bool
  l₂ = proj₂ (phiTowerOf (isOrdinal , precedes) 2)

_ : run₁ (membership epsilonTower₂) vφε ≡ just (truth (m₂ vφε))
_ = refl

_ : run₂ (comparison epsilonTower₂) v1 vε ≡ just (truth (l₂ v1 vε))
_ = refl

_ : run₂ (comparison epsilonTower₂) vε v1 ≡ just (truth (l₂ vε v1))
_ = refl

-- What they answer.

_ : m₁ tε₁ ∷ m₁ tfixed ∷ m₁ tfixed′ ∷ m₁ tup ∷ [] ≡ true ∷ false ∷ false ∷ false ∷ []
_ = refl

_ : l₁ tε+ε tε₁ ∷ l₁ tε₁ tφω ∷ l₁ tφω tε+1 ∷ [] ≡ true ∷ true ∷ false ∷ []
_ = refl

_ : m₂ vφε ∷ l₂ v1 vε ∷ l₂ vε v1 ∷ [] ≡ true ∷ true ∷ false ∷ []
_ = refl

-- epsilon.px: the first rung of the ladder.

private
  mε₁ : Tree → Bool
  mε₁ = proj₁ (epsilonLadder 1)

  lε₁ : Tree → Tree → Bool
  lε₁ = proj₂ (epsilonLadder 1)

  -- ω, ε₀ and ε₀ + 1 over the notations below ε₀; 1 + ε₀, not
  -- descending.
  eω eε eε+1 eup : Tree
  eω = (atom "Base" ∙ n1) ∙ Nil
  eε = Nil ∙ Nil
  eε+1 = Nil ∙ (atom "Base" ∙ Nil) ∙ Nil
  eup = (atom "Base" ∙ Nil) ∙ Nil ∙ Nil

_ : run₁ (membership epsilonLadder₁) eε+1 ≡ just (truth (mε₁ eε+1))
_ = refl

_ : run₁ (membership epsilonLadder₁) eup ≡ just (truth (mε₁ eup))
_ = refl

_ : run₂ (comparison epsilonLadder₁) eω eε ≡ just (truth (lε₁ eω eε))
_ = refl

_ : run₂ (comparison epsilonLadder₁) eε+1 eω ≡ just (truth (lε₁ eε+1 eω))
_ = refl

_ : mε₁ eω ∷ mε₁ eε ∷ mε₁ eε+1 ∷ mε₁ eup ∷ [] ≡ true ∷ true ∷ true ∷ false ∷ []
_ = refl

_ : lε₁ eω eε ∷ lε₁ eε eε+1 ∷ lε₁ eε+1 eω ∷ [] ≡ true ∷ true ∷ false ∷ []
_ = refl

-- sums.px: the sum of the ladder.

_ : run₁ sumInCode (Zero ∙ nω) ≡ just (truth (sumIn epsilonLadderOf (Zero ∙ nω)))
_ = refl

_ : run₁ sumInCode (numeral 1 ∙ eε+1) ≡ just (truth (sumIn epsilonLadderOf (numeral 1 ∙ eε+1)))
_ = refl

_ : run₁ sumInCode (numeral 1 ∙ eup) ≡ just (truth (sumIn epsilonLadderOf (numeral 1 ∙ eup)))
_ = refl

_ : run₂ sumBelowCode (Zero ∙ nω) (numeral 1 ∙ Nil) ≡
    just (truth (sumBelow epsilonLadderOf (Zero ∙ nω) (numeral 1 ∙ Nil)))
_ = refl

_ : run₂ sumBelowCode (numeral 1 ∙ eε) (numeral 1 ∙ eω) ≡
    just (truth (sumBelow epsilonLadderOf (numeral 1 ∙ eε) (numeral 1 ∙ eω)))
_ = refl

_ : run₂ sumBelowCode (numeral 1 ∙ eω) (numeral 1 ∙ eε) ≡
    just (truth (sumBelow epsilonLadderOf (numeral 1 ∙ eω) (numeral 1 ∙ eε)))
_ = refl
