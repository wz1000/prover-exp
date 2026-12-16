# Busy Beaver runtime records

Snapshot of the [BusyBeaverWiki contributors' Champions page](https://wiki.bbchallenge.org/w/index.php?title=Champions&oldid=13003) on 16 December 2026, revision 13003.
See the [live tables](https://wiki.bbchallenge.org/wiki/Champions) for updates and the [PX comparison](COMPRESSED-CLIMB.md#comparison-with-the-records) for the 65-state case.

[Binary](#2-symbols) · [3](#3-symbols) · [4](#4-symbols) · [5](#5-symbols) · [6](#6-symbols) · [7](#7-symbols) · [8](#8-symbols) · [9](#9-symbols) · [10](#10-symbols) · [11+ on the wiki](https://wiki.bbchallenge.org/wiki/Champions/11%2B_Symbols) · [Extensions of ZF](#conditional-results-from-extensions-of-zf) · [Laver tables](#conditional-results-from-laver-tables) · [Transition strings](#transition-strings)

The cases give the number of working states, followed by the alphabet size when it differs from two.
A leading $>$ marks a reported lower bound on runtime. A dash indicates a blank cell in this revision.
For one symbol the maximum is the number of states. For one state it is one step.

**Evidence.** The links and status are those reported by the wiki. “Unchecked” marks an explicit warning about independent verification. Its absence does not establish verification. The last two tables require additional assumptions. $f$ denotes the [fast-growing hierarchy](https://wiki.bbchallenge.org/wiki/Fast-Growing_Hierarchy). Superscripts on functions denote iteration. For exact conventions, including the successor iteration count, use the linked proof for each machine.

Adapted under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The transcription converts mathematical notation to LaTeX, abbreviates credits and evidence, separates transition strings, and omits ellipsis rows. It keeps the source's case order, links and reported claims.

## 2 symbols

| Case | Steps | Machine | Credit | Evidence |
| --- | --- | --- | --- | --- |
| [BB(2)][ref1] | $6$ | [T1](#t1) ([bbch][ref2]) [T2](#t2) ([bbch][ref3]) [T3](#t3) ([bbch][ref4]) [T4](#t4) ([bbch][ref5]) [T5](#t5) ([bbch][ref6]) | [Tibor Radó][ref7] | Simulation |
| [BB(3)][ref8] | $21$ | [T6](#t6) ([bbch][ref9]) | Proof by [Shen Lin][ref10] | Simulation |
| [BB(4)][ref11] | $107$ | [T7](#t7) ([bbch][ref12]) | Allen Brady | Simulation |
| [BB(5)][ref13] | $47\,176\,870$ | [T8](#t8) ([bbch][ref14]) | Heiner Marxen & Jürgen Buntrock, 1989 | Simulation |
| [BB(6)][ref15] | $>10\uparrow\uparrow10\uparrow\uparrow10\uparrow\uparrow8$ | [T9](#t9) ([bbch][ref16]) | mxdys, 2025 | mxdys analysis |
| [BB(7)][ref17] | $>f_{\omega+1}(30)$ | [T10](#t10) ([bbch][ref18]) | Jeff Ketchersid + GPT, 2026-12 (claimed) | [Claude analysis][ref19] · Unchecked |
| [BB(8)][ref20] | $>f_{\omega+1}^{2}(38)>g_{64}$ | [T11](#t11) ([bbch][ref21]) | maxilism, 2026-12 | [Rocq proof][ref22] |
| BB(9) | — | — | — | — |
| BB(10) | — | — | — | — |
| BB(11) | $>f_{\omega+2}^{2}(f_{\omega}(729))$ | [T12](#t12) ([bbch][ref23]) | maxilism, 2026-12 | [Coq proof][ref24] |
| BB(12) | $>f_{\omega+2}^{8}(f_{3}(6))$ | [T13](#t13) ([bbch][ref25]) | maxilism, 2026-12 | [Runtime][ref26] |
| BB(13) | $>f_{\omega+3}(19)$ | [T14](#t14) ([bbch][ref27]) | Jeff Ketchersid, Claude + Gemini, 2026-11 (claimed) | [Claude analysis][ref28] · Unchecked |
| BB(14) | $>f_{\omega+3}^{9}(3)$ | [T15](#t15) ([bbch][ref29]) | maxilism, 2026-12 | [Bound][ref30] · [Verifier][ref31] |
| BB(15) | $>f_{\omega\cdot2}(f_{14}(2))$ | [T16](#t16) ([bbch][ref32]) | maxilism, 2026-12 | [Runtime][ref33] |
| BB(16) | $>f_{\omega\cdot2}(f_{\omega}^{10}(f_{15}(2)))$ | [T17](#t17) ([bbch][ref34]) | maxilism, 2026-12 | [Runtime comparison][ref35] · [Detour proof][ref36] |
| BB(17) | $>f_{\omega\cdot2}(f_{\omega}^{10}(f_{15}(2)))$ | [T18](#t18) ([bbch][ref37]) | maxilism, 2026-12 | [Runtime comparison][ref35] · [Detour proof][ref36] |
| BB(18) | $>f_{\omega\cdot2}^{4}(f_{\omega+13}(11))$ | [T19](#t19) ([bbch][ref38]) | maxilism, 2026-12 | [Runtime][ref39] |
| BB(19) | $>f_{\omega\cdot2}^{5}(f_{5}(2))$ | [T20](#t20) ([bbch][ref40]) | maxilism, 2026-12 | [Reference halting proof][ref41] · [Runtime transfer][ref42] · [Start-state check][ref43] |
| BB(20) | $>f_{\omega^{\omega^{\omega^{2}+1}+1}}(100)$ | [T21](#t21) ([bbch][ref44]) | [hzyhhzy + GPT, 2026-12][ref45] | [Bound][ref46] · [Runtime comparison][ref47] · Unchecked |
| BB(21) | $>f_{\varepsilon_{0}}^{2}(10\uparrow\uparrow10\uparrow\uparrow8)$ | [T22](#t22) ([bbch][ref48]) | [hzyhhzy + GPT, 2026-12][ref45] | [Bound][ref49] · [Construction and halting proof][ref50] · Unchecked |
| BB(22) | — | — | — | — |
| BB(23) | $>f_{\varepsilon_{0}+1}(f_{\varepsilon_{0}}(4))$ | [T23](#t23) ([bbch][ref51]) | maxilism, 2026-12 | [Bound][ref52] · [Verifier][ref53] |
| BB(24) | $>f_{\zeta_{0}}(5)$ | [T24](#t24) ([bbch][ref54]) | [hzyhhzy + GPT, 2026-12][ref45] | Unchecked |
| BB(25) | $>f_{\zeta_{0}}^{2}(3)$ | [T25](#t25) ([bbch][ref55]) | maxilism, 2026-12 | [Bound][ref56] |
| BB(26) | $>f_{\zeta_{0}}^{3}(16)$ | [maxilism GitHub][ref57] | maxilism, 2026-12 | [Bound][ref58] |
| BB(27) | $>f_{\eta_{0}}(5)$ | [hzyhhzy][ref59] | hzyhhzy + GPT, 2026-12 | Unchecked |
| BB(28) | $>f_{\eta_{0}}^{2}(3)$ | [maxilism GitHub][ref60] | maxilism, 2026-12 | [Bound][ref56] |
| BB(29) | $>f_{\eta_{0}}^{3}(60)$ | [maxilism GitHub][ref61] | maxilism, 2026-12 | [Bound][ref62] |
| BB(30) | $>f_{\varphi(4,0)}(5)$ | [hzyhhzy][ref63] | hzyhhzy + GPT, 2026-12 | Unchecked |
| BB(31) | $>f_{\varphi(4,0)}^{2}(3)$ | [maxilism GitHub][ref64] | maxilism, 2026-12 | [Bound][ref56] |
| BB(32) | $>f_{\varphi(4,0)}^{3}(78)$ | [maxilism GitHub][ref65] | maxilism, 2026-12 | [Bound][ref62] |
| BB(33) | $>f_{\varphi(4,0)}^{5}(78)$ | [T26](#t26) | 67, 2026-12 | Unchecked |
| BB(34) | $>f_{\varphi(5,0)}^{2}(3)$ | [LPRSS34_F2][ref66][T27](#t27) | maxilism, 2026-12 | [Bound][ref67] |
| BB(35) | $>f_{\varphi(5,0)}^{3}(150)$ | [LPRSS35_F4][ref66][T28](#t28) | maxilism, 2026-12 | [Bound][ref67] |
| BB(36) | $>f_{\varphi(\omega,0)}^{61}(10^{42})$ | [T29](#t29) | 67, 2026-12 | Unchecked |
| BB(37) | $>f_{\psi_{0}(\Omega\uparrow\uparrow4)}(10)>\mathrm{TREE}(3)$ | [binary_bpss-37][ref68] | [ctpoyo + GPT Astra, 2026-12][ref68] | Unchecked |
| BB(38) | $>f_{\psi_{0}(\Omega_{2})}(f_{\omega^{\omega}}(10))$ | [binary_bpss-38][ref68] | [ctpoyo + GPT Astra, 2026-12][ref68] | Unchecked |
| BB(39) | $>f_{\psi_{0}(\Omega_{2})}^{3}(f_{\zeta_{0}}(10))$ | [binary_bpss-39][ref68] | [ctpoyo + GPT Astra, 2026-12][ref68] | Unchecked |
| BB(40) | $>f_{\psi_{0}(\Omega_{2})}^{3}(f_{\psi_{0}(\Omega\uparrow\uparrow4)}(10))$ | [binary_bpss-40][ref68] | [ctpoyo + GPT Astra, 2026-12][ref68] | Unchecked |
| BB(41) | $>f_{\psi_{0}(\Omega_{2})}^{4}(f_{\omega^{\omega}}(10))$ | [binary_bpss-41][ref68] | [ctpoyo + GPT Astra, 2026-12][ref68] | Unchecked |
| BB(42) | $>f_{\psi_{0}(\Omega_{\omega})}(4)$ | [NAT42][ref68] | [ctpoyo + GPT Astra, 2026-12][ref68] | Unchecked |
| BB(43) | $>f_{\psi_{0}(\Omega_{\omega})}(16)$ | [NAT43][ref68] | [ctpoyo + GPT Astra, 2026-12][ref68] | Unchecked |
| BB(44) | $>f_{\psi_{0}(\Omega_{\omega})}(f_{\psi_{0}(\Omega_{5})}(10))$ | [NAT44][ref68] | [ctpoyo + GPT Astra, 2026-12][ref68] | Unchecked |
| BB(45) | $>f_{\psi_{0}(\Omega_{\omega})}^{2}(16)$ | [NAT45][ref68] | [ctpoyo + GPT Astra, 2026-12][ref68] | Unchecked |
| BB(46) | $>f_{\psi_{0}(\Omega_{\omega})}^{3}(16)$ | [NAT46][ref68] | [ctpoyo + GPT Astra, 2026-12][ref68] | Unchecked |
| BB(47) | $>f_{\psi_{0}(\Omega_{\omega})+1}(f_{\psi_{0}(\Omega_{5})}(10))$ | [NAT47][ref68] | [ctpoyo + GPT Astra, 2026-12][ref68] | Unchecked |
| BB(51) | $>f_{\psi_{0}(\Omega_{\omega})+2}(f_{\psi_{0}(\Omega_{5})}(10))$ | [NAT51][ref68] | [ctpoyo + GPT Astra, 2026-12][ref68] | Unchecked |
| BB(64) | $>f_{\lim(\mathrm{BMS})}(6)$ | [BMS-64-x6][ref69] | hzyhhzy + GPT, 2026-12 (after maxilism’s [BM4 construction][ref70]) | [Bound][ref71] · [Verifier][ref72] · Unchecked |
| BB(65) | $>f_{\lim(\mathrm{BMS})}(7)$ | [BMS-65-x7][ref73] | hzyhhzy + GPT, 2026-12 (after maxilism’s [BM4 construction][ref70]) | [Bound][ref71] · [Verifier][ref72] · Unchecked |
| BB(69) | $>f_{\lim(\mathrm{BMS})}(12)$ | [hzyhhzy][ref74] | hzyhhzy + GPT, 2026-12 | Unchecked |
| BB(70) | $>f_{\lim(\mathrm{BMS})}(14)$ | [hzyhhzy][ref75] | hzyhhzy + GPT, 2026-12 | Unchecked |
| BB(71) | $>f_{\lim(\mathrm{BMS})}(15)$ | [hzyhhzy][ref76] | hzyhhzy + GPT, 2026-12 | Unchecked |
| BB(76) | $>f_{\lim(\mathrm{BMS})}(21)$ | [hzyhhzy][ref77] | hzyhhzy + GPT, 2026-12 | Unchecked |
| BB(77) | $>f_{\lim(\mathrm{BMS})}(23)$ | [hzyhhzy][ref78] | hzyhhzy + GPT, 2026-12 | Unchecked |
| BB(79) | $>f_{\lim(\mathrm{BMS})}(230)$ | [hzyhhzy][ref79] | hzyhhzy + GPT, 2026-12 | Unchecked |
| BB(81) | $>f_{\lim(\mathrm{BMS})}(3100)$ | [hzyhhzy][ref80] | hzyhhzy + GPT, 2026-12 | Unchecked |
| BB(83) | $>f_{\lim(\mathrm{BMS})}(46000)$ | [hzyhhzy][ref81] | hzyhhzy + GPT, 2026-12 | Unchecked |
| BB(85) | $>f_{\lim(\mathrm{BMS})}(10^{15})$ | [hzyhhzy][ref82] | hzyhhzy + GPT, 2026-12 | Unchecked |
| BB(87) | $>f_{\lim(\mathrm{BMS})}(10^{600})$ | [hzyhhzy][ref83] | hzyhhzy + GPT, 2026-12 | Unchecked |
| BB(141) | $>f_{\lim(\mathrm{BMS})+1}(13)$ | [Adaptive-1Y-141][ref84] | maxilism, 2026-12 | [Proof + checks][ref85] |
| BB(208) | $>f_{\mathrm{PTO}(Z_{\omega})+1}(255)$ | [Free-return-208][ref86] | hzyhhzy + GPT Astra, 2026-12 | [Proof][ref87] · [Fundamental sequences][ref88] · [Verifier][ref89] · Unchecked |
| BB(334) | $>W_{\mathrm{CC}_{\omega}}^{16}(2)>D^{5}(99)$ | [CCW-334][ref90] | maxilism, 2026-12 | [Proof + checks][ref91] ($\mathrm{CC}_{\omega}$, ZFC) |
| BB(993) | $>f_{\mathrm{PTO}(\mathrm{ZFC})}(2\uparrow\uparrow\uparrow5)$ | — | [67, 2026-12][ref92] | Unchecked |

## 3 symbols

| Case | Steps | Machine | Credit | Evidence |
| --- | --- | --- | --- | --- |
| [BB(2,3)][ref93] | $38$ | [T30](#t30) ([bbch][ref94]) | Allen Brady, 1988 | Simulation |
| [BB(3,3)][ref95] | $>10^{17}$ | [T31](#t31) ([bbch][ref96]) | Terry & Shawn Ligocki, 2007 | [Pascal Michel][ref97] |
| [BB(4,3)][ref98] | $>10\uparrow^{4}10\uparrow^{4}4$ | [T32](#t32) ([bbch][ref99]) | roromachine14, 2026-12 | [Rocq proof][ref100] |
| BB(5,3) | $>f_{\omega}^{5}(2\uparrow^{7}7)$ | [T33](#t33) ([bbch][ref101]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref102] | Unchecked |
| BB(6,3) | $>f_{\omega+1}(10\uparrow\uparrow\uparrow5)>g_{64}$ | [T34](#t34) ([bbch][ref103]) | [roromachine14, 2026-11][ref104] | Unchecked |
| BB(7,3) | $>f_{\omega+2}(16)$ | [T35](#t35) ([bbch][ref105]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(8,3) | $>f_{\omega\cdot2+1}(16)$ | [T36](#t36) ([bbch][ref107]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(9,3) | $>f_{\omega^{2}}(f_{4}(119))$ | [T37](#t37) ([bbch][ref108]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(10,3) | $>f_{\omega^{2}}(f_{\omega}(119))$ | [T38](#t38) ([bbch][ref109]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(13,3) | $>f_{\omega^{2}}(f_{\omega\cdot2}(17))$ | [T39](#t39) ([bbch][ref110]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(24,3) | $>f_{\varphi(\omega,0)}^{2}(6)$ | [T40](#t40) ([bbch][ref111]) | maxilism, 2026-12 | [Lean 4 cert][ref112] · [Proof][ref113] |
| BB(52,3) | $>f_{\lim(\mathrm{BMS})}(7)$ | [BM4-52x3-x7][ref114] | maxilism, 2026-12 | [Proof][ref115] · [Verification][ref116] |
| BB(53,3) | $>f_{\lim(\mathrm{BMS})}(13)$ | [BM4-53x3-x13][ref117] | maxilism, 2026-12 | [Proof][ref115] · [Verification][ref116] |
| BB(109,3) | $>f_{\lim(\mathrm{BMS})+1}(5)$ | [Adaptive-1Y-109x3][ref118] | maxilism, 2026-12 | [Proof + checks][ref85] |

## 4 symbols

| Case | Steps | Machine | Credit | Evidence |
| --- | --- | --- | --- | --- |
| [BB(2,4)][ref119] | $3\,932\,964$ | [T41](#t41) ([bbch][ref120]) | Terry & Shawn Ligocki, 2005 | Pascal Michel, Heiner Marxen, Allen Brady |
| [BB(3,4)][ref121] | $>f_{\omega}^{2}(23)$ | [T42](#t42) ([bbch][ref122]) | [Pavel Kropitz, 2026-12][ref123] | Unchecked |
| [BB(4,4)][ref124] | $>f_{\omega+1}(2\uparrow^{17}3)>g_{64}$ | [T43](#t43) ([bbch][ref125]) | [roromachine14, 2026-11][ref126] | Unchecked |
| BB(5,4) | $>f_{\omega\cdot2}(f_{\omega+1}(f_{\omega}(8)))$ | [T44](#t44) ([bbch][ref127]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(6,4) | $>f_{\omega\cdot2}^{4}(12)$ | [T45](#t45) ([bbch][ref128]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref102] | Unchecked |
| BB(7,4) | $>f_{\omega^{2}+1}^{2}(f_{\omega^{2}}(241))$ | [T46](#t46) ([bbch][ref129]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(8,4) | $>f_{\varepsilon_{0}}(10)$ | [T47](#t47) ([bbch][ref130]) | [roromachine14, 2026-12][ref131] | Unchecked |
| BB(9,4) | $>f_{\varepsilon_{0}}^{2}(f_{\omega^{\omega^{\omega}}}(10))$ | [T48](#t48) ([bbch][ref132]) | [roromachine14, 2026-12][ref131] | Unchecked |
| BB(10,4) | $>f_{\varepsilon_{0}}^{4}(f_{\omega^{\omega^{\omega}}}(10))$ | [T49](#t49) ([bbch][ref133]) | [roromachine14, 2026-12][ref131] | Unchecked |
| BB(11,4) | $>f_{\varepsilon_{0}+1}(f_{\omega^{\omega^{\omega}}}(10))$ | [T50](#t50) ([bbch][ref134]) | [roromachine14, 2026-12][ref131] | Unchecked |
| BB(12,4) | $>f_{\varepsilon_{0}+1}(f_{\varepsilon_{0}}(f_{\omega^{\omega^{\omega}}}(10)))$ | [T51](#t51) ([bbch][ref135]) | [roromachine14, 2026-12][ref131] | Unchecked |
| BB(13,4) | $>f_{\varepsilon_{0}+1}^{3}(f_{\varepsilon_{0}}^{7}(10))$ | [T52](#t52) ([bbch][ref136]) | [roromachine14, 2026-12][ref131] | Unchecked |
| BB(14,4) | $>f_{\varepsilon_{0}+2}^{3}(8)$ | [T53](#t53) ([bbch][ref137]) | [roromachine14, 2026-12][ref131] | Unchecked |
| BB(15,4) | $>f_{\varepsilon_{0}+2}^{4}(8)$ | [T54](#t54) ([bbch][ref138]) | [roromachine14, 2026-12][ref131] | Unchecked |
| BB(16,4) | $>f_{\varepsilon_{0}+3}(2049)$ | [T55](#t55) ([bbch][ref139]) | [roromachine14, 2026-12][ref131] | Unchecked |
| BB(20,4) | $>f_{\psi_{0}(\Omega_{2})}(8)>\mathrm{TREE}(3)$ | [T56](#t56) ([bbch][ref140]) | [Loader3229][ref141], 2026-12 | Unchecked |
| BB(37,4) | $>f_{\psi_{0}(\Omega_{3})}(3)$ | Discord | [roromachine14 + Gemini, 2026-12][ref142] | Unchecked |
| BB(38,4) | $>f_{\psi_{0}(\Omega_{3})}(4)$ | Discord | [roromachine14 + Gemini, 2026-12][ref142] | Unchecked |
| BB(39,4) | $>f_{\psi_{0}(\Omega_{3})}(5)$ | Discord | [roromachine14 + Gemini, 2026-12][ref142] | Unchecked |
| BB(40,4) | $>f_{\psi_{0}(\Omega_{3})}(6)$ | Discord | [roromachine14 + Gemini, 2026-12][ref142] | Unchecked |
| BB(91,4) | $>f_{\lim(\mathrm{BMS})+1}(6)$ | [Adaptive-1Y-91x4][ref143] | maxilism, 2026-12 | [Proof + checks][ref85] |

## 5 symbols

| Case | Steps | Machine | Credit | Evidence |
| --- | --- | --- | --- | --- |
| [BB(2,5)][ref144] | $>10^{10^{10^{3\,314\,360}}}$ | [T57](#t57) ([bbch][ref145]) | Daniel Yuan, 2024 | [mxdys in Rocq][ref146] |
| [BB(3,5)][ref147] | $>f_{\omega+1}(f_{\omega}(5))>g_{64}$ | [T58](#t58) ([bbch][ref148]) | [ctpoyo + GPT 6.2 Astra, 2026-12][ref149] | Unchecked |
| BB(4,5) | $>f_{\omega+6}(14)$ | [T59](#t59) ([bbch][ref150]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(5,5) | $>f_{\omega^{2}}^{2}(16)$ | [T60](#t60) ([bbch][ref151]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(6,5) | $>f_{\varphi(\omega,0)}(13)$ | [T61](#t61) ([bbch][ref152]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(7,5) | $>f_{\varphi(\omega,0)+3}(f_{\varphi(\omega,0)+2}(4))$ | [T62](#t62) ([bbch][ref153]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(8,5) | $>f_{\varphi(\omega,0)+3}^{2}(2)$ | [T63](#t63) ([bbch][ref154]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(9,5) | $>f_{\varphi(\omega,0)+3}^{2}(6)$ | [T64](#t64) ([bbch][ref155]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(14,5) | $>f_{\psi_{0}(\Omega_{2})}(13)>\mathrm{TREE}(3)$ | [T65](#t65) ([bbch][ref156]) | [Loader3229][ref141], 2026-12 | Unchecked |
| BB(15,5) | $>f_{\psi_{0}(\Omega_{2})}(22)$ | [T66](#t66) ([bbch][ref157]) | [Loader3229][ref141], 2026-12 | Unchecked |
| BB(18,5) | $>f_{\psi_{0}(\Omega_{2})+1}(f_{\psi_{0}(\Omega_{2})}(5))$ | [T67](#t67) ([bbch][ref158]) | [ctpoyo + GPT Astra, 2026-12][ref68] | Unchecked |
| BB(19,5) | $>f_{\psi_{0}(\Omega_{2})+2}(f_{\psi_{0}(\Omega_{2})}(5))$ | [T68](#t68) ([bbch][ref159]) | [ctpoyo + GPT Astra, 2026-12][ref68] | Unchecked |

## 6 symbols

| Case | Steps | Machine | Credit | Evidence |
| --- | --- | --- | --- | --- |
| [BB(2,6)][ref160] | $>10\uparrow\uparrow10\uparrow\uparrow10^{10^{115}}$ | [T69](#t69) ([bbch][ref161]) | Pavel Kropitz, 2023 | [Shawn Ligocki][ref162] |
| BB(3,6) | $>f_{\omega+2}(2\uparrow\uparrow65537)$ | [T70](#t70) ([bbch][ref163]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(4,6) | $>f_{\omega^{2}}^{2}(f_{\omega\cdot2}(36))$ | [T71](#t71) ([bbch][ref164]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(5,6) | $>f_{\varphi(\omega,0)}^{2}(14)$ | [T72](#t72) ([bbch][ref165]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(6,6) | $>f_{\varphi(\omega,0)+2}^{8}(2)$ | [T73](#t73) ([bbch][ref166]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(7,6) | $>f_{\varphi(\omega,0)+\omega+1}(148)$ | [T74](#t74) ([bbch][ref167]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(8,6) | $>f_{\varphi(\omega,0)+\omega+2}^{2}(143)$ | [T75](#t75) ([bbch][ref168]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(9,6) | $>f_{\varphi(\omega,0)+\omega+4}(143)$ | [T76](#t76) ([bbch][ref169]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(10,6) | $>f_{\varphi(\omega,0)+\omega+5}(143)$ | [T77](#t77) ([bbch][ref170]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(22,6) | $>f_{\psi_{0}(\Omega_{\omega})}(f_{\omega^{\omega}}(4))$ | [T78](#t78) ([bbch][ref171]) | [ctpoyo + GPT Astra, 2026-12][ref68] | Unchecked |

## 7 symbols

| Case | Steps | Machine | Credit | Evidence |
| --- | --- | --- | --- | --- |
| [BB(2,7)][ref172] | $>10\uparrow\uparrow\uparrow10\uparrow\uparrow30$ | [T79](#t79) ([bbch][ref173]) | [mineralli, 2026-11][ref174] | Unchecked |
| BB(3,7) | $>f_{\omega+2}^{5}(f_{\omega}^{3}(124))$ | [T80](#t80) ([bbch][ref175]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(4,7) | $>f_{\omega^{2}+1}^{5}(f_{\omega\cdot5}(8))$ | [T81](#t81) ([bbch][ref176]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(5,7) | $>f_{\varphi(\omega,0)+2}(f_{\varphi(\omega,0)}(4))$ | [T82](#t82) ([bbch][ref177]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(6,7) | $>f_{\varphi(\omega,0)+\omega+3}(10)$ | [T83](#t83) ([bbch][ref178]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(7,7) | $>f_{\varphi(\omega,0)+\omega^{2}+2}(10^{10})$ | [T84](#t84) ([bbch][ref179]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(8,7) | $>f_{\varphi(\omega,0)+\omega^{2}+\omega\cdot2}(7)$ | [T85](#t85) ([bbch][ref180]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(20,7) | $>f_{\psi_{0}(\Omega_{\omega})}(f_{\omega^{\omega}}(4))$ | [T86](#t86) ([bbch][ref181]) | [ctpoyo + GPT Astra, 2026-12][ref68] | Unchecked |
| BB(25,7) | $>f_{\psi_{0}(\Omega_{\omega^{2}})}(f_{\omega^{\omega}}(4))$ | [T87](#t87) ([bbch][ref182]) | [ctpoyo + GPT Astra, 2026-12][ref68] | Unchecked |

## 8 symbols

| Case | Steps | Machine | Credit | Evidence |
| --- | --- | --- | --- | --- |
| [BB(2,8)][ref183] | $>f_{\omega}(2\uparrow^{5}4)$ | [T88](#t88) ([bbch][ref184]) | [ctpoyo + GPT Astra, 2026-12][ref68] | Unchecked |
| BB(3,8) | $>f_{\omega+3}(f_{\omega+1}(32))$ | [T89](#t89) ([bbch][ref185]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(4,8) | $>f_{\omega^{2}+2}(f_{\omega\cdot11}(20))$ | [T90](#t90) ([bbch][ref186]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(5,8) | $>f_{\varphi(\omega,0)+3}(f_{\varphi(\omega,0)}(4))$ | [T91](#t91) ([bbch][ref187]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(6,8) | $>f_{\varphi(\omega,0)+\omega^{2}}(143)$ | [T92](#t92) ([bbch][ref188]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(7,8) | $>f_{\varphi(\omega,0)+\omega^{2}+\omega+2}(6)$ | [T93](#t93) ([bbch][ref189]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(8,8) | $>f_{\varphi(\omega,0)+\omega^{2}\cdot2}(3)$ | [T94](#t94) ([bbch][ref190]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |

## 9 symbols

| Case | Steps | Machine | Credit | Evidence |
| --- | --- | --- | --- | --- |
| BB(2,9) | $>f_{\omega+1}(3\uparrow^{4}3)>g_{64}$ | [T95](#t95) ([bbch][ref191]) | [ctpoyo + GPT Astra, 2026-12][ref68] | Unchecked |
| BB(3,9) | $>f_{\omega+4}(7)$ | [T96](#t96) ([bbch][ref192]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(4,9) | $>f_{\omega^{2}+2}^{18}(f_{\omega^{2}+1}(f_{\omega\cdot9}(22)))$ | [T97](#t97) ([bbch][ref193]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(5,9) | — | — | — | — |
| BB(6,9) | $>f_{\varphi(\omega,0)+\omega^{2}}^{2}(10)$ | [T98](#t98) ([bbch][ref194]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(7,9) | — | — | — | — |
| BB(8,9) | $>f_{\varphi(\omega,0)+\omega^{2}\cdot2}(3)$ | [T99](#t99) ([bbch][ref195]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(9,9) | $>f_{\varphi(\omega,0)+\omega^{2}\cdot2}(K-2)$ | [T100](#t100) ([bbch][ref196]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(10,9) | $>f_{\varphi(\omega,0)+\omega^{2}\cdot2}^{2}(M_{2}(2)-1)$ | [T101](#t101) ([bbch][ref197]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(11,9) | — | — | — | — |
| BB(12,9) | $???$ | [T102](#t102) ([bbch][ref198]) | [Loader3229][ref141], 2026-12, after Mira-Cult’s Z2 unary halter | Unchecked |
| BB(17,9) | $>f_{\psi_{0}(\Omega_{\omega})}(22)$ | [T103](#t103) ([bbch][ref199]) | [Loader3229][ref141], 2026-12 | Unchecked |

## 10 symbols

| Case | Steps | Machine | Credit | Evidence |
| --- | --- | --- | --- | --- |
| BB(2,10) | $>f_{\omega+1}^{2}(3\uparrow^{4}3)$ | [T104](#t104) ([bbch][ref200]) | [ctpoyo + GPT 6.3 Astra, 2026-12][ref106] | Unchecked |
| BB(10,10) | $???$ | [T105](#t105) ([bbch][ref201]) | [Loader3229][ref141], 2026-12, after Mira-Cult’s Z2 unary halter | Unchecked |

## Conditional results from extensions of ZF

| Case | Steps | Machine | Credit and assumption |
| --- | --- | --- | --- |
| BB(358) | $>D_{\mathrm{ZFC}}^{2\uparrow\uparrow(2^{2^{44}})}(0)$ | [ZFC-CDAG-358][ref202] | [maxilism, 2026-12][ref203] (1-Con(ZFC)) |
| BB(613) | $>D_{ZF(j)+Reinhardt}^{2^{65536}}(0)$ | [Reinhardt-613][ref204] | [maxilism, 2026-12][ref205] (1-Con(ZF(j)+Reinhardt), no DC) |
| BB(840) | $>D_{ZF+Berkeley}^{2^{65536}}(0)$ | [Berkeley-840][ref206] | [maxilism, 2026-12][ref207] (1-Con(ZF+Berkeley)) |
| BB(874) | $>D_{ZF+LCB}^{2^{65536}}(0)$ | [LCB-874][ref208] | [maxilism, 2026-12][ref209] (1-Con(ZF+LCB)) |
| BB(919) | $>D_{ZF+limit HLCB}^{2^{65536}}(0)$ | [HLCB-919][ref210] | [maxilism, 2026-12][ref211] (1-Con(ZF+limit HLCB)) |
| BB(1216) | $>f_{\mathrm{PTO}(ZF+Berkeley)}(2\uparrow\uparrow\uparrow5)$ | — | [67, 2026-12][ref92] |
| BB(1391) | $>f_{\mathrm{PTO}(ZF+LCB)}^{f_{\mathrm{PTO}(ZF+LCB)}(2\uparrow\uparrow\uparrow5)}(2\uparrow\uparrow\uparrow5)$ | — | [67, 2026-12][ref92] |
| BB(1435) | $>f_{\mathrm{PTO}(ZF+limitHLCB)}(2\uparrow\uparrow\uparrow5)$ | — | [67, 2026-12][ref212] |

## Conditional results from Laver tables

| Case | Steps | Extra axiom | Machine | Credit |
| --- | --- | --- | --- | --- |
| BB(24) | $>2^{2^{q(5)}}>f_{\lim(\mathrm{BMS})+\omega+1}(3)$ | 4-huge | [T106](#t106) ([bbch][ref213]) | [Adam P. Goucher + GPT Astra, 2026-12][ref214] |
| BB(26) | $>q_{17}(5)>q(q(q(16)))$ | 7-huge | [hzyhhzy][ref215] | hzyhhzy + GPT Astra, 2026-12 |
| BB(27) | $>q^{5}(5)$ | 8-huge | [Laver-27][ref216] | [hzyhhzy + GPT Astra, 2026-12][ref217] |
| BB(29) | $>q^{13}(5)$ | 16-huge | [Laver-29][ref218] | [hzyhhzy + GPT Astra, 2026-12][ref217] |
| BB(30) | $>q^{29}(5)$ | 32-huge | [Laver-30][ref219] | [hzyhhzy + GPT Astra, 2026-12][ref217] |
| BB(34) | $>q^{125}(5)$ | 128-huge | [Laver-34][ref220] | [hzyhhzy + GPT Astra, 2026-12][ref221] |
| BB(37) | $>q^{(2^{2^{q(5)-1}-1}-3)}(5)>q^{q(5)}(5)$ | n-huge | [Laver-37][ref222] | [hzyhhzy + GPT Astra, 2026-12][ref223] |
| BB(15,3) | $>q(5)$ | 4-huge | [T107](#t107) ([bbch][ref224]) | [hzyhhzy + GPT Astra, 2026-12][ref225] |
| BB(10,4) | $>q(5)$ | 4-huge | [T108](#t108) ([bbch][ref226]) | [hzyhhzy + GPT Astra, 2026-12][ref227] |
| BB(88) | $>F_{1}(2)+2>f_{\varepsilon_{\Lambda+1}}(6)$ | I2 | [LTY-88][ref228] | [maxilism, 2026-12][ref229] |
| BB(35,3) | $>F_{1}(2)^{3}/4>f_{\varepsilon_{\Lambda+1}}(6)$ | I2 | [LTY-35x3][ref230] | [maxilism, 2026-12][ref231] |
| BB(27,4) | $>F_{1}(2)^{3}/4>f_{\varepsilon_{\Lambda+1}}(6)$ | I2 | [LTY-27x4][ref232] | [maxilism, 2026-12][ref231] |
| BB(20,5) | $>F_{1}(2)^{3}/4>f_{\varepsilon_{\Lambda+1}}(6)$ | I2 | [T109](#t109) ([bbch][ref233]) | [maxilism, 2026-12][ref234] |

## Transition strings

These are the encodings included directly in the source tables. The remaining entries link out to machine files or announcements when available.

### T1

BB(2) · `1RB1LB_1LA1RZ`

### T2

BB(2) · `1RB0LB_1LA1RZ`

### T3

BB(2) · `1RB1RZ_1LB1LA`

### T4

BB(2) · `1RB1RZ_0LB1LA`

### T5

BB(2) · `0RB1RZ_1LA1RB`

### T6

BB(3) · `1RB1RZ_1LB0RC_1LC1LA`

### T7

BB(4) · `1RB1LB_1LA0LC_1RZ1LD_1RD0RA`

### T8

BB(5) · `<a href="/wiki/1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA" class="mw-redirect" title="1RB1LC 1RC1RB 1RD0LE 1LA1LD 1RZ0LA">1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA</a>`

### T9

BB(6) · `<a href="/wiki/1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE" title="1RB1RA 1RC1RZ 1LD0RF 1RA0LE 0LD1RC 1RA0RE">1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE</a>`

### T10

BB(7) · `1RB1RG_1RC0LB_1LD1LB_1RE0LC_1RZ0RF_0RG1RD_1RA1RF`

### T11

BB(8) · `1RB1RG_1RC0LB_1LD1LB_1RE0LC_1RB0RF_0RG1RH_1RA1RF_1RE1RZ`

### T12

BB(11) · `1LE1LB_1RC0LA_1LA1RJ_1RB1RH_1LF1LE_1RG0LE_1RD1RG_0LI1LF_0RC1LI_1RK0RG_1RZ0LB`

### T13

BB(12) · `1RG0LH_1RI1RC_0LD1LA_0RE1LD_1RZ1RF_0LL0RG_1RB1RG_1LA1LH_1RK0LJ_1RL1LI_0LL0RD_0LH1LK`

### T14

BB(13) · `1RB1RA_1RI1RC_0LD1LG_0RE1LD_0LM1RF_1RG0RA_1RA0LH_1LG1LH_1RE0LJ_1LH1LI_1RZ0LL_0LM1LK_0LG1LL`

### T15

BB(14) · `0RB1RZ_1LC0RG_1LD0LD_0LE0LK_1LF1LE_1RG0LE_1RH1RG_1RL1RI_0LJ1LF_0RK1LJ_0LD1RB_1RM0LN_1RA0LE_1RD1LL`

### T16

BB(15) · `1LG1LA_0LI1RC_0LD1LG_0RK1LD_0RM1RL_1RB1RF_1LH0LA_1RF1LE_1LJ1LI_0LK1RI_1RL1RE_0RL0RF_0LG0RN_1LM1RO_1RZ1RM`

### T17

BB(16) · `0LI1RC_1LG1LB_0LD1LG_0RE1LD_0RP1RL_1RA1RF_1LH0LB_1RF0RN_1LJ1LI_0LK1RI_1RL1RE_0RL0RF_0LG0RN_1RZ1RO_1RB1RM_0LB0RO`

### T18

BB(17) · `0LI1RC_1LG1LB_0LD1LG_0RE1LD_0RP1RL_1RA1RF_1LH0LB_1RF0RN_1LJ1LI_0LK1RI_1RL1RE_0RL0RF_0LG0RN_1RZ1RO_0LQ1RM_0LQ0RO_0LC1LQ`

### T19

BB(18) · `0RB1LE_1RC1RB_0RD1LB_1LE1LG_0RF1RM_0LG1RF_0LJ1LH_0LH0LI_1LA1LI_1RE0LK_1RZ1LL_1RH1LJ_1RO0RN_1RM1RN_1RL1LP_0RM0LQ_0RE1LR_0RR1LP`

### T20

BB(19) · `0LP1RN_1RC1RN_1RD1RC_0LE1RQ_1LF1LE_0LG1RE_1RQ1RI_0RH0RC_0RJ1RH_1RZ0RK_1LS1RL_1RK1RJ_1LP1LM_0LO0RO_0LQ1RA_1LB0LM_0LR1LP_0RI1LR_0LS0LB`

### T21

BB(20) · `0LR1RT_1LQ1RR_0RN0LI_0RF1LG_0LH0LI_0RJ1RK_1LD0LD_1LL0LL_0LM1LE_1RZ0RN_1LO0RR_1LP1LH_0LQ0LP_1RS0RS_0LQ1RF_1RO1LM_0RD1RC_1RB0RB_1LT1RN_0LL1RA`

### T22

BB(21) · `1LB1RZ_1RC0RC_1LD1RB_0RE1RF_0RG1LH_0LI0LJ_0RK1RL_1LE0LE_1LA0LM_0LN1LF_0LD0RO_0RO0RB_0LB1RP_0LG0LQ_1RR0RR_0LS1RM_1RT1LN_1LP1RO_1LQ1LU_0LG1RG_1LS0LS`

### T23

BB(23) · `1RB1LG_0LC1LH_0LE1RD_1RC0RC_0LN1LF_1LR0LG_1LA0LA_0RJ0RI_0RW1RH_1RK0RK_1RL1RJ_1LM1RW_1RQ1LE_0LO0LS_1RZ0LP_0LQ0LL_0LF1LN_1RO1RD_1LT0LT_1RU1LS_0RK1LV_0RG1LU_1RQ0RL`

### T24

BB(24) · `1RR1LC_1LJ0LK_1LA1LQ_1LM1LO_0RT0RN_1RN1RL_0LC1RD_0LS0LP_1RU1RT_0RL0RW_1RB1LB_1LM0RF_0LE1LD_0LP1RF_0RR0LD_0LB1LH_1LB0LC_1LV1RE_1RZ0LB_1LQ0RI_1RG1RI_1RW1RX_1RG1RV_1RI0RV`

### T25

BB(25) · `1RB1LH_0RC1RI_0RD0RU_1LE0RN_1LF1LS_1LG0RJ_1LQ0LH_1LA1LG_0RF0RM_1RK1RF_1RL1RJ_0LH1RS_0LO1RN_1RM1RD_0LQ1LP_0LT0LO_1LC0LR_1RQ1LQ_1LE1LW_0LY0LQ_1RL1RV_1RU1RX_0RB0LS_1RJ0RV_1RW0RZ`

### T26

BB(33) · `1RB1RF_1LC1RA_0LL1LD_0LE0LT_1RF0LY_1RG0RA_1RI0RH_1LG1RG_0LJ0LN_1RL0LK_1LT1 LJ_0LI1RM_1RL1RX_1LS1LO_1LN1LP_1LQ0LO_1LR1Lb_1LS1LQ_0RA1LM_0RU1LK_0RG1RV_0 RW0RU_0Rf0RG_0LC0RM_1La1LE_1LS1LY_1Lc0LQ_1Ld1Le_1LS1Lc_1LY0Lc_1LC0Rg_1LX0R h_1Lg0LZ`

### T27

BB(34) · `1RB1LH_0RC1RI_0RD0RU_1LE0RN_1LF1LS_1LG0RJ_1LQ0LH_1LA1LG_0RF0RM_1RK1RF_1RL1RJ_0LH1RS_0LO1RN_1RM1RD_0LQ1LP_0LT0LO_1LC0LR_1RQ1LQ_1LE1LW_0Li0LQ_1RL1RV_1RU1RX_0RB0LS_1RY0RV_1Ra1Rb_1RL1RY_1Rc0RY_1Rd1Re_1RL1Rc_1Rf0Rc_1Rg1Rh_1RL1Rf_1RJ0Rf_1RW0RZ`

### T28

BB(35) · `1RB1RF_1LC1RA_0LL1LD_0LE0LT_1RF0LY_1RG0RA_1RI0RH_1LG1RG_0LJ0LN_1RL0LK_1LT1LJ_0LI1RM_1RL1RX_1LS1LO_1LN1LP_1LQ0LO_1LR1Lb_1LS1LQ_0RA1LM_0RU1LK_0RG1RV_0RW0RU_0Ri0RG_0LC0RM_1La1LE_1LS1LY_1Lc0LQ_1Ld1Le_1LS1Lc_1Lf0Lc_1Lg1Lh_1LS1Lf_1LY0Lf_1LC0Rj_1LX0LZ`

### T29

BB(36) · `1RB1LS_0LC1RC_1LF1RD_1LE1Ri_0LG0LF_0LD0LE_0LH0LG_0LI1LM_0RJ1LH_1RK0RL_0RJ0 RJ_0RA0RR_1RN1LH_0RO1RO_1LP1RN_0LX1LQ_1Rh0LH_1Re1LL_0LT1Re_1RU1LP_1RV1Rh_0 LX1RW_1RV1RV_0Rd0LY_0La1La_1Rb1LY_0LT0Rc_1RS1Rd_0Rc1Rc_1Rg0Rf_1Re1Le_0LQ1L X_0RU1RU_1LF1Rj_1LE1Rk_1LF0LZ`

### T30

BB(2,3) · `1RB2LB1RZ_2LA2RB1LB`

### T31

BB(3,3) · `<a href="/wiki/0RB2LA1RA_1LA2RB1RC_1RZ1LB1LC" class="mw-redirect" title="0RB2LA1RA 1LA2RB1RC 1RZ1LB1LC">0RB2LA1RA_1LA2RB1RC_1RZ1LB1LC</a>`

### T32

BB(4,3) · `1RB1RC2RA_2LC0LD0RC_1RA0LD1RZ_1LC1LB0RA`

### T33

BB(5,3) · `1RE2LE1RZ_2RB0LD1RC_2LB1LE1RC_0LB2LD1RD_2LC0LA2LE`

### T34

BB(6,3) · `1RB2RC2RE_2LC2RB2LF_1LD1RC2RC_2LD1LD1LA_2LD1RE0RE_1RZ0LA1LB`

### T35

BB(7,3) · `1LE1LA1LG_2RB0LD1RC_2LB1RF1RC_0LB2LD1RD_0LC2LE2LE_0LA2LG0LE_1RZ0LG2LA`

### T36

BB(8,3) · `2LE2LH2RA_1LD2RG2LB_0RG1RC2RA_1LH1RD0LG_0LB1LE1LF_1RB1RZ1LE_0LF1LH2RG_0RC2LH1LB`

### T37

BB(9,3) · `1RC1RA0LG_2LE2LH2RB_0RI1RC2RB_1LA2RG2LD_0LD1LE1LF_0RA2LI1LE_0LF1LH2RG_1LA2LH1LD_2RD0LF1RZ`

### T38

BB(10,3) · `2RJ2LI1LE_2LE2LH2RB_0RC1RC2RB_1RC1RD0LG_0LF1LE1LA_1LD2RG2LF_0LA1LH2RG_0RB2LH1LF_2RF0LA1RZ_2RE2RJ1RI`

### T39

BB(13,3) · `2LF2LH2RA_1LD2RG2LB_0RC1RC2RA_0RC1RD0LG_0LF1LE1LE_1RD1LG1LI_0LE1LH2RG_1RA2LH1LB_---1RJ1LE_2RA1RJ2RK_0LM1LL2LL_0RJ0LM2LE_1RZ1LL1LL`

### T40

BB(24,3) · `1RB2RB0LR_0RC0RD1RE_2LB1RC1LB_1RL2LW2RC_1RW1RN1RF_1RG1RF0RK_2LH0LI0LI_2LJ2RI1LP_2RG0LH2LJ_0LA1LM1LG_1RD1RK1RK_1RG1RQ2RL_0LP2RE2RE_0RE1RE0LO_2LE1LO1LJ_0RQ1RH2RS_0RL1RL1LX_1RA2RA0RB_0LS1LS1LT_0LU1LT1LT_0LO1RV0RZ_0LW2LQ1LS_0RU0RN0RU_0LX1LX1RU`

### T41

BB(2,4) · `<a href="/wiki/1RB2LA1RA1RA_1LB1LA3RB1RZ" title="1RB2LA1RA1RA 1LB1LA3RB1RZ">1RB2LA1RA1RA_1LB1LA3RB1RZ</a>`

### T42

BB(3,4) · `1RB2RC1RC1RZ_2LC1LA3RB0RC_3LA2LB0RA0LB`

### T43

BB(4,4) · `1RB3RA2LB1LA_1RC3RC1RB2LA_2LD3RC1LB0RD_1RA3LD1RZ3LD`

### T44

BB(5,4) · `2LC1RZ1RA3LC_0LE2LB1RB3RC_1RC0LB3LD3RA_3RE2LD0LD1LC_2RE0LB1RA2LD`

### T45

BB(6,4) · `1LD3LE1RZ1RA_2LF0RA1RB3LF_0LF2LC1RC1RD_1RD2RA3LC3RA_3RF2LE0LE3LE_2RF0LC1RB2LE`

### T46

BB(7,4) · `1LB2LA3LD1RG_2LF1LD1RB3LF_0LF2LC1RC1RD_1RD1LA3LC3LE_3RF0LE0LE3RE_2RF0LC1RB2LE_0LD1RG2RD1RZ`

### T47

BB(8,4) · `2LH3RA3LE1RA_0RF2RC2RC2LB_3RG3RC1LD1RC_3RF3LD3LB1LD_1LC3LE2RF1LE_1RZ0RC1LH2RA_0LD3LA3LE3RG_1RC0LB0LD2LH`

### T48

BB(9,4) · `1RG3LA2RE1LA_0RE2RC2RC2LB_3RG3RC1LD1RC_3RE3LD3LB1LD_2LI0RC3RC2RF_2LH3RF3LA1RF_0LD1RI3LA3RG_1RZ0LB0LD2LH_2LH0RG1RI1LI`

### T49

BB(10,4) · `1LC---------_0RF2RC2RC2LB_3RH3RC1LD1RC_3RF3LD3LB1LD_2RJ3LE2RF1LE_2LJ0RC1RD2RG_2LI3RG3LE1RG_0LD1RJ3LE3RH_1RZ0LB0LD2LI_2LI0RH1RJ1LJ`

### T50

BB(11,4) · `1LK2RB------_0RF2RC2RC2LB_3RH3RC1LD1RC_3RF3LD3LB1LD_1RZ3LE2RF1LE_2LJ0RC0RK2RG_2LI3RG3LE1RG_0LD1RJ3LE3RH_2LE0LB0LD2LI_2LI0RH1RJ1LJ_1RD1RK1RK0RA`

### T51

BB(12,4) · `3LB------0RB_2RA1RL0RB1RA_0RG2RD2RD2LC_3RI3RD1LE1RD_3RG3LE3LC1LE_1RZ3LF2RG1LF_2LK0RD0RL2RH_2LJ3RH3LF1RH_0LE1RK3LF3RI_2LF0LC0LE2LJ_2LJ0RI1RK1LK_1RE1RL1RL1RL`

### T52

BB(13,4) · `2RB0RM1RB2RA_1LB3RA3LA2RB_0RG2RD2RD2LC_3RI3RD1LE1RD_3RG3LE3LC1LE_1RZ3LF2RG1LF_2LK0RD0LM2RH_2LJ3RH3LF1RH_0LE1RK3LF3RI_2LF0LC0LE2LJ_2LJ0RI1RK1LK_1RE1RL1RL---_0RL---0RM---`

### T53

BB(14,4) · `1RC---------_0RF2RC2RC2LB_3RH3RC1LD1RC_3RF3LD3LB1LD_2LN3LE2RF1LE_2LJ0RC0LL2RG_2LI3RG3LE1RG_0LD1RJ3LE3RH_2LE0LB0LD2LI_2LI0RH1RJ1LJ_1RD1RK1RK---_0RK---0RL---_0RL2RM2RM0RI_1RZ2LN3RN0RM`

### T54

BB(15,4) · `3RB0RN3RA1RB_1LB2RA3RB2LA_0RG2RD2RD2LC_3RI3RD1LE1RD_3RG3LE3LC1LE_2LO3LF2RG1LF_2LK0RD0LM2RH_2LJ3RH3LF1RH_0LE1RK3LF3RI_2LF0LC0LE2LJ_2LJ0RI1RK1LK_1RE1RL1RL---_0RL---0RM---_0RM2RN2RN---_1RZ------0RN`

### T55

BB(16,4) · `1LB2RA1LA1LA_1RB1RA3LB1LC_0RO3RC3RC3RC_0RH2RE2RE2LD_3RJ3RE1LF1RE_3RH3LF3LD1LF_2LP3LG2RH1LG_2LL0RE0LN2RI_2LK3RI3LG1RI_0LF1RL3LG3RJ_2LG0LD0LF2LK_2LK0RJ1RL1LL_1RF1RM1RM---_0RM---0RN---_0RN2RO2RO---_1RZ------0RO`

### T56

BB(20,4) · `1LR1RZ0LC0LA_0LA2LG2RB3RB_0LJ1LD1LI3LD_0LH1RB2LE1LD_0LS1RL2LE0RF_0RC3LT2RF3RF_0LT0LS2LG3LG_0RI---2LH3LH_0LN0LN2RJ0LD_0LG2LD2LT3LG_3RB1RK2RK3RK_0RM1RL2RL3RL_1RI3LS2RM3RM_3RO1LN2LN3LN_1RK0RE0RP0RQ_2LR1RP2RP3RP_3LN1RQ2RQ3RQ_2RO1LR2LR3LR_1LO1LS2LS3LS_3LD1LO2LT3LT`

### T57

BB(2,5) · `<a href="/wiki/1RB3LA4RB0RB2LA_1LB2LA3LA1RA1RZ" title="1RB3LA4RB0RB2LA 1LB2LA3LA1RA1RZ">1RB3LA4RB0RB2LA_1LB2LA3LA1RA1RZ</a>`

### T58

BB(3,5) · `4RB3RA1LC2RB1RZ_3LC3LA4LA2RB3LB_3RA1LA3LC2RC4LB`

### T59

BB(4,5) · `2LD4LD1RA3LB2LC_2RB0LC1RA2LD2RB_0LB2LC1RC4LA1RD_1RD0LC3LC1RZ4RB`

### T60

BB(5,5) · `2LC4LB3LB3LD1RA_2RE2LB1RB1RA4LA_3LB3LE1RC3LA2LA_0RD4LD4LD3RD3RE_1RZ0LE1RC2LD2RE`

### T61

BB(6,5) · `3RD0LC3RB1LA0RD_4RD2LF4RB3LF1RB_4RE2RB1RZ1LC4RA_3LF4LE4RD3LE1RD_1RA4LE1RB3RC2LE_0RD4LF4LC3RA2LF`

### T62

BB(7,5) · `1RE4LA1RB3RC2LA_4RD2LF4RB3LF1RB_4RG2RB1RZ1LC0RG_3LF4LA4RD3LA1RD_1LG0LC3RB1LE0RD_1RE4LF4LC3RE2LF_3RD0LC0RC2LG4RG`

### T63

BB(8,5) · `4LC0RA0RA0RA0RA_1RF4LB1RC3RD2LB_4RE2LG4RC3LG1RC_4RH2RC1RZ1LD0RH_3LG4LB4RE3LB1RE_1LH0LD3RC1LF0RE_1RF4LG4LD3RF2LG_3RE0LD0RD2LH4RH`

### T64

BB(9,5) · `2LB0RA0RA0RA0RA_1LD0RA0RA0RA0RA_1RG4LC1RD3RE2LC_4RF2LH4RD3LH1RD_4RI2RD1RZ1LE0RI_3LH4LC4RF3LC1RF_1LI0LE3RD1LG0RF_1RG4LH4LE3RG2LH_3RF0LE0RE2LI4RI`

### T65

BB(14,5) · `4RG2LF2LF1LA4RC_3RC1RB4LN0LH0LC_0LB2RC2RC3RC3RC_0LH3LM2RD3RD0LE_1RN1RI2LE3LE4LK_0LA2LM2LF4RD4LK_1LM2LF2RG3RG1RZ_2LI4RB2LH3LH4RN_2LK1RI2RI3RI0RG_3LM1RJ2RJ3RJ0LF_2RL1LK2LK3LK1LL_1RB4RE0RI0RJ1LE_3RL1LM2LM3LM3LA_0LG4LL1RN3LA0LN`

### T66

BB(15,5) · `4RG2LF2LF1LA4RC_3RC1RB4LN0LH0LO_0LB1RO2RC3RC3RC_0LH3LM2RD3RD0LE_1RN1RI2LE3LE4LK_0LA2LM2LF4RD4LK_1LM2LF2RG3RG1RZ_2LI4RB2LH3LH4RN_2LK1RI2RI3RI0RG_3LM1RJ2RJ3RJ0LF_2RL1LK2LK3LK1LL_1RB4RE0RI0RJ1LE_3RL1LM2LM3LM3LA_0LG4LL1RN3LA0LN_0RC1LN------0RF`

### T67

BB(18,5) · `4LC2LF2LF1LA4RC_3RC1RB4LN0LH4RP_0LB3RC2RC3RC3RC_0LH3LM2RD3RD0LE_1RN1RI2LE3LE4LK_0LA2LM2LF4RD4LK_1LM2LF2RG3RG4LO_2LI4RB2LH3LH4RN_2LK1RI2RI3RI0RG_3LM1RJ2RJ3RJ0LF_2RL1LK2LK3LK1LL_1RB4RE0RI0RJ1LO_3RL1LM2LM3LM3LA_0LG4LL1RN3LA0LN_3LP1LO2LE4LP1LR_3RQ3RP---3LP4LR_2RR3RP---3RQ4RB_4RI------4LQ1RZ`

### T68

BB(19,5) · `4LC2LF2LF1LA4RC_3RC1RB4LN0LH4RP_0LB3RC2RC3RC3RC_0LH3LM2RD3RD0LE_1RN1RI2LE3LE4LK_0LA2LM2LF4RD4LK_1LM2LF2RG3RG4LO_2LI4RB2LH3LH4RN_2LK1RI2RI3RI0RG_3LM1RJ2RJ3RJ0LF_2RL1LK2LK3LK1LL_1RB4RE0RI0RJ1LO_3RL1LM2LM3LM3LA_0LG4LL1RN3LA0LN_2RP1LO2LE4LP1LS_3RQ2RP3LS3LP4LP_2RR3RQ3RS3RQ4RB_4RI---2RR3RQ1RZ_2RR---2LS4LQ3RQ`

### T69

BB(2,6) · `<a href="/wiki/1RB3RB5RA1LB5LA2LB_2LA2RA4RB1RZ3LB2LA" title="1RB3RB5RA1LB5LA2LB 2LA2RA4RB1RZ3LB2LA">1RB3RB5RA1LB5LA2LB_2LA2RA4RB1RZ3LB2LA</a>`

### T70

BB(3,6) · `3RB1LC3LA2RA4LA4LB_5LA3RB5LB2RC1RZ4LA_5LB3LC1LA2RC2LC3RB`

### T71

BB(4,6) · `2LC4LB1RA3LB2LA5LA_2RD2LB1RB1RC4LA3LC_3RD4LC5LB1LC1RC5LC_1RZ3RD1RA2RD2RD0LA`

### T72

BB(5,6) · `4RC5LD5LB3LD5RA4RA_4RE5RA2RE2LB5LB4LB_3LD4LD1RD3LD5RC4RC_1RE4LD3RE2RA5LD4LD_4LD0LB1RZ1LE0RC2RA`

### T73

BB(6,6) · `1RC4LA2LA3RC1RE1RB_2RD2LF2RB3LF1RB0RB_0RE5RB0RB1LC4RE1LB_3LF4LA2RD3LA1RD1RZ_5LC0LC3RB1LE4RD3RD_0RC4LF2LF3RE1RE4LC`

### T74

BB(7,6) · `3LF4LF2LF3LF4RA5RA_0RG3RG4RE1LB4LB5LB_2LG3RC5RC0RG4RC1RZ_1LC4RD0LB1LD1RA5LF_5LA5LB2LB3LB4RE5RE_2RG3RG4LF1RE4LF5LF_5RG1RA3RD1LD0RA1RE`

### T75

BB(8,6) · `5LE5LB2LB3LB4RA5RA_0RG3RG4RA1LB4LB5LB_2LG3RC4RC0RG2LH5RC_1LC5RD0LB1LD5LF1RE_3LF4LF2LF3LF4RE5RE_2RG3RG4LF1RA4LF5LF_1RH1RE3RD1LD0RE1RA_1LC4RH0RH1RZ4RG2RB`

### T76

BB(9,6) · `5LE5LB2LB3LB4RA5RA_0RG3RG4RA1LB4LB5LB_2LG3RC4RC0RG2LH5RC_1LC5RD0LB1LD5LF1RE_3LF4LF2LF3LF4RE5RE_2RG3RG4LF1RA4LF5LF_1RH1RE3RD1LD0RE1RA_1LC4RH0RH2LI4RG5RH_1LH1RI1RI5RI1RI1RZ`

### T77

BB(10,6) · `3LF4LF2LF3LF4RA5RA_0RG3RG4RE1LB4LB5LB_2LG3RC4RC0RG2LH5RC_1LC5RD0LB1LD5LF1RA_5LA5LB2LB3LB4RE5RE_2RG3RG4LF1RE4LF5LF_1RH1RA3RD1LD0RA1RE_1LC4RH0RH2LI4RG4RJ_1LH1RI1RI5LJ1RI1RZ_1LH3RJ3RJ1RJ1RZ0RI`

### T78

BB(22,6) · `1RR1RA5LA5LF5RA1RS_2LG1RB0RS3LD1LN1RZ_0LD0RC2RC3RC3RC3RC_0LU4RC0LQ0LD2RI4RV_0LI1RE2RE3RE0LU5RE_4LP3LG2LG4RH5RB0LT_3LN2LG2LG4RE4LG5LM_1LP1RH2RH3RH1RF5RH_4RB0LP2LI3LI4RB5LI_2LK1RF2RJ3RJ4RJ5RJ_3RN2RN2LK3LK4LK5LK_3LK5RB2RL3RL4RL5RL_1RB1LM2LM3LM1LN5LM_1LM4RO1RJ0RL4LM5LM_4LK1RO2RO3RO0RO0RS_2RR1LP2LP3LP3LF5LP_2LG2LF0LA4RF---2RQ_4RV0RC0RS3RC4LN---_5LJ1RS2RS3RS4RV1LP_2LP5LT2LT3LT1LM5LV_0LU4LP2LU3LU4LM---_5RB5RV2RV3RV3LT5RQ`

### T79

BB(2,7) · `1RB2LB3LA4LA3RA6RB3RB_2LA4RA3LB2RB5RA3RA1RZ`

### T80

BB(3,7) · `5LB3RA1LC2RB6RA3LB1LA_2RC3LA5LB2RB4LA6LB4LC_3RA1LA3LC2RC5LC4LC1RZ`

### T81

BB(4,7) · `3LC2LA1RA0RA2LD5LD5LA_6RD2LB1RB1RC4LD1RZ1RB_0LD4LC5LB0LC1RC2LC6LC_3RD4LB1RA5LB6RD2LD4LD`

### T82

BB(5,7) · `3RC4LA5LA4RB3RE4LA1RE_2RD5LA5LC3LA5RB2RB1RZ_4RD5RB5LC2LC4RE4LC6RE_3LA4LA6LD3LA5RD2RD1LE_0RD0LC4RD1LE6RD4RB0LC`

### T83

BB(6,7) · `3LF4LF4RC3LF1RA4RA6LF_5LF5RA0LD1LB6RA5RE1LC_6LB3RC0RC6RB0RA2LB6RC_5LC4LD1RE1LD5LD3RB6RB_4RA5LD1RZ3LD1RE4RE6LD_1RC4LF4LF5RE5LF3RB2RB`

### T84

BB(7,7) · `3LF4LF2RD3LF4RA1RA6LF_5LF5RA0LC1LB0RA5RE1LD_2LB6RC2RE1LC6RG0RE6RB_6LG3RD0RD6RB3RC1RZ6RD_1RA5LG3RE3LG4RE1RE6LG_2RB5LF4LF5RE4LF3RB2RC_4RC5LG4LC1LB4LG3RB6LG`

### T85

BB(8,7) · `4RE3RF0LC1LA0RF3RE1LD_0RH4LC4LB3RA5LB5RC4RD_1RD6RC1RE1LC5RF5RE6RA_6LH3RD0RD6RA1RZ3RC6RD_4RF5LB1RD3LB2RE4RE6LB_3LG4LG0RB3LG2RF4RF6LG_2RA2RE4LG3RA5LG2RC2RH_5RB2LE2RC1LA6RF0RE6LH`

### T86

BB(20,7) · `1RH2LA2LA3LA3LE6LA---_2LL1RB1RR3LC---0RQ1RZ_0LD4RC2RC3RC3RC0RQ3RC_2LF1RP0LT0LD2RE---2RD_4RD---2LF4RG0RB---0LA_3LN2LF2LF4RQ4LF---6LL_1LO1RG2RG3RG------6RG_4RO0LO2LH3LH4RB---6LH_2LJ---2RI3RI4RI5RE6RI_3RN2RN2LJ3LJ4LJ1LL6LJ_3LJ---2RK3RK4RK---6RD_1RB1LL2LL3LL1LN1LN6LL_4LJ1RM2RM3RM0RM---0RR_1LL4RM1RI0RK4LL---6LL_6RB1LO2LO3LO3LE---6LO_5RK---6LP6LE---------_0LS1RT2RQ3RQ---0RQ6RT_6LI6LN2RR3RR---5RR5LS_0LS2RB2LS3LS4LL5LS---_0LH1RT0LP3LE------6RT`

### T87

BB(25,7) · `1RI1RA5LA5LF5RA1RS0RR_3LN1RB0RS3LD3LD1RZ6LP_0LD0RC2RC3RC3RC3RC6RC_0LU4RC0LQ0LD6LQ4RV4LR_0LI1RE2RE3RE0LU5RE6RE_4LP5RL2LG4RH5RB0LT6LG_6LQ4LM2LG4RE4LM5LM6LG_1LP1RH2RH3RH1RF5RH6RH_4RV0LP2LI3LI4RB5LI6LI_2LK1RF2RJ3RJ4RJ5RJ6RJ_3RN2RN2LK3LK4LK5LK6LK_3LK0LW2RL3RL4RL5RL6RL_1RB1LM2LM3LM1LN6RN6LM_1LM4RO1RJ0RL4LM5LM5RW_4LK1RO2RO3RO0RO0RS6RO_2RR1LP2LP3LP3LF5LP6LP_6LB2LQ0LA4RF5LY1RQ6LQ_2LG0RC0RS3RX4LN2RR6RQ_5LJ1RS2RS3RS0LW1LP6RS_2LP5LT2LT3LT1LM5LV6LT_0LU4LP2LU3LU4LM---6LU_5RR5RV2RV3RV3LT5RR6RV_6LY1RW2RW3RW4RW2RX6RW_5LY0RC2RX3RX5LY1RX6RX_1LM5RW2LY3LY1RF1LY6LY`

### T88

BB(2,8) · `4RB1LB3LA2RA2RA0LB2LA6LA_7LB5LB1LA2RB6RA2RB4RA1RZ`

### T89

BB(3,8) · `0RC3LB5LA2RA4LB6LA7LC6LC_2LA3RB1LC2RA3RB6LA2RA1RZ_3RB1LB3LC2RC7LC4LC7LA5LC`

### T90

BB(4,8) · `3LC2LA1RA0RA2LD5LD5LA5RC_6RD2LB1RB1RC4LD1RZ1RB1RA_0LD4LC5LB0LC1RC2LC7LC6LC_3RD4LB1RA2LC6RD2LD4LD7RD`

### T91

BB(5,8) · `3RC4LA5LA4RB3RE4LA1RE3RB_2RD5LA5LC3LA5RB2RB7RB0RE_4RD5RB5LC2LC4RE4LC6RE7LE_3LA4LA6LD3LA5RD2RD1LE1RZ_0RD0LC4RD1LE6RD4RB0LC7RB`

### T92

BB(6,8) · `7LD4LA4RD1LA2RD5LA6RB3LF_5RD3RE0LA1LB0RE3RD1LC1LB_6LF7RC0RC6RB6LC2RC6RC5RA_5RA5LF1RZ2LE1RD5RD6LF7LF_7LF4LF4RC1RE1RE5RE6LF7LF_2RB4LF4LF3RB4LA5LF6LF1LB`

### T93

BB(7,8) · `3LF4LF1RZ3LF2RA5RA6LF7LE_6LF7RB0RB6RD4RA7RG6RB3RC_5RB6RC0RE1LC4RA7RE6RD2LE_5RE3RA0LC1LD1RA3RE1LB1LD_5RA5LG7LB3LG2RE5RE6LG3LB_2RE2RD4LF3RD2RC5LF6LF1LD_4LC4RG4LG3RD4RC5LG3LE7RC`

### T94

BB(8,8) · `5RD3RE0LB1LA1RE3RD1LC1RZ_0RH6RB4RD1LB0RE7RD6RA7LE_6LH3RC0RC6RA7RE1RD6RC3RB_5RE5LG1RA3LG2RD5RD6LG4RG_3LF4LF5LH3LF2RE5RE6LF3RE_2RB2RA4LF3RA2RD5LF2RH2RC_0RH1RC4LG3RA4LB5LG7RH7RB_0RG6RE7RC1LA6RE0RD6LH3RB`

### T95

BB(2,9) · `7RB2LA4LA4LA3RA6RB2RB2LB8RA_1LA8LB1RB4LB5RA6RA1RZ5RB1RB`

### T96

BB(3,9) · `7LC3LB5LA2RA4LB6LA4LC3RA6LC_8RA3RB1LC2RA3RB6LA2RA3RC1RZ_3RB1LB3LC2RC5LC4LC0LA0RA8LC`

### T97

BB(4,9) · `7LC3LA1RA6RD2LD5LD5LA8RA0LA_6RD2LB1RB1RC4LD0RD1RB1RZ2RC_0LD4LC5LB0LC1RC2LC6LC3RC8LD_3RD4LB1RA2LC6RD2LD4LD7RA8LD`

### T98

BB(6,9) · `7LD4LA4RD1LA2RD5LA6RB3LF1RZ_5RD3RE0LA1LB0RE3RD1LC1LB1RZ_6LF7RC0RC6RB6LC2LB6RC5RB2LB_5RA5LF4RC2LE1RD5RD6LF7LF1RZ_7LF4LF8RC1RD1RE5RE6LF7LF1RZ_2RB4LF4LF3RB4LA5LF6LF1LB1RZ`

### T99

BB(8,9) · `5RD3RE0LB1LA1RE3RD1LC3RA8LC_0LA6RB4RD1LB0RE7RD6RA8RH2LA_6LH3RC0RC6RA8RE8RD6RC3RB0RG_5RE5LG1RA3LG2RD5RD6LG1RA1RA_3LF4LF1RA3LF2RE5RE6LF1RA1RA_2RB2RA4LF3RA2RD5LF2RH7RB2RC_0RH6RE4LG3RA4LB5LG7RE7RB8RC_0RG4RB7RB1LA6RE0RD6LH1RZ8RB`

### T100

BB(9,9) · `2LB7LG3RI3RH7LG4RB6RC7RA8LH_5LG0RF0LE1LB1RF0RD1LC7RD8RC_6LH3RC0RC6RB7RA6RH6RC7LI1RC_5RF5LE2RA3LE4RD5RD6LE7LE8LI_3RB6RE4RD1LE4LE5LE6RB2LC1RA_3LG4LG6RH3LG4RF5RF6LG2RA1RA_3RB2RB4LG0RD4LG5LG6RF7LG8RA_6RG7RA7LI1LB6RF6RB6LH7LH8LG_8RA4RB4RB0RH4LI6RE5LA7LI1RZ`

### T101

BB(10,9) · `6LH3RA0RA6RB3RD0RC6RA7LH8LH_5RC3RE0LD1LB1RE3RC1LA7LI8LI_5RE5LG7LD3LG2RC5RC6LG5RG8LC_5RF6RD4RC1LD4RG4RC6RB7LD1LJ_3LF4LF5LA3LF2RE5RE6LF0LF0RG_0LE2RB4LF3RB2RC5LF8RI4RG7RI_0RI7LD4LG3RB4LD5LG6RA7RG2RI_4RB4RB8LH1LB4RB4RB6LH7LH8LH_5RG8LC1RZ6LA8RE1RI6RA8LC8RI_1RA1RA1RF1RJ1RA1RA2LJ1RA1RA`

### T102

BB(12,9) · `3RK1RL---1RA---1LA1RA------_1RC5LB7LB4RG2LB3LB0LB1RB1LB_6RC8RC4RC5RC4LK1RC0LB2RC7LK_5RI0LD3LD3LJ4LF7LD5LD---2LD_5LB5LE7LE3RH0RE3LE6LE0RE1LE_5LI0LF3LF0RB5RB7LF5LG5RI3LJ_1RG0LF2LJ2RG4LJ4LG7RL5RG2LF_0RE7LH---2RH4RJ3LH4LH7RH---_1RI4LC8RI2RI0LF6RI6LL5RI3LK_3LE0LF2LF3LD1RZ7LJ5LG7LD---_6RF4LH8LB3LL3LK8LD1LG---8LE_4RK2RK3LL2LK3RG3RE1RA------`

### T103

BB(17,9) · `0LH1RA---------5RA---0LG3LE_2LE1RB1RF3LC---1LL---------_0LD4RC7RC8RC8RC5LG8RC6RH---_0LQ1RA7RD8RD1RZ5RA0RD0LA0LD_---6LN1RF8RD1LL---0RD2LF4RG_0LO---7RF8RF---6LQ6RF2LF4RD_1LP1RG7RG8RG---5RG---5LG5LE_7LM0LP------4RB5LH---2LH3LH_2LJ---7RI8RI4RI---6RI------_8RN7RN------4LJ---6LJ2LJ3LJ_3LJ---7RK8RK4RK------------_1RB1LL------1LN------2LL3LL_4LJ1RM7RM8RM0RM---0RO------_1RB4RM1RI0RK4LL---6LL------_6RI2LO7RO---3LE---5LO2LO3LO_---1LP------3LE5LP---2LP3LP_0LQ7RE------4LL---6LQ2LQ3LQ`

### T104

BB(2,10) · `7RB2LA4LA4LA3RA6RB2RB2LB8RA9RB_1LA8LB1RB4LB5RA6RA9RA5RB1RB1RZ`

### T105

BB(10,10) · `5LH1RB7RA------7RG---0LJ---7RE_0RH3RB2RE1LB3RI2LB6RG1RA7LB7RD_6LH1RC6RC6LC0LC2LC1LC7RJ8LC5RD_7LI5RD6RD4LF3RD8RD4LE4LF2LJ4RD_2LC5RE6RE4LF3RE1LE9LF7LE5LD9LE_5LJ5RD5RB4LF2LE1LF2LF9LB5LD0RB_5RD1LG1RB4LG9LG1LG2LG7LF5LG2LE_3RI0RH9RC6LH0LH2LH1LH0RH4LH9LH_4RI6RI5RI1LJ8RI5RF3RI7LJ4LH9RI_3RD1LG2LG7LB3LC8LG3LH1RZ0LD2LJ`

### T106

BB(24) · `1LK0LF_1LB1LD_0R-1LI_1LD0LN_0RA1RE_1RX1RP_0RG0RQ_0RH1RQ_0LW0RS_1LM1LJ_1LF1RK_0LD1LQ_1LT1LT_0LJ1LN_0RW0RE_1LL0RP_0RC1LU_1RG1RH_0RK1RS_0RI0RM_0LU0LR_1RF1RA_0LB0RO_1RH1RV`

### T107

BB(15,3) · `2LI1LD1RA_2LB2LB2LL_0RE1RC1RJ_1LD2LB0LK_2LG2LI1RE_0RF0RF1RG_2LE2RJ1RG_0LM2LH1LH_1RL2RO0LN_1RZ1LA2LM_0RF0LK0RE_1RA1LH1RI_1RC1LM2RN_2RD0RN1RJ_2LL2LL1RO`

### T108

BB(10,4) · `1LG3LA2LJ1LA_3LC3LF3RE1RB_1LA1LA3LE1RC_3LE0RB3LE1RD_3RZ2LA2LA0LH_3RH3RD0RF1RB_1RD3LG3LG3LC_2RE2RH1LH3RI_2RE1RI0LG2RG_0RF2LJ3LG2LJ`

### T109

BB(20,5) · `1RB0RA0RA3RN3RA_0RC4LB1RB0RJ0RA_1RD3LP2LA1RK0RC_1RE0LR4LC4LT0RA_1LF2RE0RA1RE3LP_0LG2LF1LF3RN4RF_3RH3LG4LI1LG0RA_0RI3RH3RQ1RH0RP_4LK2RI1RJ3LG3RN_0LN1LE1RJ1RJ3LQ_4LL0RH4LK1RK2RN_0RM2LL2RM4LM0RA_4LJ2LS2RF4LM3RA_4LO0LD4LD3LM4LD_1RP2LO0RA4LO0RA_1RQ4RJ1RP0RE3RP_0LR4LT0LO2RI2LG_1RZ2LL4LK3LR0RA_0RK4LS3LQ3LS3LS_3LO3LT4LB3LS4LT`

[ref1]: <https://wiki.bbchallenge.org/wiki/BB(2)>
[ref2]: <https://bbchallenge.org/1RB1LB_1LA1RZ&status=halt>
[ref3]: <https://bbchallenge.org/1RB0LB_1LA1RZ&status=halt>
[ref4]: <https://bbchallenge.org/1RB1RZ_1LB1LA&status=halt>
[ref5]: <https://bbchallenge.org/1RB1RZ_0LB1LA&status=halt>
[ref6]: <https://bbchallenge.org/0RB1RZ_1LA1RB&status=halt>
[ref7]: <https://wiki.bbchallenge.org/wiki/Tibor_Rad%C3%B3>
[ref8]: <https://wiki.bbchallenge.org/wiki/BB(3)>
[ref9]: <https://bbchallenge.org/1RB1RZ_1LB0RC_1LC1LA&status=halt>
[ref10]: <https://wiki.bbchallenge.org/wiki/Shen_Lin>
[ref11]: <https://wiki.bbchallenge.org/wiki/BB(4)>
[ref12]: <https://bbchallenge.org/1RB1LB_1LA0LC_1RZ1LD_1RD0RA&status=halt>
[ref13]: <https://wiki.bbchallenge.org/wiki/BB(5)>
[ref14]: <https://bbchallenge.org/1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA&status=halt>
[ref15]: <https://wiki.bbchallenge.org/wiki/BB(6)>
[ref16]: <https://bbchallenge.org/1RB1RA_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_1RA0RE&status=halt>
[ref17]: <https://wiki.bbchallenge.org/wiki/BB(7)>
[ref18]: <https://bbchallenge.org/1RB1RG_1RC0LB_1LD1LB_1RE0LC_1RZ0RF_0RG1RD_1RA1RF&status=halt>
[ref19]: <https://github.com/jeff87654/busy-beaver/tree/main/BB7>
[ref20]: <https://wiki.bbchallenge.org/wiki/BB(8)>
[ref21]: <https://bbchallenge.org/1RB1RG_1RC0LB_1LD1LB_1RE0LC_1RB0RF_0RG1RH_1RA1RF_1RE1RZ&status=halt>
[ref22]: <https://github.com/maxilism/busy-beaver-research/tree/bcea68f723331b92d13e0522fc91298fb720d553/proofs/bb8/g12-return>
[ref23]: <https://bbchallenge.org/1LE1LB_1RC0LA_1LA1RJ_1RB1RH_1LF1LE_1RG0LE_1RD1RG_0LI1LF_0RC1LI_1RK0RG_1RZ0LB&status=halt>
[ref24]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/runtime/bb11/BB11_C4D.v>
[ref25]: <https://bbchallenge.org/1RG0LH_1RI1RC_0LD1LA_0RE1LD_1RZ1RF_0LL0RG_1RB1RG_1LA1LH_1RK0LJ_1RL1LI_0LL0RD_0LH1LK&status=halt>
[ref26]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/runtime/bb12-14/NOTE.md#twelve-a-translated-join-then-a-variable-charge>
[ref27]: <https://bbchallenge.org/1RB1RA_1RI1RC_0LD1LG_0RE1LD_0LM1RF_1RG0RA_1RA0LH_1LG1LH_1RE0LJ_1LH1LI_1RZ0LL_0LM1LK_0LG1LL&status=halt>
[ref28]: <https://github.com/jeff87654/busy-beaver/tree/main/BB13>
[ref29]: <https://bbchallenge.org/0RB1RZ_1LC0RG_1LD0LD_0LE0LK_1LF1LE_1RG0LE_1RH1RG_1RL1RI_0LJ1LF_0RK1LJ_0LD1RB_1RM0LN_1RA0LE_1RD1LL&status=halt>
[ref30]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/markdown/bb14-r9.md>
[ref31]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/bb-x-2/bb14-r9/verify_bb14.py>
[ref32]: <https://bbchallenge.org/1LG1LA_0LI1RC_0LD1LG_0RK1LD_0RM1RL_1RB1RF_1LH0LA_1RF1LE_1LJ1LI_0LK1RI_1RL1RE_0RL0RF_0LG0RN_1LM1RO_1RZ1RM&status=halt>
[ref33]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/runtime/clock15/NOTE.md>
[ref34]: <https://bbchallenge.org/0LI1RC_1LG1LB_0LD1LG_0RE1LD_0RP1RL_1RA1RF_1LH0LB_1RF0RN_1LJ1LI_0LK1RI_1RL1RE_0RL0RF_0LG0RN_1RZ1RO_1RB1RM_0LB0RO&status=halt>
[ref35]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/runtime/wiki45/NOTE.md>
[ref36]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/runtime/other-times/NOTE.md#a-directly-countable-part-of-the-g45-runs>
[ref37]: <https://bbchallenge.org/0LI1RC_1LG1LB_0LD1LG_0RE1LD_0RP1RL_1RA1RF_1LH0LB_1RF0RN_1LJ1LI_0LK1RI_1RL1RE_0RL0RF_0LG0RN_1RZ1RO_0LQ1RM_0LQ0RO_0LC1LQ&status=halt>
[ref38]: <https://bbchallenge.org/0RB1LE_1RC1RB_0RD1LB_1LE1LG_0RF1RM_0LG1RF_0LJ1LH_0LH0LI_1LA1LI_1RE0LK_1RZ1LL_1RH1LJ_1RO0RN_1RM1RN_1RL1LP_0RM0LQ_0RE1LR_0RR1LP&status=halt>
[ref39]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/runtime/clock18/NOTE.md>
[ref40]: <https://bbchallenge.org/0LP1RN_1RC1RN_1RD1RC_0LE1RQ_1LF1LE_0LG1RE_1RQ1RI_0RH0RC_0RJ1RH_1RZ0RK_1LS1RL_1RK1RJ_1LP1LM_0LO0RO_0LQ1RA_1LB0LM_0LR1LP_0RI1LR_0LS0LB&status=halt>
[ref41]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/runtime/reference19/Halt.v>
[ref42]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/runtime/bb19/NOTE.md>
[ref43]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/runtime/joins.py>
[ref44]: <https://bbchallenge.org/0LR1RT_1LQ1RR_0RN0LI_0RF1LG_0LH0LI_0RJ1RK_1LD0LD_1LL0LL_0LM1LE_1RZ0RN_1LO0RR_1LP1LH_0LQ0LP_1RS0RS_0LQ1RF_1RO1LM_0RD1RC_1RB0RB_1LT1RN_0LL1RA&status=halt>
[ref45]: <https://github.com/hzyhhzy/busy-beaver-results>
[ref46]: <https://github.com/hzyhhzy/busy-beaver-results/blob/main/bb20/bounds.zh-CN.md>
[ref47]: <https://github.com/hzyhhzy/busy-beaver-results/blob/main/bb20/runtime.md>
[ref48]: <https://bbchallenge.org/1LB1RZ_1RC0RC_1LD1RB_0RE1RF_0RG1LH_0LI0LJ_0RK1RL_1LE0LE_1LA0LM_0LN1LF_0LD0RO_0RO0RB_0LB1RP_0LG0LQ_1RR0RR_0LS1RM_1RT1LN_1LP1RO_1LQ1LU_0LG1RG_1LS0LS&status=halt>
[ref49]: <https://github.com/hzyhhzy/busy-beaver-results/blob/main/bb21/bounds.zh-CN.md>
[ref50]: <https://github.com/hzyhhzy/busy-beaver-results/blob/main/bb21/README.md>
[ref51]: <https://bbchallenge.org/1RB1LG_0LC1LH_0LE1RD_1RC0RC_0LN1LF_1LR0LG_1LA0LA_0RJ0RI_0RW1RH_1RK0RK_1RL1RJ_1LM1RW_1RQ1LE_0LO0LS_1RZ0LP_0LQ0LL_0LF1LN_1RO1RD_1LT0LT_1RU1LS_0RK1LV_0RG1LU_1RQ0RL&status=halt>
[ref52]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/markdown/eps0p1.md>
[ref53]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/bb-x-2/eps0p1/verify_bb23.py>
[ref54]: <https://bbchallenge.org/1RR1LC_1LJ0LK_1LA1LQ_1LM1LO_0RT0RN_1RN1RL_0LC1RD_0LS0LP_1RU1RT_0RL0RW_1RB1LB_1LM0RF_0LE1LD_0LP1RF_0RR0LD_0LB1LH_1LB0LC_1LV1RE_1RZ0LB_1LQ0RI_1RG1RI_1RW1RX_1RG1RV_1RI0RV&status=halt>
[ref55]: <https://bbchallenge.org/1RB1LH_0RC1RI_0RD0RU_1LE0RN_1LF1LS_1LG0RJ_1LQ0LH_1LA1LG_0RF0RM_1RK1RF_1RL1RJ_0LH1RS_0LO1RN_1RM1RD_0LQ1LP_0LT0LO_1LC0LR_1RQ1LQ_1LE1LW_0LY0LQ_1RL1RV_1RU1RX_0RB0LS_1RJ0RV_1RW0RZ&status=halt>
[ref56]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/bb-x-2/lprss-reflect-25-32/PROOF.md#51-family-1-lprss25_f2-25-lprss28_f2-28-lprss31_f2-31>
[ref57]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/bb-x-2/lprss-reflect-25-32/tables/lprss26_f4.bbchallenge.txt>
[ref58]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/bb-x-2/lprss-reflect-25-32/PROOF.md#52-family-2-d--2-lprss26_f4-26-states>
[ref59]: <https://github.com/hzyhhzy/busy-beaver-results/blob/main/bb24-27-30/lprss-27.tm>
[ref60]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/bb-x-2/lprss-reflect-25-32/tables/lprss28_f2.bbchallenge.txt>
[ref61]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/bb-x-2/lprss-reflect-25-32/tables/lprss29_f4.bbchallenge.txt>
[ref62]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/bb-x-2/lprss-reflect-25-32/PROOF.md#53-family-2-d--3-4-lprss29_f4-29-and-lprss32_f4-32>
[ref63]: <https://github.com/hzyhhzy/busy-beaver-results/blob/main/bb24-27-30/lprss-30.tm>
[ref64]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/bb-x-2/lprss-reflect-25-32/tables/lprss31_f2.bbchallenge.txt>
[ref65]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/bb-x-2/lprss-reflect-25-32/tables/lprss32_f4.bbchallenge.txt>
[ref66]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/bb-x-2/lprss-reflect-25-32/PROOF.md#23-counter-hooks-exact-reflection-times-and-exact-halt-ones-sigma--h_textfinal--1>
[ref67]: <https://github.com/maxilism/busy-beaver-research/blob/main/support/verification/bb-x-2/lprss-reflect-25-32/PROOF.md#6-companion-extension-to-d--5-bb34-and-bb35>
[ref68]: <https://discord.com/channels/960643023006490684/1573798756229316681/1581183973323972711>
[ref69]: <https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb64-65/BMS-64-x6.tm>
[ref70]: <https://github.com/maxilism/busy-beaver-research/blob/dbf59fa2930e2c01f21978e80c213a74956fbea7/support/verification/bb-x-2/bm4-milestones/README.md>
[ref71]: <https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb64-65/README.md>
[ref72]: <https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb64-65/verify.py>
[ref73]: <https://github.com/hzyhhzy/busy-beaver-results/blob/c4dbb7181b8401cbb8dba271fc38f9202edc08dc/bb64-65/BMS-65-x7.tm>
[ref74]: <https://github.com/hzyhhzy/busy-beaver-results/blob/main/bb68/variants/BMS-69-x12.tm>
[ref75]: <https://github.com/hzyhhzy/busy-beaver-results/blob/main/bb68/variants/BMS-70-x14.tm>
[ref76]: <https://github.com/hzyhhzy/busy-beaver-results/blob/main/bb68/variants/BMS-71-x15.tm>
[ref77]: <https://github.com/hzyhhzy/busy-beaver-results/blob/main/bb68/variants/BMS-76-x21.tm>
[ref78]: <https://github.com/hzyhhzy/busy-beaver-results/blob/main/bb68/variants/BMS-77-x23.tm>
[ref79]: <https://github.com/hzyhhzy/busy-beaver-results/blob/main/bb68/variants/BMS-79-x230.tm>
[ref80]: <https://github.com/hzyhhzy/busy-beaver-results/blob/main/bb68/variants/BMS-81-x3100.tm>
[ref81]: <https://github.com/hzyhhzy/busy-beaver-results/blob/main/bb68/variants/BMS-83-x46000.tm>
[ref82]: <https://github.com/hzyhhzy/busy-beaver-results/blob/main/bb68/variants/BMS-85-x1e15.tm>
[ref83]: <https://github.com/hzyhhzy/busy-beaver-results/blob/main/bb68/variants/BMS-87-x1e600.tm>
[ref84]: <https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/adaptive-one-y-141-milestones/x5e_141.rules>
[ref85]: <https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/adaptive-one-y-141-milestones/README.md>
[ref86]: <https://github.com/hzyhhzy/busy-beaver-results/blob/a133094e9efe2045c8634bf8036f9b0b4273fa3e/bb208/machine.tm>
[ref87]: <https://github.com/hzyhhzy/busy-beaver-results/blob/a133094e9efe2045c8634bf8036f9b0b4273fa3e/bb208/README.md>
[ref88]: <https://github.com/hzyhhzy/busy-beaver-results/blob/a133094e9efe2045c8634bf8036f9b0b4273fa3e/bb208/hierarchy.md>
[ref89]: <https://github.com/hzyhhzy/busy-beaver-results/blob/a133094e9efe2045c8634bf8036f9b0b4273fa3e/bb208/verify.py>
[ref90]: <https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bb-x-2/cc-omega-334-milestone/table.tbl>
[ref91]: <https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bb-x-2/cc-omega-334-milestone/README.md>
[ref92]: <https://discord.com/channels/960643023006490684/1578521460786471002/1578762551938785392>
[ref93]: <https://wiki.bbchallenge.org/wiki/BB(2,3)>
[ref94]: <https://bbchallenge.org/1RB2LB1RZ_2LA2RB1LB&status=halt>
[ref95]: <https://wiki.bbchallenge.org/wiki/BB(3,3)>
[ref96]: <https://bbchallenge.org/0RB2LA1RA_1LA2RB1RC_1RZ1LB1LC&status=halt>
[ref97]: <https://bbchallenge.org/~pascal.michel/beh#tm33h>
[ref98]: <https://wiki.bbchallenge.org/wiki/BB(4,3)>
[ref99]: <https://bbchallenge.org/1RB1RC2RA_2LC0LD0RC_1RA0LD1RZ_1LC1LB0RA&status=halt>
[ref100]: <https://discord.com/channels/960643023006490684/960643023530762341/1582581727031853140>
[ref101]: <https://bbchallenge.org/1RE2LE1RZ_2RB0LD1RC_2LB1LE1RC_0LB2LD1RD_2LC0LA2LE&status=halt>
[ref102]: <https://discord.com/channels/960643023006490684/1573798756229316681/1581705352779530391>
[ref103]: <https://bbchallenge.org/1RB2RC2RE_2LC2RB2LF_1LD1RC2RC_2LD1LD1LA_2LD1RE0RE_1RZ0LA1LB&status=halt>
[ref104]: <https://discord.com/channels/960643023006490684/1573798756229316681/1576035861970030793>
[ref105]: <https://bbchallenge.org/1LE1LA1LG_2RB0LD1RC_2LB1RF1RC_0LB2LD1RD_0LC2LE2LE_0LA2LG0LE_1RZ0LG2LA&status=halt>
[ref106]: <https://discord.com/channels/960643023006490684/1573798756229316681/1582306394609033327>
[ref107]: <https://bbchallenge.org/2LE2LH2RA_1LD2RG2LB_0RG1RC2RA_1LH1RD0LG_0LB1LE1LF_1RB1RZ1LE_0LF1LH2RG_0RC2LH1LB&status=halt>
[ref108]: <https://bbchallenge.org/1RC1RA0LG_2LE2LH2RB_0RI1RC2RB_1LA2RG2LD_0LD1LE1LF_0RA2LI1LE_0LF1LH2RG_1LA2LH1LD_2RD0LF1RZ&status=halt>
[ref109]: <https://bbchallenge.org/2RJ2LI1LE_2LE2LH2RB_0RC1RC2RB_1RC1RD0LG_0LF1LE1LA_1LD2RG2LF_0LA1LH2RG_0RB2LH1LF_2RF0LA1RZ_2RE2RJ1RI&status=halt>
[ref110]: <https://bbchallenge.org/2LF2LH2RA_1LD2RG2LB_0RC1RC2RA_0RC1RD0LG_0LF1LE1LE_1RD1LG1LI_0LE1LH2RG_1RA2LH1LB_---1RJ1LE_2RA1RJ2RK_0LM1LL2LL_0RJ0LM2LE_1RZ1LL1LL&status=halt>
[ref111]: <https://bbchallenge.org/1RB2RB0LR_0RC0RD1RE_2LB1RC1LB_1RL2LW2RC_1RW1RN1RF_1RG1RF0RK_2LH0LI0LI_2LJ2RI1LP_2RG0LH2LJ_0LA1LM1LG_1RD1RK1RK_1RG1RQ2RL_0LP2RE2RE_0RE1RE0LO_2LE1LO1LJ_0RQ1RH2RS_0RL1RL1LX_1RA2RA0RB_0LS1LS1LT_0LU1LT1LT_0LO1RV0RZ_0LW2LQ1LS_0RU0RN0RU_0LX1LX1RU&status=halt>
[ref112]: <https://github.com/maxilism/busy-beaver-research/blob/dbf59fa2930e2c01f21978e80c213a74956fbea7/support/verification/bb-x-3/ulprss-24-milestones/BB24_3_ULPRSS_PhiOmega.lean>
[ref113]: <https://github.com/maxilism/busy-beaver-research/blob/dbf59fa2930e2c01f21978e80c213a74956fbea7/support/verification/bb-x-3/ulprss-24-milestones/README.md>
[ref114]: <https://github.com/maxilism/busy-beaver-research/blob/dbf59fa2930e2c01f21978e80c213a74956fbea7/support/verification/adaptive-one-y-milestones/ternary/fixed7-52.txt>
[ref115]: <https://github.com/maxilism/busy-beaver-research/blob/dbf59fa2930e2c01f21978e80c213a74956fbea7/support/verification/adaptive-one-y-milestones/TERNARY.md>
[ref116]: <https://github.com/maxilism/busy-beaver-research/blob/dbf59fa2930e2c01f21978e80c213a74956fbea7/support/verification/adaptive-one-y-milestones/README.md>
[ref117]: <https://github.com/maxilism/busy-beaver-research/blob/dbf59fa2930e2c01f21978e80c213a74956fbea7/support/verification/adaptive-one-y-milestones/ternary/fixed13-53.txt>
[ref118]: <https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/adaptive-one-y-141-milestones/x5e_q3_109.rules>
[ref119]: <https://wiki.bbchallenge.org/wiki/BB(2,4)>
[ref120]: <https://bbchallenge.org/1RB2LA1RA1RA_1LB1LA3RB1RZ&status=halt>
[ref121]: <https://wiki.bbchallenge.org/wiki/BB(3,4)>
[ref122]: <https://bbchallenge.org/1RB2RC1RC1RZ_2LC1LA3RB0RC_3LA2LB0RA0LB&status=halt>
[ref123]: <https://discord.com/channels/960643023006490684/1084047886494470185/1578885973926748171>
[ref124]: <https://wiki.bbchallenge.org/wiki/BB(4,4)>
[ref125]: <https://bbchallenge.org/1RB3RA2LB1LA_1RC3RC1RB2LA_2LD3RC1LB0RD_1RA3LD1RZ3LD&status=halt>
[ref126]: <https://discord.com/channels/960643023006490684/1573798756229316681/1576256107892973571>
[ref127]: <https://bbchallenge.org/2LC1RZ1RA3LC_0LE2LB1RB3RC_1RC0LB3LD3RA_3RE2LD0LD1LC_2RE0LB1RA2LD&status=halt>
[ref128]: <https://bbchallenge.org/1LD3LE1RZ1RA_2LF0RA1RB3LF_0LF2LC1RC1RD_1RD2RA3LC3RA_3RF2LE0LE3LE_2RF0LC1RB2LE&status=halt>
[ref129]: <https://bbchallenge.org/1LB2LA3LD1RG_2LF1LD1RB3LF_0LF2LC1RC1RD_1RD1LA3LC3LE_3RF0LE0LE3RE_2RF0LC1RB2LE_0LD1RG2RD1RZ&status=halt>
[ref130]: <https://bbchallenge.org/2LH3RA3LE1RA_0RF2RC2RC2LB_3RG3RC1LD1RC_3RF3LD3LB1LD_1LC3LE2RF1LE_1RZ0RC1LH2RA_0LD3LA3LE3RG_1RC0LB0LD2LH&status=halt>
[ref131]: <https://discord.com/channels/960643023006490684/1573798756229316681/1581154535462670478>
[ref132]: <https://bbchallenge.org/1RG3LA2RE1LA_0RE2RC2RC2LB_3RG3RC1LD1RC_3RE3LD3LB1LD_2LI0RC3RC2RF_2LH3RF3LA1RF_0LD1RI3LA3RG_1RZ0LB0LD2LH_2LH0RG1RI1LI&status=halt>
[ref133]: <https://bbchallenge.org/1LC---------_0RF2RC2RC2LB_3RH3RC1LD1RC_3RF3LD3LB1LD_2RJ3LE2RF1LE_2LJ0RC1RD2RG_2LI3RG3LE1RG_0LD1RJ3LE3RH_1RZ0LB0LD2LI_2LI0RH1RJ1LJ&status=halt>
[ref134]: <https://bbchallenge.org/1LK2RB------_0RF2RC2RC2LB_3RH3RC1LD1RC_3RF3LD3LB1LD_1RZ3LE2RF1LE_2LJ0RC0RK2RG_2LI3RG3LE1RG_0LD1RJ3LE3RH_2LE0LB0LD2LI_2LI0RH1RJ1LJ_1RD1RK1RK0RA&status=halt>
[ref135]: <https://bbchallenge.org/3LB------0RB_2RA1RL0RB1RA_0RG2RD2RD2LC_3RI3RD1LE1RD_3RG3LE3LC1LE_1RZ3LF2RG1LF_2LK0RD0RL2RH_2LJ3RH3LF1RH_0LE1RK3LF3RI_2LF0LC0LE2LJ_2LJ0RI1RK1LK_1RE1RL1RL1RL&status=halt>
[ref136]: <https://bbchallenge.org/2RB0RM1RB2RA_1LB3RA3LA2RB_0RG2RD2RD2LC_3RI3RD1LE1RD_3RG3LE3LC1LE_1RZ3LF2RG1LF_2LK0RD0LM2RH_2LJ3RH3LF1RH_0LE1RK3LF3RI_2LF0LC0LE2LJ_2LJ0RI1RK1LK_1RE1RL1RL---_0RL---0RM---&status=halt>
[ref137]: <https://bbchallenge.org/1RC---------_0RF2RC2RC2LB_3RH3RC1LD1RC_3RF3LD3LB1LD_2LN3LE2RF1LE_2LJ0RC0LL2RG_2LI3RG3LE1RG_0LD1RJ3LE3RH_2LE0LB0LD2LI_2LI0RH1RJ1LJ_1RD1RK1RK---_0RK---0RL---_0RL2RM2RM0RI_1RZ2LN3RN0RM&status=halt>
[ref138]: <https://bbchallenge.org/3RB0RN3RA1RB_1LB2RA3RB2LA_0RG2RD2RD2LC_3RI3RD1LE1RD_3RG3LE3LC1LE_2LO3LF2RG1LF_2LK0RD0LM2RH_2LJ3RH3LF1RH_0LE1RK3LF3RI_2LF0LC0LE2LJ_2LJ0RI1RK1LK_1RE1RL1RL---_0RL---0RM---_0RM2RN2RN---_1RZ------0RN&status=halt>
[ref139]: <https://bbchallenge.org/1LB2RA1LA1LA_1RB1RA3LB1LC_0RO3RC3RC3RC_0RH2RE2RE2LD_3RJ3RE1LF1RE_3RH3LF3LD1LF_2LP3LG2RH1LG_2LL0RE0LN2RI_2LK3RI3LG1RI_0LF1RL3LG3RJ_2LG0LD0LF2LK_2LK0RJ1RL1LL_1RF1RM1RM---_0RM---0RN---_0RN2RO2RO---_1RZ------0RO&status=halt>
[ref140]: <https://bbchallenge.org/1LR1RZ0LC0LA_0LA2LG2RB3RB_0LJ1LD1LI3LD_0LH1RB2LE1LD_0LS1RL2LE0RF_0RC3LT2RF3RF_0LT0LS2LG3LG_0RI---2LH3LH_0LN0LN2RJ0LD_0LG2LD2LT3LG_3RB1RK2RK3RK_0RM1RL2RL3RL_1RI3LS2RM3RM_3RO1LN2LN3LN_1RK0RE0RP0RQ_2LR1RP2RP3RP_3LN1RQ2RQ3RQ_2RO1LR2LR3LR_1LO1LS2LS3LS_3LD1LO2LT3LT&status=halt>
[ref141]: <https://wiki.bbchallenge.org/wiki/User:Loader3229>
[ref142]: <https://discord.com/channels/960643023006490684/1573798756229316681/1577176838399074385>
[ref143]: <https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/adaptive-one-y-141-milestones/x5e_q4_91.rules>
[ref144]: <https://wiki.bbchallenge.org/wiki/BB(2,5)>
[ref145]: <https://bbchallenge.org/1RB3LA4RB0RB2LA_1LB2LA3LA1RA1RZ&status=halt>
[ref146]: <https://discord.com/channels/960643023006490684/1259770421046411285/1379877629288644722>
[ref147]: <https://wiki.bbchallenge.org/wiki/BB(3,5)>
[ref148]: <https://bbchallenge.org/4RB3RA1LC2RB1RZ_3LC3LA4LA2RB3LB_3RA1LA3LC2RC4LB&status=halt>
[ref149]: <https://discord.com/channels/960643023006490684/1573798756229316681/1577710760631734312>
[ref150]: <https://bbchallenge.org/2LD4LD1RA3LB2LC_2RB0LC1RA2LD2RB_0LB2LC1RC4LA1RD_1RD0LC3LC1RZ4RB&status=halt>
[ref151]: <https://bbchallenge.org/2LC4LB3LB3LD1RA_2RE2LB1RB1RA4LA_3LB3LE1RC3LA2LA_0RD4LD4LD3RD3RE_1RZ0LE1RC2LD2RE&status=halt>
[ref152]: <https://bbchallenge.org/3RD0LC3RB1LA0RD_4RD2LF4RB3LF1RB_4RE2RB1RZ1LC4RA_3LF4LE4RD3LE1RD_1RA4LE1RB3RC2LE_0RD4LF4LC3RA2LF&status=halt>
[ref153]: <https://bbchallenge.org/1RE4LA1RB3RC2LA_4RD2LF4RB3LF1RB_4RG2RB1RZ1LC0RG_3LF4LA4RD3LA1RD_1LG0LC3RB1LE0RD_1RE4LF4LC3RE2LF_3RD0LC0RC2LG4RG&status=halt>
[ref154]: <https://bbchallenge.org/4LC0RA0RA0RA0RA_1RF4LB1RC3RD2LB_4RE2LG4RC3LG1RC_4RH2RC1RZ1LD0RH_3LG4LB4RE3LB1RE_1LH0LD3RC1LF0RE_1RF4LG4LD3RF2LG_3RE0LD0RD2LH4RH&status=halt>
[ref155]: <https://bbchallenge.org/2LB0RA0RA0RA0RA_1LD0RA0RA0RA0RA_1RG4LC1RD3RE2LC_4RF2LH4RD3LH1RD_4RI2RD1RZ1LE0RI_3LH4LC4RF3LC1RF_1LI0LE3RD1LG0RF_1RG4LH4LE3RG2LH_3RF0LE0RE2LI4RI&status=halt>
[ref156]: <https://bbchallenge.org/4RG2LF2LF1LA4RC_3RC1RB4LN0LH0LC_0LB2RC2RC3RC3RC_0LH3LM2RD3RD0LE_1RN1RI2LE3LE4LK_0LA2LM2LF4RD4LK_1LM2LF2RG3RG1RZ_2LI4RB2LH3LH4RN_2LK1RI2RI3RI0RG_3LM1RJ2RJ3RJ0LF_2RL1LK2LK3LK1LL_1RB4RE0RI0RJ1LE_3RL1LM2LM3LM3LA_0LG4LL1RN3LA0LN&status=halt>
[ref157]: <https://bbchallenge.org/4RG2LF2LF1LA4RC_3RC1RB4LN0LH0LO_0LB1RO2RC3RC3RC_0LH3LM2RD3RD0LE_1RN1RI2LE3LE4LK_0LA2LM2LF4RD4LK_1LM2LF2RG3RG1RZ_2LI4RB2LH3LH4RN_2LK1RI2RI3RI0RG_3LM1RJ2RJ3RJ0LF_2RL1LK2LK3LK1LL_1RB4RE0RI0RJ1LE_3RL1LM2LM3LM3LA_0LG4LL1RN3LA0LN_0RC1LN------0RF&status=halt>
[ref158]: <https://bbchallenge.org/4LC2LF2LF1LA4RC_3RC1RB4LN0LH4RP_0LB3RC2RC3RC3RC_0LH3LM2RD3RD0LE_1RN1RI2LE3LE4LK_0LA2LM2LF4RD4LK_1LM2LF2RG3RG4LO_2LI4RB2LH3LH4RN_2LK1RI2RI3RI0RG_3LM1RJ2RJ3RJ0LF_2RL1LK2LK3LK1LL_1RB4RE0RI0RJ1LO_3RL1LM2LM3LM3LA_0LG4LL1RN3LA0LN_3LP1LO2LE4LP1LR_3RQ3RP---3LP4LR_2RR3RP---3RQ4RB_4RI------4LQ1RZ&status=halt>
[ref159]: <https://bbchallenge.org/4LC2LF2LF1LA4RC_3RC1RB4LN0LH4RP_0LB3RC2RC3RC3RC_0LH3LM2RD3RD0LE_1RN1RI2LE3LE4LK_0LA2LM2LF4RD4LK_1LM2LF2RG3RG4LO_2LI4RB2LH3LH4RN_2LK1RI2RI3RI0RG_3LM1RJ2RJ3RJ0LF_2RL1LK2LK3LK1LL_1RB4RE0RI0RJ1LO_3RL1LM2LM3LM3LA_0LG4LL1RN3LA0LN_2RP1LO2LE4LP1LS_3RQ2RP3LS3LP4LP_2RR3RQ3RS3RQ4RB_4RI---2RR3RQ1RZ_2RR---2LS4LQ3RQ&status=halt>
[ref160]: <https://wiki.bbchallenge.org/wiki/BB(2,6)>
[ref161]: <https://bbchallenge.org/1RB3RB5RA1LB5LA2LB_2LA2RA4RB1RZ3LB2LA&status=halt>
[ref162]: <https://www.sligocki.com/2023/05/20/bb-2-6-p3.html>
[ref163]: <https://bbchallenge.org/3RB1LC3LA2RA4LA4LB_5LA3RB5LB2RC1RZ4LA_5LB3LC1LA2RC2LC3RB&status=halt>
[ref164]: <https://bbchallenge.org/2LC4LB1RA3LB2LA5LA_2RD2LB1RB1RC4LA3LC_3RD4LC5LB1LC1RC5LC_1RZ3RD1RA2RD2RD0LA&status=halt>
[ref165]: <https://bbchallenge.org/4RC5LD5LB3LD5RA4RA_4RE5RA2RE2LB5LB4LB_3LD4LD1RD3LD5RC4RC_1RE4LD3RE2RA5LD4LD_4LD0LB1RZ1LE0RC2RA&status=halt>
[ref166]: <https://bbchallenge.org/1RC4LA2LA3RC1RE1RB_2RD2LF2RB3LF1RB0RB_0RE5RB0RB1LC4RE1LB_3LF4LA2RD3LA1RD1RZ_5LC0LC3RB1LE4RD3RD_0RC4LF2LF3RE1RE4LC&status=halt>
[ref167]: <https://bbchallenge.org/3LF4LF2LF3LF4RA5RA_0RG3RG4RE1LB4LB5LB_2LG3RC5RC0RG4RC1RZ_1LC4RD0LB1LD1RA5LF_5LA5LB2LB3LB4RE5RE_2RG3RG4LF1RE4LF5LF_5RG1RA3RD1LD0RA1RE&status=halt>
[ref168]: <https://bbchallenge.org/5LE5LB2LB3LB4RA5RA_0RG3RG4RA1LB4LB5LB_2LG3RC4RC0RG2LH5RC_1LC5RD0LB1LD5LF1RE_3LF4LF2LF3LF4RE5RE_2RG3RG4LF1RA4LF5LF_1RH1RE3RD1LD0RE1RA_1LC4RH0RH1RZ4RG2RB&status=halt>
[ref169]: <https://bbchallenge.org/5LE5LB2LB3LB4RA5RA_0RG3RG4RA1LB4LB5LB_2LG3RC4RC0RG2LH5RC_1LC5RD0LB1LD5LF1RE_3LF4LF2LF3LF4RE5RE_2RG3RG4LF1RA4LF5LF_1RH1RE3RD1LD0RE1RA_1LC4RH0RH2LI4RG5RH_1LH1RI1RI5RI1RI1RZ&status=halt>
[ref170]: <https://bbchallenge.org/3LF4LF2LF3LF4RA5RA_0RG3RG4RE1LB4LB5LB_2LG3RC4RC0RG2LH5RC_1LC5RD0LB1LD5LF1RA_5LA5LB2LB3LB4RE5RE_2RG3RG4LF1RE4LF5LF_1RH1RA3RD1LD0RA1RE_1LC4RH0RH2LI4RG4RJ_1LH1RI1RI5LJ1RI1RZ_1LH3RJ3RJ1RJ1RZ0RI&status=halt>
[ref171]: <https://bbchallenge.org/1RR1RA5LA5LF5RA1RS_2LG1RB0RS3LD1LN1RZ_0LD0RC2RC3RC3RC3RC_0LU4RC0LQ0LD2RI4RV_0LI1RE2RE3RE0LU5RE_4LP3LG2LG4RH5RB0LT_3LN2LG2LG4RE4LG5LM_1LP1RH2RH3RH1RF5RH_4RB0LP2LI3LI4RB5LI_2LK1RF2RJ3RJ4RJ5RJ_3RN2RN2LK3LK4LK5LK_3LK5RB2RL3RL4RL5RL_1RB1LM2LM3LM1LN5LM_1LM4RO1RJ0RL4LM5LM_4LK1RO2RO3RO0RO0RS_2RR1LP2LP3LP3LF5LP_2LG2LF0LA4RF---2RQ_4RV0RC0RS3RC4LN---_5LJ1RS2RS3RS4RV1LP_2LP5LT2LT3LT1LM5LV_0LU4LP2LU3LU4LM---_5RB5RV2RV3RV3LT5RQ&status=halt>
[ref172]: <https://wiki.bbchallenge.org/wiki/BB(2,7)>
[ref173]: <https://bbchallenge.org/1RB2LB3LA4LA3RA6RB3RB_2LA4RA3LB2RB5RA3RA1RZ&status=halt>
[ref174]: <https://discord.com/channels/960643023006490684/1084047886494470185/1573682633827815566>
[ref175]: <https://bbchallenge.org/5LB3RA1LC2RB6RA3LB1LA_2RC3LA5LB2RB4LA6LB4LC_3RA1LA3LC2RC5LC4LC1RZ&status=halt>
[ref176]: <https://bbchallenge.org/3LC2LA1RA0RA2LD5LD5LA_6RD2LB1RB1RC4LD1RZ1RB_0LD4LC5LB0LC1RC2LC6LC_3RD4LB1RA5LB6RD2LD4LD&status=halt>
[ref177]: <https://bbchallenge.org/3RC4LA5LA4RB3RE4LA1RE_2RD5LA5LC3LA5RB2RB1RZ_4RD5RB5LC2LC4RE4LC6RE_3LA4LA6LD3LA5RD2RD1LE_0RD0LC4RD1LE6RD4RB0LC&status=halt>
[ref178]: <https://bbchallenge.org/3LF4LF4RC3LF1RA4RA6LF_5LF5RA0LD1LB6RA5RE1LC_6LB3RC0RC6RB0RA2LB6RC_5LC4LD1RE1LD5LD3RB6RB_4RA5LD1RZ3LD1RE4RE6LD_1RC4LF4LF5RE5LF3RB2RB&status=halt>
[ref179]: <https://bbchallenge.org/3LF4LF2RD3LF4RA1RA6LF_5LF5RA0LC1LB0RA5RE1LD_2LB6RC2RE1LC6RG0RE6RB_6LG3RD0RD6RB3RC1RZ6RD_1RA5LG3RE3LG4RE1RE6LG_2RB5LF4LF5RE4LF3RB2RC_4RC5LG4LC1LB4LG3RB6LG&status=halt>
[ref180]: <https://bbchallenge.org/4RE3RF0LC1LA0RF3RE1LD_0RH4LC4LB3RA5LB5RC4RD_1RD6RC1RE1LC5RF5RE6RA_6LH3RD0RD6RA1RZ3RC6RD_4RF5LB1RD3LB2RE4RE6LB_3LG4LG0RB3LG2RF4RF6LG_2RA2RE4LG3RA5LG2RC2RH_5RB2LE2RC1LA6RF0RE6LH&status=halt>
[ref181]: <https://bbchallenge.org/1RH2LA2LA3LA3LE6LA---_2LL1RB1RR3LC---0RQ1RZ_0LD4RC2RC3RC3RC0RQ3RC_2LF1RP0LT0LD2RE---2RD_4RD---2LF4RG0RB---0LA_3LN2LF2LF4RQ4LF---6LL_1LO1RG2RG3RG------6RG_4RO0LO2LH3LH4RB---6LH_2LJ---2RI3RI4RI5RE6RI_3RN2RN2LJ3LJ4LJ1LL6LJ_3LJ---2RK3RK4RK---6RD_1RB1LL2LL3LL1LN1LN6LL_4LJ1RM2RM3RM0RM---0RR_1LL4RM1RI0RK4LL---6LL_6RB1LO2LO3LO3LE---6LO_5RK---6LP6LE---------_0LS1RT2RQ3RQ---0RQ6RT_6LI6LN2RR3RR---5RR5LS_0LS2RB2LS3LS4LL5LS---_0LH1RT0LP3LE------6RT&status=halt>
[ref182]: <https://bbchallenge.org/1RI1RA5LA5LF5RA1RS0RR_3LN1RB0RS3LD3LD1RZ6LP_0LD0RC2RC3RC3RC3RC6RC_0LU4RC0LQ0LD6LQ4RV4LR_0LI1RE2RE3RE0LU5RE6RE_4LP5RL2LG4RH5RB0LT6LG_6LQ4LM2LG4RE4LM5LM6LG_1LP1RH2RH3RH1RF5RH6RH_4RV0LP2LI3LI4RB5LI6LI_2LK1RF2RJ3RJ4RJ5RJ6RJ_3RN2RN2LK3LK4LK5LK6LK_3LK0LW2RL3RL4RL5RL6RL_1RB1LM2LM3LM1LN6RN6LM_1LM4RO1RJ0RL4LM5LM5RW_4LK1RO2RO3RO0RO0RS6RO_2RR1LP2LP3LP3LF5LP6LP_6LB2LQ0LA4RF5LY1RQ6LQ_2LG0RC0RS3RX4LN2RR6RQ_5LJ1RS2RS3RS0LW1LP6RS_2LP5LT2LT3LT1LM5LV6LT_0LU4LP2LU3LU4LM---6LU_5RR5RV2RV3RV3LT5RR6RV_6LY1RW2RW3RW4RW2RX6RW_5LY0RC2RX3RX5LY1RX6RX_1LM5RW2LY3LY1RF1LY6LY&status=halt>
[ref183]: <https://wiki.bbchallenge.org/wiki/BB(2,8)>
[ref184]: <https://bbchallenge.org/4RB1LB3LA2RA2RA0LB2LA6LA_7LB5LB1LA2RB6RA2RB4RA1RZ&status=halt>
[ref185]: <https://bbchallenge.org/0RC3LB5LA2RA4LB6LA7LC6LC_2LA3RB1LC2RA3RB6LA2RA1RZ_3RB1LB3LC2RC7LC4LC7LA5LC&status=halt>
[ref186]: <https://bbchallenge.org/3LC2LA1RA0RA2LD5LD5LA5RC_6RD2LB1RB1RC4LD1RZ1RB1RA_0LD4LC5LB0LC1RC2LC7LC6LC_3RD4LB1RA2LC6RD2LD4LD7RD&status=halt>
[ref187]: <https://bbchallenge.org/3RC4LA5LA4RB3RE4LA1RE3RB_2RD5LA5LC3LA5RB2RB7RB0RE_4RD5RB5LC2LC4RE4LC6RE7LE_3LA4LA6LD3LA5RD2RD1LE1RZ_0RD0LC4RD1LE6RD4RB0LC7RB&status=halt>
[ref188]: <https://bbchallenge.org/7LD4LA4RD1LA2RD5LA6RB3LF_5RD3RE0LA1LB0RE3RD1LC1LB_6LF7RC0RC6RB6LC2RC6RC5RA_5RA5LF1RZ2LE1RD5RD6LF7LF_7LF4LF4RC1RE1RE5RE6LF7LF_2RB4LF4LF3RB4LA5LF6LF1LB&status=halt>
[ref189]: <https://bbchallenge.org/3LF4LF1RZ3LF2RA5RA6LF7LE_6LF7RB0RB6RD4RA7RG6RB3RC_5RB6RC0RE1LC4RA7RE6RD2LE_5RE3RA0LC1LD1RA3RE1LB1LD_5RA5LG7LB3LG2RE5RE6LG3LB_2RE2RD4LF3RD2RC5LF6LF1LD_4LC4RG4LG3RD4RC5LG3LE7RC&status=halt>
[ref190]: <https://bbchallenge.org/5RD3RE0LB1LA1RE3RD1LC1RZ_0RH6RB4RD1LB0RE7RD6RA7LE_6LH3RC0RC6RA7RE1RD6RC3RB_5RE5LG1RA3LG2RD5RD6LG4RG_3LF4LF5LH3LF2RE5RE6LF3RE_2RB2RA4LF3RA2RD5LF2RH2RC_0RH1RC4LG3RA4LB5LG7RH7RB_0RG6RE7RC1LA6RE0RD6LH3RB&status=halt>
[ref191]: <https://bbchallenge.org/7RB2LA4LA4LA3RA6RB2RB2LB8RA_1LA8LB1RB4LB5RA6RA1RZ5RB1RB&status=halt>
[ref192]: <https://bbchallenge.org/7LC3LB5LA2RA4LB6LA4LC3RA6LC_8RA3RB1LC2RA3RB6LA2RA3RC1RZ_3RB1LB3LC2RC5LC4LC0LA0RA8LC&status=halt>
[ref193]: <https://bbchallenge.org/7LC3LA1RA6RD2LD5LD5LA8RA0LA_6RD2LB1RB1RC4LD0RD1RB1RZ2RC_0LD4LC5LB0LC1RC2LC6LC3RC8LD_3RD4LB1RA2LC6RD2LD4LD7RA8LD&status=halt>
[ref194]: <https://bbchallenge.org/7LD4LA4RD1LA2RD5LA6RB3LF1RZ_5RD3RE0LA1LB0RE3RD1LC1LB1RZ_6LF7RC0RC6RB6LC2LB6RC5RB2LB_5RA5LF4RC2LE1RD5RD6LF7LF1RZ_7LF4LF8RC1RD1RE5RE6LF7LF1RZ_2RB4LF4LF3RB4LA5LF6LF1LB1RZ&status=halt>
[ref195]: <https://bbchallenge.org/5RD3RE0LB1LA1RE3RD1LC3RA8LC_0LA6RB4RD1LB0RE7RD6RA8RH2LA_6LH3RC0RC6RA8RE8RD6RC3RB0RG_5RE5LG1RA3LG2RD5RD6LG1RA1RA_3LF4LF1RA3LF2RE5RE6LF1RA1RA_2RB2RA4LF3RA2RD5LF2RH7RB2RC_0RH6RE4LG3RA4LB5LG7RE7RB8RC_0RG4RB7RB1LA6RE0RD6LH1RZ8RB&status=halt>
[ref196]: <https://bbchallenge.org/2LB7LG3RI3RH7LG4RB6RC7RA8LH_5LG0RF0LE1LB1RF0RD1LC7RD8RC_6LH3RC0RC6RB7RA6RH6RC7LI1RC_5RF5LE2RA3LE4RD5RD6LE7LE8LI_3RB6RE4RD1LE4LE5LE6RB2LC1RA_3LG4LG6RH3LG4RF5RF6LG2RA1RA_3RB2RB4LG0RD4LG5LG6RF7LG8RA_6RG7RA7LI1LB6RF6RB6LH7LH8LG_8RA4RB4RB0RH4LI6RE5LA7LI1RZ&status=halt>
[ref197]: <https://bbchallenge.org/6LH3RA0RA6RB3RD0RC6RA7LH8LH_5RC3RE0LD1LB1RE3RC1LA7LI8LI_5RE5LG7LD3LG2RC5RC6LG5RG8LC_5RF6RD4RC1LD4RG4RC6RB7LD1LJ_3LF4LF5LA3LF2RE5RE6LF0LF0RG_0LE2RB4LF3RB2RC5LF8RI4RG7RI_0RI7LD4LG3RB4LD5LG6RA7RG2RI_4RB4RB8LH1LB4RB4RB6LH7LH8LH_5RG8LC1RZ6LA8RE1RI6RA8LC8RI_1RA1RA1RF1RJ1RA1RA2LJ1RA1RA&status=halt>
[ref198]: <https://bbchallenge.org/3RK1RL---1RA---1LA1RA------_1RC5LB7LB4RG2LB3LB0LB1RB1LB_6RC8RC4RC5RC4LK1RC0LB2RC7LK_5RI0LD3LD3LJ4LF7LD5LD---2LD_5LB5LE7LE3RH0RE3LE6LE0RE1LE_5LI0LF3LF0RB5RB7LF5LG5RI3LJ_1RG0LF2LJ2RG4LJ4LG7RL5RG2LF_0RE7LH---2RH4RJ3LH4LH7RH---_1RI4LC8RI2RI0LF6RI6LL5RI3LK_3LE0LF2LF3LD1RZ7LJ5LG7LD---_6RF4LH8LB3LL3LK8LD1LG---8LE_4RK2RK3LL2LK3RG3RE1RA------&status=halt>
[ref199]: <https://bbchallenge.org/0LH1RA---------5RA---0LG3LE_2LE1RB1RF3LC---1LL---------_0LD4RC7RC8RC8RC5LG8RC6RH---_0LQ1RA7RD8RD1RZ5RA0RD0LA0LD_---6LN1RF8RD1LL---0RD2LF4RG_0LO---7RF8RF---6LQ6RF2LF4RD_1LP1RG7RG8RG---5RG---5LG5LE_7LM0LP------4RB5LH---2LH3LH_2LJ---7RI8RI4RI---6RI------_8RN7RN------4LJ---6LJ2LJ3LJ_3LJ---7RK8RK4RK------------_1RB1LL------1LN------2LL3LL_4LJ1RM7RM8RM0RM---0RO------_1RB4RM1RI0RK4LL---6LL------_6RI2LO7RO---3LE---5LO2LO3LO_---1LP------3LE5LP---2LP3LP_0LQ7RE------4LL---6LQ2LQ3LQ&status=halt>
[ref200]: <https://bbchallenge.org/7RB2LA4LA4LA3RA6RB2RB2LB8RA9RB_1LA8LB1RB4LB5RA6RA9RA5RB1RB1RZ&status=halt>
[ref201]: <https://bbchallenge.org/5LH1RB7RA------7RG---0LJ---7RE_0RH3RB2RE1LB3RI2LB6RG1RA7LB7RD_6LH1RC6RC6LC0LC2LC1LC7RJ8LC5RD_7LI5RD6RD4LF3RD8RD4LE4LF2LJ4RD_2LC5RE6RE4LF3RE1LE9LF7LE5LD9LE_5LJ5RD5RB4LF2LE1LF2LF9LB5LD0RB_5RD1LG1RB4LG9LG1LG2LG7LF5LG2LE_3RI0RH9RC6LH0LH2LH1LH0RH4LH9LH_4RI6RI5RI1LJ8RI5RF3RI7LJ4LH9RI_3RD1LG2LG7LB3LC8LG3LH1RZ0LD2LJ&status=halt>
[ref202]: <https://github.com/maxilism/busy-beaver-research/blob/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/zfc-358-cdag-milestone/zfc_diag.tm>
[ref203]: <https://github.com/maxilism/busy-beaver-research/blob/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/zfc-358-cdag-milestone/PROOF.md>
[ref204]: <https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bb-x-2/reinhardt-613-milestone/table.tm>
[ref205]: <https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bb-x-2/reinhardt-613-milestone/README.md>
[ref206]: <https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bb-x-2/berkeley-840-milestone/data/table.json.gz>
[ref207]: <https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bb-x-2/berkeley-840-milestone/README.md>
[ref208]: <https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bb-x-2/limit-club-berkeley-874-milestone/data/table.json.gz>
[ref209]: <https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bb-x-2/limit-club-berkeley-874-milestone/README.md>
[ref210]: <https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bb-x-2/hyper-limit-club-berkeley-919-milestone/data/table.json.gz>
[ref211]: <https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bb-x-2/hyper-limit-club-berkeley-919-milestone/README.md>
[ref212]: <https://discord.com/channels/960643023006490684/1578521460786471002/1578776076954370259>
[ref213]: <https://bbchallenge.org/1LK0LF_1LB1LD_0R-1LI_1LD0LN_0RA1RE_1RX1RP_0RG0RQ_0RH1RQ_0LW0RS_1LM1LJ_1LF1RK_0LD1LQ_1LT1LT_0LJ1LN_0RW0RE_1LL0RP_0RC1LU_1RG1RH_0RK1RS_0RI0RM_0LU0LR_1RF1RA_0LB0RO_1RH1RV&status=undecided>
[ref214]: <https://github.com/apgoucher/wa0_beeper/blob/master/q5/README.md>
[ref215]: <https://github.com/hzyhhzy/laver-table-results/blob/main/busy-beaver/row17-26x2/transitions.txt>
[ref216]: <https://github.com/hzyhhzy/laver-table-results/blob/main/busy-beaver/critical-sequence-iterates/markerless/R9-27.txt>
[ref217]: <https://github.com/hzyhhzy/laver-table-results/blob/main/busy-beaver/critical-sequence-iterates/markerless/README.md>
[ref218]: <https://github.com/hzyhhzy/laver-table-results/blob/main/busy-beaver/critical-sequence-iterates/markerless/R17-29.txt>
[ref219]: <https://github.com/hzyhhzy/laver-table-results/blob/main/busy-beaver/critical-sequence-iterates/markerless/R33-30.txt>
[ref220]: <https://github.com/hzyhhzy/laver-table-results/blob/main/busy-beaver/critical-sequence-iterates/bb34/transitions.txt>
[ref221]: <https://github.com/hzyhhzy/laver-table-results/blob/main/busy-beaver/critical-sequence-iterates/bb34/README.md>
[ref222]: <https://github.com/hzyhhzy/laver-table-results/blob/main/busy-beaver/critical-sequence-iterates/bb37/transitions.txt>
[ref223]: <https://github.com/hzyhhzy/laver-table-results/blob/main/busy-beaver/critical-sequence-iterates/bb37/README.md>
[ref224]: <https://bbchallenge.org/2LI1LD1RA_2LB2LB2LL_0RE1RC1RJ_1LD2LB0LK_2LG2LI1RE_0RF0RF1RG_2LE2RJ1RG_0LM2LH1LH_1RL2RO0LN_1RZ1LA2LM_0RF0LK0RE_1RA1LH1RI_1RC1LM2RN_2RD0RN1RJ_2LL2LL1RO&status=undecided>
[ref225]: <https://github.com/hzyhhzy/laver-table-results/blob/main/busy-beaver/q5-15x3/transitions.txt>
[ref226]: <https://bbchallenge.org/1LG3LA2LJ1LA_3LC3LF3RE1RB_1LA1LA3LE1RC_3LE0RB3LE1RD_3RZ2LA2LA0LH_3RH3RD0RF1RB_1RD3LG3LG3LC_2RE2RH1LH3RI_2RE1RI0LG2RG_0RF2LJ3LG2LJ&status=undecided>
[ref227]: <https://github.com/hzyhhzy/laver-table-results/blob/main/busy-beaver/q5-10x4/transitions.txt>
[ref228]: <https://github.com/maxilism/busy-beaver-research/blob/dbf59fa2930e2c01f21978e80c213a74956fbea7/support/verification/laver-table-yarn-milestones/88.txt>
[ref229]: <https://github.com/maxilism/busy-beaver-research/blob/dbf59fa2930e2c01f21978e80c213a74956fbea7/support/verification/laver-table-yarn-milestones/README.md>
[ref230]: <https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/laver-table-yarn-27-35-milestones/lty-35x3.tbl>
[ref231]: <https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/laver-table-yarn-27-35-milestones/README.md>
[ref232]: <https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/laver-table-yarn-27-35-milestones/lty-27x4.tbl>
[ref233]: <https://bbchallenge.org/1RB0RA0RA3RN3RA_0RC4LB1RB0RJ0RA_1RD3LP2LA1RK0RC_1RE0LR4LC4LT0RA_1LF2RE0RA1RE3LP_0LG2LF1LF3RN4RF_3RH3LG4LI1LG0RA_0RI3RH3RQ1RH0RP_4LK2RI1RJ3LG3RN_0LN1LE1RJ1RJ3LQ_4LL0RH4LK1RK2RN_0RM2LL2RM4LM0RA_4LJ2LS2RF4LM3RA_4LO0LD4LD3LM4LD_1RP2LO0RA4LO0RA_1RQ4RJ1RP0RE3RP_0LR4LT0LO2RI2LG_1RZ2LL4LK3LR0RA_0RK4LS3LQ3LS3LS_3LO3LT4LB3LS4LT&status=undecided>
[ref234]: <https://github.com/maxilism/busy-beaver-research/blob/c0396d03e473f79464be1397bb89949c06eae802/support/verification/bbi/sparse-lty-89-93-milestones/README.md>
