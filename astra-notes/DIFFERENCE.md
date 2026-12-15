# Difference tests from a finite list of possible names

[Catalogue](RESULTS.md) · [Agda proofs](../agda/Shared/Difference/) · [PX proofs](../theories/Shared/Difference/)

A test receives a program naming a point. Can we instead give it an arbitrary name of the point and an upper bound on the length of a shortest program for that point? At level ω the useful fact is that **the same two candidate programs can be reused at every finite rank**, however high the first rank is. One further program handles the time before the first hit.

The construction below works for finite sequences of singleton and infinite Cantor blocks. It also handles any fixed finite number of answers. Its main simplification is to **improve a single entry of one covering witness**. The proof never selects a minimum for each simulated program, computes a maximum over completions, or decides that the simulations have stopped changing.

A *Markov description* here supplies an index. [Markov's principle](MARKOV.md) is a separate axiom about double negation. All the Agda results here check in safe mode. The [internal PX proofs](PX-OMEGA.md) check in base mode.

## The question

M. Hoyrup and C. Rojas, *On the information carried by programs about the objects they compute* ([arXiv:1409.6977](https://arxiv.org/abs/1409.6977); STACS 2015, [doi:10.4230/LIPIcs.STACS.2015.447](https://doi.org/10.4230/LIPIcs.STACS.2015.447); Theory of Computing Systems 61(4), 2017, [doi:10.1007/s00224-016-9726-9](https://doi.org/10.1007/s00224-016-9726-9)) prove that the two descriptions give the same classes at every finite level of the effective difference hierarchy. Their §6 asks: "Determine for which levels of the effective difference hierarchy the Markov-model and the K-model are equivalent. We know from Theorem 4 that the equivalence holds for the finite levels. What about the level ω?" The paper does not define level ω. [Levels](../agda/Shared/Difference/Omega/Levels.agda) uses the definition in M. Hoyrup, *Topological aspects of representations in computable analysis* (habilitation, Université de Lorraine, 2023, p. 59): the sets $\bigcup_n A_{2n+1}\setminus A_{2n}$ for a computable growing sequence of effective opens. A point lies in such a set exactly when its least hit exists and is odd.

**At ω both translations are checked for every numbering with a stated interface.** [Numbering](../agda/Shared/Difference/Omega/Numbering.agda) asks for enumeration by stages, index tests read by stages, a description length with a computable finite list of short codes, and one instance of the recursion theorem with parameters: a fixed point for the procedure that switches between three candidates according to the least rank reported for its own index. [Classes](../agda/Shared/Difference/Omega/Classes.agda) defines both classes over an effective space with effective finite intersections. With excluded middle as a hypothesis it proves that a Markov description yields a K description computed from the test code alone, and that a K description yields an index test computed from the family alone. The latter is a Markov description wherever that index test has a code. The [tree numbering](../agda/Shared/Difference/Omega/Trees.agda) satisfies the interface, and [Scott](../agda/Shared/Difference/Omega/Scott.agda) gives a space in which every hypothesis of the forward translation holds.

**PX programs are an instance with a universal program.** [PX.Numbering](../agda/Shared/Difference/Omega/PX/Numbering.agda) takes as codes the PX closures whose atoms are among the fourteen atoms of PX code, closures and truth values, measured by their number of pairs. Stage $s$ runs a code on the input and within the depth of applications that the $s$-th pair of the diagonal enumeration gives, by an [evaluator](../agda/Shared/Difference/Omega/PX/Evaluator.agda) that is sound and complete for the evaluation relation transcribed from the kernel. So $W_e$ is the set of members of the lists $e$ returns for numerals, and $I_q$ the set of names for which the test returns $q$ on some input, as in the PX theorems. A [PX self-interpreter](../agda/Shared/Difference/Omega/PX/Interpreter.agda) gives that evaluator's result as a value; the [fixed point](../agda/Shared/Difference/Omega/PX/Fixed.agda) is a PX program that rebuilds its own code by self-application and runs the test and the three sources through the interpreter. [Effective](../agda/Shared/Difference/Omega/Effective.agda) adds to the interface a family of opens for each code and a code for the index test read off that family; for PX the family of $u$ gives at bound $k$ and rank $q$ the basis indices $u$ returns for $[k,q,i]$, and the [test](../agda/Shared/Difference/Omega/PX/Backward.agda) is a PX program, computed from $u$ by a PX program, that reports exactly the ranks the test read off the family reports. [PX.Classes](../agda/Shared/Difference/Omega/PX/Classes.agda) states the result on any effective space, with excluded middle as a hypothesis: the Markov class is contained in the K class, and every K class whose family is a PX program is a Markov class. In the two-case form of `Correct`, `classes₂` states the same inclusions with no classical step; [Levels](../agda/Shared/Difference/Omega/Levels.agda)`.toDω`, which reads the two cases as membership in $D_\omega$, is the one use of excluded middle. With PX as the machine, [Complexity](../agda/Shared/Difference/Omega/PX/Complexity.agda) checks both computable bounds between Kolmogorov complexity, the length of a shortest PX program computing a Type-2 name, and the length of a shortest name: a program of length $k$ computing a name gives a name of length $k+c$, and a name of length $k$ of a point in some basic open gives a program of length $k+c'$ computing a name, both by PX programs. So on a space whose points each lie in a basic open the K classes are the same with either bound. [Names](../agda/Shared/Difference/Omega/PX/Names.agda) reads an index test on one kind of name on the other, by a PX program that applies it to the wrapped or listed name, so on such a space the Markov classes are the same whether points are given by the paper's numbering ν, PX programs computing a Type-2 name, or by enumerations. [Transfer](../agda/Shared/Difference/Omega/PX/Transfer.agda) states what acceptability of PX must mean for the result to pass to another machine, such as the paper's: translations of programs both ways that keep what they compute, lengthen by at most a constant (the invariance theorem), and are computed by programs of the machine that receives the translated program as data. From these hypotheses alone it proves that the machine's Markov classes, over programs computing Type-2 names, and its K classes, with coded families and K-complexity bounds, are those of PX; [Within](../agda/Shared/Difference/Omega/PX/Within.agda) identifies those PX classes with the ones above.

**For PX the Markov classes are the K classes of PX families.** [Forward](../agda/Shared/Difference/Omega/PX/Forward.agda) gives the forward translation as a PX program computed from the test's code by a PX program, given a PX program that computes finite intersections of basic opens. Every step of the search over certificates in [Enumerate](../agda/Shared/Difference/Omega/Enumerate.agda) is a PX program proved to give its Agda counterpart: the list of candidates of length at most $k$, in the order of `upto k` ([Search](../agda/Shared/Difference/Omega/PX/Search.agda)); the rank and stage tables, read off a numeral of the input so that every table is read off some numeral ([Grid](../agda/Shared/Difference/Omega/PX/Grid.agda)); the conjunction of the record checks of [Cells](../agda/Shared/Difference/Omega/PX/Cells.agda) over the cells and the union of their observations; and the score $2\sum(r_{ij}+1)+b$, $b=1$ exactly when some row is odd throughout, proved to be the score of the ω block ([Score](../agda/Shared/Difference/Omega/PX/Score.agda)). [Coverage](../agda/Shared/Difference/Omega/PX/Coverage.agda) proves, through the certificates of [Certificates](../agda/Shared/Difference/Omega/PX/Certificates.agda), that a point lies in the family's open of rank $q$ at bound $k$ exactly when Enumerate emits at bound $k$ an event of rank $q$ whose demands the point meets. The two are compared by the points they cover, since the events are lists of demands and the family gives basis indices, and the classes see only which points lie in which opens. So on a space whose finite intersections a PX program computes, `PX.Classes.Intersections.translations` proves with no classical step that the family of a test and the test of a PX family are each computed from the other code by a fixed PX program, and `equal₂` that the Markov classes are exactly the K classes whose family is a PX program; `equal` reads it as membership in $D_\omega$, and `Machines.transferred` gives the same equality for every machine acceptable in the sense of Transfer.

**Not checked.** The two translations between PX programs and a textbook machine that Transfer takes as hypotheses. That a given space's finite intersections are computed by a PX program is a hypothesis of the equality; the paper's computable intersection of two basic opens gives one on paper. A K class whose family is an arbitrary Agda function is not shown to be a Markov class; the paper's K classes have effective families, which for PX are the PX families. Levels beyond ω are treated [below](#beyond-ω).

## Beyond ω

**Level α along a presentation.** [Presentation](../agda/Shared/Difference/Levels/Presentation.agda) gives an ordinal α by a decidable strict order on ranks coded by natural numbers, irreflexive, transitive, trichotomous and well-founded, with the parity of each rank and of α fixed by four laws: a rank with no immediate predecessor is even, a successor has the other parity, and likewise for α. For a growing family the level holds the points whose least β with $x\in A_\beta$ has parity different from that of α (A. S. Kechris, *Classical descriptive set theory*, 22.E). At the natural presentation of ω this is the definition used above, and the two-case form is that of the ω theorem. Each field has one use. The decidable order tracks the least rank reported so far; irreflexivity and transitivity make that tracking settle below every report; trichotomy makes the least hit the β of the definition; well-foundedness gives a least hit from a hit, with excluded middle; the parities choose sources; the codes let index tests report ranks. [Classes](../agda/Shared/Difference/Levels/Classes.agda) defines the two classes there.

**What the ω proof needs of a presentation: a normal form.** [Form](../agda/Shared/Difference/Levels/Form.agda) asks for a block code built from singletons and powers of ω as in [the block construction](#multiple-blocks-and-more-than-two-answers), a map of ranks into it that keeps and reflects the order and keeps parities, a map back that keeps the strict order and parities, and a computable slot of each rank, its block and parity, on which alone the source a strategy copies depends. Index tests are read through [Tracking](../agda/Shared/Difference/Levels/Tracking.agda): the least rank reported by each stage, which settles below every report, and the recursion theorem with parameters for the procedure that copies the source of that slot. [Forward](../agda/Shared/Difference/Levels/Forward.agda) then proves the translation as at ω and builds its own traces: one switching procedure per strategy, its records, and an open for every certificate that a decision procedure accepts, scored in the block code and carried back. [Search](../agda/Shared/Difference/Levels/Search.agda) reads a hit of any stack of power blocks as a way to its block and a stage per cell, so no trace is supplied. [Reverse](../agda/Shared/Difference/Levels/Reverse.agda) uses nothing about the order. [Theorem](../agda/Shared/Difference/Levels/Theorem.agda) states the classes on any effective space, with excluded middle only to read the two-case form: the Markov class is contained in the K class, and the K class in the class of index tests given by procedures, which is the Markov class wherever those have codes. [Decoded](../agda/Shared/Difference/Levels/Decoded.agda) tracks the single-code tests of Classes at every presentation, leaving only the fixed point to the numbering.

**ω·2 is a theorem for tree and PX programs.** [OmegaTwo](../agda/Shared/Difference/Levels/OmegaTwo.agda) gives the natural presentation, $n$ and $\omega+n$ coded by $2n$ and $2n+1$, and its normal form, two powers of ω stacked; a strategy copies one of five sources. With index tests given block by block, one code reporting the lower ranks and one the upper, [TwoTests](../agda/Shared/Difference/Levels/TwoTests.agda) tracks them for every numbering. [Trees](../agda/Shared/Difference/Levels/Trees.agda) and [PX](../agda/Shared/Difference/Levels/PX.agda) build the fixed point: two trackers and a selection by the lower least rank, then by the upper one. So the family computed from the two test codes alone is correct at ω·2 at every bound admitting a name of the point, for tree programs and for PX programs, and the classes are related as at ω. [Examples](../agda/Shared/Difference/Levels/Examples.agda) computes the family at bound zero: a lower test reporting 1 gives an open at 5, an upper one an open at $\omega+5$, and with both the upper certificate reads a lower record and gives $\omega+0$. Reading one code with interleaved ranks as two block codes needs a split of codes, which for an abstract numbering is a paper step. For tree programs [Interleaved](../agda/Shared/Difference/Levels/Interleaved.agda) writes the split: two tree programs halve the even and the odd reports of a test, the least decoded rank is that of the two blocks, and the fixed point of the two blocks is that of the decoded switching procedure. So for tree programs the theorem at ω·2 is about the Markov class of Classes itself, one code with $2n$ for $n$ and $2n+1$ for $\omega+n$.

**ω².** [OmegaSquared](../agda/Shared/Difference/Levels/OmegaSquared.agda) gives the natural presentation, coded by the diagonal enumeration, and a normal form: one power block whose exponents are a single label, $\omega\cdot i+n$ being $i$ labels with tail $n$.

**One fixed point for every computed presentation.** A presentation is computed by programs of a language when every code decodes to a rank and programs of the language compare two codes in its order and give the slot of a code. For such a presentation [TreeSwitching](../agda/Shared/Difference/Levels/TreeSwitching.agda) and [PXSwitching](../agda/Shared/Difference/Levels/PXSwitching.agda) give the fixed point of the decoded switching procedure as one program, built from the two programs: a tracker that keeps the least code reported so far with the comparison program, the slot of that code, and the history of the source at that slot, picked from a list of sources; the PX program rebuilds its own code by self-application. So at every presentation with a normal form computed by tree programs, or by PX programs, the classes of Classes are related as at ω for that language, with no hypothesis on the numbering. [TreeOrders](../agda/Shared/Difference/Levels/TreeOrders.agda) and [PXOrders](../agda/Shared/Difference/Levels/PXOrders.agda) write the comparison and slot programs at ω·2, codes of one parity comparing as their halves, and at ω², pairs compared lexicographically after unpairing. So at ω·2, one interleaved index test, and at ω² the theorem holds for tree programs and for PX programs with no hypothesis.

**Every level below ω^ω.** Write $0<\alpha<\omega^\omega$ in Cantor normal form, $\alpha=\omega^{e_1}+\dots+\omega^{e_m}$ with $e_1\ge\dots\ge e_m$. [Cantor](../agda/Shared/Difference/Levels/Cantor.agda) presents α by the stack of its exponents: a rank is a rank of the lower summands or one of the last, a point for $\omega^0$ and for $\omega^{k+1}$ the vector of its $k+1$ coefficients compared lexicographically. It proves the order decidable, trichotomous and well-founded, the four parity laws from the sorting of the exponents, and the normal form: the block code of [VectorBlock](../agda/Shared/Difference/Levels/VectorBlock.agda), whose power blocks have these vectors as ranks, with componentwise sum as natural sum, so that both maps are the identity and the slot is the block and the parity of the last coefficient. Codes are read by the diagonal enumeration, a first component 0 selecting the last summand, and coefficients by unpairing again. [CantorTrees](../agda/Shared/Difference/Levels/CantorTrees.agda) and [CantorPX](../agda/Shared/Difference/Levels/CantorPX.agda) build the comparison and slot programs along the stack, each PX program a closure over those of the last summand and of the summands below. So for every α below ω^ω with this presentation, ω·k and ω^k among them, and for tree programs and for PX programs, the Markov and K classes at level α are related exactly as at ω, with no hypothesis (`At`, `AtMultiple`, `AtPower`).

**Normal forms below ε₀.** [Powers](../agda/Shared/Difference/Levels/Powers.agda) states what the block code asks of a power block: a decidable well-order with a least element and a successor, a parity on which a tag writes, a natural sum strictly increasing in each argument, and codes; it builds the block code for every such block, and [Stacks](../agda/Shared/Difference/Levels/Stacks.agda) presents every stack of singletons and such blocks with no singleton below a power, with its parity laws and normal form. Cantor above is its instance with vectors. [CnfBlock](../agda/Shared/Difference/Levels/CnfBlock.agda) gives the power block of $\omega^a$ for every Cantor normal form $a\ge1$ of [Ordinals/Cantor](../agda/Shared/Ordinals/Cantor.agda): a rank is $\lambda+n$, its limit part a normal form with exponents in $[1,a)$, compared lexicographically; the natural sum inserts the exponents of one limit part into the other, and insertion is strictly increasing and commutes, which gives commutativity and strict monotonicity on both sides; well-foundedness comes from that of normal forms. [Epsilon](../agda/Shared/Difference/Levels/Epsilon.agda) so presents every $0<\alpha<\varepsilon_0$ in Cantor normal form, exponents again normal forms, with its normal form. So at every such level the classes are related as at ω for every numbering with the fixed point of its switching procedure, and for tree programs and PX programs as soon as programs compare its codes and give their slots (`WithTrees`, `WithPX`).

**Where it stops.** The recursion through the exponents goes through for the normal forms; it stops at the programs. Below ω^ω a rank is a vector of fixed length and the comparison programs are built by recursion in Agda along the stack and the length. From ω^ω on, the limit part of a rank has unboundedly many summands, so comparing two codes needs a loop for tree programs or self-application for PX programs, decoding a term, checking it is in normal form below the exponent and comparing it lexicographically; those programs and their correctness are not written, so beyond ω^ω the theorem for tree and PX programs keeps that one hypothesis.

**Not checked.** Which computable ordinals beyond ε₀ have a presentation with a normal form; the sorted lists of exponent labels of [Rank presentations](PRESENTATIONS.md#a-supply-the-arithmetic-with-the-presentation) over an arbitrary presentation of the exponents are on paper there. Changing the presentation and the separation for one presentation of ω remain paper arguments. [Separation](../agda/Shared/Difference/Levels/Separation.agda) states the separation and shows that a presentation with a normal form cannot witness it except by separating families given by codes from arbitrary ones. The forward output is an Agda function of the test codes, as at ω.

## Statement and scope

Write $E_x=\{u:x\in B_u\}$ for the basic neighbourhoods of a point. An index $e$ is valid for $x$ when $W_e=E_x$. Assume a uniform enumeration of programs, a parameterized fixed point for enumeration, and an effective basis with effective finite intersections. Given $k$, we can compute a finite nonempty list $L_k$ of programs containing some valid index for every $x$ with $K(x)\le k$. Compile all descriptions up to length $k$, including invalid ones. There is no test of validity. In the other direction we can compute the length of a description compiled from $e$.

For the binary difference level $D_\alpha$, take the least rank $\xi<\alpha$ whose test succeeds. With no hit use $\alpha$. Accept if and only if its finite-tail parity differs from that of $\alpha$. Replacing each test by the union through its rank preserves this convention.

Under those assumptions, for the rank presentations described below, the two descriptions give the same classifications of computable points.

* The index description is a uniformly c.e. family $I_\xi$ on program indices. The answer must be correct on **every** valid index.
* The bounded description is a uniformly effective family of opens $V_{k,\xi}$. For fixed $k$ it need only be correct at points with $K(x)\le k$. The supplied name need not be computable.

The corresponding finite-colour claim assigns an answer to each singleton, colours an infinite block by the finite tail of its residual modulo $m>0$, and specifies a default answer. Compute the colour of the first hit, or use the default. For $m=2$, every infinite Cantor block starts at an even ordinal. Use the actual parities of the singletons and default, then compare the resulting bit with the default for acceptance.

**What is checked.** [The uniform numerical ω translation](OMEGA.md) builds and verifies finite batches of ranked observations for every numbering with the interface above, and a reverse compiler in a concrete tree numbering. For every presentation with a normal form Agda proves both translations with no supplied traces, and at ω·2 for tree and PX programs ([beyond ω](#beyond-ω)). PX proves both directions at [numerical ω](PX-OMEGA.md) and [ω·2](PX-BLOCKS.md), and now for [finite stacks of executable blocks](PX-GENERAL.md) with binary answers. The general program is instantiated at ω² and ω+1. The steps to the standard numbering listed [above](#the-question) and which ordinals have a presentation with a normal form remain mathematical arguments. [Rank presentations](PRESENTATIONS.md) compares three ways of choosing the order and gives a proposed separation when the order must stay fixed.

## Why the switch works

Fix a point and a slice. Choose a position $d$ in $L_k$ that names this point **in the proof only**. Write $t$ for the correct answer. Every complete strategy gives a program with its own index $e$. At stage zero its rank is the default. At later stages it follows the least rank yet seen for $e$ by finite dovetailing of the index tests.

1. At the initial stage and on each strict drop, record the rank and **all earlier emissions**.
2. Select the source for the current rank. Emit its entire finite approximation through the current stage.

The entire approximation matters. A source entered late may have reported an essential neighbourhood long before it was selected. Only the union of the outputs of the procedure must equal $W_e$. The compiled fixed point can have different timing.

A record is *compatible* if all its earlier emissions belong to $E_x$. Suppose it selects $d$ and there is no compatible record of smaller rank for this strategy. Until the next drop, copying $d$ can only add elements of $E_x$. Thus a next drop would itself give a smaller compatible record. The rank stays fixed. The previous prefix is safe and the procedure eventually emits all of $E_x$. Correctness on the resulting valid index forces the current colour to be $t$.

[Trace.forced](../agda/Shared/Difference/Copy.agda) proves this by induction on later stages. [Translation](../agda/Shared/Difference/Translation.agda) derives correctness on a stable trace from the index test. Every observed rank below the default must be genuine. Every hit must eventually rule out all strictly higher observed ranks. These requirements permit arbitrary finite delays.

## The calculation at ω

Use one program per triple $(a,i,j)$, with $a,i,j\in L_k$.

| Current rank | Source |
| --- | --- |
| No finite hit yet | $a$ |
| Finite even | $i$ |
| Finite odd | $j$ |

Fix $a$. Choose a finite record for each pair $(i,j)$. Intersect the positive tests for their prefixes. With $R$ the matrix of chosen ranks, put this open at

$$
2\sum_{i,j}R_{ij} + b(R), \qquad
b(R)=1 \iff \exists i\ \forall j\quad R_{ij}\text{ is odd}.
$$

Take the union for each score over all choices and all $a$. If a globally least covering witness exists, **none of its entries admits a smaller compatible record**. One replacement would decrease twice the sum by at least two, while the bit could increase by at most one.

* If $t=1$, an even entry on row $d$ would copy $d$ and force $t=0$. The entire row is odd.
* If $t=0$, an odd entry on column $d$ would copy $d$ and force $t=1$. No row can be all odd.

With no covering witness, assume $t=1$ and take $a=d$. For each pair the absence of any compatible finite record would force the initial colour 0. Hence for every pair there is a compatible finite record under double negation. Finite [double-negation shift](../agda/Shared/Difference/Finite.agda) gives a covering table under double negation, contradicting no hit. This proves the default case without extracting a table.

The general implementation charges $R_{ij}+1$ at the bottom block. That adds $2|L_k|^2$ to every score on the slice and leaves the classification unchanged. For two candidates and the matrix $((1,1),(0,0))$ the original score is 5 and the general score is 13. [Examples](../agda/Shared/Difference/Examples.agda) checks the latter by computation.

## Multiple blocks and more than two answers

Expand the Cantor normal form of $\alpha$, repeating powers according to coefficients. Add a conceptual default singleton at the top. Read the blocks from highest to lowest when making a strategy. For $\omega\cdot2+1$ these positions are the default, the singleton at $\omega\cdot2$, the second ω block, and the first ω block. Jumps can skip positions. Every strategy still specifies them all.

A singleton takes one candidate index. An infinite block takes a proposed colour $b$ other than zero and two indices $i,j$. The procedure copies $j$ when the current colour equals $b$ and $i$ otherwise. Thus for two colours there is just one proposal and the ordinary even/odd pair suffices. Zero is the fallback of this local decision. The default at the very top can be any colour.

### Generating a covering test

Fix the choices for all strictly higher blocks. In the current block $[\delta,\delta+\beta)$, choose one record **below the upper endpoint** for every completion. Records below $\delta$ are allowed. The test is the intersection of all the finite prefix tests. For a singleton, put that open at $\delta$. The default singleton is implicit and emits no open.

In an infinite block $\beta=\omega^\gamma$, let $m$ be the number of colours. The cells are $(b,i,j,k)$ where $k$ now ranges over lower-block completions. The following table defines the charge and the contribution to the colour test.

| Chosen rank | Charge | Colour available |
| --- | --- | --- |
| $r<\delta$ | $0$ | None |
| $r=\delta+\xi$ | $\xi+1$ | Tail of $\xi$ modulo $m$ |

Let $H$ be the Hessenberg natural sum of the charges of **all cells**. A proposal $b$ wins when

$$
\exists i\ \forall j\ \exists k\quad
\text{the cell } (b,i,j,k)\text{ is inside this block and has colour } b .
$$

Choose a winning colour if one exists and zero otherwise. Denote the result by $v$. Both the search and the fallback are finite computations on the chosen records. Put the open at

$$
\delta + m\cdot H + v.
$$

Multiplication by $m$ is on the **left**. It leaves the positive-exponent coefficients unchanged and multiplies the finite tail by $m$. Every score remains in the block. The extra one in $\xi+1$ distinguishes a record at the very start of the block from a record below it. Clipping both to zero would break the one-entry improvement argument. A proof based on maxima can use a different clipping convention.

[Score](../agda/Shared/Difference/Score.agda) stores positive exponents in a finite list with repetition and stores the finite tail separately. Concatenation adds multiplicities. A strict comparison exhibits a coefficient that increases with no decrease above it. For finite support in a linear order this agrees with comparing at the highest differing exponent. Adding the same coefficients preserves that witness. Furthermore, if $H<H'$, then for *all* colour codes $v,v'<m$,

$$
m\cdot H+v < m\cdot H'+v'.
$$

At a positive exponent the witness is unchanged. At the finite tail this is elementary multiplication of naturals. Since all high labels belong to the allowed exponent set for the block, no operation introduces an out-of-range exponent. To obtain canonical notation sort the finite list. The Agda representation allows permutations of the same multiset. In the external presentation take the union of the opens assigned to equal ordinals.

### Why a least covering witness is right

Work at its block, with its fixed prefix of higher choices.

1. **Each current choice needs an inside completion.** If all its chosen records lay below the block, fix that choice in the prefix. The same records would supply every remaining completion in the lower part. [Code.cover](../agda/Shared/Difference/Blocks.agda) would give a lower covering test. At the bottom there is no lower rank.
2. **Every chosen inside record is locally minimal.** Any smaller compatible record for that cell would still be below the upper endpoint. Replace just that entry. Its charge strictly decreases, even if the replacement falls below this block. By the calculation above the score decreases regardless of the new colour. [PowerBlock](../agda/Shared/Difference/PowerBlock.agda) constructs this replacement.
3. **The colour is forced.** If $t\ne0$, use $b=t$ and $i=d$. For each $j$ some completion is inside. Any such cell of a different colour would copy $d$, an impossibility. So $t$ wins. Conversely, take any winning $b$ and look at column $j=d$ of its winning row. Its inside witness has colour $b$ and copies $d$, so $b=t$. This also rules out all winners when $t=0$. [Matrix](../agda/Shared/Difference/Matrix.agda) implements the decision and proves these implications.

**Singletons require a different proof.** There is no room to improve their score within the block. Fix the current choice to $d$. Suppose the singleton's colour is wrong. For each lower completion, a chosen record below the singleton is already suitable for a lower test. If the chosen record is at the singleton, ruling out all lower compatible records would force the allegedly wrong colour. In either case a lower record exists under double negation. Combine the finitely many double negations and contradict the absence of a lower covering test. The same proof applies to the default, whose initial empty record is always available.

This trades the smaller matrices of a maxima-based construction for direct sums over more cells. It simplifies the proof and can increase the numerical scores and the size of the enumerated tests.

## Effectivity and what the interfaces assume

[Patterns](../agda/Shared/Difference/Patterns.agda) and [Opens](../agda/Shared/Difference/Opens.agda) unpack a hit as a finite certificate. It specifies the initial source, the block and higher choices, a rank for every required cell, and an actual stage for every requested record. The stage and rank checks are independent of $E_x$. The only requirements on $E_x$ are membership of individual outputs at stages strictly before the selected stages. Every stage has a supplied finite listing. The two directions `to-open` and `from-open` preserve the rank exactly.

With computable stage data and a decidable rank presentation, enumerate patterns, rank arrays and stage arrays by dovetailing. Their dimensions are finite and known from the slice and block data. Check the rank and drop constraints, then enumerate the finite intersection of basic opens at the computed score. This enumerates the required family without querying a negative fact about the supplied name. There is no complexity bound on how long one must wait for a covering test.

For the reverse direction take the compiled description length $k(e)$. At rank $r$, wait for a basis index in both the description of $V_{k(e),r}$ and $W_e$. On a valid index this is equivalent to membership at that rank. [Pullback](../agda/Shared/Difference/Pullback.agda) checks transfer of the least-hit and missing-hit cases assuming the bound is valid.

The formal construction accepts an explicit finite sequence of blocks. For ordinary Cantor notation below $\varepsilon_0$, each block supplies its positive exponent labels below $\gamma$. The argument also works given a computable presentation of the necessary exponent orders and block endpoints. For an arbitrary fixed computable ordinal one can choose such a presentation by giving a computable copy of its largest exponent with a top adjoined, the least label, and the finite list of exponent cutoffs for its Cantor terms. The construction takes each cutoff as a parameter. No algorithm for finding this decomposition in an arbitrary computable copy is established here.

Two implementation boundaries matter.

* [PX](PX-OMEGA.md) computes a fixed point, dovetails partial names, proves the switching implication and compiles the binary table into a program on finite tickets. Its [general finite-colour matrix lemma](../theories/Shared/Difference/matrix.px) takes the local hypotheses separately. The [PX compiler at ω·2](PX-BLOCKS.md) builds its own two traces and a five-source program. The [general PX compiler](PX-GENERAL.md) generates its own traces for every finite stack of blocks satisfying the interface. [Translation](../agda/Shared/Difference/Translation.agda) takes traces as parameters; [Levels/Forward](../agda/Shared/Difference/Levels/Forward.agda) supplies them from the fixed point for every presentation with a normal form.
* The size of a literal PX tree over unbounded atom names need not give finitely many programs of bounded size. Use an actual finite-alphabet description length, or supply the finite candidate list explicitly. [Proof search up to renaming](RENAMING.md) preserves the observations of a fixed checker under suitable renamings. That does not establish that two renamed enumerators name the same point.

## Exactly where a decision principle enters

A correctness proof conditional on a least hit or on no hit is enough for the ordinary external argument. A nonempty set of ordinals has a least element in the classical interpretation. The safe Agda translation takes the two cases separately. A hypothetical witness of a smaller score suffices to contradict minimality. The proof never has to decide that there is no smaller score.

A **uniform selector** would be a different theorem. For a stream of optional ranks, return a witnessed least hit or a proof there is no hit. [Selection](../agda/Shared/Difference/Selection.agda) proves that for any inhabited well-founded order with decidable comparison, this operation is equivalent to the limited principle of omniscience (LPO), formulated as decidability of existence for every decidable predicate on the naturals.

* Even with one rank, emit it at stage $j$ precisely when the predicate holds at $j$. A selector decides the existential.
* With LPO, decide whether any hit occurs. Given a hit, decide whether a strictly lower hit occurs anywhere and descend on accessibility. When none occurs the current hit is least.

The [internal PX equivalences](PX-BLOCKS.md#what-a-selector-would-cost) cover numerical and two-block index tests and open tickets. They quantify over total PX bit streams. The separate diagonal theorem excludes an executable decider even for these streams. [Comparisons built from bounded evaluation](RANK-REFLECTION.md) expose a further assumption. For that family, total outcome selection requires both the stream principle and induction for program predicates.

Markov's principle takes **double-negated existence** to existence for the relevant predicates. The selector would have to settle existence without that premise. The finite double-negation shift used here does neither search nor elimination of double negation on an unbounded witness. It combines a finite family of negative arguments into one contradiction.

## Checking the results

From the repository root, with the checkout-local Agda library list if present,

```sh
(cd agda && agda --library-file=../vendor/libraries Everything.agda)
cabal run -v0 prover-exp -- --no-markov theories/Shared/Difference/reverse.px
cabal run -v0 prover-exp -- --no-markov examples/Shared/Difference/omega.px
cabal run -v0 prover-exp -- --no-markov --recheck self/check.px theories/Shared/Difference/copy.px
cabal run -v0 prover-exp -- --no-markov --recheck self/check.px theories/Shared/Difference/matrix.px
```

[Examples](../agda/Shared/Difference/Examples.agda) instantiates the binary construction at $\omega$, $\omega\cdot2+1$ and $\omega^\omega$. It checks the source choices and computes scores for an odd row, a table with half its entries in a lower block, and an infinite residual with repeated exponents.
