# What an effective difference rank remembers

[Difference tests](DIFFERENCE.md) · [Catalogue](RESULTS.md)

Fix a computable well-order $A$ with computable finite-tail parity. The test uses the parity of the **least** hit. With no hit the answer is rejection. Use the convention that acceptance means a parity different from that of the order type. At $\omega$, odd means yes. A name enumerates the positive basic neighbourhoods of a point. A Markov test sees an index for that enumeration. A bounded test sees the name and an upper bound on the length of a shortest program for it.

These are three different assertions about preserving the level. The following arguments concern effectively countably based spaces. The separation uses a particular space. [Presentation](../agda/Shared/Difference/Levels/Presentation.agda) fixes what a presentation is and the level along it ([beyond ω](DIFFERENCE.md#beyond-ω)).

| Claim | Result |
| --- | --- |
| A. For each nonzero computable ordinal, choose a suitable presentation. | Checked for every presentation with a [normal form](../agda/Shared/Difference/Levels/Form.agda) and every numbering with the fixed point of its switching procedure ([Theorem](../agda/Shared/Difference/Levels/Theorem.agda)); a theorem for tree and PX programs at every ordinal below ω^ω in its [Cantor presentation](../agda/Shared/Difference/Levels/Cantor.agda); below ε₀ the [presentation with its normal form](../agda/Shared/Difference/Levels/Epsilon.agda) is checked, the programs comparing its codes are not written. That every computable ordinal has a presentation with a normal form is the paper argument of [A](#a-supply-the-arithmetic-with-the-presentation). |
| B. Start from an arbitrary presentation and allow a different presentation of the same type. | Paper argument. For infinite input levels a new copy of ω already suffices. |
| C. Preserve every individual presentation. | [Stated](../agda/Shared/Difference/Levels/Separation.agda), not proved. The paper construction below gives a counterexample at ω, even with computable parity; its rank budgets and [one requirement](../agda/Shared/Difference/Requirement.agda) against the reports of a bounded test are checked. A presentation with a normal form cannot witness it. |

The [PX presentation theorems](PX-BLOCKS.md#changing-the-rank-presentation) establish the reverse implication for arbitrary comparison and colouring programs on numerical codes. At $\omega\cdot2$ the forward compiler takes programs for reading and writing block coordinates. A verified example interleaves the two blocks in the underlying numerical coding. The [general PX compiler](PX-GENERAL.md) uses a finite stack of executable cuts, products and scores. The [single-power criterion](PX-GENERAL.md#exactly-what-a-single-power-needs) characterizes the operations required on the original codes for that method. The [diagonal theorem](RANK-REFLECTION.md#why-a-proof-search-can-miss-ordinary-ω) concerns the separate problem of recognizing valid presentations.

The reverse implication works in the original presentation in all cases. Use the description length compiled from the supplied index and enumerate intersections with its positive observations. In the forward direction A fixes the output presentation before seeing a test. B allows the new presentation to depend on the input. C must work with the supplied order itself.

## A. Supply the arithmetic with the presentation

For a fixed computable ordinal write its Cantor terms with coefficients expanded. Supply an order on exponent labels with the exponents of these finitely many terms distinguished. One can take a computable copy of the largest exponent with a new top and hardwire the finitely many required labels. Even when that exponent equals the original ordinal this uses only the underlying order. Sorted finite lists of these labels below the fixed Cantor list give the desired presentation. The finite tail is readable, block offsets are removable prefixes and merging lists implements natural sum. The [block proof](DIFFERENCE.md#multiple-blocks-and-more-than-two-answers) now applies to every test on this one presentation.

At numerical ω, [Uniform.agda](../agda/Shared/Difference/Omega/Uniform.agda) gives a concrete [effective translation](OMEGA.md). It does not need any information about how a particular input test will eventually change its answer.

**What the checked proof asks.** [Form](../agda/Shared/Difference/Levels/Form.agda) is the exact use the proof makes of the presentation: a map of ranks into a block code built from singletons and powers of ω, keeping and reflecting the order and keeping parities, a map back keeping the strict order and parities, and a computable slot, block and parity, on which the copied source depends. [Forward](../agda/Shared/Difference/Levels/Forward.agda) and [Theorem](../agda/Shared/Difference/Levels/Theorem.agda) prove both translations for every such presentation, given the recursion theorem for the procedure that copies by slot. The natural presentations of [ω·2](../agda/Shared/Difference/Levels/OmegaTwo.agda) and [ω²](../agda/Shared/Difference/Levels/OmegaSquared.agda) have normal forms. Below ω^ω the presentation of this section is checked with its normal form: [Cantor](../agda/Shared/Difference/Levels/Cantor.agda) stacks one block per summand, the ranks of $\omega^{k+1}$ being coefficient vectors compared lexicographically with componentwise sum as natural sum, so that both maps are the identity; well-foundedness and the parity laws are proved, and [tree](../agda/Shared/Difference/Levels/CantorTrees.agda) and [PX](../agda/Shared/Difference/Levels/CantorPX.agda) programs compute its order and slots. Below ε₀, with exponents themselves normal forms, [Epsilon](../agda/Shared/Difference/Levels/Epsilon.agda) checks it too: a rank of $\omega^a$ is a limit part with exponents in $[1,a)$ and a finite part, the natural sum inserts exponents, and again both maps are the identity; only the programs comparing its codes are missing. Over an arbitrary presentation of the exponents it remains on paper: carry a list into the code as it is and back by sorting. For a presentation of type ω a normal form gives a computable order embedding into the numbers, hence a computable bound on the predecessors of each rank.

## B. Put the finite histories in the order

The following argument uses only eventual stabilization. Take a computable binary approximation which converges on *every* program index. Only on valid indices does its limit have to be correct. There is no given countdown. Every difference test on a computable well-order supplies such an approximation by tracking its current least hit. A strictly decreasing sequence in the well-order is finite even at invalid indices.

For bound $k$, use the list of all short descriptions compiled to enumerators. For each pair $(i,j)$ form a fixed point that copies $i$ while the approximation on its own index is zero and $j$ while it is one. Record the stage and the previous emissions initially and whenever the bit flips. Copy the full current approximation at each stage.

A table chooses one record stage per pair. Its open requires all recorded prefixes to be contained in the supplied point. The table bit is one if some row consists entirely of ones. The initial table is always available.

**Use only actual record stages as coordinates of the output order.** Its elements are $(k,T,b)$ for such tables $T$ and bits $b$. A proposed element is decidable by finite simulation, since each cell names the exact stage to check. The validity of a stage as a record is independent of the point. Order first by increasing $k$, then by *decreasing sum of the table's stages*, then lexicographically by the stage vector, then by increasing bit. Use both bit positions for every table and put the open only at its own bit and its own slice.

Each slice is finite and nonempty. Thus this is one computable order of type ω with the advertised parity, even though there need be no computable bound on the size of a slice. A decidable infinite domain can be numbered in increasing order of the natural **codes** of its elements. No enumeration in ordinal order is required.

At a least covering table the sum of the stages is maximal. No entry has a later compatible record. Replacing just that entry would strictly improve the table regardless of the bit. If the selected source is genuine, the next flip would have a compatible prefix, so there is no next flip. The program names the point and the bit is correct. As in the [binary proof](DIFFERENCE.md#the-calculation-at-ω), a genuine row forces yes on positive points and a genuine column rules it out on negative ones.

[Histories.agda](../agda/Shared/Difference/Histories.agda) checks the changing stage labels, the record bound given a stabilization stage, and the maximal-table implication. The effective presentation and its order type are justified by the finite-group argument here.

Two refinements are useful.

* For an input order fixed in advance this new ω presentation can serve **all** difference tests using that order. Group by a computable pairing of test code and bound. Dovetail all enumerations, ignoring malformed ranks. Even a test with no correctness guarantee gives finite descending traces. A given test uses empty opens in the other groups.
* To insist on type $\alpha\ge\omega$, append an unused computable tail of type $\beta$ with $\omega+\beta=\alpha$. Use the raw parity of the final input prediction, including the parity at the default. Then the acceptance convention at $\alpha$ is unchanged. For $\alpha\ge\omega^2$ take $\beta=\alpha$ and reuse the input order. For $\alpha=\omega n+r$ take $\beta=\omega(n-1)+r$. This last description is per ordinal or with the finite parameters supplied. The uniform construction of the ω copy itself needs no decomposition. Finite levels can use the singleton construction with their finite order given.

This explains why changing presentation is powerful. The termination of each finite group is a mathematical fact used in the order-type proof. An algorithm that could identify the last record of every trace would provide much more information.

## C. One order where the two tests separate

We construct a computable copy $A$ of ω, a space $X$ and a property $P$ of its computable points. A single uniformly c.e. family of index tests classifies $P$ at $D_A$. Every candidate uniformly c.e. family of bounded opens fails somewhere on $X$ at that same $D_A$.

### The space and the two names

Work with sets of tokens and basic opens $B_F=\{x:F\subseteq x\}$ for finite $F$. We take a subspace consisting just of the two final points of each attempt in the construction. Give an attempt a fresh identifying token. Its two enumerators have this common token and each has one of two fresh private tokens. In a new round both sets first receive their union, then each receives a new private token. They grow monotonically. The last round keeps its two points distinct.

Intersections take unions of finite demands. The points are uniformly c.e. from the attempt identifier and side. The basic neighbourhoods of a point can be enumerated from its tokens, and singleton demands recover the tokens. Nonemptiness of a basic open is uniformly c.e. by dovetailing the point enumerators. If the basis must omit empty opens, enumerate the nonempty demands by that dovetailing. A valid point's positive evidence still suffices to enumerate exactly its basic neighbourhoods. The space is effectively countably based and $T_0$. Every point is computable. These assertions do not require knowing which round is last.

At launch compute a common bound $k$ for the two descriptions, by taking the larger of the lengths of the two programs simulating this construction and enumerating the corresponding point's neighbourhoods. To make the dependency precise, parameterize the construction by its own stage-program index. Compile a point enumerator with that index, the attempt identifier and the side hardwired. Its length is computable without running it. Apply the parameterized recursion theorem once to the stage program. All observations of other computations, including computations simulating this construction, use bounded dovetailing.

### One round

A requirement addresses a proposed bounded test at the common bound $k$. Simulate its c.e. enumeration of triples $(k,r,F)$. On each side track the least rank among the triples seen so far whose finite demands are satisfied so far. Previously satisfied demands stay satisfied. Wait until the two current minima both exist and are odd.

* During this wait both points are designated positive. If the wait lasts forever, at least one classification fails. Each minimum eventually stabilizes and each true finite demand eventually becomes visible.
* Once both are odd choose one side and designate it negative. The other remains positive. Wait for an even minimum on the chosen side. A permanent wait again means failure.
* If the test responds, merge the evidence of the two sides and start the next round with two positive points. Both new points extend the evidence for the previous even minimum.

Consequently $B$ completed rounds require a strictly decreasing chain of $2B$ ranks starting at or below the larger of the two first odd minima. Take the odd rank of the chosen side followed by its even rank in each round. The merge makes the strict decrease between rounds unavoidable.

### The cheaper index test

Dovetail all indices $e$. Assign an index permanently to the first component tag it enumerates, with a fixed rule for simultaneous tags. For the current round watch which of the two fresh private tokens have appeared in its enumeration. Act only while exactly one is visible. In that case predict the current designation of that side. Otherwise retain the previous bit, initially zero. A change of bit issues the next strictly lower rank of the appropriate parity from a reserved finite list. There is no initial hit.

In a final round a valid index eventually displays the correct tag and exactly the private token of its point. This rule therefore stabilizes correctly for **all** valid indices, including those that followed a different side in an earlier round. No assumption is made about the validity of any particular index.

An index can change at most once during the positive wait and once during the subsequent wait. Within a round its private evidence can grow from neither to one to both. It cannot change from exactly one side to exactly the other.

**Save one change on a designated index.** At the end of the positive wait, if this index displays exactly one private token, choose the *other* side to become negative. The designated index cannot subsequently display just the negative side. It has spent at most one change in the round. If it displayed neither, it spent no change in the positive wait and can spend at most one afterwards. If it displayed both, it could already have spent a change, but can never spend another in this round. Here the snapshot uses precisely the finite enumeration prefixes processed by the index test. Process all scheduled updates before choosing the negative side and process no other update in between.

Use the snapshot of the designated index only if already assigned to this component. An unassigned index has spent nothing here so far. It can spend at most one change in the remaining phase of the round.

The choice only has to protect one index per round. The bounded test already committed to odd on **both** points.

### Reserving enough ranks

Construct the order from pairs of consecutive elements, even then odd. Give each new element the next unused natural code. Appending pairs at the top and inserting pairs between old pairs preserve every old comparison and parity. At launch append a private marker pair. Until the first two odd minima appear, an index can only change from zero to one, using the odd marker.

When those minima appear, let $J$ be the total number of elements allocated so far. Only use observed ranks already allocated, retaining all other reports until their codes appear. Let $m\ge1$ bound the finite initial segment of indices processed so far, so that no index $e\ge m$ has made any change. Choose

$$
h=2(J+1),\qquad N=mh,\qquad B=N+J+1.
$$

1. Insert $N$ consecutive pairs immediately below the marker. Early indices use the descending list beginning with the odd marker, then its even partner, then these new pairs in reverse order. Count a previously issued marker as already spent.
2. Append $B$ fresh pairs above the entire current order. Late indices can use this second descending list. Each index has its own history and may reuse the same list of ranks as another index.
3. In the first $N$ rounds designate the $m$ early indices cyclically, giving each $h$ turns. Use arbitrary choices for the remaining rounds. The first round is included, since the first negative side has not yet been chosen.

An early index needs at most $2B-h=2N$ changes over the full schedule, and has $2N+2$ ranks available. A late one needs at most $2B$. [Budget.agda](../agda/Shared/Difference/Budget.agda) checks the snapshot bounds and both numerical inequalities, given a log with the stated turn count and per-round costs. A stopped prefix satisfies the same budgets, since future rounds have nonnegative allowances. A never-ending wait still has at most one change in that phase. Upon cancellation freeze the two points and their current designations permanently, and keep processing their indices. This is just an indefinitely extended last phase.

At the snapshot the first two odd minima had fewer than $J$ predecessors. Even after insertion, at most $J+2N$ elements lie at or below their larger one. Appending the late list has no effect below it. But $2B>J+2N$. In the absence of further insertions below that rank the bounded test cannot complete the schedule.

### Combining the requirements

Use one requirement for each c.e. enumeration of candidate bounded tests, in order of its program number. Run fair finite stages, appending at least one extra pair per stage. Each live requirement has one attempt. Launch missing attempts in order, eventually attending to every requirement. The following rule ensures that outstanding reservations do not spoil the counting argument.

When a requirement makes its one insertion, cancel all currently active **lower priority** attempts. Freeze their points as described above, including those that were still waiting for the first pair of odd answers. Their replacements start with fresh tags and markers appended above all ranks allocated so far. Handle simultaneous requests in priority order. If a schedule ever completes despite the count, freeze it at the last negative phase. The counting argument shows that the attempt must already have been cancelled by a higher priority insertion. No fresh insertion is needed to freeze a component.

After an insertion, every possible lower priority insertion is now above the snapshot. A subsequent higher priority insertion cancels the attempt. By induction on priority each requirement is cancelled finitely often, since each higher requirement makes at most one insertion per attempt. Its final attempt therefore stalls in one of its two waits and defeats that test. The construction never needs to recognize a final attempt.

Every element has finitely many predecessors. Only the finitely many markers already allocated when it was created can cause later insertions below it, and each is used at most once. The order is infinite, has type ω and has decidable comparison and parity by waiting for the two natural codes to be allocated. Simulate test enumerators for bounded steps even when they themselves compute comparisons. This prevents any dependence on completion of a future allocation.

The property is well defined by the final designations. Different components have disjoint tags and the two final points in each are distinct. The index test enumerates its hits effectively with ranks from this very order. In particular the space, order, and index test are all fixed before quantifying over possible successful translations. The argument defeats *every* bounded test in it. It separates existence of descriptions, which is stronger than merely ruling out a uniform compiler.

### What is checked

[Separation](../agda/Shared/Difference/Levels/Separation.agda) states C for families given by codes: a presentation of type ω, a space and a property in the Markov class at that presentation and put at its level by no family given by a code. Type ω is asked under double negation, since the order above has no computable count of predecessors; the natural presentation has it outright. Of the construction [Budget](../agda/Shared/Difference/Budget.agda)'s savings and the inequality $2B>J+2N$ are checked, and [Requirement](../agda/Shared/Difference/Requirement.agda) checks one requirement against the reports of the bounded test it addresses. Ranks are read as positions, with their parity. A round gives two reports, the least rank so far for each point at each stage, never increasing; a completion is a stage where both are odd and a later one where the negative report is even, and the construction acts at the first such stages; the reports of the next round lie at or below the even rank read. Then the odd ranks read fall by at least two from round to round, so if the first $B$ rounds are completed the first odd rank is at least $2B-1$; if the first odd reports lie among the $J+2N$ reserved positions, some round among the $B=J+1+N$ of the schedule is never completed (`Attempt.stalls`). With excluded middle a report that has started has a final value, the test's answer being its parity, and a round never completed misclassifies a point: before a decision some positive point has no odd final report, after one the negative point has an odd one (`stall`). A presentation with a normal form cannot witness C: there the Markov class lies in the K class (`normal-forms`). The order above has none, since its insertions leave no computable bound on the predecessors of a rank. Reading the construction again found no failing step. A full proof must still settle that the reports of a uniformly c.e. bounded family on the points of an attempt are such rounds, settling because evidence only grows and chained because the merged points extend the evidence of the even rank, with positions fixed below the snapshot until a higher requirement inserts; that cancellation leaves every requirement a last attempt; that every index valid for a final point changes its bit only within the ranks reserved for it, which Budget checks given a log of its changes but not from the index test; and the order, space and recursion-theorem bound themselves.

## Why scores and online allocation can fail

There is a separate, shorter obstruction that does not use points or program indices. Suppose a score in a given copy of ω is required to decrease strictly whenever either of two coordinates decreases, even if the requested final bit changes. An online version sees an initial pair and has to supply a rank, then supply strictly lower ranks for successive improvements. It may inspect all the previous evidence and take unbounded finite time per answer.

For one proposed algorithm, append a fresh pair with upper element $x$. Give it $(x,x)$. Wait for its first rank $y$. Once that rank is allocated let $J$ be the number of allocated elements. Insert $N>J$ pairs immediately before the marker pair of $x$. Walk the first coordinate down through all $2N$ new ranks, then the second through the same ranks. This forces $4N$ strict decreases. At most $J+2N$ elements are at or below $y$. The algorithm runs out of room. The requests can alternate bits, so the same argument applies when a decrease is required only on a bit change.

For a single computable order defeating all algorithms, use the same fresh markers and priority cancellation as above. These requirements can also be interleaved with the bounded-test requirements in one priority list. Each strategy acts at most once per attempt. Unanswered initial requests already defeat totality. For an algorithm that works only with enumeration of evidence, hold each request fixed until it produces the required current answer. A permanent failure to respond is a counterexample on the stopped stream.

This refutes a general product score even without a parity constraint. It does not conflict with the numerical score at the standard presentation, where inserting predecessors of an existing number is impossible. It also rules out the corresponding online countdown procedure. Neither obstruction alone implies C. The split-and-merge construction above is needed to enforce the difference between a **valid index** and a **name with a complexity bound**.
