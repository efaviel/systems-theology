# The sharp leading coefficient of FC(4,n)

For the least number $FC(4,n)$ of four-sets forcing Frankl-completeness, the integer certificate computations and the finite argument below give

$$
\lim_{n\longrightarrow\infty}\frac{FC(4,n)}{n^2}=\frac14.
$$

More explicitly, put $M=12{,}000{,}000$. If $n\ge1$ and $r$ is any integer with $4n7^r\le8^r$, every non-FC family $G$ of distinct four-subsets of an $n$-point ground set satisfies

$$
|G|\le\frac{n(n-1)}4+48(M-1)nr+12{,}341n. \tag{1}
$$

The Poonen criterion used here asks for nonnegative point weights of positive total and a nonnegative weighted row sum on every stable union-closed test. The proof combines external exhaustive integer certificates with Lean theorems.

## The heavy triples and the common vertex order

For a triple $T$, let $d(T)$ count the points $x\notin T$ with $T\cup\{x\}\in G$. Let $H$ consist of all triples with $d(T)\ge M$. Heredity of the non-FC property permits repeated deletion of a point whose three-uniform link has matching size below $r$. A maximal matching covers that link with fewer than $3r$ vertices. For each selected pair comprising the deleted point and one cover vertex, its complementary graph has matching size at most eight by the nine-petal FC theorem. A maximal matching gives at most sixteen more cover vertices. Consequently at most $48nr$ triple centers cover every block of $G$. Each light center covers at most $M-1$ blocks, leaving at most $48(M-1)nr$ blocks with no heavy triple. The logarithmic matching bound and this covering argument are given in `FCAsym/LogarithmicMatching.txt`, with the link and sunflower results in `FCStructure` and `FCUpper/NinePetal.lean`.

The robust source-promotion theorem excludes a listed $m$-triple configuration on $v$ points with margin one and total integer weight $W$ from $H$ whenever $49\cdot 2^v(W+m)\le M$. Its leaves may overlap across source triples. The largest threshold in the five tables of `FCDesign/ScoreProofs.py` is $49\cdot 2^{10}(220+5)=11{,}289{,}600$. The separate four-petal triple sunflower uses threshold 1,029. The chosen $M$ exceeds both. The following two structural consequences are used from `FCDesign/HeavyComponents.txt` and `FCStructure/RobustPromotion.lean`.

1. Every point has degree at most three in $H$. Each component containing a degree-three point consists of exactly three triples, either on a common pair with three distinct tips, or on one common point with three disjoint pairs. The ten intersecting four-star types and the disjoint four-petal sunflower rule out a fourth incident triple. Among three incident triples the remaining three peripheral pair-graph types are robust. The eight one-triple continuations of the two surviving stars are also robust. This is why the star supports are isolated. All other components have maximum point degree two.
2. For the ordinary components the robust cubic overlap and short graph configurations are the indicated rows of `CUBIC` and `PULAJ` in the same tables. The last table includes the ten-point path with one doubled edge.

In particular $3|H|=\sum_y\deg_H(y)\le3n$. The kernel theorem `FCAsym.exists_all_core_order` in `FCAsym/EveryCore.lean` supplies common positive integer weights on the points. Each $T$ has at most 48 leaves $x$ whose weight reaches even one weight on $T$. Order all points by decreasing weight, resolving ties arbitrarily. Choose one heavy triple in each covered block and call its remaining point its destination. Discard the exceptional choices just described, at most $48|H|\le48n$. All three points of every remaining source triple now strictly precede its destination. Write $F_x$ for the selected heavy triples at destination $x$. A single triple-destination incidence represents exactly one block.

## Common satellites and the nine-point claw

A common-satellite certificate for a pattern $P$ means that the four-family $\{T\cup\{z\}:T\in P,\ z\in Z\}$ is FC for some fixed finite $Z$ disjoint from the sources. Consequently a given source copy can occur inside at most $|Z|-1$ destination families. Each simultaneous destination lies outside every triple of the copy and hence outside its whole support.

For the three-triple isolated stars, the common-pair rectangle with five common satellites is FC by `Core/PairRectangles.tex`, and the common point with three disjoint pairs and three common satellites is FC by `FCStructure/SunGrid_Verdict.txt`. For each star and each of its at most four destinations receiving all three, delete one of the three incidences. There are at most $n$ such components and their total cost is at most $4n$.

For adjacent doubled edges, the four triples with masks $7,28,35,88$ and three common satellites are FC. The integer replay in `FCDesign/AdjacentDoubles.py` checks a tree of 107,921 nodes. The common-satellite cap is two.

For the linear claw let the four triples on nine points be $012,034,156,278$. Put weight two on $0,1,2$ and one on each remaining point, with total $W=12$. For a test $D$ let $Q(D)$ be its old weighted frequency score, the sum over its members of twice the weight of the member minus $W$. The claw certificate in `Core/ClawCertificate.py` proves

$$
Q(D)\ge {\bf1}_{V\in D}-{\bf1}_{\varnothing\in D}
$$

for every old stable union-closed test. A nonempty stable test contains all nine points as a single member because adjoining all four generators yields $V$. Hence every stable score is nonnegative and a nonempty zero-score test contains the empty member.

Here is the consequent finite lifting argument, specialized from `Core/CommonLift.tex`. Give $s=2^{10}W=12{,}288$ common satellites weight one each and scale the old weights by $s/W$. In any full stable test denote the old slice on exact satellite set $U$ by $A_U$. Every slice is union-closed. Every nonempty-satellite slice is old-stable because a generator can use a satellite already in $U$. Each cube edge $U\to U'=U+z$ contributes $|A_{U'}|-|A_U|$ to the sum of satellite frequency rows. Distribute $Q(A_\varnothing)/W$ to each of the $s$ edges from the empty satellite set. This uses precisely its entire scaled old score.

Consider an upper slice $D=A_{U'}$ of score zero. If $D$ is empty, generator stability forces each lower slice $A$ to be empty. Otherwise $\varnothing\in D$, and union closure implies $A\subseteq D$. On an edge from the empty satellite set, $-Q(A)=Q(D\setminus A)\le W(|D|-|A|)$, which pays its additional term. All edges to this tight upper slice therefore have nonnegative adjusted score.

If $Q(D)>0$, a base set missing from $D$ can occur in at most one immediate predecessor slice. Its two occurrences with distinct predecessor satellite sets would have union with satellite set $U'$. Thus the total cardinality loss of all edges into $D$ is at most $2^9$. The possible edge from the empty satellite set costs at most a further $2^9$ in its additional term. The integer score $Q(D)\ge1$ supplies at least $s/W=2^{10}$ of scaled old score at that upper slice. Summing pays every edge and proves FC. The cap for a given linear claw is consequently 12,287.

Every four-triple claw or adjacent-doubles copy in $H$ lies wholly in an ordinary component, since the exceptional source components consist of just three triples. The central triple determines a claw copy uniquely there. Each of its three coordinates has at most one other incident triple. Hence there are at most $|H|\le n$ claws. The central single shared point between the two middle triples similarly determines the adjacent-doubles copy. Its two incident triples are uniquely fixed. In each of these triples, either of the two remaining points determines its unique possible other triple sharing both. Thus at most $n$ copies occur. Remove one incidence from each present pattern in every simultaneous destination. The total additional cost is at most $(12{,}287+2)n$. Deletions preserve avoidance for all subfamily patterns. Both counted patterns have connected support.


## The ordinary degree-two components

Assume every ground point of the ordinary part belongs to at most two source triples. For any retained $F_x$ form the auxiliary multigraph on these triples. Each point shared by two triples gives an edge. An unshared point is private. The graph is loopless with maximum degree three and multiplicity at most two. A component with $t$ triples and $e$ shared points uses $3t-e$ ground points. Its triple density is at most one half exactly when $e\le t$.

At a cubic vertex with three distinct neighbours the robust source exclusions in `FCDesign/HeavyComponents.txt` leave only the linear claw. Excluding its appearance at a destination therefore makes every cubic vertex an endpoint of a double edge. Double edges are pairwise vertex-disjoint. Contract them and mark the new vertices. Each unmarked vertex has degree at most two. A marked vertex has at most two exterior incidences, one at each endpoint of the original double edge. Consequently each contracted component is a path or cycle, with a singleton path allowed. No loop can result from contraction since that would require two identical triples. Parallel edges in the quotient give a cycle of length two.

Write $k$ for the number of marks. Contracting a double edge decreases the number of vertices by one and the number of edges by two. Thus $e-t=k-1$ for a quotient path and $e-t=k$ for a quotient cycle. Positive excess is possible only on a path containing at least two marks, or a cycle containing at least one.

If two marks occur, choose a pair at minimum distance, following the interval between them. At distance one the four original endpoints induce the adjacent-doubles path with edge multiplicities $2,1,2$. The exception is a two-vertex quotient cycle whose two marks have two connecting edges. At distance two the five original vertices induce the path with multiplicities $2,1,1,2$. An extra connection between the two marks would have made their distance one. At distance at least three select the first mark's two endpoints and follow its first three ordinary edges. Use just the arrival endpoint if the third step ends at a mark. These five triples induce the path with multiplicities $2,1,1,1$. Minimum distance precludes an additional edge among them.

For a quotient cycle with exactly one mark, length at least five gives the same $2,1,1,1$ path. Lengths two, three and four give the short overlap and the marked four- and five-vertex cycles recorded below. This also accounts for cycles with multiple marks through the preceding distance argument.

| Source multigraph | Triple masks | Support | Relevant ordinary FC fact |
| --- | --- | ---: | --- |
| Linear claw | 7, 25, 98, 388 | 9 | Pulaj, Table 6, last row |
| Adjacent doubles | 35, 7, 28, 88 | 7 | Four triples on seven points |
| Doubles at distance two | 67, 7, 140, 56, 304 | 9 | Five triples on nine points |
| Double followed by three singles | 35, 7, 76, 152, 784 | 10 | Pulaj, Proposition 4, last case |
| One doubled edge on a four-cycle | 7, 11, 56, 84 | 7 | Four triples on seven points |
| One doubled edge on a five-cycle | 7, 11, 88, 176, 292 | 9 | Five triples on nine points |
| Opposite doubled edges on a four-cycle | 7, 11, 56, 52 | 6 | Four triples on six points |
| One doubled edge on a triangle | 7, 11, 28 | 5 | Three triples on five points |

The ten-point path is isomorphic to $\{123,124,356,678,79(10)\}$. The residual three-triple family $\{123,124,356\}$ itself is non-FC and uses exactly two points per triple. By the non-FC projection construction it admits arbitrarily many common satellites. The reduction retains this half-dense pattern and uses only connected configurations. The estimates of FC(3,n) and the individual configurations are from [Jonad Pulaj, Characterizing 3-sets in Union-Closed Families](https://arxiv.org/pdf/1903.02317).

`PulajModels.py` builds the incidence masks independently and verifies the asserted induced pattern for each of the 4,016 path and cycle encodings of positive excess on up to ten quotient vertices. The distance argument covers all larger encodings.

## Counting clean rows and finishing the limit

In each cleaned isolated star at most two triples reach a given destination. Zero, one or two distinct triples occupy at least zero, three or four distinct source points. Each such selection therefore has at most one triple per two used points. In the ordinary part all seven kinds of positive-excess obstruction above are absent after including the preliminary robust exclusions. Each component has $e\le t$ and uses $3t-e\ge2t$ points. Summing over disjoint supports shows that every clean $F_x$ has at most half the number of points in the prefix before $x$.

These prefix sizes are $0,1,\ldots,n-1$. Their halves sum to $n(n-1)/4$. The exceptional counts are $48(M-1)nr$ for the light blocks, $48n$ for the ordering, $4n$ for isolated stars, $12{,}287n$ for claws and $2n$ for adjacent doubles. This proves (1).

The Wave 14 definition of $FC(4,n)$ is one plus the maximum non-FC family size. The kernel theorem `FCAsym.fcFour_lower` gives $n^2+4\le4FC(4,n)+3n$. For the upper bound take $r=\lceil\log_{8/7}(4n)\rceil$. This satisfies the required geometric inequality and has $r/n\to0$. Dividing the lower bound and (1) plus one by $n^2$ proves the displayed limit. In particular $FC(4,n)=n^2/4+O(n\log n)$.

The same leading coefficient follows using only the global degree-three bound and the classification of three incident triples at a point. For each point of degree three, delete one incident triple at every destination receiving all three. The matching and rectangle certificates allow at most four such destinations per point. All retained fibers now have point degree at most two. At global degree three there are at most eight claw copies per central triple, since each coordinate has at most two other incident triples. An adjacent-doubles copy admits at most twelve choices per central point, by choosing two of at most three incident central triples and one of at most two possible outer triples on each side. The linear term in (1) becomes $(48+4+8\cdot12{,}287+12\cdot2)n=98{,}372n$. This version bypasses the eight source-star continuation computations.

## A finite count using a uniform satellite cutoff

The assembled proof uses a coarser absolute constant to simplify the exceptional-copy count. In the heavy triple family at cutoff $M=12{,}000{,}000$, each point belongs to at most three triples and $|H|\le n$. At most nine triples of $H$ meet a fixed triple, counting the selected triple when it meets itself. Each of the four exceptional source families (pair star, matching star, linear claw and adjacent doubles) lies within two such intersection steps of one of its triples. This ball has at most 81 triples. Counting its subfamilies for each root bounds the number of exceptional source families by $2^{81}|H|$.

The old-support witnesses for the two stars, adjacent doubles and the claw give respective common-satellite thresholds of 768, 2,048, 5,120 and 12,288. Charge one deleted triple at each simultaneous destination to its source copy, allowing the common bound 12,288 throughout. The total charge is at most $2^{81}\cdot12{,}288n$. After these deletions any remaining point in three triples would realize one of the two source stars. The residual graph argument then bounds the number of remaining triples at each destination by half the number of strictly heavier points. The check `FCProjection.earlier_sum` sums both directions of strict comparison and handles tied weights.

With $L=11{,}999{,}999$, `ThreeProblems.TripleConcentration.light_bound` pays $3(8L+32)rn$ for the family outside the heavy triples. The singleton ordering pays a further $48n$. Thus, for $4n7^r\le8^r$, the assembled specialization has $4|G|\le n^2+C n(r+1)$ with $C=4\bigl(3(8L+32)+48+2^{81}\cdot12{,}288\bigr)$. The earlier displayed estimate gives the smaller secondary coefficient by distinguishing the components.

## Reproduction and proof scope

`FCProjection/PulajModels.py` reads the published integer weight lists without executing their generators. It verifies the maximum promotion threshold, identifies all eight graph shapes against their certified source masks, and checks the local extraction on the 4,016 positive-excess marked quotient encodings with at most ten quotient vertices. The nearest-mark argument proves the structural assertion at all orders.

The strict Lean replay of `FCProjection/FiberCounting.lean` checks `clean_occurrences` and `quarter_of_clean_fibers`. The former deletes one selected triple per source-pattern occurrence with a cost at most the sum of its common-destination bounds. The latter proves the exact finite prefix inequality including both error budgets. `FCProjection/OrderedCover.lean` constructs those prefixes from the full singleton order and covers every block outside the two error families. Counting pairs in both directions gives the same bound when some of the weights are equal.

`FCProjection/RowRealization.lean` and `ModelRealization.lean` identify a finite row profile with a point embedding when each coordinate belongs to at most two triples. `ProfileExclusions.lean` checks all completions of the six local multigraph obstructions against the twelve recorded source models. `TripleGraph.lean` converts the sum of overlap multiplicities to a ground-support bound, and `ChargeCount.lean` bounds this sum whenever a cubic vertex can be assigned a leaf at one or two ordinary edges. Each of these modules has passed strict kernel replay. `LocalCharge.lean` proves that every cubic vertex reaches such a leaf. In `PrefixHalf.lean`, `half_of_no_sources` assembles the graph bound for the actual embedded mask families and `quarter_of_no_sources` applies it after bounded-occurrence cleanup. These three theorems have also passed strict replay and report only the standard Lean axioms.

References to counts in this document concern exact integer certificates. The reported search sizes count branches in the respective exhaustive verifiers.
