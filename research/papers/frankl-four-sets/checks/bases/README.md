# Upper covers for eighteen and nineteen four-sets on ten labels

The replay verifies that every non-FC family of 18 distinct four-sets on ten labels is isomorphic to one of the [31 rows](data/c18.strict.txt), and every such family of 19 sets to one of the [four rows](data/c19.rem). It also regenerates the smaller tables needed in the eleven-label calculation. A cover may contain FC families. No negative witness for any survivor is needed.

## Running the check

Use Python 3.10 or later and a C++20 compiler. From this directory run

~~~powershell
python -B check.py
~~~

[The driver](check.py) uses the compiler named by CXX or looks for clang++ and g++. It builds [bases.cpp](bases.cpp) in a temporary directory here, checks the local certificates and pattern tables, and streams the compressed integer records to the executable. The computation uses one process for enumeration, the Python standard library, and no solver, network or random seed. To use an existing build instead, run

~~~powershell
clang++ -std=c++20 -O3 bases.cpp -o bases.exe
python -B check.py --exe .\bases.exe
~~~

All tables are bundled in [data](data/). The [verification log](verification.log) records a full run. If a sibling directory named **replay** is present, the program also requires the nine corresponding tables below in its **data** directory. A directory containing only this **bases** package checks the bundled tables alone.

| File | Labels | Four-sets | Orbits |
|---|---|---|---|
| ten_input7.txt | 7 | 1 to 9 | 309 |
| ten_input8.txt | 8 | 9 to 11 | 68 |
| pre7_need.txt | 8 | 7 | 9,201 |
| pre8_need.txt | 8 | 8 | 4,322 |
| roots13.txt | 9 | 13 | 40 |
| roots14.txt | 9 | 14 | 5 |
| roots15.txt | 9 | 15 | 14 |
| c18.strict.txt | 10 | 18 | 31 |
| c19.rem | 10 | 19 | 4 |

The first two tables are inputs from [Liu's release](https://github.com/michaeliu4/frankl-complete-four-sets/tree/17002022f9bb033fb6b40e7b5d1484e78ceb0ac2/fc49), supplied under the [MIT notice](LICENSE-Liu.txt). We assume the completeness of these small classifications and the upper limits of nine and eleven non-FC sets on seven and eight labels respectively. The replay checks their labelled counts and regenerates every subsequent cover from them. It compares the full orbit sets in each table and rejects repeated isomorphism classes. File order, edge order and the choice of labels in a representative do not affect this comparison.

Each family row begins with its cardinality, followed by the four-set masks in decimal. Point zero is the least significant bit. Isolated points are allowed. A family is FC if every finite union-closed family containing it has a point in its support belonging to at least half the rows. Additional points in an extension are allowed. A subfamily of a non-FC family is non-FC, since the same extension works on its smaller support. Every deletion below discards the sets meeting the deleted labels.

## Local certificates

At point \(v\) take the link \(L_v\) of triples obtained by removing \(v\) from sets containing it. The first test is [Long's local allocation criterion](https://github.com/long-mathematics/frankl-union-closed-sets/blob/015c273b971ed0a51c577d5409a70694ca3b2e44/research/feedback/links/README.md). With common positive point weights \(w\), choose nonnegative masses \(p_T\) of positive total at each point. Require
\[
 w_v\sum_{T\in L_v}p_T(2^{|T\cap S|}-1)
 \le w(S)\sum_{T\in L_v}p_T
 \tag{1}
\]
for every set \(S\) of other labels containing no member of \(L_v\) as a proper subset. These are the tests on complete families in the C++ replay.

For completeness, suppose all support points are rare in a finite union-closed extension. A lower endpoint at \(v\) is a row \(X\) missing \(v\) with \(X+v\) absent, and an upper endpoint a row \(Y\) containing \(v\) with \(Y-v\) absent. By cancelling paired rows, lower endpoints outnumber upper endpoints at each point. Normalize the masses in each link to total \(w_v\). Each lower endpoint sends the mass for \(T\) to a minimal present \(Y\) between \(X+v\) and \(X\cup T+v\). The latter row is present since \(T+v\) is a generator.

At fixed \(Y\), write \(D=Y\setminus X\) for an arrival. It includes \(v\) and some other point. Every present subrow of \(Y\) containing \(v\) contains \(D\), by adjoining that subrow to \(X\) and using minimality. Say \(v\) forces these points. If two differences meet, each source misses a point forced by the other center, hence misses that center. The centers force each other. Group mutually forcing centers. The unions \(R\) of differences are disjoint across groups. Each difference contains the whole group of centers \(C\). Each point of \(R-C\) is an upper endpoint at \(Y\), as is every center if \(|C|\ge2\).

For \(v\in C\), the set \(R-v\) is admissible for (1). If a generator through \(v\) lies inside \(R\), adjoining it to a source at \(v\) forces the corresponding difference into that generator. Thus it contains \(C\), and adjoining it at every source of the group gives equality with \(R\). For each triple put \(r=|T\cap R|\). At a singleton group there are at most \(2^r-1\) possible differences for that triple and each fixes the source. Inequality (1) pays these arrivals with \(w(R-v)\). For \(b=|C|\ge2\), each contributing triple has at most \(2^{r-b+1}\) possible differences. Apply (1) and the normalization to get a bound \(w(R)/2^{b-1}\) per center. Summing works since \(b\le2^{b-1}\). The weighted upper endpoints therefore pay all lower endpoints, a contradiction.

### Probabilities depending on the sending row

For the necessary link-shape test we use unit weights and the following variant. Choose any sublink \(J\) with support \(U\). For each eligible trace \(x\subseteq U\) containing no member of \(J\), let \(p(x,T)\) be probabilities on \(J\). For every \(\varnothing\ne S\subseteq y\subseteq U\) such that \(S\) lies in each triple of \(J\) contained in \(y\), and every \(B\subseteq S\), require
\[
 (|B|+1)\sum_{T\in J}
 \sum_{\substack{\varnothing\ne A\subseteq T\cap S,\ B\subseteq A\\
                  y\setminus A\ \mathrm{eligible}}}
 p(y\setminus A,T)
 \le |S|+\mathbf{1}_{B\ne\varnothing}.
 \tag{2}
\]
The trace of a lower endpoint on \(U\) is eligible, since otherwise the generator supplies \(X+v\). Send its unit mass using those probabilities. At a fixed receiving group use \(y=Y\cap U\), \(B=C-v\) and take \(S\) to be the union of the differences from center \(v\) alone, with \(v\) removed. Adjoining any generator through \(v\) whose triple is in \(y\) forces \(S\) inside that triple. The choice \(A=D-v\) contains \(B\) and recovers the trace of the source. Thus (2) bounds all arrivals from this center by \(|S|\le|R|-1\) in a singleton group and by \((|S|+1)/|C|\le|R|/|C|\) otherwise. The same upper endpoints pay these bounds. If every link contains such a sublink the family is FC.

The Python driver checks [15 integer records](data/units.json) over all 102,214 instances of (2). A record gives its triple masks in **J** and integer masses in **p** with one common denominator. When **X** is present, it lists the eligible traces indexing the rows of **p**. Otherwise all traces use the same masses.

Starting with a single triple, append any triple on the old points and up to three new points. Retain every type containing none of the certified sublinks. Deletion preserves this condition, so the enumeration is exhaustive. To decide isomorphism, permute the triples and compare sorted incidence columns with multiplicities. There are six uncovered four-triple types and four uncovered five-triple types. At size four, these are the stars with at most one exception and the two cones over a four-cycle and a path on five points. A cone adds a common point to each graph edge. At size five a pair lies in all triples with at most one exception, which must meet the pair exactly once.

The pair condition persists at every larger size. Choose four triples sharing a pair in a five-subset. Including any fifth triple shows that it must meet this pair, since a different pair could occur in at most one of the four. Two exceptions together with three of the four would violate the five-triple condition. Thus in a non-FC family of minimum degree at least four there is at least one point of a listed type. It need not be a minimum-degree point.

The driver checks the required patterns in each pointed table by fixing the pair and the star leaves, then testing all possible numbers of exception leaves already used. Tables **link4** through **link7** apply at size 12 on nine labels. Tables **wide5** through **wide7** also retain extra shapes for the earlier nine-label searches. Tables **ten7** and **ten8** apply on ten labels. The only effect of extra patterns is that more families must be checked.

## Generation and relabelling

In an ordinary augmentation, choose a point of minimum degree \(d\) last. From an \((m-d)\)-edge base on \(n-1\) labels, add \(d\) of the possible triples joined to the new label, in increasing mask order. Require \(nd\le4m\). Every old degree must finish in \([d,4m-(n-1)d]\). With \(j\) edges still to add, an individual deficit must be at most \(j\), and all deficits sum to at most \(3j\). A point with deficit \(j\) occurs in all remaining choices, and a point at its upper bound in none.

For a pointed augmentation, the last label instead has prescribed link size \(k\) and the required minimum is \(d\). An old degree must finish in \([d,4m-k-(n-2)d]\). Try all assignments of pattern labels to the old ground set satisfying these bounds. Impose increasing image order within each class of pattern labels interchangeable by a single transposition. These swaps preserve the whole pattern, hence one assignment remains for every possible image.

Every affected seven-label restriction of size at least four and eight-label restriction of size at least nine must belong to the corresponding labelled table. A nine-label restriction may have at most 15 sets, by the separate size-16 search. The conditions are hereditary, so a failing choice cannot become valid after adding more edges. With the restricted vertices compressed in increasing order, edge masks stay ordered. For edge indices \(0\le i_1<\cdots<i_s\) the key
\[
 16\sum_{j=1}^s \binom{i_j}{j}+s
\]
is injective in the ranges used. The hash table compares the full integer keys. The different preliminary screen for twelve sets on nine labels uses a hash of codegree histograms. A collision there can only retain a further case. The final deletion test compares full canonical forms.

For an orbit key, form the codegree matrix with degrees on the diagonal. Sort each row and order the points by these sorted rows. Exhaust all permutations among ties, keeping the least sorted edge list. This procedure is invariant under relabelling and returns an actual representative, so it distinguishes nonisomorphic inputs even when their sorted codegree rows agree.

## Eight and nine labels

For five through eight sets on eight labels, deleting a minimum-degree point leaves a nonempty seven-point base. Ordinary augmentation gives 610, 4,085, 21,444 and 63,608 orbits respectively. After (1), the retained counts are 610, 3,843, 9,201 and 4,322. The six-set list is used unfiltered in the first nine-label calculation and filtered in the second.

On nine labels a minimum-degree deletion from 16 or 15 sets leaves at least nine sets on eight labels. The 16-set search gives zero, and the 15-set search retains all 14 resulting orbits. For sizes \(m=10,\ldots,14\) the ordinary searches cover cases with minimum at most \(m-9\).

| Size on nine labels | Ordinary orbits | Further steps |
|---|---|---|
| 14 | 419 | 414 positive certificates, leaving five |
| 13 | 38,541 | 38,503 positive certificates, leaving 38 |
| 12 | 49,463 | Merge with the pointed cases below for the size-18 search |
| 11 | 12,380 | Used for high minimum degree on ten labels |
| 10 | 1,162 | Used for high minimum degree on ten labels |

At size 14 with minimum at least six, a point of the required link type has degree six or seven. In the latter case its six arms and exception force degrees at least seven at the center and the anchor in the exception. The other seven points have degree exactly six by the total degree 56. The second anchor therefore has only the six arms and can be used as the degree-six point. The degree-six pointed search yields 1,389 orbits and all pass (1).

At size 13 with minimum at least five, delete a marked point of degree 5, 6 or 7. Starting respectively from 4,322, 9,201 or 4,085 eight-label bases produces 293,540, 178,548 and 77 orbits. For every deletion retaining seven or eight sets, check the corresponding retained eight-label list. Merging leaves 11,996 distinct rows, of which 11,994 pass (1). The two survivors join the earlier 38. The total cover for sizes 13 through 15 therefore has \(40+5+14=59\) orbits.

At size 12 with minimum at least four, the pointed degrees 4 through 7 use 4,322, 9,201, 3,843 and 610 bases. The preliminary screen tests the old degree-four through degree-six deletions. We retain only families with a possible marked point, testing the common neighbor and the required second frequency at degree at least five. Test every deletion leaving at least six sets against the appropriate retained eight-label table. The union with the low-minimum branch after the same deletion test has 392,797 distinct rows. Of these 392,537 pass (1), leaving 260 orbits.

## Ten labels

### Nineteen sets

The nine-label upper bound requires minimum degree at least four. Ordinary augmentation through degree six gives the following counts.

| Degree | Bases | Orbits | Certified FC | Retained |
|---|---|---|---|---|
| 4 | 14 | 1,514 | 1,514 | 0 |
| 5 | 5 | 120 | 116 | 4 |
| 6, low minimum on the base | 38 | 8,193 | 8,193 | 0 |
| 6, high minimum on the base | 2 | 1,399 | 1,399 | 0 |

### Eighteen sets

Through minimum degree five, the 59 nine-label bases yield 143,111 orbits, of which 143,080 pass (1). This leaves 31.

At minimum degree six choose a point \(v\) of the required link type. If its degree is six, choose it last and add six sets from seven possible arms \(vabj\) and one possible exception containing \(v,a\) but missing \(b\). Iterate over the ordered pair \(a,b\) and all exceptions. The choice may omit the exception, covering pure stars.

If \(v\) has degree seven or eight, delete a point \(w\) of degree six. The common anchor \(a\) cannot be \(w\). If \(w=b\), there are six arms and one exception, so \(b\) is itself a pure degree-six point already covered. Otherwise \(w\) is a leaf and deletion loses at most one arm and at most one exception. At least five arms remain, and \(v\) retains between five and seven incident sets. Enumerate every ordered marking \(v,a,b\) of this type in the 260 bases. The possible final numbers of arms and exceptions are \((7,0),(6,1),(7,1)\). Permit every added edge avoiding \(v\), and allow the possible new arm and exception types through \(v\). The degree offsets in **exclude6** impose the necessary final lower bounds at \(v,a,b\). This can retain extra extensions if the requested marking is not attained exactly.

Together these cases produce 40,466 orbits. Each deletion of a degree-six point must return one of the 260 bases. No orbit survives this test.

### Minimum degree at least seven for either size

Let \(m\in\{18,19\}\). A marked point \(v\) has degree \(k=7\) or 8, and anchors \(a,b\) with at least \(k,k-1\) incidences through \(v\) respectively. If \(G-v\) had minimum at least \(m-8-k\), then \(a,b\) in \(G\) would have degrees at least \(m-8,m-9\). Thus
\[
 4m\ge k+(m-8)+(m-9)+7\cdot7\ge 2m+39,
\]
which is impossible in either case. Therefore \(G-v\) admits a deletion leaving at least nine sets on eight labels. Its ordinary nine-label cover above applies. For 19 sets the two pointed searches use 49,463 and 12,380 bases. For 18 they use 12,380 and 1,162. All four give zero.

### Excluding twenty sets

The verifier checks that every remaining 19-set representative has exactly two points of degree 13 and none of higher degree. If a non-FC family had 20 sets, deleting any one set would give such a representative. Every original degree is at most 13, by deleting a set avoiding the point, or any set if the point is universal. Count the degree-13 points over the 20 deletions. The list gives 40 in total. Each point of degree 13 in the original family contributes exactly seven times, and each lower degree contributes zero. Since seven does not divide 40, the non-FC family cannot exist. Heredity excludes larger families as well.

## Integer streams

[earlier.txt.gz](data/earlier.txt.gz) contains six shared certificate sections of lengths 1,389, 414, 38,503, 59,286, 12,243 and 11,994. [nineteen.txt.gz](data/nineteen.txt.gz) has only the four further sections of lengths 1,514, 116, 8,193 and 1,399. Each section begins with its count. Each record names an actual regenerated family in canonical order, gives one positive weight per point, then the nonnegative link masses by increasing point and increasing incident-edge mask. A certified family must still be present and is removed once.

The compact streams [pre6.txt.gz](data/pre6.txt.gz), [nine12.txt.gz](data/nine12.txt.gz) and [low18.txt.gz](data/low18.txt.gz) follow the lexicographic order of regenerated families within their searches. A single zero retains a row. Otherwise the record begins with the positive point weights, followed by masses in the same order as before. They contain 242, 392,537 and 143,080 positive records. Across the five streams the replay verifies **670,910 positive certificates**.

The integer fields for weights and masses are bounded by \(10^6\), and every link must have positive total mass. Both sides of (1) fit within \(19\cdot10\cdot10^{12}\), safely within signed 64-bit arithmetic. The compact verifier skips tests only if the budget already dominates every possible coefficient. The maximum is seven generally and three on admissible sets of size other than three. All bytes are decompressed locally and the verifier rejects trailing certificate fields.
