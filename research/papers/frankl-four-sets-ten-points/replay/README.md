# The threshold on ten labels

A four-set family is FC if every finite union-closed extension has a point of its original support in at least half the rows. Extra labels are allowed. Write \(F(n)\) for one plus the largest size of a non-FC family of distinct four-sets on \(n\) labels, allowing isolated labels. Then
\[
 F(10)=20,\qquad 4F(10)-10(10-3)=10.
\]
The lower bound is [Liu, Theorem 1.4 and Appendix D](https://hexagonmath.org/pdf/2612.04284v2). The upper bound proved here is a finite reduction using his smaller classifications. It makes no assertion about permanence of the value under further lifts.

## Replay and inputs

Run in this directory with a C++20 compiler. The checker has no solver or network dependency.

~~~powershell
clang++ -std=c++20 -O3 ten.cpp -o verify.exe
.\verify.exe
~~~

[Verification log](verification.log). The inputs [ten_input7.txt](ten_input7.txt) and [ten_input8.txt](ten_input8.txt) use [Liu's release](https://github.com/michaeliu4/frankl-complete-four-sets/tree/17002022f9bb033fb6b40e7b5d1484e78ceb0ac2/fc49). The first is the seven-point list of 309 nonempty non-FC representatives, decoded from the seven-point foundation directories having a result without a positive proof tree, in increasing four-set bitmask order. The second is the eight-point catalog of 68 non-FC representatives of sizes 9 to 11. Each line starts with its size, followed by numerical masks with the first point in the low bit. These data and \(F(6)=7,F(7)=10,F(8)=12,F(9)=16\) use the published small-case results. Completeness of the supplied classifications is an input. The checker expands all permutations and verifies labelled counts. It does not reprove the classifications from Liu's certificate trees.

The original [MIT notice](LICENSE-Liu.txt) accompanies these catalog data. The optional [rebuild script](rebuild_inputs.py) regenerates both files from the pinned release using the Python standard library and an internet connection. The upper bound for six points follows already from the seven-point classification, since each of the sixteen seven-set representatives has full support. The upper bound for nine points is replayed explicitly by deleting a minimum-degree point from a hypothetical 16-set family, leaving at least nine sets on eight points. All 68 possible bases give zero leaves in 139,591 search nodes.

The file [positive.txt](positive.txt) contains five sections with 81, 1,389, 414, 4 and 8,280 certificates. Each begins with its record count. A record lists the family as above, the point weights, then the link masses by ascending center and ascending incident edge. A certificate can discard a candidate only once, after matching against the regenerated family and checking every admissible subset using integers. Each scalar is bounded by \(10^6\), so even \(20\cdot7\cdot10^{12}\) and \(20\cdot10\cdot10^{12}\) fit signed 64-bit arithmetic. Durations in the log have no mathematical role.

## Local test

At each point \(i\) let \(L_i\) consist of triples obtained by removing \(i\) from incident sets. For positive point weights \(w\), require link masses \(p_T\ge0\), with positive sum, satisfying
\[
 w_i\sum_{T\in L_i} p_T(2^{|T\cap S|}-1)
 \le w(S)\sum_{T\in L_i}p_T
 \tag{1}
\]
whenever \(S\) avoids \(i\) and contains no member of \(L_i\) as a proper subset. If all points pass for the same weights, the family is FC. This is [Long's local allocation test](https://github.com/long-mathematics/frankl-union-closed-sets/blob/015c273b971ed0a51c577d5409a70694ca3b2e44/research/feedback/links/README.md). Here is the argument for actual four-set generators.

Normalize each link to total mass \(w_i\). For each row \(X\) missing \(i\) with \(X+i\) absent, send each link mass to a minimal present row \(Y\) between \(X+i\) and \(X\cup T+i\). The upper limit is present. For an arrival let \(D=Y\setminus X\). It contains \(i\) and at least one other point. Every row inside \(Y\) containing \(i\) must contain \(D\), by union with \(X\) and minimality. At a fixed \(Y\), if two differences meet then the two centers force each other inside \(Y\). Indeed each source misses a point forced by the other center, hence misses that center. Group mutually forcing centers. The unions \(R\) of their differences are disjoint across groups. Every difference contains the whole center set \(C\) of its group.

For \(i\in C\), \(R-\{i\}\) is admissible. If a generator through \(i\) lies in \(R\), adjoining it to an arrival source at \(i\) forces the difference into that generator. The generator therefore contains all centers and the argument applies to every arrival of the group, giving equality with \(R\). For a single center, (1) pays all arrivals with \(w(R-\{i\})\), since at a fixed link triple at most \(2^{|T\cap R|}-1\) distinct differences are possible. Every point charged has \(Y-j\) absent. For \(b=|C|\ge2\) all points of \(R\) have this property. For a fixed center and link triple with any arrival, put \(r=|T\cap R|\). There are at most \(2^{r-b+1}\) differences at that link triple. Use
\[
 2^{r-b+1}\le (2^r-1+1)/2^{b-1}.
\]
Thus the cost at each center is at most \(w(R)/2^{b-1}\) by (1) and normalization. Summing works since \(b\le 2^{b-1}\). If no support point is abundant, the number of lower endpoints strictly exceeds the number of upper endpoints at every point by cancellation of paired rows. This contradicts the allocation.

## Shape of a failing link

At unit point weights, checking pairs and link triples suffices. Other admissible sets of size at least three meet every triple at most twice and singletons are automatic. A failed link is one with no feasible unit allocation. On its triples make a graph joining pairs that meet in at most one point. Any graph cycle gives an allocation uniform on its vertices. A pair of points belongs to an independent set of triples, hence to at most half the cycle vertices. At a triple on the cycle, two neighbors compensate for the self coefficient 7. All other triples have coefficient at most 3 per mass.

A failing link of at least seven triples has a common pair in all but at most one triple. Any exception contains precisely one point of the pair. To prove this, first take seven triples. The graph is a forest. A largest independent set has size \(k\ge4\). Its triples meet pairwise in two points. Starting with \(abc,abd\), every other such triple contains \(ab\) or is \(acd\) or \(bcd\). In the latter case all are confined to four points. Thus the independent set is a pair star or a tetrahedron. Each outsider has at least \(k-2\) neighbors in it. For a star an outsider can use only one core point and two star leaves to meet two star triples twice. For a tetrahedron an outsider uses at most two points of the tetrahedron.

When \(k\ge6\), at most one outsider exists. If it misses both star points, choose two star triples disjoint from it. Masses 4 on the outsider and 3 on each chosen triple satisfy (1) at unit weights. When \(k=5\), both outsiders have three neighbors in the star and use all six forest edges. Their pairs of leaves must be disjoint, since otherwise they have two common neighbors. But then they are adjacent, impossible.

When \(k=4\), all six graph edges run between the four independent vertices and three outsiders of degree two. Suppressing the three outsiders gives a tree on the four independent vertices. Two disjoint tree edges would give adjacent outsiders. In a pair star the outsiders use the two complementary leaves for each edge, and in a tetrahedron they use the two omitted labels of its endpoints and one exterior point. Thus the tree is a star. Give weight 3 to its center, 1 to each leaf and 2 to each suppressed outsider. Every vertex has neighbors of total mass twice its own, verifying the triple inequalities. An independent set containing the center has weight at most 6. One avoiding it takes at most 2 from each leaf and corresponding outsider. This verifies pairs as well. For larger links apply the seven-triple conclusion to all seven-subsets, since a feasible distribution extends by zeros. Adjacent seven-subsets share at least four triples containing both high-frequency pairs. Distinct pairs occur together in at most one triple, so the pair is the same throughout. Two exceptions would occur together in a seven-subset.

For six triples on eight neighbors, pairwise intersections all of size two give a pair star as above. Otherwise normalize two triples to masks 7 and 25 or 7 and 56. The checker tests all \(2\binom{54}{4}=632{,}502\) possibilities for four more triples. It accepts a cycle or a directly verified unit allocation. The pivot search is only a way to find such a certificate, with intermediate entries limited to \(10^9\) in absolute value. Every remaining case is checked for membership in the labelled expansion of eight displayed patterns in the source, which include the clique case. No failed search is used as proof of infeasibility.

## Deletion enumeration

All subfamilies of a non-FC family are non-FC by the same witnessing extension on the smaller support, after renaming extra labels if necessary. Deleting a point drops every incident set. A minimum degree \(d\) in a family of \(m\) four-sets on \(n\) labels satisfies \(d\le\lfloor4m/n\rfloor\). Choose this point last. From a retained \((m-d)\)-set base on \(n-1\) labels, try all increasing choices of \(d\) triples through the last point. Every final old degree must lie in \([d,4m-(n-1)d]\). Its deficit from the lower bound cannot exceed the remaining number of choices. All deficits together require at most three incidences per remaining choice.

[The checker](ten.cpp) tests every affected seven-point and eight-point restriction and rejects nine-point restrictions of size at least 16. For eight points only cardinalities at least nine receive a direct test. All cuts are hereditary, so a choice excluded now may be removed from the entire subtree. Each restriction with increasing zero-based edge indices \(i_1<\dots<i_s\) has the injective key \((s,\sum_j\binom{i_j}j)\). Compressing unused bits preserves this order. Keys are compared exactly. To identify isomorphic rows the checker groups points by sorted rows of the codegree matrix, with degrees on its diagonal, and exhausts permutations within ties.

For a prescribed failing link, the checker tries all assignments of its point roles consistent with degree limits, ordering only twins whose transposition preserves the link. On ten labels the seven-triple shapes are the seven-leaf star or a six-leaf star with an exception. The missing leaf may belong to the exception or lie outside it. At eight triples only the full star with an exception is possible.

The base counts before direct certificates are as follows.

| Labels | Sets | Degree range covered | Orbits |
|---|---|---|---:|
| 8 | 8 | All | 63,608 |
| 9 | 15 | All | 14 |
| 9 | 14 | Minimum at most 5 | 419 |
| 9 | 13 | Minimum at most 4 | 38,541 |
| 9 | 12 | Minimum at most 3 | 49,463 |

The nine-point rows here come from deleting a point to leave at least nine sets on eight labels. At 15 sets the average degree already forces this.

For nine points and 14 sets with minimum degree at least six, some point fails (1) at unit weights. A failing point of degree at least seven would have degree seven with all incident sets containing another point and six containing a further common neighbor. The first two points exhaust the excess \(56-9\cdot6=2\) above degree six. The third has degree six, all in this link. The remaining seven sets live on six points, contradicting \(F(6)=7\). Thus use the six-triple test on the 63,608 eight-set bases. This gives 1,530 leaves, 1,389 distinct, all certified FC. Direct certificates also remove 414 of the 419 other bases of size 14.

## Excluding twenty sets

Suppose \(G\) is non-FC with 20 sets on ten points. Its minimum degree is at least five by \(F(9)=16\). Degree five reduces to the 14 size-15 bases. Their 81 extension candidates have positive certificates. Degree six reduces to the five surviving size-14 bases. All four extension candidates have positive certificates.

For minimum degree at least seven choose a failing point \(v\). Its incident edges are \(vabx\) for \(p\) distinct leaves \(x\), with possibly one exception \(vayz\) for distinct leaves \(y,z\). Write \(e\) for the number of exceptions and \(d=p+e\). Then \((p,e)\) is one of \((7,0),(6,1),(7,1)\). The leaves are all seven points outside \(v,a,b\).

Put \(B=G-v\). If its minimum degree is at most \(11-d\), its size \(20-d\) puts it in one of the last two rows of the table. The link-shape extensions give no survivors, with 198,079 degree-compatible arrangements at \(d=7\) and 1,664 at \(d=8\).

Otherwise \(a,b\) have degree at least \(12-d\) in \(B\), hence at least \(12,12-e\) in \(G\). The leaf degree sum \(D\) satisfies
\[
 49\le D\le80-d-12-(12-e)=56-p.
\]
At most one leaf has degree eight, all others have degree seven. Count leaf pairs in all sets with multiplicity. A set of \(B\) containing \(k\) leaves contributes at least \(3k-6\), since \(\binom k2\ge3k-6\). The \(B\)-sets have \(D-p-2e\) leaf incidences. The exception contributes one further pair if present, so the pair total satisfies
\[
 P\ge3(D-p-2e)-6(20-d)+e=3D-120+3p+e.
\]
There is a degree-seven leaf \(w\) whose deletion reduces another leaf to degree at most four. Otherwise every pair of degree-seven leaves has codegree at most two and a pair involving a degree-eight leaf has codegree at most three, giving \(P\le42+6(D-49)\). At \(D=49\) the lower bound is at least 46. At \(D=50\) necessarily \((p,e)=(6,1)\), giving at least 49 against 48.

Now \(H=G-w\) is a nine-point size-13 base of minimum degree at most four. At \(v\) there are five to seven incident sets all containing \(a\), with five or six of them containing \(b\) and at most one exception. Among 38,541 bases exactly 8,315 admit such a marking. Of these 8,280 have allocation certificates. For each of the 35 remaining bases, try all ordered choices \(v,a,b\) and all three patterns of \((p,e)\). The final test tries all degree-seven extensions respecting the allowed new edge types through \(v\), possibly retaining extra cases. It enforces lower bounds \(d,12,12-e\) at the marked points and seven elsewhere by shifting degrees in the ordinary augmentation. The unused total above these lower bounds is \(7-p\). This bounds each individual excess as well. The 176 compatible markings give zero extensions. This proves the upper bound.
