# A quadratic reconstruction bound for twin multiplicities

Let \(H\) be the known \(t\)-position directed quotient. Compare two colorings of \(H\) by multiplicities, with the same histogram of \(q\) distinct values of frequencies \(f_v\). Put \(s=t-q=\sum_v(f_v-1)\). The invariant moments in Core/TwinMoments.tex determine these frequencies up to degree \(\min(t,2q)\). We work with distinct positions in every sample. We may prescribe every directed comparison in a colored induced pattern, or sum over some of them.

**Theorem.** Conditional on the quotient and the invariant-moment lemma in Core/TwinMoments.tex, a separating degree is
\[
\lfloor(t-1)^2/4\rfloor+3.
\]
In particular \(\lfloor t^2/4\rfloor\) suffices for \(t\ge 6\). As in that note, the deck order is \(k=t+d\), with \(t+1\le k\le |P|\) for the exact-size deck. The argument works for a finite binary relational structure when the profile of an ordered pair records its relations in both directions.

## Counting a pattern using a specified set of colors

Let \(J\) be the colors appearing in a named pattern. An unrestricted extension adjoins enough distinct, labelled positions to use all \(f_v\) copies of every color \(v\in J\). Sum over the possible extra comparisons. Each occurrence of the original pattern with \(e_v\) positions of color \(v\) contributes exactly \(\prod_{v\in J}(f_v-e_v)!\) such extensions. Their counts determine the original count.

Fix a completed pattern and process its colors in any fixed order. At a step with target color \(v\), let \(W\) be the alphabet of colors still available and put \(e=f_v\). For the \(e\) selected coordinates use the divided difference of order \(e-1\) of
\[
g(T)=(T-v)^{e-1}\prod_{w\in W\setminus\{v\}}(T-w)^{\min(e,f_w)}.
\]
This divided difference is a polynomial in its \(e\) arguments of total degree at most \(\sum_{w\in W\setminus\{v\}}\min(e,f_w)\). One elementary definition takes the coefficient of \(T^{e-1}\) in the remainder of \(g(T)\) upon division by \(\prod_{j=1}^e(T-z_j)\). For a monomial \(T^n\), this coefficient is homogeneous of total degree \(n-e+1\) for \(n\ge e-1\), and is zero for \(n<e-1\). Equivalently, strip the monic factors \(T-z_1,\ldots,T-z_{e-1}\) by successive quotient divisions and evaluate the surviving quotient at \(z_e\). The Newton expansion has this value as the top coefficient of the remainder. The degree assertions follow by monic division, assigning weight one to \(T\) and each \(z_j\).

On a feasible tuple with at least one coordinate different from \(v\), the sample multiplicity at \(v\) is at most \(e-1\). All the other sample multiplicities are at most \(\min(e,f_w)\). Hence the divisor splits off \(g\) and the remainder is zero. At the all-\(v\) tuple the specified coefficient equals \(\prod_{w\in W\setminus\{v\}}(v-w)^{\min(e,f_w)}\), which is nonzero. Divide by this fixed scalar. The product of these normalized tests is the required indicator on the common histogram. Earlier tests have certified and used all their positions, which justifies reducing \(W\) at later steps.

Sum the product over all distinct embeddings of the uncolored pattern into \(H\). This is a rational polynomial invariant under \(\operatorname{Aut}(H)\). Its total degree is at most
\[
D_J=\sum_{\{v,w\}\,:\,\{v,w\}\cap J\ne\varnothing}\min(f_v,f_w).
\]
Each unordered pair touching \(J\) is charged once, at its first tested endpoint. With \(g=|J|\), the unit part of this sum is \(g(q-1)-\binom g2\). Put \(u_h=|\{v:f_v\ge h+1\}|\). The remaining contribution is at most \(\sum_{h\ge1}\binom{u_h}{2}\le\binom{s}{2}\), since \(\sum_h u_h=s\).

## Choosing singleton markers

**Color-restriction lemma.** Two finite binary structures with the same color histogram are isomorphic by a color-preserving bijection if their restrictions to every union of at most \(s+2\) named color classes are color-preservingly isomorphic. The proof below gives a distinguishing named subpattern in such a union whenever extension fails.

Begin with the original colors as cells. For an ordered list \(M\) of markers, each point's cell is its original color together with its ternary comparison word to the markers. Each marker must be the unique point of its cell at the time it is chosen. The ordered colored pattern on \(M\) consequently has a unique embedding in the source. Match the marker positions in the target successively. For each attainable profile, the count of the ordered marker pattern with one further vertex gives its cell size conditional on the markers. The marker vertices themselves are already known and can be added back when counting. Thus either this statistic distinguishes the structures or the next singleton marker has a unique match. The path of matched markers always has the same internal comparisons in both structures.

Whenever a current singleton has different comparisons to two points of the same cell, append it. Each step increases the cell count by at least one. Existing markers have constant comparisons on every cell, so a new marker is distinct from all earlier ones. If the process stops after \(m\) steps with \(C\) cells, let \(b=t-C\). Then \(m+b\le s\). There are at most \(b\) nontrivial cells, since each contains a point in addition to its representative. Their union \(R\) therefore uses at most \(b\) original colors.

At termination every singleton's comparisons are constant on each cell in the source. With two further sampled vertices, the statistics conditional on the uniquely named marker tuple determine the comparisons between each singleton and each cell in the target. This includes the constancy requirement there. Where an endpoint is an existing marker the comparison is already specified. The other tests use at most \(m+2\le s+2\) original colors. For each pair of distinct singletons the two sampled vertices give its comparison. Strict posets fix every diagonal entry. For structures with loops, the one-vertex extensions record each singleton's diagonal entry.

Take the entire induced pattern on \(M\cup R\), using its original colors. It uses at most \(m+b\le s\) original colors. In the source its count is positive. If this count agrees, a matching embedding in the target fixes the named marker tuple and sends each selected point to the correct refined cell. Cell sizes agree, so it covers all corresponding nontrivial cells exactly. Extend by the unique bijection of the remaining singleton cells. The two-vertex tests just checked every comparison with an endpoint among those singletons. This extension is an isomorphism. The same argument includes an empty marker list, empty residual set, and a completely discrete final partition.

## Universal arithmetic

A histogram-sensitive sufficient degree is \(\max\{\min(t,2q),D_{\rm all}-D_{\rm small}\}\). Here \(D_{\rm all}=\sum_{i<j}\min(f_i,f_j)\), and \(D_{\rm small}\) is the same sum on the smallest \(\max(0,q-s-2)\) frequencies. For a fixed size of \(J\), omitting these smallest frequencies minimizes the discarded pair sum.

For \(q\ge s+2\) the bound on \(D_J\) is increasing through \(g=s+2\). All tests above cost at most
\[
(s+2)(q-1)-\binom{s+2}{2}+\binom{s}{2}
=(s+2)(q-3)+3
\le \lfloor (t-1)^2/4\rfloor+3 .
\]
The last inequality is the product bound for two numbers with sum \(t-1\). For \(q=s\) or \(q=s+1\), use \(J\) equal to the full alphabet. The bound \(\binom q2+\binom s2\) is at most \(\lfloor(t-1)^2/4\rfloor\). For \(q<s\), write the full sum as \(\sum_{i<j}\min(f_i,f_j)\le \tfrac12\sum_{i<j}(f_i+f_j)=t(q-1)/2\le\lfloor(t-1)^2/4\rfloor\). When \(s=0\) and \(t\ge2\), two saturated singleton colors suffice for each pair comparison. Their degree is \((t-1)+(t-2)=2t-3\), already covered by the formula. The degree also covers histogram recovery since \((t-1)^2/4+3-t=(t-3)^2/4+1\). The assumption \(k\ge t+1\) handles \(t=1\).

Equivalently the sufficient deck order is \(\lfloor(t+1)^2/4\rfloor+3\). Any exact \(k\)-deck collision with \(3\le k\le |P|\) consequently has at least \(\lceil 2\sqrt{k-2}-1\rceil\) twin classes on each side.

The exact-integer replay in `CheckDegree.py` tested 11,662 feasible Hermite tuples over subsets of the alphabet \(\{-2,0,3,7\}\), with each available frequency between one and three. It also tested all 81,155 positive frequency partitions with \(t\le35\). For a given number of allowed colors the largest \(D_J\) is obtained by retaining the highest frequencies. Forty-seven partitions attain the displayed numerical envelope. For example, five double colors and five singleton colors have \(t=15\). Taking all five double colors and two singleton colors gives \(D_J=52=\lfloor(t-1)^2/4\rfloor+3\). This is equality in the partial-pattern cost estimate. The minimum degree sufficient for those colored orders remains a separate question.

The older coefficient \(3/8\) is valid. Its one-step separation proof can count each selected marker as a whole degree-\(q-1\) test. The smaller bound uses markers that become unique after earlier comparisons, and it also exploits the multiplicity limits when testing several positions of the same original color.

## A sharp example for the colored-restriction argument

For \(s\ge2\), take \(H\) to consist of two disjoint copies of the fence with \(s+2\) vertices, and one isolated point. Orient each fence alternately, so strict comparisons are just the adjacent comparisons. The fences have at least four vertices, and all nonisolated vertices have distinct nonempty neighborhoods. Thus \(H\) is a twin-free quotient. In each internal column \(j\), give both vertices the same color \(c_j\), distinct for different columns. Give the two left endpoints, the two right endpoints, and the isolated point five distinct singleton colors. Compare this coloring with the result of swapping the two right endpoint colors.

The colored orders differ because the left endpoint labels determine which component maps to which component. Any color restriction omitting an internal column has an isomorphism that exchanges the right fragments across that gap. If a restriction includes every internal color but includes endpoint colors on at most one side, either the identity or the full copy swap is an isomorphism. A distinguishing restriction therefore needs all \(s\) internal colors, at least one left endpoint color, and at least one right endpoint color. These \(s+2\) colors suffice by testing connectivity between the named endpoints in the restriction.

Here \(q=s+5\) and \(t=2s+5\). The least completed-color cost of a distinguishing restriction is exactly
\[
\binom{s+5}{2}+\binom s2-3=(s+2)^2+3=\lfloor (t-1)^2/4\rfloor+3 .
\]
For the same example there is a quadratic invariant. Sum the squares of the total coordinate weights in the two fence components. Swapping right endpoints changes it by \(2(L_0-L_1)(R_0-R_1)\), which is nonzero for distinct left and right labels. This separates tightness of the restriction and interpolation estimate from the true degree needed for this quotient.

The replay tested all 8,064 color restrictions for the fences with two through seven internal colors by enumerating the color-preserving bijections and comparing the directed edge sets.

