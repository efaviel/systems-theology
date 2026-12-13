# Triple-center projection and the size of local deletion tests

Let $G$ be a family of quadruples on $n$ points. A family is non-FC when it admits a union-closed extension in which every original point has frequency strictly less than one half. This property passes to subfamilies and to smaller ground sets containing their supports. The two forcing certificates can be checked directly.

## Fractional triple centers

For a triple $T$, let $L(T)$ be the points outside $T$ for which $T\cup\{x\}\in G$, and write $d(T)=|L(T)|$. In a non-FC family, every two triples of degree at least three satisfy

$$
 |L(T)\cap S|+|L(S)\cap T|\le4.
$$

If the triples intersect, each term is at most two. Otherwise write them as $abc$ and $def$. If the sum is at least five, one triple sends to all three points of the other, and the other sends to at least two. Relabel so $def$ sends to $a,b,c$ and $abc$ sends to $d,e$. A third leaf of $abc$ either is $f$ or is outside both triples. These give the two FC subfamilies in the table. Integers encode point sets with bit zero representing $a$.

| Point count | Quadruple masks | Poonen weights in point order | Search tree nodes |
| --- | --- | --- | --- |
| 6 | 15, 23, 39, 57, 58, 60 | 1, 1, 1, 1, 1, 1 | 13 |
| 7 | 15, 23, 71, 57, 58, 60 | 25, 25, 25, 24, 24, 16, 10 | 85 |

The individual forcing certificates are in `Pattern0001.lean` and `Pattern0002.lean`. `Reciprocal.lean` transports them through arbitrary injections and proves the displayed inequality.

Choose nonnegative weights $b_T$ on any collection of triples, with $f(x)=\sum_{T\ni x} b_T\le1$ at every point, and write $W=\sum_T b_T$. For $n\ge6$,

$$
  \sum_T b_T d(T)\le W(n-W)\le 2n^2/9.
$$

First suppose each supported triple has degree at least three. Let $D(x)=\sum_{T:x\in L(T)} b_T\le W$. Then $\sum_x f(x)=3W$, so $3W\le n$. By the reciprocal bound,

$$
  2\sum_x f(x)D(x)
  =\sum_{T,S} b_Tb_S\big(|L(T)\cap S|+|L(S)\cap T|\big)
  \le4W^2.
$$

Also $\sum_x(1-f(x))D(x)\le W(n-3W)$. Adding gives $\sum_T b_Td(T)=\sum_xD(x)\le W(n-W)$. The last inequality follows from
$2n^2-9W(n-W)=(n-3W)(2n-3W)\ge0$.
For arbitrary degrees, let $H$ be the weight on degrees at least three. The remaining contribution is at most $2(W-H)$. Since $n-W-H\ge n/3\ge2$, this is at most $W(n-W)-H(n-H)$.

`Packing.lean` proves the bound for degrees at least three. `AllTriples.lean` handles arbitrary degrees and the disjoint matching.

For a matching of disjoint triple centers, take weight one on each. Every covered block is counted precisely once. For any sequence with $|G|\ge(1/4-o(1))n^2$, every such matching leaves at least $(1/36-o(1))n^2$ blocks uncovered. The same conclusion in weighted form holds if one gives each block credit equal to the smaller of one and the weight of its center triples. These bounds permit both directions between triples. The number of blocks outside a fractional cover is an additional parameter for the unrestricted problem.

## A uniform certificate for four quadruples

Every family of at most four distinct quadruples, on any finite ground set, is non-FC. For each point $i$, take the canonical test $B_i$ consisting of all subsets omitting $i$, together with all supersets of a generator through $i$. This family is union-closed and stable under adjoining a generator. Weight its frequency row by $1,1,2,3,5$ for point degrees $0,1,2,3,4$, respectively.

Pad the support of four quadruples to 16 points. Encode each point by the subset of the four generator labels that contain it. Enumerate the multiplicities of the eleven signatures of size at least two, with each row sum at most four. The four singleton multiplicities are forced by the row sums, and the zero multiplicity pads the ground set. Skip equal generator rows. This visits 3,642 types with labeled generators, representing 278 isomorphism classes.

For a nonempty selection $J$ of generators, write $U_J=\bigcup J$, $I_J=\bigcap J$. For coordinate $j$, the weighted sum of twice the occurrences minus the test cardinalities is exactly

$$
 -2^{15}b_j+
   \sum_{\emptyset\ne J}(-1)^{|J|+1}2^{16-|U_J|}
   \boldsymbol1_{j\in U_J}\sum_{i\in I_J}b_i .
$$

Indeed all sets omitting the pivot contribute only to its own coordinate. A complete upper subcube above $U_J$ contributes its cardinality on coordinates in $U_J$ and zero elsewhere. Inclusion-exclusion gives the stated row sum. `FourBlocks.py` checks it using only integer operations for every coordinate of every type. The largest margin is $-768$. Thus the canonical tests form a strict separator. Replacing isolated points scales the active margins by the corresponding power of two and assigns each isolated point a strictly negative margin. The same check at zero, one, two, and three generators visits respectively 1, 1, 4, and 68 ordered types and again gives strictly negative margins.

## Random families passing every ten-point test

There exist $n$-point families with $|G|=(1/4+o(1))n^2$ such that every restriction on at most ten vertices is genuinely non-FC, and every four-point deletion removes $(4+o(1))n$ blocks, uniformly over the point sets deleted.

Choose each of the $\binom n4$ blocks independently with probability $6/n^2$. A vertex has mean degree $n+O(1)$, and a pair has bounded mean codegree. For a sum of independent Bernoulli indicators of mean $m$, the fourth centered moment is at most $m+3m^2$, by expanding the fourth power and using independence. A union bound with vertex tolerance $n^{7/8}$ and pair tolerance $n^{3/4}$ shows that simultaneously every degree is $n+o(n)$ and every pair codegree is $o(n)$ with probability tending to one. The expected number of ten-point subsets equipped with five selected distinct blocks is at most $\binom n{10}\binom{210}{5}(6/n^2)^5=O(1)$. With probability tending to one this number is at most $\sqrt n$. Delete one block from every recorded configuration. The resulting family has all degrees $n+o(n)$ and all pair codegrees $o(n)$. Every restriction on at most ten points has at most four blocks and hence is non-FC by the uniform certificate.

The degree sum gives the claimed total size. For every four-point set $X$, the number of destroyed blocks lies between $\sum_{x\in X}d(x)-\sum_{\{x,y\}\subset X}d(x,y)$ and $\sum_{x\in X}d(x)$, proving uniformity. In particular every probability distribution on four-point deletions has the same leading cost here.

These examples can be chosen globally FC by planting the verified pair sunflower from `FCUpper/NinePetal.lean`. Its nine petals are disjoint pairs, and all nine quadruples share the two core points. No ten points contain five planted blocks. For any fixed selection of $k$ planted blocks, $1\le k\le4$, a ten-point set containing them has $2+2k$ prescribed vertices. The expected number of five-block configurations using exactly these $k$ planted blocks is $O(n^{8-2k}(6/n^2)^{5-k})=O(n^{-2})$. There are finitely many selections of planted blocks. With probability tending to one all five-block configurations to be destroyed use only random edges, so the retained family contains the entire forcing sunflower.

The same alteration yields superquadratic examples. For $k=8,9,10$, take $p=c n^{-(k-4)/4}$ with a sufficiently small fixed $c>0$. The expected initial number of blocks has order $c n^{5-k/4}$, and the expected deletion count is at most $C_k c^5 n^{5-k/4}$. Some outcome retains at least a positive constant times $n^{5-k/4}$ blocks after the deletions. Thus even the exact $k$-point obstruction status alone permits growth orders at least $n^3,n^{11/4},n^{5/2}$, respectively. These constructions establish a limitation of local projection arguments. The order $O(n^2)$ for actual non-FC families uses stronger global information. The existence and value of the unrestricted limiting coefficient remain open in this argument.

## Explicit finite example and audit

On affine five-point lines, select one center on each line and include the four quadruples containing that center. Each pair belongs to exactly one line, hence has codegree at most three. Every point has degree at least $3(n-1)/4$, so every four points meet at least $3n-21$ blocks. The total size is $n(n-1)/5$. This applies in every positive dimension over the field of five elements.

Every restriction to at most eight points embeds in one of two genuinely non-FC eight-point models. Three active lines would require at least $12-3=9$ vertices. Two active lines can give a five-point star and a quadruple meeting it in one point, or just two quadruples. The two glued models distinguish whether the common point is the star center or a leaf. They contain the subcases of two intersecting or disjoint quadruples, and a single-line restriction. `Local.lean` checks canonical-test margins $-432$ and $-27792$ in all eight coordinates. `Audit.py` also checks 12,650 four-point deletions on the affine plane with the smallest point chosen as center on each line. The minimum is 60.

The audit tested the reciprocal inequality on all 309 seven-point and 68 eight-point non-FC entries in the pinned index, and on all 243 and 14 available nine-point obstruction candidates at 14 and 15 blocks, respectively. The maximum reciprocal count was four in each group. Across all 280 partitions of nine points into three triples, the largest number of covered blocks was 12 on the 14-block layer and 10 on the 15-block layer. Run `python FourBlocks.py` and `python Audit.py` from this directory. The two numerical audits have no third-party Python dependencies.


## The area of two ordered triple systems

Let the heavy triples be the disjoint union of two systems on disjoint supports. In the first, every vertex has degree at most three and there are at least five support vertices per three triples. In the second, every vertex has degree at most two. Let $B,D$ count their triples. Counting incidences in the second system gives the common budget $10B+9D\le6n$.

A triple is active at prefix $p$ if the first $p$ points contain at least two of its vertices. Write $a,b$ for the active counts in the two systems and $u,v$ for the prefix counts of their support vertices. Then $2a\le3u$, $b\le v$, and $u+v\le p$. Substituting $a\le B$ and $b\le D$ gives three simultaneous bounds on $f(p)=a+b$,

$$
2f(p)\le3p,\qquad 3f(p)\le3p+B,\qquad f(p)\le B+D.
$$

Their sum over the $n$ prefixes satisfies $68\sum_{p<n}f(p)\le33n^2$. For a proof without rounding, subdivide each prefix step into 17 equal parts, giving $g(j)=17f(\lfloor j/17\rfloor)$ for $0\le j<17n$. Use the three bounds on the intervals $[0,5n)$, $[5n,8n)$ and $[8n,17n)$ in that order. Summing the affine bounds and eliminating $10B+9D$ gives $4\sum_j g(j)+21n\le561n^2$. Since $\sum_jg(j)=289\sum_p f(p)$, this proves the claim. If $E$ is the family of exceptional blocks and each remaining block has a satellite that follows two points of one of its triple centers, then $68|G|\le33n^2+68|E|$.

The coefficient is sharp for the three displayed prefix bounds and the common budget. For $n=34t$, $B=15t$, $D=6t$, take $f(p)=\lfloor3p/2\rfloor$ for $p<10t$, then $p+5t$ for $10t\le p<16t$, and $21t$ thereafter. The sum is $561t^2-13t$. This sharpness statement concerns the prefix inequalities. To apply the upper bound to non-FC families one must supply the structural split and a bound for the exceptional blocks.

`MixedArea.lean` proves the natural-number inequality. `MixedSatellites.lean` deduces the prefix and block bounds for actual finite triple systems.

The complete leading-coefficient proof uses the stronger full-source ordering and the certified common-satellite bounds in `PulajFibers.md`.
