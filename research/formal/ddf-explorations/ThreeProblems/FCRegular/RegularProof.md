# The regular twenty-block branch

Let H be a four-uniform family of twenty blocks on ten points. Suppose each point occurs in eight blocks and H has a deficient extension. Every vertex deletion then has twelve blocks and inherits a deficient extension. The construction below starts from the seven- and eight-block catalogues on eight points. An independent nine-point catalogue gives a second verification.

## Pairs of large codegree

Write c for the maximum number of blocks containing a pair. The eight-point deletion of a pair attaining c has exactly 4+c blocks. The eight-point upper bound of twelve implies c≤7. The degree sum in a nine-point deletion gives c≥3.

For c=6 or 7, none of the 13 ten-block and 3 eleven-block eight-point catalogue rows satisfies the inherited codegree bound. For c=5, only two of the 52 nine-block rows have maximum codegree at most five. Both include all five extensions of one triple by any fourth point in the eight-point complement.

In H a triple with those five blocks uses five of the eight incidences at each of its points. Two distinct such triples have at most one block in common, so they are disjoint. Every pair of a saturated triple has codegree five. Its eight-point deletion therefore produces another saturated triple. A saturated triple uniquely determines the two omitted points because its five extensions already use all five available incidences of each of its pairs. The three pairs give three distinct additional triples. The four disjoint triples would need twelve points. Lean checks this argument in `FCRegular.High`.

### A reduction to the 52 nine-block rows

For an eight-point family G, let s(G) be the sum of 2 raised to the codegree of i,j over all 64 ordered pairs i,j. On the diagonal the codegree is the vertex degree. Relabeling preserves s(G). The 52 catalogued nine-block families have 47 distinct scores.

Adjoining one previously absent four-set to each of those 52 rows gives 1,259 labeled ten-block extensions of maximum degree at most eight and maximum pair codegree at most seven. In each, a block can be erased to leave a score missing from the 47 values. The fewest such erasures in any extension is five. A deficient ten-block family would have a catalogued nine-block deletion and every other nine-block deletion would also be deficient, contradicting the missing score. `BuildTen.py` records a violating degree, codegree, or one explicit erasure for every possible extension.

It follows that a deficient ten-block family of maximum degree at most eight must have a pair of codegree eight. A deficient core at c=6 or c=7 has at least ten blocks and all its pair codegrees are at most seven. Any ten-block subfamily gives the contradiction.

At c=8 the core contains twelve blocks and its maximum vertex degree is at most eight. If a pair has codegree eight, erase any block containing it. Its two vertices then have degree at most seven. A remaining pair of codegree eight would have disjoint endpoints from the original pair. In a four-uniform family two disjoint pairs can occur together in at most one block, so their two sets of eight blocks would require at least fifteen blocks. If every pair of the original core has codegree at most seven, the first erasure can be arbitrary. Erasing one more block gives ten blocks of maximum pair codegree seven in either case. Combining this reduction with the saturated-triple argument uses the size-nine cover for all c≥5.

## Generating the nine-point boundary from eight points

After the large-codegree cases have been removed, each nine-point deletion has degree between four and eight and pair codegree at most four. Its degree sum is 48. A vertex of minimum degree therefore has degree four or five. Deleting that vertex gives an eight-point family on eight or seven blocks, respectively. At least three vertices have degree at most five, since two degrees of four and seven degrees of six would already sum to 50. Every such deletion must occur in the corresponding eight-point catalogue.

For each admissible eight-point seed, `FourSeed.cpp` adjoins the minimum-degree vertex by enumerating all increasing lists of four or five triples. It discards a branch if its remaining triples cannot supply the required vertex degrees or if a degree or codegree exceeds its limit. At a leaf it checks the fingerprint of every other degree-four or degree-five deletion against the appropriate eight-point catalogue. In particular, a degree-five deletion of a row whose minimum degree is four can have an isolated point. Those rows are kept in the fingerprint table.

`Seed.prefix_bounds` proves the three numerical degree cuts. With d incident triples to choose and t already present, each point can gain at most d−t further incidences, and all old points combined can gain exactly 3(d−t). The original eight-point degree at every point is at least d minus the pair codegree bound.

| Degree at the new point | Eligible seeds | Complete degree-feasible extensions | Passing the other deletion checks |
| --- | ---: | ---: | ---: |
| 4 | 3,509 | 239,803,294 | 1,036,759 |
| 5 | 8,340 | 145,087,113 | 1,162,895 |

The resulting 2,199,654 labeled rows give 695,785 classes under exact point permutation. Four classes have independent positive certificates. Two are the nine-point patterns in `FCPositive.Claim00` and `FCPositive.Claim01`. The other two contain the eight-point patterns with block masks `[166,177,184,202,204,209]` and `[120,142,180,210,225]`. Their injections map the source labels in order to `[8,6,7,3,2,4,1,5]` and `[5,0,1,4,8,3,2,6]`. Lean verifies the two injections in `FCRegular.Extra` and the corresponding weight certificates in `FCBulk.RegularRows`. The theorem `ResidualSix.residual_six` verifies the same two positives and all four remaining removals in the six-class intermediate fixed point.

The twelve triangle rounds leave 470,097, 381,831, 319,358, 265,480, 214,209, 161,885, 105,861, 50,506, 10,664, 245, 1, and 0 rows. The signed certificate replaces 82,139,318 directed arcs with 17,250,268 signed entries. It occupies 32,470,023 bytes and has SHA-256 digest `9C0A662A9794BBB16A731CFEEEF27055DC04A2851A2323D95B2DD9BCEDEA0E19`. Its replay recomputes all rooted colors and checks every active color pair and every signed removal witness in thirteen seconds. The labeled stream and its exact quotient have SHA-256 digests `4E56823764749BA63874EDDD00655647E35D7660BC4F3405D4325BDB5899C9CF` and `90993B4208C0C032D892BDEC8DF8679E25735208EE2802445377030FE332D551`, respectively.

```powershell
clang++ -std=c++20 -O3 -march=native FourSeed.cpp -o .build\fourSeed.exe
clang++ -std=c++20 -O3 -march=native TriangleTrial.cpp -o .build\triangle.exe
.\.build\fourSeed.exe
.\.build\triangle.exe --quotient .build\four-seed-screen9.txt .build\four-seed-classes.txt
.\.build\triangle.exe --input .build\four-seed-classes.txt --positive ExtraNine.txt 4 0 2 0 1 .build\fourbase-complete.bin
.\.build\triangle.exe --input .build\four-seed-classes.txt --positive ExtraNine.txt 4 0 2 0 1 .build\fourbase-complete.bin replay
```

These commands export the last 245 active rows and rebuild their two-round Lean tables.

```powershell
.\.build\triangle.exe --input .build\four-seed-classes.txt --positive ExtraNine.txt 4 0 2 0 1 .build\fourbase-complete.bin replay 10 .build\tail245.txt
python -B BuildTail.py
```

The two graphs use the same 435 projected color labels. Lean verifies all 17,640 rooted colors directly from the ordinary nine-point block masks in `TailChecks`. It verifies each earlier arc and the disjoint neighborhoods of the removal witnesses. `Tail.last_two` proves the actual two-round sieve on these 245 families is empty. `Tail.boundary_of_first_ten` uses the remaining finite condition that all families surviving the first ten rounds occur among those 245.

## Deletion triangles

For distinct x,y,z, let C(x,y,z) be the color of the eight-point family obtained by deleting x and y and distinguishing z. It obeys C(x,y,z)=C(y,x,z). A nine-point deletion at x gives a pair of colors C(x,y,z) and C(x,z,y) for each of its 36 unordered pairs y,z. In the deletions at y and z, those two colors both have C(y,z,x) as a neighbor.

Start with any catalogue covering all possible nine-point deletions. At each round put all color pairs of all remaining rows in one undirected graph. Remove each row containing an edge whose endpoints have disjoint neighborhoods. An actual deletion always survives if the other deletions still occur. Equivalently, choose an actual deletion of smallest recorded removal rank. Its witness edge cannot have disjoint neighborhoods, since the other two deletions have at least that rank. The latter proof needs no large tensor-product or ten-point extension search. It is the theorem `TriangleChart.excludes` in `FCRegular.Regular`.

An independent nine-point, twelve-block catalogue used by FCSearch contains 1,984,395 rows before applying the degree and codegree bounds. They leave 567,810 rows. Two have independent positive certificates in `FCPositive.Claim00` and `FCPositive.Claim01`. Removing them leaves 567,808 candidates.

The native run uses a rooted color formed from degree, codegree with the root, and one additional sum of the vertex tags in every surviving block. All arithmetic is unsigned modulo 2^64. A collision only adds possible edges, so injectivity of the color is unnecessary. `FCRegular.Fingerprint` specifies the color and proves its invariance under any relabeling.

| Completed round | Rows remaining |
| --- | ---: |
| 1 | 345,522 |
| 2 | 248,826 |
| 3 | 174,108 |
| 4 | 107,263 |
| 5 | 47,613 |
| 6 | 9,241 |
| 7 | 154 |
| 8 | 0 |

The first graph has 15,532,517 directed arcs. The native trial takes 35 seconds on one core on BOX. Run the following commands from the FCRegular directory after generating the input file `../FCSearch/.build/o9_12.txt`.

```powershell
clang++ -std=c++20 -O3 -march=native TriangleTrial.cpp -o .build\triangle.exe
.\.build\triangle.exe 4 0 2
```

Running with final argument 1 omits the block sums. That weaker color leaves 557,410 rows after stabilization.

## The signed certificate

Only the two endpoint neighborhoods of a removal witness need to be separated. Unused colors can accept all neighbors. A marked color stores either its actual neighbors or the smaller set of neighbors it must forbid. To separate two allowed lists, check disjointness. To separate an allowed list and a forbidden list, check that the latter contains the former. For every active row the verifier checks all 72 directed pairs against the signed lists.

Across eight rounds the original graphs have 46,888,314 directed adjacency entries. The signed tables use 11,315,555 entries. The file contains the signed lists and one witness byte for each active row in each layer. It occupies 21,650,776 bytes. The replay reads this certificate, reconstructs the rooted colors from the source catalogue, checks the witnesses, and reproduces all eight counts without rerunning the triangle search. The generator takes 35 seconds and the independent replay takes 18 seconds.

```powershell
.\.build\triangle.exe 4 0 2 0 1 .build\four.bin
.\.build\triangle.exe 4 0 2 0 1 .build\four.bin replay
```

The semantic proof for this compression is `FCRegular.Compact.admitted`. The binary replay and the Lean theorem use the same three separation conditions. The SHA-256 digest of this certificate is `DD8AD7A08CC61D81B8F5E9133A99C275C18B905B205422D1134BC4C905CBF3E3`.

## Kernel boundary

`FCRegular.regular_covered` assumes the eight-point threshold, three eight-point catalogue covers, and `TriangleChart.NineBoundary`. The theorem `Fingerprint.boundary_of_rows` splits this last condition into independent catalogue coverage and one positivity or elimination check per representative. The computable `Sieve.layer` reconstructs the ordinary triangle graphs and their deletions from the input rows.

The endpoint `FCRegular.checked_regular_from_eight` uses the seven- and eight-block catalogues on eight points, two finite checks, and the four unconditional positive certificates. The finite checks assert coverage of the four- and five-triple augmentations and emptiness of the twelve-round sieve. `SeedHash.sound` proves that every covered eight-point deletion passes the fingerprint test used in the native augmentation. `FCRegular.checked_boundary_from_eight` supplies the chart hypothesis for the independent ten-point degree-branch assembly. The native programs replayed both large numerical checks. Their complete Lean kernel replay remains open.

In the smaller c≤3 case the independent nine-point catalogue has 512 rows, including the same two positives. The remaining 510 require three rounds, removing 493, 14 and 3. The rooted degree and codegree multiset suffices. `Three.regular_three_excluded` checks all 510 raw rows and their eliminations and assumes coverage by this smaller nine-point catalogue. In the independent cap-four calculation `LastFour.each_row_removed` validates all 154 rows in the final round, including their rooted block hashes.

The minimum degree in an admissible nine-point row is four or five because the nine degrees sum to 48 and each is at least four. Enumerating those rows by minimum-degree augmentation only needs the eight-point bases with seven and eight blocks. The earlier eight-point covers at nine through eleven blocks are used independently to exclude high codegrees.

## Independent cap-three enumeration from eight points

When c≤3, every nine-point degree is at least five. At least six of the nine vertices have degree five, since the total excess over five is three. Deleting one of these vertices gives a seven-block family on eight points. Its vertex degrees are at least two and its pair codegrees are at most three. The size-seven catalogue has 1,844 representatives with those properties.

`ThreeSeed.cpp` augments each of these representatives by five distinct triples at a new point. It checks degree at least five and at most eight, pair codegree at most three, and membership of every other degree-five deletion's fingerprint in the eight-point catalogue. Fingerprint collisions retain additional rows. The search visits 74,482,129 nodes, reaches 7,114,228 complete families satisfying the degree bounds, and retains 5,909 after the other deletion checks. Exact isomorphism tests reduce these to 814 classes, including two positive rows. All 812 remaining classes are eliminated in a single round. The graph has 45,373 arcs, or 2,220 entries in the signed certificate after taking the quotient. The resulting certificate occupies 7,801 bytes. Lean checks all 58,464 rooted colors, the entire elimination round and both positive certificates in `SeedThree.regular_seed_three_excluded`. This leaves the weak eight-point catalogue cover and coverage of its five-triple augmentations as explicit hypotheses.

```powershell
clang++ -std=c++20 -O3 -march=native ThreeSeed.cpp -o .build\threeSeed.exe
.\.build\threeSeed.exe
.\.build\triangle.exe --quotient .build\seed9_12.txt .build\seed9-classes.txt
.\.build\triangle.exe --input .build\seed9-classes.txt 3 0 2 0 1 .build\seedclasses.bin
.\.build\triangle.exe --input .build\seed9-classes.txt 3 0 2 0 1 .build\seedclasses.bin replay 0 .build\end3.txt
python -B BuildLast.py --seed
python -B BuildRoots.py --seed
```
