# Eleven labels and 24 distinct four-sets

This is the solver-free replay of the eleven-label calculation. Under the smaller-order coverage results and the allocation and link lemmas of the paper, the computation gives a single non-FC orbit at size 24 and excludes size 25. It checks a literal deficient extension for the surviving orbit.

## Running the replay

Use a C++20 compiler with its standard library. Start in this directory with the data subdirectory intact. In PowerShell run

```powershell
clang++ -std=c++20 -O3 verify.cpp -o verify.exe
.\verify.exe
```

The program takes no arguments, reads only relative paths under data, and writes only to standard output and standard error. A failed check terminates with a nonzero exit status. The last line of a successful run reads

```text
PASS unique 24-edge non-FC orbit on 11 labels, F(11) = 25
```

All decisions use integer arithmetic. The three main bitset tables occupy 96 MiB in total. No solver, network connection or prebuilt executable is needed.

## Inputs and proof dependencies

This stage uses the following **upper covers** on smaller ground sets, including the bounds excluding larger restrictions. Their completeness is a separate prerequisite. Row counts and permutation expansions are checked here. A retained candidate need not be non-FC.

| Labels | Set counts used | Files in data | Rows |
| --- | --- | --- | --- |
| 7 | 5 and above | ten_input7.txt | 309 including smaller rows |
| 8 | 9 and above | ten_input8.txt | 68 |
| 8 | 7 and 8 | pre7_need.txt, pre8_need.txt | 9,201 and 4,322 |
| 9 | 13, 14 and 15 | roots13.txt, roots14.txt, roots15.txt | 40, 5 and 14 |
| 10 | 18 and 19 | c18.strict.txt, c19.rem | 31 and 4 |

The seven- and eight-label catalogues are derived from [Mingchang Liu's tables](https://github.com/michaeliu4/frankl-complete-four-sets/tree/17002022f9bb033fb6b40e7b5d1484e78ceb0ac2/fc49). See [the license](LICENSE-Liu.txt). The nine-label step deliberately uses the full 59-row cover. The calculation does not need the exact number of non-FC orbits among those 59 rows.

A family row begins with its size followed by its distinct four-set masks, sorted in increasing order. Bit zero denotes point zero. The remaining three inputs are as follows.

* **positive.txt** gives 760 family rows at size 24, each followed on its line by eleven point weights and then the masses for each point in point order. At a fixed point use its incident edges in row order. The program checks every admissible subset and requires all 760 distinct orbits to be reached.
* **local.txt** contains 4,602 support certificates. Each line gives a center index, eleven point weights, a family row and masses in incident edge order at that center. Each certificate is checked before use. The three distinguished labels are 0 and 1 for the anchors and 2 for the tip. Leaf labels are interchangeable. Checked supports are indexed by the marked orbit of the incident family alone and by the normalized price triple.
* **lift11.txt** gives the proposed negative orbit. Its test bases and multiplicities are constants in Negative::check. The verifier confirms that the generated untagged layer and each test are union-closed and that each test contains the untagged layer. It computes every original-point balance.

## Reading the calculation

**Restriction checks.** The seven-, eight- and nine-point catalogues expand to 665,021, 468,020 and 2,618,280 labelled rows respectively. Their exact keys are bitsets indexed by the four-subsets in increasing mask order. A separate invariant uses the intersection-size histogram at each edge for the two eight-label residual tables and the ten-label tables. Equal invariants only retain candidates. Hash collisions cannot justify an exclusion. The complete orbit comparison tries all orders within tied degree and codegree classes and compares full relabelled edge lists.

**Low minimum degree.** By the ten-point threshold the minimum degree is at least five. Low::run restores a minimum point to every ten-label root of size 19 or 18. It uses the first remaining chosen edge incident to a point of largest positive deficit, keeping all later choices. With no deficit it branches on the first chosen edge. Impossible degree demands and failed restrictions prune partial choices. Four of sixteen degree-five completions survive the ten-label invariant and agree with the same lift. At degree six, 3,838 of 5,882 completions survive in 760 orbits. Their full allocations pass 4,634,656 admissible inequalities.

**Minimum degree at least seven.** A failed unit link has a tip, two anchors and the star shape from the paper, with at most one exception. Rich::search tries deletion of a tip and either anchor whenever at least thirteen sets remain. It places all the tip edges before filling the remaining slots through the restored anchor. For tip degrees 7, 8 and 9 it tries 836,856, 238,419 and 29,736 placements respectively. None completes. Thus every bad tip has two good anchors of degrees at least 12 and 11, or both at least 12 for a pure tip.

**Anchor search.** One bad tip must resist every proposal increasing only the prices of its anchors. Otherwise the pointwise maximum of proposals supports all points. High::walk first grows one anchor link and then the other. It uses only certified supports at the tip and raised anchors, with the orientation of the pure case chosen so the first anchor fails at the balanced price. The local certificates pass 2,669,336 admissible inequalities. Counts after the two stages are as follows.

| Shape | Degree | First links | Paired links |
| --- | ---: | ---: | ---: |
| Pure | 7 | 124 | 279 |
| Pure | 8 | 30 | 42 |
| Exceptional | 7 | 11 | 15 |
| Exceptional | 8 | 6 | 8 |
| Exceptional | 9 | 0 | 0 |

High::finish tries all 16,559,900 pure and 465,360 exceptional assignments with at least nine sets on the eight leaves. Only 9,256 meet the degree requirements and all fail further restrictions. The shorter completions use a direct recursive search on the 70 possible leaf sets, again with zero survivors.

**Witness and threshold.** Assign 1,582 distinct seven-element tags on thirteen new labels to the indicated tests. Use every larger tag with the entire eleven-point cube and the empty tag with the 408 generated unions. Omit the remaining tags. Unions of distinct seven-element tags reach a full cube, and all smaller combinations are covered by the checked closure and containment. This gives 7,080,662 rows. The largest original-point balance, twice the incidence count minus the row count, is negative twenty. Each of the 306 possible extra four-sets permits an old-edge deletion changing the degree multiset. Uniqueness at 24 therefore rules out a non-FC family of size 25.
