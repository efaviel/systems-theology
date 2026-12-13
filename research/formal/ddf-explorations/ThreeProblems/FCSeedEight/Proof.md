# The eight-point nine-block seed

`ThreeProblems.FCSeedEight.covers9` in `Seed.lean` shows that every four-uniform family of nine blocks on eight points with a deficient extension is isomorphic to one of the 52 retained families. The inputs are the seven-point catalogues for sizes five through nine and positivity of the rows in `Seven.positive` and `Eight.positive`.

The degree sum is 36. A point of minimum degree therefore has degree at most four. Deleting that point preserves the existence of a deficient extension and leaves between five and nine blocks. The corresponding seven-point catalogue identifies the unmarked blocks up to relabeling. The blocks through the deleted point then correspond to distinct triples of the seven remaining points. The following counts include every choice of triples for every base.

| Unmarked blocks | Bases | Triples to choose from 35 | Choices across all bases |
| ---: | ---: | ---: | ---: |
| 5 | 126 | 4 | 6,597,360 |
| 6 | 111 | 3 | 726,495 |
| 7 | 16 | 2 | 9,520 |
| 8 | 3 | 1 | 105 |
| 9 | 1 | 0 | 1 |

Each certificate gives a set of required triples, a catalogue row, and a permutation of the eight points. After applying the permutation, the row lies in the union of the base and the required marked blocks. A positive row contradicts the deficient extension by monotonicity. A retained row has nine blocks, so its containment gives equality with the complete family. `Swaps.lean` proves the action on the 256 possible block masks, and `Fast.lean` proves these two consequences of containment.

`Sieve.lean` checks every certificate and runs an increasing-index search. With each chosen prefix it keeps all earlier subsets. If an earlier subset together with the next index contains a certified witness, the entire branch is covered. The search checks the stored key before accepting a lookup. The unrestricted certificates in the `Batch` modules contain 152,302 pattern witnesses. `Reduction.lean` transports the resulting permutation back to the original labels.

## Minimum-degree replay

`MinSeed.lean` uses the minimum-degree condition on the two largest layers. If the distinguished point has degree `d`, all eight vertices have degree at least `d`. Since the degree sum is 36, the degree of each vertex is at most `36 - 7d`. For an old vertex with base degree `a`, suppose that `h` of the `s` triples already chosen contain it. The final degree lies between `a + h` and `a + h + d - s`. Disjointness from the required degree interval excludes every extension of the partial choice.

| Unmarked blocks | Choices satisfying the degree constraints |
| ---: | ---: |
| 5 | 399,865 |
| 6 | 423,664 |
| 7 | 9,330 |
| 8 | 105 |
| 9 | 1 |

Across all five layers, the mixed covering certificate uses 72,335 pattern witnesses and 48,091 degree exclusions. The two dense layers use 68,612 pattern witnesses and 48,085 degree exclusions. The three smaller layers reuse their unrestricted proofs. This specific combination checks 72,341 embeddings and 48,085 degree exclusions. Among those embeddings, 1,120 use the 308 positive nine-block rows and 155 use the 52 retained rows. `DegreeSeed.lean` transports the degree bounds through the vertex deletion and the subsequent relabeling. The marked modules check all 68,612 patterns in 650 packets with the shared 128-lane permutation checker in `FCExact.BulkSmall`. Each dense base also exports `Bounded.evidence{k}_{b}`, containing its validated packet array, hash table, and finite search proof. The smaller layers expose `evidence{k}_{b}` for their scalar witnesses.

## Distinct representatives

For a pair of distinct vertices, its codegree is the number of blocks containing both. For each unordered triangle, take the cube of the product of its three pair codegrees and sum over all triangles. A permutation preserves this integer. Across the 360 rows in `FCExact.Weak.rows`, the values range from 63,844 to 23,015,128 and are pairwise distinct. These rows include all 52 retained families.

`TriangleMoment.lean` proves invariance for every finite order. Its ordered sum is six times the unordered sum. `TriangleCatalogue.lean` checks all 360 codegree matrices and scores, and proves `boundary_iso_iff_eq` and `keep9_iso_iff_eq`. To replay this independent calculation, run `./CheckSeed.ps1 -Module TriangleMoment` followed by `./CheckSeed.ps1 -Module TriangleCatalogue`. `MomentNumbers.py` regenerates the finite certificate from the catalogue declarations.

## Replay

From this directory, `./Replay.ps1 -Resume` checks the minimum-degree proof and emits `Seed.olean` through the canonical strict checker. The script uses `../ReplayLean.ps1 -PlanOnly` for the local import order and checks at most two modules concurrently. `-Resume` reuses current batch objects. `./Replay.ps1 -Unrestricted -Resume` selects the separate all-augmentation proof in `AllChoices.lean`.

Add `-Regenerate` to rebuild the finite certificates. `Catalogues.py` extracts the declared arrays from `../FCExact/SevenData.lean` and `../FCExact/EightData.lean`. `Generate.cpp` searches for embeddings, `DegreeReduction.cpp` computes degree exclusions, and `Reduce.cpp` selects a covering family. `Emit.py` and `Bounded.py` render the resulting Lean tables. `Audit.py` independently decodes the marked tables, applies every recorded point permutation, and replays the degree exclusions and all increasing-index searches.
