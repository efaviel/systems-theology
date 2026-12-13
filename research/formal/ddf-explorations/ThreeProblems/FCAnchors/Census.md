# Nine-point FC anchor census

The two prescribed nine-point anchor catalogues contain 239 FC and four non-FC families at fourteen blocks, and 3,785 FC and eighteen non-FC families at thirteen blocks. Every block has size four. Here FC means that every finite union-closed extension containing the given blocks has an original point in at least half its members. The extension may include auxiliary points. Row numbers below start at one in the original input file.

The Lean kernel checked `all_thirteen` and `all_fourteen` in `DirectAll.lean`. Each theorem identifies the families admitting a deficient extension exactly by membership in the explicit list below. The theorems `thirteen_class_sizes` and `fourteen_class_sizes` establish the counts.

| Catalogue | Rows | FC | Non-FC | Positive source families |
| --- | ---: | ---: | ---: | ---: |
| `FCExact/.build/o9_14.txt` | 243 | 239 | 4 | 33 |
| `FCExact/.build/o9newA.txt` | 3,803 | 3,785 | 18 | 332 |

The deficient fourteen-block rows are 22, 56, 187 and 215. The deficient thirteen-block rows are 593, 918, 1204, 1226, 1283, 1284, 1844, 2297, 2299, 2563, 2978, 3118, 3265, 3311, 3389, 3799, 3802 and 3803.

## Certificates

A positive record gives a list of four-set masks, integer point weights, a branch tree and a permutation for each assigned anchor. Bit zero denotes point zero. Each permutation maps the source blocks into the target. Its remaining blocks may be arbitrary. An FC family forces the same conclusion for every containing family, including extensions with auxiliary points.

For a stable family of tests, assign each member the sum of its present point weights minus the sum of its absent point weights. Integral flow at each leaf bounds the total from below by zero. A split distinguishes including a subset from excluding its orbit under the certified symmetry group. The two children cover every stable family up to a permutation preserving both generators and weights. Poonen's theorem then gives the FC conclusion.

A negative record gives stable test families and nonnegative integer multipliers. In each of the nine coordinates, the weighted sum of twice the frequency minus the family size is strictly negative. Pairwise union closure and closure under adjoining each input block can both be checked directly from the stored masks.

The files `Anchors14.json.gz` and `Anchors13.json.gz` are self-contained proof bundles for the two lists. Each bundle stores the SHA-256 of its input, all positive weights and branch decisions, an explicit injection for each assigned positive anchor, and all negative stable tests. Run `python -B MakeBridge.py 13 --from-bundle` and `python -B MakeBridge.py 14 --from-bundle` to regenerate the complete Lean permutation tables from the frozen assignments. Both invocations reproduce the checked files byte for byte. The catalogue reader can also recover both original input files, including their SHA-256 digests, from the checked Lean literals in `FCNineCover/Data13.lean` and `FCNineCover/Data14.lean`. Pass `--lean-input` to force that reconstruction. The separate `Fourteen.json.gz` gives all 239 positive fourteen-block trees directly in the target labels. Its 991,071 decision nodes replay using `python -B Fourteen.py verify`.

## Replay and Lean interfaces

Run `python -B VerifyAnchors.py 14 --mode paths` and `python -B VerifyAnchors.py 13 --mode paths` from this directory with the local `FCPositive/.build/proof.exe` available. The paths check verifies each integral augmentation, residual capacity and branch constraint using the independent Python path checker. An exact previously confirmed result from the separate `FCDual` verifier also discharges the corresponding source. Use `--fresh` with paths mode to recompute every signed path. The tree mode performs a fresh C++ replay. Both modes check the entire partition and every mapped block.

`FourteenCover.lean` and `ThirteenCover.lean` reduce the two positive complements to the 33 and 332 explicitly listed nine-point source families. Their positive-source hypotheses are the obligations for a full Lean replay of the flow proofs. `Negative.lean` and `NegativeThirteen.lean` give the deficient extensions on the other twenty-two rows. The direct `Anchor13Source78.lean` proof provides the uniform nine-point weight certificate for source 78 of the thirteen-block catalogue, row 1843. Generate it with `python -B KernelSource.py 13 78`.

## Direct joint cover

`python -B VerifyUnion.py` checks the entire classification from the frozen weights, containment maps and both Lean catalogues using only the Python standard library. It checks 56,264 two-input and 344 three-input inequalities, followed by the signed balance on every subset and the deficient tests.

The 113 families in `DirectCover.lean` cover all 4,024 positive anchors. The theorem `all_direct_sources` in `DirectAll.lean` proves FC for all 113 sources and supplies the premise of `direct_thirteen_complement` and `direct_fourteen_complement`. `DirectSources.json.gz` contains their weights, 1,833,601 branch decisions and one explicit permutation for each positive anchor. The first 243 positions refer to the fourteen-block catalogue. The following 3,803 refer to the thirteen-block catalogue. All weights, source proofs and inclusions passed independent replay.

Run `python -B DirectCover.py --verify paths --jobs 2` to reconstruct the Lean map table and replay the exact paths. Add `--fresh` to recompute each flow even when a successful receipt exists. For a consumer using both initial source arrays, `CompactCover.lean` and `CompactSources.json.gz` reduce those obligations to 141 families. The corresponding replay is `python -B CompactCover.py --verify paths --jobs 2`.

`PositiveExamples.lean` proves unconditional positivity for all 538 listed thirteen-block and 100 listed fourteen-block images of the shared seven-block family. It also proves positivity of thirteen-block row 1843. Its leading source has masks 78, 102, 113, 393, 394, 404 and 432.

## Minimum spanning positive subfamily

Six blocks suffice. The masks 106, 141, 278, 368, 432 and 449 have positive weights 45, 49, 47, 47, 56, 60, 65, 63 and 73. They span all nine points. `SixBlockPattern.json` lists 419 checked embeddings, including 400 of the thirteen-block anchors.

A second example has masks 99, 240, 368, 396, 432 and 464. Its point weights are 1, 1, 1, 1, 3, 3, 3, 3 and 3. `SymmetricSix.lean` proves its positivity using 1,895 decision nodes. `SymmetricSix.json` gives its 40 embeddings into thirteen-block catalogue rows.

Six is also necessary for a spanning positive subfamily in this corpus. The two catalogues have 973 isomorphism types of five-block subfamilies spanning all nine points. For each, `FiveBlockDeficiency.json.gz` stores nine pivot tests and a strict negative multiplier. For pivot i its test consists of the full cube away from i and all supersets of its listed cores through i. It is union-closed and contains all source blocks. A spanning positive subfamily with fewer than five blocks could be enlarged to five within its anchor, preserving positivity. The exhaustive native five-block check excludes that possibility. The Lean theorem `spanning_six_fc` in `SixExample.lean` proves the six-block upper bound.

Run `python -B Minimum.py verify --recount` with `SharedPatterns.cpp` compiled as `.build/SharedPatterns.exe` to re-enumerate these types and verify the integer signs.

