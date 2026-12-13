# Direct positive evidence for the nine-point anchors

The Lean kernel verified all 4,046 catalogue rows. Import `FCAnchors.DirectAll` for `ThreeProblems.FCAnchors.all_thirteen` and `ThreeProblems.FCAnchors.all_fourteen`. They show that a catalogue family admits a deficient extension exactly when it belongs to the corresponding explicit list. The count theorems give 3,785 FC and 18 deficient thirteen-block rows, and 239 FC and four deficient fourteen-block rows. All five public theorems in the module use only `propext`, `Classical.choice` and `Quot.sound`.

The premise for either positive-complement reduction in `DirectCover.lean` is `all_direct_sources`. The 22 deficient witnesses are in `Negative.lean` and `NegativeThirteen.lean`.

Run `python -B VerifyUnion.py` for a standard-library replay of all 113 positive weight decompositions, 4,024 explicit positive embeddings and the 22 strict negative multiplier records. It reconstructs the two catalogues directly from the Lean source. It checks 56,264 two-input and 344 three-input inequalities by enumerating the input sublists and their least stable union-closed families.

## Short union certificates

Write $x_a$ for the membership indicator of subset $a$ in a union-closed stable test. If adjoining generators to either $a$ or $b$ reaches $v$, then $x_a+x_b\le x_{a\cup b}+x_v$. Membership of both inputs forces their union. Membership of either input forces the common upper image. A nonnegative integer combination whose coefficient at each subset is its signed Poonen score proves nonnegative score for every stable test. `Cone.lean` proves the implication, and `FCBulk/ConeRadix.lean` verifies the coefficient identities using packed integers.

`ConeSources.json.gz` contains exact weights and term lists for 105 sources. Its input digest identifies the immutable `DirectSources.json.gz` catalogue. Each term `[a,b,v,k]` contributes $k(e_{a\cup b}+e_v-e_a-e_b)$, where $e_u$ is the coordinate for subset $u$. The masks are ordinary integers. For a common upper image $v$, let $h$ be the bitwise union of the original generators contained in $v$. The checker verifies $a\cup h=b\cup h=v$ and every score identity. Together the 105 certificates have 52,685 terms and 131- to 215-bit integer weights. The branch-free two-input check leaves indices 82, 86, 88, 91, 98, 105, 108 and 111. Their three-input certificates are exported by `FCProjection.ThreeInputExceptionsAll`.

For a three-input rule, take any sublist of its three inputs. Close that sublist under unions and adjoining the generators. At least as many output positions must occur in this closure as there were selected inputs. Taking the sublist of inputs that belong to an arbitrary stable test proves the indicator inequality. This criterion also handles repeated inputs or outputs.

Run `ConeReplay.ps1 -AllGroups` after strictly emitting `FCAnchors.Cone` and `FCBulk.ConeRadix`. The five groups contain 8, 8, 30, 30 and 29 sources. It recreates each finite Lean module from the frozen certificate, runs one strict Lean worker and keeps source and object hashes with the completed group. After `FCProjection.ThreeInputExceptionsAll` has been emitted, run `python -B ConeCases.py --exceptions` and strictly emit `FCAnchors.ConeExceptions`. Run `python -B ConeCases.py --join` after the ordinary groups and eight exceptions have been emitted, then strictly check `FCAnchors\DirectAll.lean`. The combined proof exports `ThreeProblems.FCAnchors.all_direct_sources`. The original integral flow records remain in `DirectSources.json.gz` and can be replayed with `python -B DirectCover.py --verify paths --fresh`.

## Other inputs to the ten-point theorem

The anchor classifications establish the two complement facts in `FCSearch.RootReduction.threshold_from_roots`. The ten-point reduction also uses the following results from other modules.

- Nine-point catalogue coverage for the thirteen-, fourteen- and fifteen-block lists and the resulting size cap.
- The eight-point upper bound, the high-boundary covers on eight points at sizes nine, ten and eleven, and the specified nine-point twelve-block triangle boundary.
- Low-extension positives for the seven-point foundation, the selected eight-point sources and the thirteen nine-point seed sources.
- Strict augmentation covers for the degree-six and degree-seven residual anchors.

The catalogue classifications quantify over union-closed extensions on arbitrary finite auxiliary ground sets. No assumption on the number of auxiliary points is used.

