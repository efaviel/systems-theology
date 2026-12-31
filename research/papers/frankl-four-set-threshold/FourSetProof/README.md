# The four-set threshold proof

Use Lean 4.36.0 and Mathlib v4.36.0. Run the following from this directory with Lean and Lake available. Lake resolves the Mathlib dependency on the first run.

```powershell
lake update
lake exe cache get
lake build FourSets.FCProjection.Quarter
lake env lean FourSetResults.lean
```

The index prints the central definitions, checks 25 statements, and reports their axiom dependencies. The final ratio theorem has no auxiliary counting hypothesis. The indexed results use at most propositional extensionality, classical choice and quotient soundness. No external solver or certificate download is required. Several certificates are large. The source includes their integer data and mathematical verification.

## Source map

* `FourSets/Separation.lean` contains the finite rational separation argument from the original elimination module.
* `FourSets/Generators.lean` contains the stable tests, strict separator, semantic equivalence, forcing threshold and recurrence from part I of the combined combinatorics module.
* `FourSets/Deletion.lean` contains part III of the original deletion module, including the vertex deletion lemmas.
* The remaining directories under `FourSets` retain the names and proof bodies of the four-set development, shortening imports. The directory named `DeckGraphs` contains the signed cone proof for the ten-point pattern.
* `FourSets/FCProjection/Quarter.lean` combines the finite bounds with the limit proof and establishes the total absolute error in the ordered profile. Its imports include the finite inequalities.
* `FourSets.lean` is a convenience import for the final module.

This standalone extract does not require the main DDF repository, its archive, or the other projects in the research library. The companion manuscript explains the proof and the larger estimate that is actually formalized for the light blocks.

The inspection file checks 27 declarations. In the FCProjection namespace, `fcFour_subset_profile` uses one order both for the total absolute error and for the signed bounds on every subset. The older `last_point_profile` follows by projection. The theorem `fcFour_parity` sums the integral capacities at each position. The theorem `assign_two_points` proves the local Hall assignment under the degree and configuration exclusions. Assembling all last points and deriving the degree estimates are written arguments.
