# Frankl forcing certificates on seven and eight points

The records describe four-element generators by subset masks. Global ordinals
1 through 344 refer to the seven-point foundation, 345 through 1283 to the
eight-point foundation, and 1284 through 2699 to the supplement. The first
two tables use the order of `FCExact.Seven.positive` and
`FCExact.Eight.positive`. The supplement uses the order of
`FCExact/Weights8.txt`.

`Collect.py` reconstructs the integer weights from the frozen sources and
exports solver trees to the local build directory. `Factor.py` factors the
final integral flow on each leaf through the branch tree. A transfer of
amount $r$ from mask $a$ to mask $b$ is allowed when every stable cut
satisfies $B(a)\le B(b)$. It adds $r$ to the score at $a$ and
subtracts $r$ at $b$. The weighted cut sum therefore decreases by
$r(B(b)-B(a))$. At a leaf, forced membership and absence permit the
remaining terminal transfers to cancel all vertex scores. Common positive
transfers can be shared at the earliest node where their implication holds.

`Transfer.lean` checks score updates by evaluating the entire score vector
at radix $2^{40}$. Its coefficient bound proves that a zero evaluation
implies every coefficient is zero. `Packets.lean` handles a distribution
of transfers sharing a union generator or a forced source or destination.
`MatrixPackets.lean` processes all root generators together. Each coordinate
sweep moves the selected radix lanes to the subsets containing that
coordinate. The generic branching theorem in `FCDual.Branching` justifies
the symmetry reductions.

`Replay.ps1` checks the selected class with the canonical strict Lean
checker. Its optional `-Regenerate` flag rebuilds the corresponding proof
data from the frozen family and weight tables. Import the emitted dependencies
from `FCDual`, `FCExact` and `FCPositive` using the shared research harness.
The two initial sample records have independent proofs in
`FCDual.WeightCase0001` and `FCDual.WeightCase1284`.

`FCBulk.SevenFive`, `FCBulk.SevenCard7`, and `FCBulk.SevenCard10`
prove forcing for all eleven five-generator, all 52 seven-generator, and
the one ten-generator row in the seven-point foundation.
`FCBulk.EightTwelve` proves the twelve-generator eight-point case.
`FCBulk.RegularRows` contains the eight-point certificates for global
ordinals 1165 and 1239.

`Priority.py` extracts the eight-point references used by the five-,
six- and seven-fold ten-point deletion arguments. `PriorityData.lean`
defines the one-based row lookup and both explicit index lists.
`ReplayPriority.ps1` checks the compact certificate modules, starting
with the 153 degree-five references. Its optional `-MatrixSources`
switch regenerates and checks the original bounded matrix proof shards.
The first nine cases also have these independent matrix certificates in
`FCBulk.PriorityPart00`.

## Branch-free integer certificates

Let $a$ and $b$ be two subset masks. Let $v$ be reachable from each by
adjoining generators. In a stable union-closed family $B$, write $x_s$
for the indicator of membership. Then

$$x_a+x_b\leq x_{a\cup b}+x_v.$$

If either source is present, the common image is present. If both sources
are present, their union is also present. A positive integer combination
of these inequalities can reproduce the entire signed point-weight row.
`FCAnchors.Cone` proves the resulting forcing theorem for any finite ground
set.

`UnionCone.py` uses a sparse linear program to propose a support. It
recovers rational coefficients by exact substitution and clears the
denominators. The program checks both the paired implications and all
coordinates of the integer identity before storing a certificate.
`ConeRadix.lean` independently verifies the resulting identity in the
Lean kernel. It selects a power of two larger than four times the sum of
the multipliers plus the sum of the point weights. Each coordinate of
the difference then has absolute value strictly smaller than that radix,
so one zero evaluation implies that every coordinate vanishes.

`ConeCatalogue.py` emits the compact terms and theorems indexed by the
three frozen source arrays. `ReplayCones.ps1` checks the generated modules
in degree-five, then remaining priority, then catalogue order. The script
reuses the signed proofs for the exceptional rows supplied in
`FCPositive.ConeFallback` modules.

`AuditCones.py` independently verifies the masks, all common images,
and the packed coefficient identity for each branch-free certificate.
The 2,689 records contain 626,247 terms in total, with at most 255 per
row. Their largest radix has 73 bits. They cover 343 of 344 seven-point
foundation rows, 930 of 939 eight-point foundation rows, and all 1,416
supplement rows. Of these 2,689 certificates, 2,679 use the published
weight direction and ten use another nonnegative weight vector.
The remaining ten records use signed certificates at global ordinals
344, 1234, 1266, and 1277 through 1283. In the kernel catalogue,
ordinals 1, 1165, 1239, and 1284 also reuse their earlier signed proofs.
The other 2,685 short certificates are embedded directly in the Lean
source modules.

From this directory, the following commands regenerate and audit the
integer identities, then replay the catalogue modules once their imported
research modules have been emitted.

```powershell
python -B UnionCone.py --priority --first 1 --last 2699
python -B AuditCones.py
python -B ConeCatalogue.py --ready --aggregate five priority seven eight supplement all
.\ReplayCones.ps1 -Stage all
```

The public eight-point index statements are
`ThreeProblems.FCBulk.ConeDegreeFive.checked` for 153 source ordinals and
`ThreeProblems.FCBulk.ConePriority.checked` for their 275-row union across
the three degree cases. The public foundation statements are
`ThreeProblems.FCBulk.ConeSevenFoundation.checked` and
`ThreeProblems.FCBulk.ConeEightFoundation.checked`. The supplement
has its own statement in `ThreeProblems.FCBulk.ConeSupplementFoundation.checked`.
The three theorems
in `FCBulk.ConeComplete` quantify over the original seven-point,
eight-point, and supplement arrays directly.
