# An unconditional certificate for the ten-point long-path score

The source generators are 7, 35, 76, 152 and 784. The point weights, indexed from zero, are 24, 24, 34, 33, 25, 15, 22, 19, 12 and 12. For each subset $S$ the score is its signed point weight minus the number of fully included generators plus the number of disjoint generators.

For a stable union-closed test family, write $x_a$ for membership of mask $a$. Whenever adjoining source generators can take both $a$ and $b$ to $v$, the family satisfies

$$ x_a+x_b \le x_{a\cup b}+x_v. $$

Presence of either input forces $v$. Presence of both also forces their union. A single forced transfer $x_a\le x_b$ is encoded by the same rule with $a\subseteq b$ and $v=b$.

The swaps of points 0 and 1, and of points 8 and 9, generate four automorphisms preserving the source and weights. Their action produces 576 subset orbits. The search produced 70,563 distinct pair-inequality columns on these orbits. A feasible linear-programming support uses 571 columns. Exact rational reconstruction gives a common denominator of 716473213251975954. Expanding the four symmetries and combining identical rules leaves 1,164 inequalities. Their exact weighted sum equals 2865892853007903816 times the original signed score at every one of the 1,024 masks. The resulting inequality applies to every stable test without case splits.

The 9,835-byte LongPathCone.json.gz has SHA256 dc1250c68c9a25c1189387b0abb9647e750687d2a1b4af64e93e41727d3ae52d. Its coefficients are stored as decimal integers in compressed JSON. The standard-library verifier checks every rule, both swaps, and all 1,024 exact balances.

Run from this directory using native PowerShell.

~~~powershell
python -B LongPathCone.py --emit
..\Check.ps1 DeckGraphs\SignedCone.lean -Strict -Emit -Quick
..\Check.ps1 DeckGraphs\LongPathScore.lean -Strict -Emit
~~~

The emitted theorem is DeckGraphs.longPathScore. Its statement uses the original source masks and weights, so it applies directly to FCDesign.LongPathScore.

To reproduce the support search with the checkout's SciPy and FLINT installations, run the following commands. The result is written to .build/LongPathScore/recovered-long-path.json and verified with integer arithmetic.

~~~powershell
$env:OPENBLAS_NUM_THREADS = $env:OMP_NUM_THREADS = '1'
python -B LongPathConeSearch.py
~~~
