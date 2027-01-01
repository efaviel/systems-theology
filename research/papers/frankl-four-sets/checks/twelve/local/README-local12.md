# Twelve labels, local certificates

These files accompany the section “The threshold on twelve labels” in `twelve.tex`. They verify its lower examples, its ordinary-point calculation and the finite local support tests used in its upper bound. The separate pair and double-star lemmas have their own replays. This check does not enumerate arbitrary twelve-label systems or rely on the existence of a small non-FC projection.

Run the following with Python 3.10 or later from the directory containing these files.

~~~powershell
python -B verify12.py
~~~

The checker uses the standard library, integer arithmetic and three JSON files read next to the script. It needs no optimization software, network or compiler. The expected output is in [replay12.log](replay12.log).

## Lower examples

In [witness12.json](witness12.json), a set is the sum of powers of two indexed by its points, starting at zero. Each record contains 28 distinct four-sets (`edges`), trigger masks to add to the blocks through each point (`extra`) and the integer list `multiplicity`. For each point take every row omitting that point and every superset of a trigger. This is a union-closed family containing the union closure of the blocks and the empty set. Use twice the indicated multiplicity of each family on private singleton traces, the union closure on the empty trace, and the full cube on all larger traces. The check computes every balance directly.

| Family | Sum of indicated multiplicities | Largest balance before doubling | Largest final balance |
|---|---:|---:|---:|
| 1 | 402,342 | −3,328 | −5,943 |
| 2 | 26,297,694 | −2,818,816 | −5,636,916 |
| 3 | 16,696,174 | −562,432 | −1,124,148 |

Only the first example is needed for the theorem.

## Ordinary points

Generate five-triple sublinks by successive extension. At every stage the check tries the fixed distributions from the proof and stops extending any successful link. Their zero extensions to larger links still work. Up to eleven neighbor positions are available. Identifying by incidence columns minimized over all triple permutations is exact. Of 111 types reached at five triples, 99 pass the fixed test. The remaining twelve consist of four tip types and eight ordinary types.

Each record of [ordinary12.json](ordinary12.json) specifies link masks `H`, a neighbor-weight vector `w`, eligible source masks `X`, denominator `D` and an integer matrix `p`. Divide each row by `D` to obtain source-dependent masses of sum 16 in the order of `H`. The checker enumerates all nested masks B contained in S contained in Y for the weighted source inequality. For a counted nonempty difference A in S the source trace Y minus A is eligible, since any chosen triple inside Y contains S. It also tests all neighbor-weight vectors satisfying the stated floors and occurrence constraints. Each dominates a checked vector for the same link. The 45 certificates cover 8,101 vectors in 47,458 exact inequalities.

## Other local tests

[anchor12.json](anchor12.json) contains records of the form `[center_weight, link_masks, neighbor_weights, mass_vector]`. Normalize each integer mass vector by multiplying by the center weight and dividing by its sum. A virtual link member uses two bits and a graph or outside triple uses three. The checker generates the required links independently of the records. For a link at an anchor, bit zero generally denotes the partner and bit one the tip. Thus mask 3 is their virtual pair. For example, masks 13 and 21 are two graph triples sharing the endpoint at bit two, while 13 and 49 describe disjoint graph edges.

The routine `templates()` lists the overlaps and permissible price floors in the proof. Every variable position ranges over 12, 15, 16, 18, 20. The generator `minimal()` removes choices dominated coordinatewise by an earlier admissible choice. For extra graph edges on a star, permutations of its leaves reduce the test to whether zero, one or two endpoints of the extra edge lie on the star. For exceptional triples the code tries every pair of old positions as well as one or two new positions. Every required record must be present, used exactly once and satisfy the mass inequality on every admissible subset of the supplied positions. This gives 268 certificates and 24,017 exact tests.

## Dependencies in the paper

The proof uses the earlier eleven-point support and source tests, the upper bound on nine labels, the classification at 24 blocks on eleven labels, the minimum-row charging inequality and the auxiliary twelve-point pair and double-star lemmas. In particular the bound on degree uses the unique eleven-point family. These deductions and the hand arguments for the remaining local inequalities are in the paper. This package supplies the local finite computations only.
