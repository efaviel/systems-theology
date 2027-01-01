# Joint support minima for four-set generators

This directory is a standalone replay of the finite calculations for the minimum support \(N(k,c)\). The generators are distinct four-element sets. A triple has one leaf for every different fourth label extending it to a generator. Interior extensions count toward the total. A common leaf extends every triple of the chosen pattern, hence lies outside the pattern support.

A non-FC witness is a union-closed extension in which each original support point is strictly below half. Auxiliary points may be abundant. The witness counts here concern Frankl-completeness and do not imply a failure of Frankl's conjecture.

## Run offline

From this directory, use Python 3.10 or later with assertions enabled.

~~~text
python -B check.py
~~~

A successful run ends with `PASS: all joint support certificates checked.` Compare the complete output with [replay.txt](replay.txt). There are no third-party packages, external solvers, network operations or catalogue lookups. The following command also disables Python's site initialization.

~~~text
python -B -S check.py
~~~

The checker uses exact integer arithmetic and rational numbers. It reads the three JSON files beside the scripts. It carries the full seventeen-row integer table of the companion local paper in [patterns.py](patterns.py). If the companion source is present at `../local/main.tex`, the replay additionally checks that the triple order and incidence weights match, allowing one positive rescaling per pattern. The companion source is optional. To require that comparison explicitly in a combined distribution, run

~~~text
python -B -c "from pathlib import Path; from patterns import compare_source; print(compare_source(Path('../local/main.tex')))"
~~~

The expected output is `17`. The standalone run checks every inequality on its embedded table even if the companion source is absent.

## Result

The minimum is over all seventeen patterns, with at least \(k\) leaves on each triple and at least \(c\) common leaves. A dash denotes an inapplicable entry. Infinity means the hypotheses force FC at every support size.

| \(k\) | \(c=0\) | 1 | 2 | 3 | 4 | 5 | 6 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 4 | 5 | - | - | - | - | - |
| 2 | 5 | 5 | 6 | - | - | - | - |
| 3 | 6 | 6 | 7 | 8 | - | - | - |
| 4 | 7 | 7 | 7 | 8 | 9 | - | - |
| 5 | 11 | 11 | 12 | ∞ | ∞ | ∞ | - |
| 6 | 15 | 15 | ∞ | ∞ | ∞ | ∞ | ∞ |

For every \(k\ge7\) the entire row is infinite. For the corresponding cutoff with no common-leaf requirement, the first impossible total on at most \(n\) labels is 1 through three labels, 2 at four, 3 at five, 4 at six, 5 from seven through ten, 6 from eleven through fourteen, and 7 thereafter.

## What the replay checks

1. [patterns.py](patterns.py) verifies the seventeen pattern signatures and all 471 connected one-edge extensions of the seven allowed paths. It checks 20,546 internal allocation inequalities, every single-triple price inequality and 3,754 admissible shared-price tests. For the three exceptions it checks the pooled slack donors and independently enumerates all antichains of possible minimal rows covering the triples. Ordinary leaves pay at least \(w(T)/7\), and selected common leaves pay \(5W/21\), where \(W=\max_T w(T)\). Thus the charging argument gives the exclusion for \(3k+2c\ge21\).
2. [charges.py](charges.py) checks the two bounded-support exclusions and the additional eleven-label exclusion with two common leaves. It computes the highest certified price among subprofiles, so adding an incidence cannot lower that price. The recurrence minimizes the cost of satisfying simultaneous mandatory overlaps. At every step it includes each triple required on all remaining leaves, excludes every triple with zero demand and enumerates all subsets of the optional triples. Feasible assignments with excess incidences can only cost more.
3. [small.py](small.py) checks the two positive M1 cases on six and seven labels. It builds the integer flow network for each node of the inclusion/exclusion tree. Reachable negative cuts violating union closure give the next split. At every terminal it checks capacity, antisymmetry and conservation of the computed flow. Both branches are taken at every split, for 143 and 1,687 total nodes. This is a direct finite verification independent of any catalogue's coverage claims.
4. [examples.py](examples.py) verifies twelve distinct support witnesses and four companion examples. For each support witness it enumerates the empty-tag generator closure and the tests attached to each point. Each test consists of all rows omitting that point and all supersets of selected actions containing it. This form guarantees union closure. Every test is checked to contain the empty-tag closure. Distinct equal-rank tags have a union of larger rank. All larger ranks carry the full original cube, counted by binomial coefficients. The program checks tag capacity, total row counts and strict negativity of every final balance. For example, the two five-leaf witnesses with one and two common leaves have 2,437,071,751 and 523,128,020 rows respectively. Their maximum balances are \(-123\) and \(-260\). No expansion of billions of tagged rows is needed.
5. [check.py](check.py) combines the exclusions and independently takes the least support among actual witnesses meeting each pair of requirements. Every finite entry must agree in both directions. The minimum support is at least \(k+3\) and \(4+c\). Equality in the second bound forces M1. The small positive tests rule out equality with three common leaves, or with two common leaves and the extra interior extension required for a third leaf.

## Coverage and certificate format

A label \(j\) occupies bit \(j-1\). The table tokens `a` and `b` mean 10 and 11. The records in [support14.json](support14.json) and [common11.json](common11.json) are arrays of the form

~~~text
[pattern, present, absent, incidence_masses, exterior_splits]
~~~

The [support10.json](support10.json) records omit the absent list. Present and absent entries are masks of interior four-sets. The incidence masses follow the displayed triples and then the listed present edges, with vertices in increasing order within each edge. The exterior split list, when nonempty, concatenates the coefficients for every nonsingleton profile in increasing profile-mask order, with its selected triples in table order. Each profile can also use the uniform split or any smaller subprofile.

The ten-label run tests 52 allocation rows. At fourteen labels the seven small patterns have 4,922 exact interior profiles, of which 34 need conditional rows. Including these rows, the replay checks 219 branches. For the other cases, coverage is checked independently by splitting on undecided interior edges. A partial assignment is pruned only when a necessary interior degree is impossible or a verified branch holds throughout that assignment. At eleven labels all 314 unresolved interior profiles are enumerated. Five M3 profiles and one T1 profile require conditional rows. The three input files contain 35, 217 and 6 additional rows for ten, fourteen and eleven labels respectively.

These finite checks accompany the mathematical charging, pooling and tagged-extension arguments. They do not formalize those arguments in a proof assistant.

## Sources and credit

* The pattern list is from C. D. Long, [Frankl-complete triple systems and sharp marked frequencies, Table 2](https://hexagonmath.org/2612.06648v2). See also Long's [local allocation criterion](https://github.com/long-mathematics/frankl-union-closed-sets/blob/015c273b971ed0a51c577d5409a70694ca3b2e44/research/feedback/links/README.md).
* The integer incidence table, ordinary and pooled tests, and additional local examples follow Elijah Faviel, *Seven extensions per triple preserve Frankl-completeness*, Table 1 and the accompanying checker. The conditional incidence and split data are the support paper's certificates.
* The two M1 weight vectors come from M. Liu's [pinned positive certificate index](https://github.com/michaeliu4/frankl-complete-four-sets/blob/17002022f9bb033fb6b40e7b5d1484e78ceb0ac2/fc49/certificate_index.json) associated with [Frankl-complete configurations and Morris's asymptotic conjecture](https://hexagonmath.org/2612.04284v2). The original seven-bit weight vectors are \((0,8,14,15,15,16,19)\) and \((8,8,8,12,12,12,15)\). The original coordinates map, in low-bit order, to \((7,5,6,2,3,4,1)\) and \((5,6,7,2,3,4,1)\). The unused first coordinate in the first vector drops out. The checker verifies the relabelings against the generator masks and recomputes both trees using these integers. For the antecedent integer-flow approach see also the [earlier catalogue proof](https://github.com/efaviel/systems-theology/blob/15eab954b6401687de78fbd405a3409b7679a2e9/research/formal/ddf-explorations/ThreeProblems/FCExact/CatalogueProof.tex).
