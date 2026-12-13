The solution is to recover the global twin relation from the distribution of local separators, then read the nine-class quotient from a transversal card. For an incomparable unordered pair, count the other vertices on which its two incident directed comparisons disagree. A nine-card determines the first seven binomial moments of this number. On fifteen points the support has only fourteen possible values and there are at most 105 pairs. The proposed sharpening is that the bounded integer moment problem forces its coefficient at zero, with degree balance supplying an additional parity restriction. Applying the same idea to tuples of equal neighborhoods should determine the twin class sizes and prevent a target with ten or more classes from imitating a nine-class source.

Once the class count is nine, all twin-free nine-cards give one quotient type. Their multiplicity is the product of the weights. Its possible values for nine positive weights summing to fifteen distinguish the eleven partitions of the six excess vertices. Twin-free eight-cards then give reciprocal-weight sums over deletion types of the quotient. Singleton deletion types recover the individual weights directly.

This is a solution-first conjecture. The integer-separator inference and the step from pair counts to class counts require independent tests.

## First test

The difference polynomial `(1-z)^8(1+z)` has coefficients
`1,-7,20,-28,14,14,-28,20,-7,1`. Its positive and negative masses
are both 70. All binomial moments of degrees zero through seven
coincide, although the constant coefficients differ. This refutes the
proposed integer shortcut for unrestricted histograms. It does not
supply two posets with equal decks.

## Second prediction

The solution is to look one vertex above a putative quotient and
identify the good deletions instead of reconstructing all twin pairs.

Let `k ≥ 3` be odd. Suppose an isolate-free height-two order has exactly
`k` distinct two-sided neighborhoods. Its ordinary directed `k`-deck
determines its unweighted quotient among arbitrary relations. Every
twin-free `k`-card must be the quotient `H`. A rival of higher rank
would contain a twin-free `(k+1)`-suborder `K`, still height two, all
of whose twin-free deletions are copies of `H`.

Write the incidence matrix of `K` with all nonzero rows on the lower
side and any isolated vertex on the column side. Call a row good if
its deletion keeps the columns distinct. Define good columns by
interchanging the sides. Suppose first that the entire matrix has no
zero row or column. A good deletion then gives a twin-free order. If
both sides have a good vertex, the two corresponding deletions either
produce an isolate or give different numbers of vertices with an
outgoing edge. Either alternative contradicts their common type.

Suppose instead that every row is bad. For each row `i`, there are
columns differing only in bit `i`. A bad column `c` uniquely
distinguishes two rows `i,j`, so it contains precisely one of them.
Every pair of columns differing only in bit `i` must include `c`,
because all other columns agree in bits `i,j`. The same holds
for `j`. Toggling either bit of `c` therefore gives an actual
column. One is lighter than `c` and the other heavier. Consequently
all lightest and heaviest columns are good. Their weights differ,
since a single-bit change occurs. Their deletions have different
numbers of comparisons. The case of all columns bad is symmetric.

If there is an isolate, the remaining `k` vertices lie on sides of
unequal sizes. There is a deletion from the larger side preserving
distinctness and nonzeroness of every row and column in the remaining
nonisolated matrix. Indeed, `t` distinct nonzero words together with
the zero word can be distinguished by at most `t` coordinates.
The resulting twin-free deletion still contains the isolate, which
contradicts the hypothesis on `H`.

A direct check of the 4,935 matrices with four distinct nonzero rows
and six distinct nonzero columns first suggested the argument. The
degree-extrema proof applies to all finite dimensions and removes
the need for that computation.

The claim about the unweighted quotient leaves assignments of the
class sizes unresolved. The original problem also permits interior
orders of greater height.

## Verified scope

The kernel checked the universal quotient result as `FastQuotient.odd_height_two_rank`
and the fifteen-point weight multiset as `FastQuotient.nine_height_two_weights`.
The proof uses the standard Lean axioms propext, Classical.choice and Quot.sound.

With three lower classes and six upper classes, the upper neighborhoods are
six of the seven nonempty subsets of the lower three. Up to row relabeling,
the omitted subset has bit mask 1, 3 or 7. For each of those three matrices,
the Lean kernel checked all 3,003 positive assignments totaling fifteen.
The six arithmetic coordinates are the product of all weights, the in-degree
and out-degree power sums of orders two and three, and the edge sum of the
squared source out-degree times the target in-degree. Two assignments agreeing
on those coordinates have the same canonical code. The standalone checks
are `validOne`, `validThree` and `validSeven` in `FastQuotient.Three`.
`FastQuotient.weightedMoment_eq` gives the general connection between
quotient-weight expressions and exact ordinary deck observations.

The strict theorem `FastQuotient.Three.weights_align` now turns equality of
the six coordinates into an actual quotient automorphism aligning all nine
weights. Its proof uses `ThreeShape` and `ThreeCertificate`. The remaining
indexing statement is `observed (edge m) (weight w) = data m w` for
`m = 1, 3, 7`. Together with the generic deck transfer and the quotient
isomorphism, this statement supplies the precise deck-to-table implication
for the three displayed quotient relations. `ThreeObserved.lean` and
`ThreeReconstruct.lean` contain this final integration. The earlier strict results stand independently of this replay.

