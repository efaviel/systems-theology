The solution is a candidate fourteen-point order obtained by gluing two doubled squares through a five-cycle on their six edges. Both squares have vertices 0, 1, 2, 3. In order, their six edges have endpoints 01, 01, 23, 23, 02, 13. Middle vertex i lies above the endpoints of the lower edge i and below the endpoints of upper edge pi(i). The permutation pi is [4,5,1,3,2,0]. Declare every lower vertex below every upper vertex. The desired result is that this strict order and its reversal have equal nine-decks and admit no anti-isomorphism.

This private scratch records the proposed construction before testing. A middle point has two neighbors in each extremal layer. The six middle points supply the required even number of two-sided vertices.

## First test

Lean's per-card in/out-degree counts separate the first candidate from its reverse on five points. The order has 64 cards comprising an outward two-prong fork and two isolated points. Its reverse has 62. On nine points, the profile (0,2) three times, (0,5) once, (1,2) once, and (3,0) four times occurs six times forward and four reversed. The exhaustive isomorphism check for this one candidate found no reversal of its lower, middle and upper layers.

## Second construction before testing

The solution is a candidate obtained by identifying the six edge labels of two tetrahedra and leaving one pair of extremal vertices incomparable. Each tetrahedron has distinguished vertex o and three other vertices numbered modulo three. Write X_i for edge oi and Y_i for the edge opposite oi. Identify the lower X_i with upper Y_(i+1), and lower Y_i with upper X_(i+2). Declare every extremal comparison except lower o to upper o. Both ends of that missing comparison are visible while the cyclic twists of the two halves differ.

## Second test

The second candidate is self-dual. The Lean kernel checked a uniform result in `FastChiral.Punctured.selfDual` for every pair of permutations u,v, for every transitive choice of extremal comparisons, and for arbitrary nontrivial index types. Map each unmarked lower i to upper v(i), each unmarked upper j to lower u⁻¹(j), X_i to Y_i, and Y_i to X_(u⁻¹(v(i))). Exchange the two central vertices. Every possible missing comparison is fixed as an unordered pair by this reversal. In the tetrahedral case this covers every alignment having a disjoint pair of central stars.

## Third construction before testing

The solution is a candidate with the seven points and seven lines of the Fano plane as the two levels. Label both sets by the nonzero three-bit vectors. Incidence is orthogonality over the two-element field. Delete the four point-line incidences (1,2), (2,5), (3,4), and (4,1). Both marked endpoint sets consist of a projective line and one outside point. The outside marked point and outside marked line belong to different deleted incidences. The target is an asymmetric placement of the deleted flags invisible to the nine-deck.

## Complete tetrahedral obstruction

The Lean kernel checked `FastChiral.Tetrahedron.selfDual` and `of_presentation` in `Tetrahedra.lean`. Every edge bijection between the two tetrahedra and every transitive choice of extremal comparisons produces a self-dual fourteen-point order. Hall's theorem produces three common representatives of the two sets of opposite-edge pairs. The representatives form either a star or a star complement on each end. Independent permutations identify the two remaining triples of edges. In the aligned case a permutation is conjugate to its inverse. In the interchanged case the reversal from the second test fixes every optional comparison. The proof avoids a census of bijections.

## Third test

All per-card joint-degree histograms agree in both orientations for each size from three through nine. The candidate is self-dual. Exchanging coordinates two and three interchanges point labels and line labels while preserving all four deleted flags. The Lean kernel checked the explicit reversal in `FastChiral.Fano.selfDual`.

## Two minima and two maxima

For a height-three order with two extrema on each side, mark a minimum by the number of its middle successors lying below both maxima. Reversing the order exchanges these marks with the corresponding marks of the maxima. Test tuples on at most five vertices measure the sum of the marks, sum of their squares, and their products with extremal degrees. Ordinary directed star counts measure the sums of degrees and squared degrees. The two marked degree pairs must match simultaneously. After alignment, subtracting the two corresponding marginal degree equations shows that the two off-diagonal singleton cells agree, including any optional direct comparisons. This predicts that a symmetric five-deck forces the entire order to be self-dual.

## Four-card lower bound before testing

The proposed sharpness example has fourteen points with singleton incidence cells, in row order, [1,1;2,2]. Two middle points lie above lower 0 and below both upper vertices. One middle lies above both lower vertices and below upper 0, and one lies above both lower vertices and below upper 1. The other middle populations vanish. All four outer comparisons are present. The two marks are 2 and 0 at the lower end, and 1 and 1 at the upper end. The four-deck is predicted to agree with its reversal. Each extremal vertex reaches six middles, and restricting to one extremal point on each side gives equally many middles touching only one of the two in either direction.

## Two-ended verdict

Lean strictly verified the universal statement in `FastChiral.TwoEnds.selfDual`. For any number of vertices at least five, a transitive order having the specified nine-cell presentation and a mirror-symmetric five-deck admits an order-reversing isomorphism. The directed tuple identities, the reconstruction of the two marked degree pairs, and the induced reversal were checked symbolically. The theorem permits a nonempty full-touch cell.

The four-card counterexample also passed strict verification. `FastChiral.SharpFour.sameFour` checks all 1,001 induced four-cards and their multiplicities in 15 directed matrix classes. `FastChiral.SharpFour.chiral` proves non-self-duality. Two distinct middle points lie above lower 0 and below both maxima. No corresponding pair lies below a single maximum and above both minima. Together these theorems show the five-card bound is sharp.

The first doubled-square failure is now kernel-certified as well. `FastChiral.Squares.chiral` and `FastChiral.Squares.distinctNine` prove that the candidate is chiral and that its reversed nine-deck differs. `FastChiral.Multiplicity.bothEnds` separately proves that, for any three-level order, a mirror-symmetric nine-deck preserves the existence of an extremal pair with at least one, two, or three distinct common middle neighbours.
