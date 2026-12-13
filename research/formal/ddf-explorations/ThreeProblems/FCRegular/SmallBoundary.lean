import FCRegular.NineOnly
import FCRegular.Tail

/-! The regular branch from three eight-point catalogue covers and two explicit finite checks. -/

namespace ThreeProblems.FCRegular

open ThreeProblems.FCSearch ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

theorem regular_from_small_boundaries
    (base7 base8 ground : List (List ℕ)) (seven : Covers 8 7 base7) (eight : Covers 8 8 base8)
    (nine : Covers 8 9 FCExact.Eight.keep9.toList)
    (augment : SeedHash.Augmentations base7 base8 (ground++positiveRows))
    (early : Sieve.layer baseChart ((ground.map (unpack 9)).toFinset) 10 ⊆ Tail.candidates)
    (H : Blocks 10) (hu : FourUniform H) (size : H.card=20) (bad : HasDeficientExtension H)
    (reg : ∀ z,vertexDegree H z=8) : False :=
  regular_impossible_from_seed nine (checked_chart_from_eight ground)
    (Tail.boundary_of_first_ten base7 base8 ground seven eight augment early) H hu size bad reg

theorem regular_covered_from_small_boundaries
    (base7 base8 ground : List (List ℕ)) (seven : Covers 8 7 base7) (eight : Covers 8 8 base8)
    (nine : Covers 8 9 FCExact.Eight.keep9.toList)
    (augment : SeedHash.Augmentations base7 base8 (ground++positiveRows))
    (early : Sieve.layer baseChart ((ground.map (unpack 9)).toFinset) 10 ⊆ Tail.candidates)
    (H : Blocks 10) (hu : FourUniform H) (size : H.card=20) (bad : HasDeficientExtension H)
    (reg : ∀ z,vertexDegree H z=8) : Covered H FCPositive.survivors :=
  (regular_from_small_boundaries base7 base8 ground seven eight nine augment early H hu size bad reg).elim

#print axioms regular_from_small_boundaries
#print axioms regular_covered_from_small_boundaries

end ThreeProblems.FCRegular
