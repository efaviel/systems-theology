import FCRegular.NineSeed
import FCRegular.Sieve
import FCRegular.Extra
import FCPositive.Claim00
import FCPositive.Claim01

/-!
# The twelve-round regular proof generated entirely from eight-point catalogues

The finite input checks are the degree-four and degree-five augmentations
of the eight-point bases and the emptiness of the resulting twelve-round
rooted-color sieve. No independent nine-point covering assumption is used.
-/

namespace ThreeProblems.FCRegular

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCSearch ThreeProblems.FCExact.Catalogue

def positiveRows : List (List ℕ) := [FCPositive.ninePatterns 0,FCPositive.ninePatterns 1,
  Extra.first,Extra.second]

private theorem positive_rows (six : ¬HasDeficientExtension (unpack 8 Extra.six))
    (five : ¬HasDeficientExtension (unpack 8 Extra.five)) :
    ∀ r ∈ positiveRows, ¬HasDeficientExtension (unpack 9 r) := by
  intro r hr
  simp only [positiveRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact FCPositive.Case00.positive
  · exact FCPositive.Case01.positive
  · exact Extra.first_positive six
  · exact Extra.second_positive five

/-- Rooted fingerprint of the shared eight-point complement. The sieve
constructs its own adjacency relation. -/
def baseChart := Fingerprint.chart (fun _ _ _ => False)

theorem regular_from_eight (upper : fcFour 8 ≤ 12) (high : HighBoundary)
    (base7 base8 rows : List (List ℕ)) (seven : Covers 8 7 base7) (eight : Covers 8 8 base8)
    (augment : Seed.Augmentations base7 base8 (rows++positiveRows))
    (empty : Sieve.layer baseChart ((rows.map (unpack 9)).toFinset) 12 = ∅)
    (six : ¬HasDeficientExtension (unpack 8 Extra.six))
    (five : ¬HasDeficientExtension (unpack 8 Extra.five))
    (H : Blocks 10) (hu : FourUniform H) (h20 : H.card = 20)
    (bad : HasDeficientExtension H) (reg : ∀ z, vertexDegree H z = 8) :
    Covered H FCPositive.survivors :=
  Sieve.regular_covered_of_empty upper high rows positiveRows
    (Seed.cover_from_augmentations _ _ _ seven eight augment)
    (positive_rows six five) baseChart 12 empty H hu h20 bad reg

#print axioms regular_from_eight

end ThreeProblems.FCRegular
