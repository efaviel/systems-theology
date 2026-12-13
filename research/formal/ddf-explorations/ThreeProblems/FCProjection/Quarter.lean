import FCProjection.QuarterBound
import FCPositive.AmbientCaps
import DeckGraphs.LongPathScore

/-! The asymptotic four-set forcing threshold, with all finite source
and common-satellite certificates supplied. -/

namespace FCProjection

open Filter
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem nonfc_quarter {n r : ℕ} (G : Family (Fin n)) (hu : FourUniform G)
    (nf : PoonenNonFC G) (radius : 4*n*7^r ≤ 8^r) :
    4*G.card ≤ n^2+coefficientError*n*(r+1) :=
  nonfc_quarter_of_caps G hu nf radius DeckGraphs.longPathScore (FCPositive.Ambient.caps G nf)

theorem fcFour_tendsto_quarter :
    Tendsto (fun n : ℕ => (fcFour n : ℝ)/(n : ℝ)^2) atTop (nhds ((1 : ℝ)/4)) :=
  fcFour_quarter_of_caps DeckGraphs.longPathScore (fun G nf => FCPositive.Ambient.caps G nf)

#print axioms nonfc_quarter
#print axioms fcFour_tendsto_quarter

end FCProjection

