import FCProjection.RankedCleanup
import FCDesign.RootedStars
import FCDesign.ResidualCases
import FCAsym.QuarterLimit

/-! The finite upper bound uses a uniform common-satellite cutoff for
the four exceptional source shapes. The robust source cutoffs and the
light-family and ordering estimates are quantitative. -/

namespace FCProjection

open Finset Filter
open FCAsym (deg leafSet)
open ThreeProblems.TripleConcentration
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def coefficientError : ℕ := 4*(3*(8*11999999+32)+48+2^81*12288)

theorem nonfc_quarter_of_caps {n r : ℕ} (G : Family (Fin n)) (hu : FourUniform G)
    (nf : PoonenNonFC G) (radius : 4*n*7^r ≤ 8^r)
    (long : FCDesign.LongPathScore) (cyl : CommonCap G 12288) :
    4*G.card ≤ n^2 + coefficientError*n*(r+1) := by
  let L := 11999999
  let H := heavy G L
  have tri (T) (hT : T ∈ H) : T.card=3 := (mem_heavy.mp hT).1
  have rich (T) (hT : T ∈ H) : 11289600 ≤ (leafSet G T).card :=
    (by decide : 11289600 ≤ 11999999+1).trans (heavy_rich hu hT)
  have roots (T) (hT : T ∈ H) : 235200 ≤ (leafSet G T).card :=
    (by decide : 235200 ≤ 11289600).trans (rich T hT)
  have degree := FCDesign.Rooted.heavy_degree_three nf tri roots
  have count : H.card ≤ n := by
    simpa only [Fintype.card_fin] using FCDesign.Rooted.heavy_card_le nf tri roots
  obtain ⟨l,_,order⟩ := FCAsym.exists_all_core_order nf
  have rooted (A : Family (Fin n)) (sub : A ⊆ H) (x : Fin n) (many : 2 < deg A x) :
      ∃ M ∈ exceptionalModels, M.Occurs A := by
    have ti (T) (ht : T ∈ A) := tri T (sub ht)
    have ri (T) (ht : T ∈ A) := roots T (sub ht)
    have cap := FCDesign.Rooted.heavy_degree_three nf ti ri x
    rcases FCDesign.Rooted.heavy_degree_three_star nf ti ri x (by omega) with pair | matching
    · exact ⟨FCDesign.Rooted.pairModel,by decide,
        FCDesign.Rooted.pairModel.occurs_mono (filter_subset _ _) pair⟩
    · exact ⟨FCDesign.Rooted.matchingModel,by decide,
        FCDesign.Rooted.matchingModel.occurs_mono (filter_subset _ _) matching⟩
  have bound := quarter_of_ordered_cover G H (light G L ∪ orderError G H l) l tri degree
    rooted (FCDesign.no_residual_sources nf rich long) cyl (ordered_cover hu L l)
  have errors : (light G L ∪ orderError G H l).card ≤ 3*(8*L+32)*r*n+n*48 :=
    (card_union_le _ _).trans (Nat.add_le_add (light_bound hu nf radius L)
      ((orderError_card G H l tri order).trans (Nat.mul_le_mul_right 48 count)))
  have costs := Nat.mul_le_mul_right 12288 (Nat.mul_le_mul_right (2^81) count)
  calc
    4*G.card ≤ n^2+4*(light G L ∪ orderError G H l).card+4*(H.card*2^81)*12288 := by omega
    _ ≤ n^2+4*(3*(8*L+32)*r*n+n*48)+4*(n*2^81)*12288 := by
      have eq1 : 4*(H.card*2^81)*12288 = 4*((H.card*2^81)*12288) := by ring
      have eq2 : 4*(n*2^81)*12288 = 4*((n*2^81)*12288) := by ring
      rw [eq1,eq2]
      omega
    _ ≤ n^2+coefficientError*n*(r+1) := by
      dsimp only [coefficientError,L]
      nlinarith only [Nat.zero_le n,Nat.zero_le (n*r)]

theorem fcFour_quarter_of_caps (long : FCDesign.LongPathScore)
    (caps : ∀ {n : ℕ} (G : Family (Fin n)), PoonenNonFC G → CommonCap G 12288) :
    Tendsto (fun n : ℕ => (fcFour n : ℝ)/(n : ℝ)^2) atTop (nhds ((1 : ℝ)/4)) := by
  apply FCAsym.fcFour_tendsto_quarter_of_counts coefficientError
  exact Eventually.of_forall fun _ _ hr G hu nf => nonfc_quarter_of_caps G hu nf hr long (caps G nf)

#print axioms nonfc_quarter_of_caps
#print axioms fcFour_quarter_of_caps

end FCProjection

