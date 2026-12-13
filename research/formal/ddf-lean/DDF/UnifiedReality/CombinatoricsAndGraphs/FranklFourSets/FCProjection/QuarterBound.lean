import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.PairDegree
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.RankedCleanup
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.RootedStars
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.ResidualCases
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.QuarterLimit

/-! The finite upper bound uses a uniform common-satellite cutoff for
the four exceptional source shapes. The robust source cutoffs and the
light-family and ordering estimates are quantitative. -/

namespace FCProjection

open Finset Filter
open FCAsym (deg leafSet)
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.TripleConcentration
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def perPoint : ℕ := 12*(8*11289599+32)+48+432*12288

def finiteError (n : ℕ) : ℕ := perPoint*n

theorem stability_of_caps {n : ℕ} (G : Family (Fin n)) (hu : FourUniform G)
    (nf : PoonenNonFC G)
    (long : FCDesign.LongPathScore) (cyl : CommonCap G 12288) :
    ∃ (l : Fin n → ℕ) (C : Fin n → Family (Fin n)),
      (∀ x, C x ⊆ orderedFiber G (heavy G 11289599) l x) ∧
      (∀ x, 2*(C x).card ≤ (earlier l x).card) ∧
      4*G.card+n+tiedPairs l+2*(∑ x, deficit l C x) ≤ n^2+4*finiteError n := by
  let L := 11289599
  let H := heavy G L
  have tri (T) (hT : T ∈ H) : T.card=3 := (mem_heavy.mp hT).1
  have rich (T) (hT : T ∈ H) : 11289600 ≤ (leafSet G T).card :=
    (by decide : 11289600 ≤ 11289599+1).trans (heavy_rich hu hT)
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
  have errors : (light G L ∪ orderError G H l).card ≤ 12*(8*L+32)*n+n*48 :=
    (card_union_le _ _).trans (Nat.add_le_add (PairDegree.light_linear hu nf L)
      ((orderError_card G H l tri order).trans (Nat.mul_le_mul_right 48 count)))
  have costs := Nat.mul_le_mul_right 12288 (Nat.mul_le_mul_right (432) count)
  obtain ⟨C,inc,half,total⟩ := bound
  refine ⟨l,C,inc,half,?_⟩
  apply total.trans
  have eq : finiteError n = 12*(8*L+32)*n+n*48+n*432*12288 := by
    unfold finiteError perPoint L
    ring
  rw [eq, Nat.mul_assoc 4 (H.card*432) 12288]
  omega

theorem nonfc_quarter_of_caps {n : ℕ} (G : Family (Fin n)) (hu : FourUniform G)
    (nf : PoonenNonFC G)
    (long : FCDesign.LongPathScore) (cyl : CommonCap G 12288) :
    4*G.card+n ≤ n^2 + 4*finiteError n := by
  obtain ⟨_,_,_,_,bound⟩ := stability_of_caps G hu nf long cyl
  omega

theorem fcFour_quarter_of_caps (long : FCDesign.LongPathScore)
    (caps : ∀ {n : ℕ} (G : Family (Fin n)), PoonenNonFC G → CommonCap G 12288) :
    Tendsto (fun n : ℕ => (fcFour n : ℝ)/(n : ℝ)^2) atTop (nhds ((1 : ℝ)/4)) := by
  apply FCAsym.fcFour_tendsto_quarter_of_counts (4*perPoint)
  apply Eventually.of_forall
  intro n r _ G hu nf
  have h := nonfc_quarter_of_caps G hu nf long (caps G nf)
  unfold finiteError at h
  have le : 4*(perPoint*n) ≤ 4*perPoint*n*(r+1) := by
    rw [← mul_assoc, mul_add, mul_one]
    omega
  omega

end FCProjection
