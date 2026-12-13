import FCSearch.SixStep22
import FCSearch.SixStep56
import FCSearch.SixStep187
import FCSearch.SixStep215
import FCSearch.SixFacts

namespace ThreeProblems.FCSearch.Six

open ThreeProblems.FCDual ThreeProblems.FCExact.Catalogue ThreeProblems.FCSearch.Clique
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem all_checked : records.all (Hyper.check db 10 6 Five.pool) = true := by
  simp only [records, List.all_cons, List.all_nil, checked22, checked56, checked187, checked215, Bool.and_self]

theorem bases_match : records.map (fun r => r.anchor.base) = bases := by decide +kernel

theorem old_ranges : bases.all (fun a => a.all (fun b => decide (b < 2^9))) = true := by decide +kernel

/-- Every augmentation of one of the remaining nine-point deletions is positive
under the named small-pattern certificates. -/
theorem degree_six {H : Family (Fin 10)} (uniform : FourUniform H) {x : Fin 10}
    (degree : vertexDegree H x = 6) (cov : Covered (deleteVertexFamily x H) bases)
    (positive : ∀ q ∈ db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    ¬ HasDeficientExtension H := by
  apply Residual.eliminate Five.full all_checked _ positive uniform degree
  · simpa only [bases_match] using old_ranges
  · simpa only [bases_match] using cov

#print axioms degree_six
end ThreeProblems.FCSearch.Six
