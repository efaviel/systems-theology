import FCSearch.SevenStep593
import FCSearch.SevenStep918
import FCSearch.SevenStep1204
import FCSearch.SevenStep1226
import FCSearch.SevenStep1283
import FCSearch.SevenStep1284
import FCSearch.SevenStep1844
import FCSearch.SevenStep2297
import FCSearch.SevenStep2299
import FCSearch.SevenStep2563
import FCSearch.SevenStep2978
import FCSearch.SevenStep3118
import FCSearch.SevenStep3265
import FCSearch.SevenStep3311
import FCSearch.SevenStep3389
import FCSearch.SevenStep3799
import FCSearch.SevenStep3802
import FCSearch.SevenStep3803
import FCSearch.SevenFacts

namespace ThreeProblems.FCSearch.Seven

open ThreeProblems.FCDual ThreeProblems.FCExact.Catalogue ThreeProblems.FCSearch.Clique
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
set_option maxRecDepth 131072
set_option maxHeartbeats 0

def records : List Hyper.Record := [R593,R918,R1204,R1226,R1283,R1284,R1844,R2297,R2299,R2563,R2978,R3118,R3265,R3311,R3389,R3799,R3802,R3803]

theorem all_checked : records.all (Hyper.check db 10 7 Five.pool) = true := by
  simp only [records, List.all_cons, List.all_nil, checked593, checked918, checked1204, checked1226, checked1283, checked1284, checked1844, checked2297, checked2299, checked2563, checked2978, checked3118, checked3265, checked3311, checked3389, checked3799, checked3802, checked3803, Bool.and_self]

theorem bases_match : records.map (fun r => r.anchor.base) = bases := by decide +kernel

theorem old_ranges : bases.all (fun a => a.all (fun b => decide (b < 2^9))) = true := by decide +kernel

/-- Every augmentation of one of the remaining nine-point deletions is positive
under the named small-pattern certificates. -/
theorem degree_seven {H : Family (Fin 10)} (uniform : FourUniform H) {x : Fin 10}
    (degree : vertexDegree H x = 7) (cov : Covered (deleteVertexFamily x H) bases)
    (positive : ∀ q ∈ db, ¬HasDeficientExtension (maskFamily q.n q.blocks)) :
    ¬ HasDeficientExtension H := by
  apply Residual.eliminate Five.full all_checked _ positive uniform degree
  · simpa only [bases_match] using old_ranges
  · simpa only [bases_match] using cov

#print axioms degree_seven
end ThreeProblems.FCSearch.Seven
