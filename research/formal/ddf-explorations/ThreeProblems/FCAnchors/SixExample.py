"""Generate the forty checked thirteen-block images of the symmetric six-block family."""
import json
from pathlib import Path
from LeadingImages import formatted

HERE=Path(__file__).resolve().parent
r=json.loads((HERE/"SymmetricSix.json").read_bytes())
assert not r["anchors14"] and len(r["anchors13"])==40
rows=[]
codes=[]
for i,perm in r["anchors13"]:
    rows.append(i)
    codes.append(sum(perm.index(j)<<(4*j) for j in range(9)))
source=f"""import FCAnchors.SymmetricSix
import FCAnchors.Reduction
import FCNineCover.Data13

/-! A spanning FC family of six four-sets on nine points and its catalogue images. -/

namespace ThreeProblems.FCAnchors

open ThreeProblems.FCNineCover
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem spanning_six_fc : ∃ G : Family (Fin 9),
    FourUniform G ∧ G.card = 6 ∧ (∀ x : Fin 9, ∃ s ∈ G, x ∈ s) ∧ ¬HasDeficientExtension G := by
  refine ⟨maskFamily 9 SymmetricSix.generators, ?_, ?_, ?_, SymmetricSix.positive⟩
  · unfold FourUniform
    decide +kernel
  · decide +kernel
  · decide +kernel

def symmetricSixIds : List ℕ := {formatted(rows)}

private def symmetricSixCodes : List ℕ := {formatted(codes,True)}

private theorem images_checked :
    checkRows #[SymmetricSix.generators] []
      (symmetricSixIds.map fun i => keep13[i-1]!) symmetricSixCodes = true := by decide +kernel

theorem symmetric_six_positive (i : ℕ) (h : i ∈ symmetricSixIds) :
    ¬HasDeficientExtension (maskFamily 9 (keep13[i-1]!)) := by
  apply reduce_checked images_checked _ _ (List.mem_map_of_mem h) (by simp)
  intro f hf
  have hx : f = SymmetricSix.generators := by simpa using hf
  simpa [hx] using SymmetricSix.positive

theorem symmetric_six_count : symmetricSixIds.length = 40 ∧ symmetricSixIds.Nodup := by decide +kernel

#print axioms spanning_six_fc
#print axioms symmetric_six_positive

end ThreeProblems.FCAnchors
"""
(HERE/"SixExample.lean").write_text(source,encoding="utf-8")

