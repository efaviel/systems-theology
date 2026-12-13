import FCExact.EightData
import FCBulk.EightLargest

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace ThreeProblems.FCBulk
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue

private theorem eight_twelve_rows :
    FCExact.Eight.positive.toList.filter (fun a => a.length == 12) = [_root_.FCBulk.Checked1283.generators] :=
  by decide +kernel

theorem eight_twelve_checked (A : List Nat) (hm : A ∈ FCExact.Eight.positive) (hs : A.length = 12) :
    ¬HasDeficientExtension (unpack 8 A) := by
  have h : A ∈ [_root_.FCBulk.Checked1283.generators] := by
    rw [← eight_twelve_rows, List.mem_filter]
    exact ⟨by simpa using hm, by simp [hs]⟩
  simp only [List.mem_singleton] at h
  subst A
  exact _root_.FCBulk.Checked1283.positive

#print axioms eight_twelve_checked
end ThreeProblems.FCBulk

