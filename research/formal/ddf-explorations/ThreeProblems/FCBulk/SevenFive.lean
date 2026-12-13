import FCBulk.Subject0060
import FCBulk.Subject0207
import FCBulk.Subject0273
import FCBulk.SevenFiveRest
import FCExact.SevenData

namespace ThreeProblems.FCBulk
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def rows : List (List Nat) :=
  [_root_.FCBulk.Subject0060.generators,_root_.FCBulk.Checked0136.generators,_root_.FCBulk.Checked0151.generators,_root_.FCBulk.Checked0161.generators,_root_.FCBulk.Checked0199.generators,_root_.FCBulk.Subject0207.generators,_root_.FCBulk.Checked0250.generators,_root_.FCBulk.Checked0251.generators,_root_.FCBulk.Checked0266.generators,_root_.FCBulk.Checked0272.generators,_root_.FCBulk.Subject0273.generators]

private theorem match_five : FCExact.Seven.positive.toList.filter (fun l => l.length == 5) = rows :=
  by decide +kernel

theorem seven_five_checked (A : List Nat) (hm : A ∈ FCExact.Seven.positive) (h5 : A.length = 5) :
    ¬HasDeficientExtension (unpack 7 A) := by
  have hf : A ∈ rows := by
    rw [← match_five, List.mem_filter]
    exact ⟨by simpa using hm, by simp [h5]⟩
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Subject0060.positive
  · exact _root_.FCBulk.Checked0136.positive
  · exact _root_.FCBulk.Checked0151.positive
  · exact _root_.FCBulk.Checked0161.positive
  · exact _root_.FCBulk.Checked0199.positive
  · exact _root_.FCBulk.Subject0207.positive
  · exact _root_.FCBulk.Checked0250.positive
  · exact _root_.FCBulk.Checked0251.positive
  · exact _root_.FCBulk.Checked0266.positive
  · exact _root_.FCBulk.Checked0272.positive
  · exact _root_.FCBulk.Subject0273.positive

#print axioms seven_five_checked

end ThreeProblems.FCBulk
