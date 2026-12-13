import FCBulk.EightSmall00
import FCBulk.EightSmall01
import FCBulk.EightSmall02
import FCBulk.EightSmall03
import FCBulk.EightSmall04
import FCExact.EightData

namespace ThreeProblems.FCBulk
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def smallRows : List (List Nat) := [_root_.FCBulk.Vector0833.generators,_root_.FCBulk.Vector1024.generators,_root_.FCBulk.Vector1165.generators,_root_.FCBulk.Vector1182.generators,_root_.FCBulk.Vector1184.generators,_root_.FCBulk.Vector1185.generators,_root_.FCBulk.Vector1189.generators,_root_.FCBulk.Vector1196.generators,_root_.FCBulk.Vector1197.generators,_root_.FCBulk.Vector1247.generators]

private theorem eight_small_rows : FCExact.Eight.positive.toList.filter (fun a => a.length == 5) = smallRows := by decide +kernel

theorem eight_five_checked (A : List Nat) (hm : A ∈ FCExact.Eight.positive) (hs : A.length = 5) :
    ¬HasDeficientExtension (unpack 8 A) := by
  have hit : A ∈ smallRows := by
    rw [←eight_small_rows,List.mem_filter]
    exact ⟨by simpa using hm, by simp [hs]⟩
  simp only [smallRows,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Vector0833.positive
  · exact _root_.FCBulk.Vector1024.positive
  · exact _root_.FCBulk.Vector1165.positive
  · exact _root_.FCBulk.Vector1182.positive
  · exact _root_.FCBulk.Vector1184.positive
  · exact _root_.FCBulk.Vector1185.positive
  · exact _root_.FCBulk.Vector1189.positive
  · exact _root_.FCBulk.Vector1196.positive
  · exact _root_.FCBulk.Vector1197.positive
  · exact _root_.FCBulk.Vector1247.positive

#print axioms eight_five_checked
end ThreeProblems.FCBulk
