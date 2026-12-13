import FCBulk.SevenRows01
import FCBulk.SevenRows02
import FCBulk.SevenRows03
import FCExact.SevenData

namespace ThreeProblems.FCBulk
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def part0 : List (List Nat) := [_root_.FCBulk.Checked0003.generators,_root_.FCBulk.Checked0006.generators,_root_.FCBulk.Checked0007.generators,_root_.FCBulk.Checked0008.generators,_root_.FCBulk.Checked0013.generators,_root_.FCBulk.Checked0014.generators,_root_.FCBulk.Checked0016.generators,_root_.FCBulk.Checked0026.generators,_root_.FCBulk.Checked0028.generators,_root_.FCBulk.Checked0029.generators,_root_.FCBulk.Checked0042.generators,_root_.FCBulk.Checked0049.generators,_root_.FCBulk.Checked0113.generators,_root_.FCBulk.Checked0133.generators,_root_.FCBulk.Checked0149.generators,_root_.FCBulk.Checked0182.generators]

private theorem part0_ok (A : List Nat) (h : A ∈ part0) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Checked0003.positive
  · exact _root_.FCBulk.Checked0006.positive
  · exact _root_.FCBulk.Checked0007.positive
  · exact _root_.FCBulk.Checked0008.positive
  · exact _root_.FCBulk.Checked0013.positive
  · exact _root_.FCBulk.Checked0014.positive
  · exact _root_.FCBulk.Checked0016.positive
  · exact _root_.FCBulk.Checked0026.positive
  · exact _root_.FCBulk.Checked0028.positive
  · exact _root_.FCBulk.Checked0029.positive
  · exact _root_.FCBulk.Checked0042.positive
  · exact _root_.FCBulk.Checked0049.positive
  · exact _root_.FCBulk.Checked0113.positive
  · exact _root_.FCBulk.Checked0133.positive
  · exact _root_.FCBulk.Checked0149.positive
  · exact _root_.FCBulk.Checked0182.positive

private def part1 : List (List Nat) := [_root_.FCBulk.Checked0280.generators,_root_.FCBulk.Checked0281.generators,_root_.FCBulk.Checked0282.generators,_root_.FCBulk.Checked0283.generators,_root_.FCBulk.Checked0284.generators,_root_.FCBulk.Checked0288.generators,_root_.FCBulk.Checked0289.generators,_root_.FCBulk.Checked0296.generators,_root_.FCBulk.Checked0297.generators,_root_.FCBulk.Checked0298.generators,_root_.FCBulk.Checked0299.generators,_root_.FCBulk.Checked0300.generators,_root_.FCBulk.Checked0301.generators,_root_.FCBulk.Checked0302.generators,_root_.FCBulk.Checked0303.generators,_root_.FCBulk.Checked0304.generators]

private theorem part1_ok (A : List Nat) (h : A ∈ part1) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Checked0280.positive
  · exact _root_.FCBulk.Checked0281.positive
  · exact _root_.FCBulk.Checked0282.positive
  · exact _root_.FCBulk.Checked0283.positive
  · exact _root_.FCBulk.Checked0284.positive
  · exact _root_.FCBulk.Checked0288.positive
  · exact _root_.FCBulk.Checked0289.positive
  · exact _root_.FCBulk.Checked0296.positive
  · exact _root_.FCBulk.Checked0297.positive
  · exact _root_.FCBulk.Checked0298.positive
  · exact _root_.FCBulk.Checked0299.positive
  · exact _root_.FCBulk.Checked0300.positive
  · exact _root_.FCBulk.Checked0301.positive
  · exact _root_.FCBulk.Checked0302.positive
  · exact _root_.FCBulk.Checked0303.positive
  · exact _root_.FCBulk.Checked0304.positive

private def part2 : List (List Nat) := [_root_.FCBulk.Checked0305.generators,_root_.FCBulk.Checked0306.generators,_root_.FCBulk.Checked0307.generators,_root_.FCBulk.Checked0308.generators,_root_.FCBulk.Checked0310.generators,_root_.FCBulk.Checked0311.generators,_root_.FCBulk.Checked0312.generators,_root_.FCBulk.Checked0313.generators,_root_.FCBulk.Checked0314.generators,_root_.FCBulk.Checked0315.generators,_root_.FCBulk.Checked0316.generators,_root_.FCBulk.Checked0320.generators,_root_.FCBulk.Checked0322.generators,_root_.FCBulk.Checked0326.generators,_root_.FCBulk.Checked0332.generators,_root_.FCBulk.Checked0333.generators]

private theorem part2_ok (A : List Nat) (h : A ∈ part2) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Checked0305.positive
  · exact _root_.FCBulk.Checked0306.positive
  · exact _root_.FCBulk.Checked0307.positive
  · exact _root_.FCBulk.Checked0308.positive
  · exact _root_.FCBulk.Checked0310.positive
  · exact _root_.FCBulk.Checked0311.positive
  · exact _root_.FCBulk.Checked0312.positive
  · exact _root_.FCBulk.Checked0313.positive
  · exact _root_.FCBulk.Checked0314.positive
  · exact _root_.FCBulk.Checked0315.positive
  · exact _root_.FCBulk.Checked0316.positive
  · exact _root_.FCBulk.Checked0320.positive
  · exact _root_.FCBulk.Checked0322.positive
  · exact _root_.FCBulk.Checked0326.positive
  · exact _root_.FCBulk.Checked0332.positive
  · exact _root_.FCBulk.Checked0333.positive

private def part3 : List (List Nat) := [_root_.FCBulk.Checked0335.generators,_root_.FCBulk.Checked0340.generators,_root_.FCBulk.Checked0341.generators,_root_.FCBulk.Checked0342.generators]

private theorem part3_ok (A : List Nat) (h : A ∈ part3) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact _root_.FCBulk.Checked0335.positive
  · exact _root_.FCBulk.Checked0340.positive
  · exact _root_.FCBulk.Checked0341.positive
  · exact _root_.FCBulk.Checked0342.positive

private def segments : List (List (List Nat)) := [part0,part1,part2,part3]

private theorem covered : FCExact.Seven.positive.toList.filter (fun l => l.length == 7) = segments.flatten := by decide +kernel

theorem seven_7_checked (A : List Nat) (hm : A ∈ FCExact.Seven.positive) (hsize : A.length = 7) :
    ¬HasDeficientExtension (unpack 7 A) := by
  have h : A ∈ segments.flatten := by
    rw [←covered,List.mem_filter]
    exact ⟨by simpa using hm, by simp [hsize]⟩
  obtain ⟨s,hs,ha⟩ := List.mem_flatten.mp h
  simp only [segments,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact part0_ok A ha
  · exact part1_ok A ha
  · exact part2_ok A ha
  · exact part3_ok A ha

#print axioms seven_7_checked

end ThreeProblems.FCBulk
