import FCBulk.SevenRows00
import FCExact.SevenData

namespace ThreeProblems.FCBulk
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def part0 : List (List Nat) := [_root_.FCBulk.Checked0344.generators]

private theorem part0_ok (A : List Nat) (h : A ∈ part0) : ¬HasDeficientExtension (unpack 7 A) := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  subst A
  exact _root_.FCBulk.Checked0344.positive

private def segments : List (List (List Nat)) := [part0]

private theorem covered : FCExact.Seven.positive.toList.filter (fun l => l.length == 10) = segments.flatten := by decide +kernel

theorem seven_10_checked (A : List Nat) (hm : A ∈ FCExact.Seven.positive) (hsize : A.length = 10) :
    ¬HasDeficientExtension (unpack 7 A) := by
  have h : A ∈ segments.flatten := by
    rw [←covered,List.mem_filter]
    exact ⟨by simpa using hm, by simp [hsize]⟩
  obtain ⟨s,hs,ha⟩ := List.mem_flatten.mp h
  simp only [segments,List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact part0_ok A ha

#print axioms seven_10_checked

end ThreeProblems.FCBulk
