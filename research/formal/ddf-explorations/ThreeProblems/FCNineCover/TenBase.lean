import FCNineCover.DegreeThree
import FCNineCover.TripleA
import FCNineCover.TripleB
import FCNineCover.TripleC
import FCNineCover.TripleD

/-! # Ten-block bases extended to thirteen blocks on nine points -/

namespace ThreeProblems.FCNineCover

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCExact

private def tenBases : List (List Nat) := [Base10Row0.base, Base10Row1.base, Base10Row2.base, Base10Row3.base, Base10Row4.base, Base10Row5.base, Base10Row6.base, Base10Row7.base, Base10Row8.base, Base10Row9.base, Base10Row10.base, Base10Row11.base, Base10Row12.base]

private theorem present : Eight.keep10.toList.all (fun r => decide (r∈tenBases)) := by
  decide +kernel

theorem ten_base_rows (red7 : ∀ r ∈ Seven.positive, ¬HasDeficientExtension (unpack 7 r))
    (red8 : ∀ r ∈ Eight.positive, ¬HasDeficientExtension (unpack 8 r))
    (supp : ∀ r ∈ FCBulk.supplement, ¬HasDeficientExtension (unpack 8 r)) :
    ∀ B ∈ Eight.keep10.toList, Augment13 B 3 keep13.toList := by
  intro B hb
  have loc : B ∈ tenBases := of_decide_eq_true (List.all_eq_true.mp present B hb)
  simp only [tenBases,List.mem_cons,List.mem_nil_iff,or_false] at loc
  rcases loc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Base10Row0.checked red7 red8 supp
  · exact Base10Row1.checked red7 red8 supp
  · exact Base10Row2.checked red7 red8 supp
  · exact Base10Row3.checked red7 red8 supp
  · exact Base10Row4.checked red7 red8 supp
  · exact Base10Row5.checked red7 red8 supp
  · exact Base10Row6.checked red7 red8 supp
  · exact Base10Row7.checked red7 red8 supp
  · exact Base10Row8.checked red7 red8 supp
  · exact Base10Row9.checked red7 red8 supp
  · exact Base10Row10.checked red7 red8 supp
  · exact Base10Row11.checked red7 red8 supp
  · exact Base10Row12.checked red7 red8 supp

#print axioms ten_base_rows

end ThreeProblems.FCNineCover
