import FCCorePerm.Check

namespace ThreeProblems.FCCorePerm

open ThreeProblems.FCNineCover ThreeProblems.FCNineCover.Double ThreeProblems.FCExact.Catalogue

theorem page_at {i lo count : Nat} (h : pageOK lo count) (hl : lo ≤ i)
    (hr : i < lo+count) : rowOK i := by
  have t := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using t

private theorem goodRows : (List.range cores.size).all (fun i =>
    decide (coreAt i).Nodup && (coreAt i).all (fun x => decide (x<128))) := by decide +kernel

private theorem goodAt (i : Fin cores.size) : Good 7 (coreAt i.val) := by
  have t := List.all_eq_true.mp goodRows i.val (List.mem_range.mpr i.isLt)
  simpa only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Good,
    show (2:Nat)^7=128 by decide] using t

private theorem coreAt_fin (i : Fin cores.size) : coreAt i.val=cores[i] := by
  simp only [coreAt,Array.getElem?_eq_getElem i.isLt,Option.getD_some]
  rfl

theorem moves_of_row (i j : Fin cores.size) (p : Equiv.Perm (Fin 7))
    (iso : rename p (unpack 7 cores[i]) = unpack 7 cores[j]) (checked : rowOK i.val) :
    i=j ∧ ∃ w∈groups[i.val]?.getD #[], ∃ hv : valid 7 w, permutation hv=p := by
  have test := List.all_eq_true.mp checked j.val (List.mem_range.mpr j.isLt)
  have matchRows := pairCheck_sound (goodAt i) (goodAt j) p
    (by simpa only [coreAt_fin] using iso) test
  exact ⟨Fin.ext (eq_of_beq matchRows.1),matchRows.2⟩

end ThreeProblems.FCCorePerm
