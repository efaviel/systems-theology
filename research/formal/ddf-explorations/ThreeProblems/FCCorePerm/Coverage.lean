import FCCorePerm.Lexicographic
import FCCorePerm.Nonempty

/-! Completeness of the 61 seven-point core move tables. -/

namespace ThreeProblems.FCCorePerm

open ThreeProblems.FCNineCover.Double ThreeProblems.FCExact.Catalogue

private theorem emptyIndex : (List.range cores.size).all (fun i =>
    if (coreAt i).isEmpty then i == 9 else true) := by decide +kernel

theorem moves_when_empty (i j : Fin cores.size) (p : Equiv.Perm (Fin 7))
    (h : rename p (unpack 7 cores[i]) = unpack 7 cores[j]) (hi : i.val=9) :
    i=j ∧ ∃ w∈groups[i.val]?.getD #[], ∃ hv : valid 7 w, permutation hv=p := by
  have atFin (u : Fin cores.size) : coreAt u.val=cores[u] := by
    simp only [coreAt,Array.getElem?_eq_getElem u.isLt,Option.getD_some]
    rfl
  have origin : coreAt 9 = [] := by decide
  rw [←atFin i,←atFin j,hi,origin] at h
  have hb : coreAt j.val = [] := by
    cases e : coreAt j.val with
    | nil => rfl
    | cons v vs => simp [e,rename] at h
  have test := List.all_eq_true.mp emptyIndex j.val (List.mem_range.mpr j.isLt)
  have hj : j.val=9 := by simpa only [hb,List.isEmpty_nil,↓reduceIte,beq_iff_eq] using test
  refine ⟨Fin.ext (hi.trans hj.symm),?_⟩
  rw [hi]
  exact empty_contains p

end ThreeProblems.FCCorePerm

namespace ThreeProblems.FCNineCover.Double

open ThreeProblems.FCExact.Catalogue ThreeProblems.FCCorePerm

/-- Any point permutation between listed cores fixes their common index and
occurs in its table with its original point action. -/
theorem core_moves (i j : Fin cores.size) (p : Equiv.Perm (Fin 7))
    (h : rename p (unpack 7 cores[i]) = unpack 7 cores[j]) :
    i=j ∧ ∃ w∈groups[i.val]?.getD #[], ∃ hv : valid 7 w, permutation hv=p := by
  by_cases empty : i.val = 9
  · exact moves_when_empty i j p h empty
  exact core_moves_of_ne_nine i j p h empty

#print axioms core_moves

end ThreeProblems.FCNineCover.Double
