import FCRegular.ThreeData

/-! Exact triangle elimination for the 510 screened nine-point families. -/

namespace ThreeProblems.FCRegular.Three

open ThreeProblems.FCRegular.Triangle

set_option maxHeartbeats 12000000
set_option maxRecDepth 131072

private theorem checked0_0 : part0.all (rowCheck 0 graph0) = true := by decide +kernel
private theorem checked0_1 : part1.all (rowCheck 0 graph0) = true := by decide +kernel
private theorem checked0_2 : part2.all (rowCheck 0 graph0) = true := by decide +kernel
private theorem checked0_3 : part3.all (rowCheck 0 graph0) = true := by decide +kernel
private theorem checked0_4 : part4.all (rowCheck 0 graph0) = true := by decide +kernel
private theorem checked0_5 : part5.all (rowCheck 0 graph0) = true := by decide +kernel
private theorem checked0_6 : part6.all (rowCheck 0 graph0) = true := by decide +kernel
private theorem checked0_7 : part7.all (rowCheck 0 graph0) = true := by decide +kernel
private theorem checked0_8 : part8.all (rowCheck 0 graph0) = true := by decide +kernel
private theorem checked0_9 : part9.all (rowCheck 0 graph0) = true := by decide +kernel
private theorem checked0_10 : part10.all (rowCheck 0 graph0) = true := by decide +kernel
private theorem checked0_11 : part11.all (rowCheck 0 graph0) = true := by decide +kernel
private theorem checked0_12 : part12.all (rowCheck 0 graph0) = true := by decide +kernel
private theorem checked0_13 : part13.all (rowCheck 0 graph0) = true := by decide +kernel
private theorem checked0_14 : part14.all (rowCheck 0 graph0) = true := by decide +kernel
private theorem checked0_15 : part15.all (rowCheck 0 graph0) = true := by decide +kernel
private theorem checked0_16 : part16.all (rowCheck 0 graph0) = true := by decide +kernel
private theorem checked0_17 : part17.all (rowCheck 0 graph0) = true := by decide +kernel
private theorem checked0_18 : part18.all (rowCheck 0 graph0) = true := by decide +kernel
private theorem checked0_19 : part19.all (rowCheck 0 graph0) = true := by decide +kernel
private theorem checked0_20 : part20.all (rowCheck 0 graph0) = true := by decide +kernel
private theorem checked0 : rows.all (rowCheck 0 graph0) = true := by
  simp only [rows,List.all_append,checked0_0,checked0_1,checked0_2,checked0_3,checked0_4,checked0_5,checked0_6,checked0_7,checked0_8,checked0_9,checked0_10,checked0_11,checked0_12,checked0_13,checked0_14,checked0_15,checked0_16,checked0_17,checked0_18,checked0_19,checked0_20,Bool.and_self]

private theorem checked1_0 : part0.all (rowCheck 1 graph1) = true := by decide +kernel
private theorem checked1_1 : part1.all (rowCheck 1 graph1) = true := by decide +kernel
private theorem checked1_2 : part2.all (rowCheck 1 graph1) = true := by decide +kernel
private theorem checked1_3 : part3.all (rowCheck 1 graph1) = true := by decide +kernel
private theorem checked1_4 : part4.all (rowCheck 1 graph1) = true := by decide +kernel
private theorem checked1_5 : part5.all (rowCheck 1 graph1) = true := by decide +kernel
private theorem checked1_6 : part6.all (rowCheck 1 graph1) = true := by decide +kernel
private theorem checked1_7 : part7.all (rowCheck 1 graph1) = true := by decide +kernel
private theorem checked1_8 : part8.all (rowCheck 1 graph1) = true := by decide +kernel
private theorem checked1_9 : part9.all (rowCheck 1 graph1) = true := by decide +kernel
private theorem checked1_10 : part10.all (rowCheck 1 graph1) = true := by decide +kernel
private theorem checked1_11 : part11.all (rowCheck 1 graph1) = true := by decide +kernel
private theorem checked1_12 : part12.all (rowCheck 1 graph1) = true := by decide +kernel
private theorem checked1_13 : part13.all (rowCheck 1 graph1) = true := by decide +kernel
private theorem checked1_14 : part14.all (rowCheck 1 graph1) = true := by decide +kernel
private theorem checked1_15 : part15.all (rowCheck 1 graph1) = true := by decide +kernel
private theorem checked1_16 : part16.all (rowCheck 1 graph1) = true := by decide +kernel
private theorem checked1_17 : part17.all (rowCheck 1 graph1) = true := by decide +kernel
private theorem checked1_18 : part18.all (rowCheck 1 graph1) = true := by decide +kernel
private theorem checked1_19 : part19.all (rowCheck 1 graph1) = true := by decide +kernel
private theorem checked1_20 : part20.all (rowCheck 1 graph1) = true := by decide +kernel
private theorem checked1 : rows.all (rowCheck 1 graph1) = true := by
  simp only [rows,List.all_append,checked1_0,checked1_1,checked1_2,checked1_3,checked1_4,checked1_5,checked1_6,checked1_7,checked1_8,checked1_9,checked1_10,checked1_11,checked1_12,checked1_13,checked1_14,checked1_15,checked1_16,checked1_17,checked1_18,checked1_19,checked1_20,Bool.and_self]

private theorem checked2_0 : part0.all (rowCheck 2 graph2) = true := by decide +kernel
private theorem checked2_1 : part1.all (rowCheck 2 graph2) = true := by decide +kernel
private theorem checked2_2 : part2.all (rowCheck 2 graph2) = true := by decide +kernel
private theorem checked2_3 : part3.all (rowCheck 2 graph2) = true := by decide +kernel
private theorem checked2_4 : part4.all (rowCheck 2 graph2) = true := by decide +kernel
private theorem checked2_5 : part5.all (rowCheck 2 graph2) = true := by decide +kernel
private theorem checked2_6 : part6.all (rowCheck 2 graph2) = true := by decide +kernel
private theorem checked2_7 : part7.all (rowCheck 2 graph2) = true := by decide +kernel
private theorem checked2_8 : part8.all (rowCheck 2 graph2) = true := by decide +kernel
private theorem checked2_9 : part9.all (rowCheck 2 graph2) = true := by decide +kernel
private theorem checked2_10 : part10.all (rowCheck 2 graph2) = true := by decide +kernel
private theorem checked2_11 : part11.all (rowCheck 2 graph2) = true := by decide +kernel
private theorem checked2_12 : part12.all (rowCheck 2 graph2) = true := by decide +kernel
private theorem checked2_13 : part13.all (rowCheck 2 graph2) = true := by decide +kernel
private theorem checked2_14 : part14.all (rowCheck 2 graph2) = true := by decide +kernel
private theorem checked2_15 : part15.all (rowCheck 2 graph2) = true := by decide +kernel
private theorem checked2_16 : part16.all (rowCheck 2 graph2) = true := by decide +kernel
private theorem checked2_17 : part17.all (rowCheck 2 graph2) = true := by decide +kernel
private theorem checked2_18 : part18.all (rowCheck 2 graph2) = true := by decide +kernel
private theorem checked2_19 : part19.all (rowCheck 2 graph2) = true := by decide +kernel
private theorem checked2_20 : part20.all (rowCheck 2 graph2) = true := by decide +kernel
private theorem checked2 : rows.all (rowCheck 2 graph2) = true := by
  simp only [rows,List.all_append,checked2_0,checked2_1,checked2_2,checked2_3,checked2_4,checked2_5,checked2_6,checked2_7,checked2_8,checked2_9,checked2_10,checked2_11,checked2_12,checked2_13,checked2_14,checked2_15,checked2_16,checked2_17,checked2_18,checked2_19,checked2_20,Bool.and_self]

private theorem ranks : rows.all (fun r => decide (r.level < 3)) = true := by decide +kernel

theorem triangle_exclusion (C : Color) (hsym : ∀ x y z, C x y z = C y x z)
    (h : CoversAt rows 0 C) : False := by
  have h1 := raise_level checked0 h hsym
  have h2 := raise_level checked1 h1 hsym
  obtain ⟨r,hr,hl,_⟩ := raise_level checked2 h2 hsym 0
  exact (not_lt_of_ge hl) (of_decide_eq_true (List.all_eq_true.mp ranks r hr))

#print axioms triangle_exclusion

end ThreeProblems.FCRegular.Three
