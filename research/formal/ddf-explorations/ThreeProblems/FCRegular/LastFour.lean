import FCRegular.LastFourData

/-! Final cap-four layer, after the first seven independent pruning rounds. -/

namespace ThreeProblems.FCRegular.LastFour

open ThreeProblems.FCRegular.Triangle

set_option maxHeartbeats 7200000
set_option maxRecDepth 131072

private theorem test0 : part0.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test1 : part1.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test2 : part2.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test3 : part3.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test4 : part4.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test5 : part5.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test6 : part6.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test7 : part7.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test8 : part8.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test9 : part9.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test10 : part10.all (rowCheck 0 graph) = true := by decide +kernel

theorem checks : rows.all (rowCheck 0 graph) = true := by
  simp only [rows,List.all_append,test0,test1,test2,test3,test4,test5,test6,test7,test8,test9,test10,Bool.and_self]

theorem ranks : rows.all (fun r => decide (r.level = 0)) = true := by decide +kernel

theorem last_four_exclusion (C : Color) (hsym : ∀ x y z, C x y z = C y x z)
    (h : CoversAt rows 0 C) : False := by
  obtain ⟨r,hr,hl,_⟩ := raise_level checks h hsym 0
  have hrank := of_decide_eq_true (List.all_eq_true.mp ranks r hr)
  omega

#print axioms last_four_exclusion

end ThreeProblems.FCRegular.LastFour
