import FCRegular.SeedThreeData

/-! The complete one-round triangle obstruction for the eight-point-seeded cap-three catalogue. -/

namespace ThreeProblems.FCRegular.SeedThree

open ThreeProblems.FCRegular.Triangle

set_option maxHeartbeats 10000000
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
private theorem test11 : part11.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test12 : part12.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test13 : part13.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test14 : part14.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test15 : part15.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test16 : part16.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test17 : part17.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test18 : part18.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test19 : part19.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test20 : part20.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test21 : part21.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test22 : part22.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test23 : part23.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test24 : part24.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test25 : part25.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test26 : part26.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test27 : part27.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test28 : part28.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test29 : part29.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test30 : part30.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test31 : part31.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test32 : part32.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test33 : part33.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test34 : part34.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test35 : part35.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test36 : part36.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test37 : part37.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test38 : part38.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test39 : part39.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test40 : part40.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test41 : part41.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test42 : part42.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test43 : part43.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test44 : part44.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test45 : part45.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test46 : part46.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test47 : part47.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test48 : part48.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test49 : part49.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test50 : part50.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test51 : part51.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test52 : part52.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test53 : part53.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test54 : part54.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test55 : part55.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test56 : part56.all (rowCheck 0 graph) = true := by decide +kernel
private theorem test57 : part57.all (rowCheck 0 graph) = true := by decide +kernel

theorem checks : rows.all (rowCheck 0 graph) = true := by
  simp only [rows,List.all_append,test0,test1,test2,test3,test4,test5,test6,test7,test8,test9,test10,test11,test12,test13,test14,test15,test16,test17,test18,test19,test20,test21,test22,test23,test24,test25,test26,test27,test28,test29,test30,test31,test32,test33,test34,test35,test36,test37,test38,test39,test40,test41,test42,test43,test44,test45,test46,test47,test48,test49,test50,test51,test52,test53,test54,test55,test56,test57,Bool.and_self]

theorem ranks : rows.all (fun r => decide (r.level = 0)) = true := by decide +kernel

theorem seed_triangle_exclusion (C : Color) (hsym : ∀ x y z, C x y z = C y x z)
    (h : CoversAt rows 0 C) : False := by
  obtain ⟨r,hr,hl,_⟩ := raise_level checks h hsym 0
  have hz := of_decide_eq_true (List.all_eq_true.mp ranks r hr)
  omega

#print axioms seed_triangle_exclusion

end ThreeProblems.FCRegular.SeedThree
