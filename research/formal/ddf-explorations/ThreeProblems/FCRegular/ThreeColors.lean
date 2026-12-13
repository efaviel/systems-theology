import FCRegular.ThreeData
import FCRegular.RootCheck

/-! Verify the rooted color dictionary on every representative. -/

namespace ThreeProblems.FCRegular.Three

open ThreeProblems.FCRegular.Triangle

set_option maxHeartbeats 40000000
set_option maxRecDepth 131072

private theorem roots0 : part0.all (rootCheck encode) = true := by decide +kernel

private theorem roots1 : part1.all (rootCheck encode) = true := by decide +kernel

private theorem roots2 : part2.all (rootCheck encode) = true := by decide +kernel

private theorem roots3 : part3.all (rootCheck encode) = true := by decide +kernel

private theorem roots4 : part4.all (rootCheck encode) = true := by decide +kernel

private theorem roots5 : part5.all (rootCheck encode) = true := by decide +kernel

private theorem roots6 : part6.all (rootCheck encode) = true := by decide +kernel

private theorem roots7 : part7.all (rootCheck encode) = true := by decide +kernel

private theorem roots8 : part8.all (rootCheck encode) = true := by decide +kernel

private theorem roots9 : part9.all (rootCheck encode) = true := by decide +kernel

private theorem roots10 : part10.all (rootCheck encode) = true := by decide +kernel

private theorem roots11 : part11.all (rootCheck encode) = true := by decide +kernel

private theorem roots12 : part12.all (rootCheck encode) = true := by decide +kernel

private theorem roots13 : part13.all (rootCheck encode) = true := by decide +kernel

private theorem roots14 : part14.all (rootCheck encode) = true := by decide +kernel

private theorem roots15 : part15.all (rootCheck encode) = true := by decide +kernel

private theorem roots16 : part16.all (rootCheck encode) = true := by decide +kernel

private theorem roots17 : part17.all (rootCheck encode) = true := by decide +kernel

private theorem roots18 : part18.all (rootCheck encode) = true := by decide +kernel

private theorem roots19 : part19.all (rootCheck encode) = true := by decide +kernel

private theorem roots20 : part20.all (rootCheck encode) = true := by decide +kernel

theorem roots : rows.all (rootCheck encode) = true := by
  simp only [rows,List.all_append,roots0,roots1,roots2,roots3,roots4,roots5,roots6,roots7,roots8,roots9,roots10,roots11,roots12,roots13,roots14,roots15,roots16,roots17,roots18,roots19,roots20,Bool.and_self]

#print axioms roots

end ThreeProblems.FCRegular.Three
