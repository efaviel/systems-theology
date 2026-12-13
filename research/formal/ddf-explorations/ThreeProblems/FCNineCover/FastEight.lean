import FCNineCover.DegreeLane

/-! Degrees of a projected eight-point row in one packed sum. -/

namespace ThreeProblems.FCNineCover.Double

def fastDegree8 (A : List Nat) : Nat := decodeDegrees (A.map degreeCol).sum - 1

theorem fastDegree8_eq (A : List Nat) (small : ∀ a∈A, a<256) (len : A.length≤16) :
    fastDegree8 A = degreeCode 8 A := by
  rw [fastDegree8,decode_degrees A (fun a ha => (small a ha).trans (by decide)) len]
  have high : (A.map (fun (a : Nat) => if a.testBit 8 then (1 : Nat) else 0)).sum=0 := by
    apply List.sum_eq_zero_iff_forall_eq_nat.mpr
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    simp [Nat.testBit_lt_two_pow (x:=a) (i:=8) (small a ha)]
  unfold degreeCode
  simp only [Fin.sum_ofFn]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last,high,pow_zero,Nat.add_sub_cancel]

end ThreeProblems.FCNineCover.Double

