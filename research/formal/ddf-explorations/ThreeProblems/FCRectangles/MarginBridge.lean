import FCRectangles.Certificate
import FCStructure.CommonSlice

namespace ThreeProblems.FCRectangles

open FCDual FCDual.Residual FCStructure.CommonLift
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem terminal_of_correction {n : Nat} {A w : List Nat}
    (checked : ∀ x : Test n A, 0 ≤ corrected w 1 x)
    (D : Family (Fin n)) (stable : StableTest (maskFamily n A) D) :
    (if Finset.univ ∈ D then (1 : Int) else 0) - (if ∅ ∈ D then 1 else 0) ≤
      score (fun i : Fin n => pointWeight w i.val) D := by
  let x : Test n A := ⟨D,stable⟩
  have h := checked x
  have bot : maskSet n 0 = ∅ := by ext; simp
  have top : maskSet n (2^n-1) = Finset.univ := by
    ext i
    simp [Nat.testBit_two_pow_sub_one,i.isLt]
  have hz : 0 < 2^n := by positivity
  have ht : 2^n-1 < 2^n := Nat.sub_lt hz (by decide)
  have row : cost w x = score (fun i : Fin n => pointWeight w i.val) D := rfl
  simp only [corrected,row,bitPair,Bool.and_self,member,hz,ht,ite_true,decide_eq_true_eq,
    bot,top,one_mul] at h
  change 0 ≤ score (fun i : Fin n => pointWeight w i.val) D + ((if ∅ ∈ D then (1:Int) else 0) -
    (if Finset.univ ∈ D then 1 else 0)) at h
  omega

theorem rootPoint_of_correction {n : Nat} {A w : List Nat}
    (span : ∀ i, ∃ E ∈ maskFamily n A, i ∈ E)
    (checked : ∀ x : Test n A, 0 ≤ corrected w 1 x) :
    RootPoint (maskFamily n A) (fun i : Fin n => pointWeight w i.val) :=
  rootPoint_of_top_bottom span (terminal_of_correction checked)

end ThreeProblems.FCRectangles

