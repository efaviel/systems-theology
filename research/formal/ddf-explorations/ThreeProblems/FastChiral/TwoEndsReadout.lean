import FastChiral.TwoEndsArithmetic
import FastChiral.TwoEndsObservations

namespace FastChiral.TwoEnds

noncomputable section
open Finset

private theorem boolNat (b : Bool) : (if b=true then (1:Nat) else 0)=b.toNat := by cases b <;> rfl

private theorem bottomDegree (T : Table) (B : Boundary) (i) : degree (raw T B) (.inl i)=row T B i := by
  simp only [degree,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_option,Fintype.sum_bool]
  cases i <;> simp [edge,raw,touches,bothReach,row,cell,boolNat] <;> omega

private theorem middleDegree (T : Table) (B : Boundary) (m : Middle T) :
    degree (raw T B) (.inr (.inl m))=if m.2.1.isNone then 2 else 1 := by
  rcases m with ⟨a,_|j,t⟩
  · simp [degree,edge,raw,Fintype.sum_sum_type,touches]
  · cases j <;> simp [degree,edge,raw,Fintype.sum_sum_type,touches]

private theorem topDegree (T : Table) (B : Boundary) (j) :
    degree (raw T B) (.inr (.inr j))=0 := by
  simp [degree,edge,raw]

private def population (T : Table) (x y z : Vertex T) : Nat :=
  match x,y,z with
  | .inl i,.inr (.inr _),.inr (.inr _) => bothReach T i
  | _,_,_ => 0

private theorem population_eq (T : Table) (B : Boundary) {x y z : Vertex T} (ne : y≠z) :
    paths (raw T B) x y z=population T x y z := by
  rcases x with i|(m|i) <;> rcases y with j|(m'|j) <;> rcases z with k|(m''|k) <;>
    simp only [paths,Fintype.sum_sum_type,edge,raw,population,ite_false,mul_zero,zero_mul,
      sum_const_zero,zero_add,add_zero]
  cases i <;> cases j <;> cases k <;>
    simp_all [Fintype.sum_sigma,Fintype.sum_option,touches,bothReach] <;> omega

private def jointTerm (T : Table) (B : Boundary) (a b : Nat) (x y z : Vertex T) : Nat :=
  match x,y,z with
  | .inl i,.inr (.inr j),.inr (.inr k) =>
      if j=k then 0 else (bothReach T i)^a*(row T B i)^b
  | _,_,_ => 0

theorem jointRead (T : Table) (B : Boundary) (a b : Nat) (pos : a≠0) :
    joint (raw T B) a b=2*twoSum (fun i => (bothReach T i)^a*(row T B i)^b) := by
  have entry (x y z : Vertex T) : (if y=z then 0 else
      (paths (raw T B) x y z)^a*(degree (raw T B) x)^b) = jointTerm T B a b x y z := by
    by_cases yz : y=z
    · subst z
      rcases x with i|(m|i) <;> rcases y with j|(m'|j) <;> simp [jointTerm]
    · rw [ite_eq_right yz,population_eq T B yz]
      rcases x with i|(m|i) <;> rcases y with j|(m'|j) <;> rcases z with k|(m''|k) <;>
        simp_all [population,jointTerm,bottomDegree,zero_pow pos]
  simp only [joint,entry,Fintype.sum_sum_type,jointTerm,Fintype.sum_bool,sum_const_zero]
  simp [twoSum]
  ring

private def middleStars (T : Table) (k : Nat) :=
  2^k * (T none none + (T (some false) none + T (some true) none)) +
    (T none (some false) + T none (some true)) +
    (T (some false) (some false) + T (some false) (some true) +
      T (some true) (some false) + T (some true) (some true))

theorem starsRead (T : Table) (B : Boundary) (k : Nat) (pos : k≠0) :
    stars (raw T B) k=twoSum (fun i => (row T B i)^k)+middleStars T k := by
  simp [stars,Fintype.sum_sum_type,bottomDegree,middleDegree,topDegree,zero_pow pos,Fintype.sum_sigma,
    Fintype.sum_option,middleStars,twoSum]
  ring

private theorem middleSym {T : Table} (eq : twoSum (bothReach T)=twoSum (bothReach (Function.swap T))) (d : Nat) :
    middleStars T d=middleStars (Function.swap T) d := by
  have ef : T (some false) none + T (some true) none = T none (some false)+T none (some true) := by
    simp only [twoSum,bothReach,Function.swap] at eq
    omega
  simp only [middleStars,Function.swap,ef]
  ring

theorem readout {T : Table} {B : Boundary} (h : Observes 5 (raw T B) (raw (Function.swap T) (Function.swap B))) :
    PairData (bothReach T) (row T B) (bothReach (Function.swap T)) (row (Function.swap T) (Function.swap B)) := by
  have linear := joint_agrees (a:=1) (b:=0) h (by decide)
  have quadratic := joint_agrees (a:=2) (b:=0) h (by decide)
  have mixed := joint_agrees (a:=1) (b:=1) h (by decide)
  simp only [jointRead _ _ _ _ (by decide : 1≠0),pow_one,pow_zero,mul_one] at linear mixed
  simp only [jointRead _ _ _ _ (by decide : 2≠0),pow_zero,mul_one] at quadratic
  have lp := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) linear
  have qp := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) quadratic
  have mx := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) mixed
  have sl := stars_agree (d:=1) h (by decide)
  have sq := stars_agree (d:=2) h (by decide)
  simp only [starsRead _ _ _ (by decide : 1≠0),pow_one,middleSym lp] at sl
  simp only [starsRead _ _ _ (by decide : 2≠0),middleSym lp] at sq
  exact ⟨lp,qp,Nat.add_right_cancel sl,Nat.add_right_cancel sq,mx⟩

#print axioms readout

end
end FastChiral.TwoEnds
