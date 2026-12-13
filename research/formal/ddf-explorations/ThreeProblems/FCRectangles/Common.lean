import FCRectangles.Certificate
import FCAnchors.Cone

/-! The orbit-averaged form of the common-upper transfer. Its four diagonal
moments allow one term to represent every relabeling of the two inputs. -/

namespace ThreeProblems.FCRectangles

open FCDual FCDual.Residual
open FCAnchors.UnionCone
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def commonAtoms (ss : List Switch) (t : Term) : List Atom :=
  let k : Int := t.k
  let u := t.a ||| t.b
  let entry (i : Nat) (h : Int) : Atom := (pairKey ss i i, h)
  entry u k :: entry t.v k :: entry t.a (-k) :: entry t.b (-k) :: List.nil

theorem common_value {n : Nat} {A w : List Nat} (x : Test n A) {ss : List Switch}
    (geom : ∀ s ∈ ss, goodSwitch n A w s = true) (t : Term) (ok : legal n A t = true) :
    0 ≤ eval (value w x) (commonAtoms ss t) := by
  obtain ⟨ha,hb,hu,hv,_⟩ := of_decide_eq_true ok
  have each (z : Same w x) : 0 ≤ (t.k : Int) * (bitPair (member z.1) (t.a ||| t.b) (t.a ||| t.b) +
      bitPair (member z.1) t.v t.v - bitPair (member z.1) t.a t.a - bitPair (member z.1) t.b t.b) := by
    have h := atom_nonnegative z.1 t ok
    rw [atom_sum z.1 t ha hb hu hv] at h
    simpa only [bitPair,member,ha,hb,hu,hv,ite_true,Bool.and_self,decide_eq_true_eq,bit] using h
  have h := Finset.sum_nonneg (s := Finset.univ) (fun z _ => each z)
  simp only [commonAtoms,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    value_key x geom hu hu,value_key x geom hv hv,value_key x geom ha ha,value_key x geom hb hb,moment]
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at h
  linarith

def commonOK (n : Nat) (A w : List Nat) (ss : List Switch) (scale : Nat) (ts : List Term) : Bool :=
  0 < scale && ts.all (legal n A) &&
    cancels (ts.flatMap (commonAtoms ss) ++ scaleAtoms (-(scale : Int)) (targetAtoms n w ss 0))

theorem common_forces {n scale : Nat} {A w : List Nat} {ss : List Switch} {ts : List Term}
    (weight : (List.range n).any (fun i => decide (0 < pointWeight w i)) = true)
    (geometry : geometryOK n A w ss = true) (certificate : commonOK n A w ss scale ts = true) :
    ¬HasDeficientExtension (maskFamily n A) := by
  obtain ⟨i,hi,hw⟩ := List.any_eq_true.mp weight
  apply forcesOfRows ⟨i,List.mem_range.mp hi,of_decide_eq_true hw⟩
  intro x
  have good (s) (h : s ∈ ss) : goodSwitch n A w s = true :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp geometry).2 _ (by simpa using h)
  obtain ⟨⟨hp,ready⟩,cancel⟩ := (Bool.and_eq_true_iff.mp certificate).imp_left Bool.and_eq_true_iff.mp
  have sum (l : List Term) (ok : ∀ t ∈ l, legal n A t = true) :
      0 ≤ eval (value w x) (l.flatMap (commonAtoms ss)) := by
    induction l with
    | nil => simp [eval]
    | cons t l ih =>
      rw [List.flatMap_cons,eval_append]
      exact add_nonneg (common_value x good t (ok t (by simp))) (ih (fun z hz => ok z (by simp [hz])))
  have h := sum ts (List.all_eq_true.mp ready)
  have z := cancels_sound (value w x) cancel
  rw [eval_append,eval_scale,target_value x good] at z
  simp only [corrected,zero_mul,add_zero] at z
  have positive : 0 < (scale : Int) := by exact_mod_cast of_decide_eq_true hp
  by_contra! bad
  have neg := mul_neg_of_pos_of_neg positive (mul_neg_of_pos_of_neg (same_card_pos w x) bad)
  linarith

#print axioms common_forces

end ThreeProblems.FCRectangles

