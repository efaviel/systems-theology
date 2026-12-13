import FCRectangles.OrbitSort
import FCRectangles.Rules
import FCRectangles.Algebra

/-! A nonnegative integer combination of pair-moment inequalities certifies
a weighted row, with an optional correction at the two boundary masks. -/

namespace ThreeProblems.FCRectangles

open ThreeProblems.FCDual ThreeProblems.FCDual.Residual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

def keyOf (ss : List Switch) : Ref → Nat
  | .one => 0
  | .pair a b => pairKey ss a b

def small (n : Nat) : Ref → Bool
  | .one => true
  | .pair a b => decide (a < 2^n ∧ b < 2^n)

def asAtoms (ss : List Switch) (c : Int) (rs : List Ref) : List Atom :=
  rs.map (fun r => (keyOf ss r,c))

theorem asAtoms_value {n : Nat} {A w : List Nat} (x : Test n A) {ss : List Switch}
    (ok : ∀ s ∈ ss, goodSwitch n A w s = true) (c : Int) (rs : List Ref)
    (legal : ∀ r ∈ rs, small n r = true) :
    eval (value w x) (asAtoms ss c rs) = c * bulk (expected w x) rs := by
  induction rs with
  | nil => simp [asAtoms,eval,bulk]
  | cons a rs ih =>
    have he : value w x (keyOf ss a) = expected w x a := by
      cases a with
      | one => rfl
      | pair a b =>
        obtain ⟨ha,hb⟩ := of_decide_eq_true (legal (.pair a b) (by simp))
        exact value_key x ok ha hb
    specialize ih (fun t h => legal t (by simp [h]))
    simp only [asAtoms,List.map_cons,eval,List.sum_cons,bulk] at ih ⊢
    rw [he,ih,mul_add]

def rowReady (n : Nat) (A : List Nat) (r : Row) : Bool :=
  license n A r && ((sides r).1 ++ (sides r).2).all (small n)

def rowAtoms (ss : List Switch) (r : Row) : List Atom :=
  asAtoms ss (r.amount : Int) (sides r).1 ++ asAtoms ss (-(r.amount : Int)) (sides r).2

theorem rows_value {n : Nat} {A w : List Nat} (x : Test n A) {ss : List Switch}
    (good : ∀ s ∈ ss, goodSwitch n A w s = true) (rs : List Row)
    (ready : ∀ r ∈ rs, rowReady n A r = true) (top : member x (2^n-1) = true) :
    0 ≤ eval (value w x) (rs.flatMap (rowAtoms ss)) := by
  induction rs with
  | nil => simp [eval]
  | cons a rs ih =>
    have ok := Bool.and_eq_true_iff.mp (ready a (by simp))
    have h := row_expect w x a ok.1 top
    have e := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg a.amount)
    have legal := List.all_eq_true.mp ok.2
    rw [List.flatMap_cons,eval_append,rowAtoms,eval_append,asAtoms_value x good _ _ (fun r hr =>
      legal r (List.mem_append_left _ hr)),asAtoms_value x good _ _ (fun r hr =>
      legal r (List.mem_append_right _ hr))]
    specialize ih (fun r h => ready r (by simp [h]))
    linarith

def scaleAtoms (c : Int) (xs : List Atom) : List Atom := xs.map fun t => (t.1,c*t.2)

theorem eval_scale (v : Nat → Int) (c : Int) (xs : List Atom) :
    eval v (scaleAtoms c xs) = c * eval v xs := by
  induction xs with
  | nil => simp [eval,scaleAtoms]
  | cons a xs ih =>
    simp only [eval,scaleAtoms,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,mul_add,mul_assoc]

theorem eval_range (v : Nat → Int) (m : Nat) (t : Nat → Atom) :
    eval v ((List.range m).map t) = ∑ i ∈ Finset.range m, (t i).2 * v (t i).1 := by
  induction m with
  | zero => simp [eval]
  | succ k ih =>
    rw [List.range_succ,List.map_append,eval_append,ih,Finset.sum_range_succ]
    simp [eval]

def targetAtoms (n : Nat) (w : List Nat) (ss : List Switch) (d : Int) : List Atom :=
  ((List.range (2^n)).map fun a => (pairKey ss a a,maskScore n w a)) ++
    [(pairKey ss 0 0,d),(pairKey ss (2^n-1) (2^n-1),-d)]

def corrected {n : Nat} {A : List Nat} (w : List Nat) (d : Int) (x : Test n A) : Int :=
  cost w x + d*(bitPair (member x) 0 0 - bitPair (member x) (2^n-1) (2^n-1))

theorem target_value {n : Nat} {A w : List Nat} (x : Test n A) {ss : List Switch}
    (good : ∀ s ∈ ss, goodSwitch n A w s = true) (d : Int) :
    eval (value w x) (targetAtoms n w ss d) = (Fintype.card (Same w x) : Int)*corrected w d x := by
  have zz : 0 < 2^n := by positivity
  have hh : 2^n-1 < 2^n := Nat.sub_lt zz (by decide)
  rw [targetAtoms,eval_append,eval_range]
  have s : (∑ i ∈ Finset.range (2^n), maskScore n w i * value w x (pairKey ss i i)) =
      (Fintype.card (Same w x) : Int)*cost w x := by
    rw [←moment_cost w x]
    apply Finset.sum_congr rfl
    intro i hi
    rw [value_key x good (Finset.mem_range.mp hi) (Finset.mem_range.mp hi)]
  simp only [s,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    value_key x good zz zz,value_key x good hh hh,(boundary_moments w x).1,(boundary_moments w x).2,
    corrected]
  ring

def geometryOK (n : Nat) (A w : List Nat) (ss : List Switch) : Bool :=
  (A.foldr (· ||| ·) 0 == 2^n-1) && ss.eraseDups.all (goodSwitch n A w)

def dualOK (n : Nat) (A w : List Nat) (ss : List Switch) (d : Int) (scale : Nat) (rs : List Row) : Bool :=
  0 < scale && rs.all (rowReady n A) &&
  cancels (rs.flatMap (rowAtoms ss) ++ scaleAtoms (-(scale : Int)) (targetAtoms n w ss d))

theorem dual_sound {n scale : Nat} {A w : List Nat} {ss : List Switch} {rs : List Row} {d : Int}
    (geom : geometryOK n A w ss = true) (proof : dualOK n A w ss d scale rs = true)
    (x : Test n A) : 0 ≤ corrected w d x := by
  obtain ⟨top,sw⟩ := Bool.and_eq_true_iff.mp geom
  have good (s) (h : s ∈ ss) : goodSwitch n A w s = true :=
    List.all_eq_true.mp sw _ (by simpa using h)
  obtain ⟨⟨hp,ready⟩,cancel⟩ := (Bool.and_eq_true_iff.mp proof).imp_left Bool.and_eq_true_iff.mp
  have hscale : 0 < (scale : Int) := by exact_mod_cast of_decide_eq_true hp
  by_cases ne : x.1.Nonempty
  · have h := rows_value x good rs (List.all_eq_true.mp ready) (top_bit x (beq_iff_eq.mp top) ne)
    have z := cancels_sound (value w x) cancel
    rw [eval_append,eval_scale,target_value x good] at z
    by_contra! neg
    have bad := mul_neg_of_pos_of_neg hscale (mul_neg_of_pos_of_neg (same_card_pos w x) neg)
    linarith
  · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
    have hz : 0 < 2^n := by positivity
    have ht : 2^n-1 < 2^n := Nat.sub_lt hz (by decide)
    simp [corrected,cost,bitPair,member,hz,ht,empty]

theorem dual_forces {n scale : Nat} {A w : List Nat} {ss : List Switch} {rs : List Row}
    (positive : (List.range n).any (fun i => decide (0 < pointWeight w i)) = true)
    (geom : geometryOK n A w ss = true) (cert : dualOK n A w ss 0 scale rs = true) :
    ¬ HasDeficientExtension (maskFamily n A) := by
  obtain ⟨i,hi,hw⟩ := List.any_eq_true.mp positive
  apply forcesOfRows ⟨i,List.mem_range.mp hi,of_decide_eq_true hw⟩
  intro x
  simpa [corrected] using dual_sound geom cert x

#print axioms dual_sound
#print axioms dual_forces

end ThreeProblems.FCRectangles

