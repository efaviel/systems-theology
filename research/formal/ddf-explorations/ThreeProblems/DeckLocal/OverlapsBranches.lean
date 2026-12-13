import DeckLocal.Overlaps
import Mathlib.Order.Preorder.Finite

/-!
# Two overlapping longest chains with independent leaf multiplicities

The two minima are followed by a common chain of length l. Each minimum
also has its own set of incomparable maximal leaves. For every l at least
two, the ordinary (l+3)-deck recognizes the entire order against arbitrary
mates, independently of both numbers of leaves.
-/

namespace DeckLocal.Overlaps.Branches

open Finset

abbrev Vertex (l u v : ℕ) := Fin (l + 2 + u + v)

def branchRel (l u v : ℕ) (x y : Vertex l u v) : Prop :=
  (x.val < y.val ∧ 2 ≤ y.val ∧ y.val < l+2) ∨
  (x.val = 0 ∧ l+2 ≤ y.val ∧ y.val < l+2+u) ∨
  (x.val = 1 ∧ l+2+u ≤ y.val)

instance (l u v : ℕ) : DecidableRel (branchRel l u v) := by
  unfold branchRel
  infer_instance

theorem irrefl (l u v : ℕ) (x : Vertex l u v) : ¬branchRel l u v x x := by
  unfold branchRel
  omega

theorem trans {l u v : ℕ} {x y z : Vertex l u v}
    (hxy : branchRel l u v x y) (hyz : branchRel l u v y z) : branchRel l u v x z := by
  unfold branchRel at *
  omega

def pattern (l : ℕ) (i j : Fin (l+1)) : Bool := decide (i < j)

def anchor (l u v : ℕ) (d : Fin 2) (i : Fin (l+1)) : Vertex l u v :=
  ⟨if i.val = 0 then d.val else i.val+1, by
    have di := d.isLt
    have ii := i.isLt
    split <;> omega⟩

@[simp] theorem anchor_zero (l u v : ℕ) (d : Fin 2) :
    (anchor l u v d 0).val = d.val := by simp [anchor]

@[simp] theorem anchor_succ (l u v : ℕ) (d : Fin 2) (i : Fin l) :
    (anchor l u v d i.succ).val = i.val+2 := by simp [anchor]

theorem anchor_copy (l u v : ℕ) (d : Fin 2) :
    IsCopy (pattern l) (branchRel l u v) (anchor l u v d) := by
  have di := d.isLt
  constructor
  · intro i j eq
    apply Fin.ext
    have e := congrArg Fin.val eq
    change (if i.val = 0 then d.val else i.val+1) =
      (if j.val = 0 then d.val else j.val+1) at e
    split_ifs at e <;> omega
  · intro i j
    apply decide_eq_decide.mpr
    have ii := i.isLt
    have jj := j.isLt
    change branchRel l u v (anchor l u v d i) (anchor l u v d j) ↔ i.val < j.val
    simp only [branchRel,anchor]
    split_ifs <;> omega

private theorem on_path {l u v : ℕ} {x y z : Vertex l u v}
    (hxy : branchRel l u v x y) (hyz : branchRel l u v y z) :
    (2 ≤ y.val ∧ y.val < l+2) ∧ (2 ≤ z.val ∧ z.val < l+2) := by
  unfold branchRel at *
  omega

private theorem is_anchor {l u v : ℕ} (long : 2 ≤ l) {a : Fin (l+1) → Vertex l u v}
    (ha : IsCopy (pattern l) (branchRel l u v) a) : ∃ d, a = anchor l u v d := by
  let p : Fin (l+1) := ⟨1,by omega⟩
  let q : Fin (l+1) := ⟨2,by omega⟩
  have rel (i j : Fin (l+1)) (ij : i < j) : branchRel l u v (a i) (a j) :=
    of_decide_eq_true ((ha.2 i j).trans (decide_eq_true ij))
  have zOne : (0 : Fin (l+1)) < p := by change 0 < 1; decide
  have stem (i : Fin l) : 2 ≤ (a i.succ).val ∧ (a i.succ).val < l+2 := by
    by_cases hi : i.val = 0
    · have zh : (0 : Fin (l+1)) < i.succ := by change 0 < i.val+1; omega
      have hq : i.succ < q := by change i.val + 1 < 2; omega
      exact (on_path (rel _ _ zh) (rel _ _ hq)).1
    · have hp : p < i.succ := by change 1 < i.val+1; omega
      exact (on_path (rel _ _ zOne) (rel _ _ hp)).2
  let f (i : Fin l) : Fin l := ⟨(a i.succ).val-2,by have := stem i; omega⟩
  have mono : StrictMono f := by
    intro i j ij
    have ord := rel i.succ j.succ (Fin.succ_lt_succ_iff.mpr ij)
    have ii := stem i
    have jj := stem j
    change (a i.succ).val-2 < (a j.succ).val-2
    unfold branchRel at ord
    omega
  have tail (i : Fin l) : (a i.succ).val = i.val+2 := by
    have eq := congrArg Fin.val (mono.apply_eq (x := i))
    change (a i.succ).val-2 = i.val at eq
    have := stem i
    omega
  let first : Fin l := ⟨0,by omega⟩
  have av := tail first
  change (a first.succ).val = 2 at av
  have edge := rel 0 first.succ (by change 0 < 0+1; decide)
  have bot : (a 0).val < 2 := by unfold branchRel at edge; omega
  refine ⟨⟨(a 0).val,bot⟩,?_⟩
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · apply Fin.ext
    rw [anchor_zero]
  · apply Fin.ext
    rw [anchor_succ,tail]

theorem exactly_two (l u v : ℕ) (long : 2 ≤ l) :
    copies (pattern l) (branchRel l u v) = {anchor l u v 0,anchor l u v 1} := by
  classical
  ext a
  rw [mem_copies,mem_insert,mem_singleton]
  constructor
  · intro ha
    obtain ⟨d,rfl⟩ := is_anchor long ha
    fin_cases d <;> simp
  · rintro (rfl | rfl) <;> exact anchor_copy _ _ _ _

theorem distinct (l u v : ℕ) : anchor l u v 0 ≠ anchor l u v 1 := by
  intro h
  have eq := congrArg Fin.val (congrFun h 0)
  simp only [anchor_zero] at eq
  exact Nat.zero_ne_one eq

/-- All l positions on the common chain belong to both copies with the same name. -/
theorem common_stem (l u v : ℕ) (i : Fin l) :
    anchor l u v 0 i.succ = anchor l u v 1 i.succ := by
  apply Fin.ext
  simp only [anchor_succ]

private def firstStem (l : ℕ) (long : 2 ≤ l) : Fin (l+1) := ⟨1,by omega⟩

noncomputable def branchRule (l : ℕ) (long : 2 ≤ l)
    (t w : Tag (Fin (l+1))) : Bool := by
  classical
  exact decide ((∃ i, (t i).1 = true ∧ (w i).2.1 = true) ∨
    (∃ i, (w i).1 = true ∧ (t i).2.2 = true) ∨
    ((t 0).1 = false ∧ (t (firstStem l long)).2.2 = true ∧
      (w 0).1 = false ∧ (w (firstStem l long)).2.2 = false ∧ (w 0).2.1 = false))

theorem coherent (l u v : ℕ) (long : 2 ≤ l) :
    Coherent (pattern l) (branchRel l u v) (branchRule l long) := by
  classical
  intro a ha x y
  obtain ⟨d,rfl⟩ := is_anchor long ha
  let a := anchor l u v d
  have a0 : (a 0).val = d.val := anchor_zero _ _ _ _
  have a1 : (a (firstStem l long)).val = 2 := by simp [a,anchor,firstStem]
  have stem (z : Vertex l u v) (hz : 2 ≤ z.val ∧ z.val < l+2) : ∃ i, a i = z := by
    let j : Fin l := ⟨z.val-2,by omega⟩
    refine ⟨j.succ,Fin.ext ?_⟩
    change (anchor l u v d j.succ).val = z.val
    rw [anchor_succ]
    change z.val-2+2 = z.val
    omega
  have di := d.isLt
  apply decide_eq_decide.mpr
  change branchRel l u v x y ↔ (∃ i, decide (a i = x) = true ∧
      decide (branchRel l u v (a i) y) = true) ∨
      (∃ i, decide (a i = y) = true ∧ decide (branchRel l u v x (a i)) = true) ∨
      (decide (a 0 = x) = false ∧ decide (branchRel l u v x (a (firstStem l long))) = true ∧
       decide (a 0 = y) = false ∧ decide (branchRel l u v y (a (firstStem l long))) = false ∧
       decide (branchRel l u v (a 0) y) = false)
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · intro xy
    by_cases hx : ∃ i, a i = x
    · obtain ⟨i,eq⟩ := hx
      exact Or.inl ⟨i,eq,eq ▸ xy⟩
    by_cases hy : ∃ i, a i = y
    · obtain ⟨i,eq⟩ := hy
      exact Or.inr (Or.inl ⟨i,eq,eq ▸ xy⟩)
    apply Or.inr
    apply Or.inr
    have x0 : a 0 ≠ x := fun eq => hx ⟨0,eq⟩
    have y0 : a 0 ≠ y := fun eq => hy ⟨0,eq⟩
    have xs : ¬(2 ≤ x.val ∧ x.val < l+2) := fun hz => hx (stem x hz)
    have ys : ¬(2 ≤ y.val ∧ y.val < l+2) := fun hz => hy (stem y hz)
    simp only [ne_eq,Fin.ext_iff] at x0 y0
    simp only [branchRel,Fin.ext_iff,a0,a1] at xy ⊢
    omega
  · rintro (⟨i,eq,hr⟩ | ⟨i,eq,hr⟩ | hr)
    · simpa only [eq] using hr
    · simpa only [eq] using hr
    · simp only [branchRel,Fin.ext_iff,a0,a1] at hr ⊢
      omega

end DeckLocal.Overlaps.Branches

#print axioms DeckLocal.Overlaps.Branches.exactly_two
#print axioms DeckLocal.Overlaps.Branches.coherent
