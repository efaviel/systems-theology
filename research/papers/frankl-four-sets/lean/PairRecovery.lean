import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Nonnegative real weights on the four-sets of a finite labelled ground.
    No union closure or extremality is assumed. -/

namespace Paper7Threshold.Pairs

abbrev Labels (n : ℕ) := Finset (Fin n)
abbrev Blocks (n : ℕ) := Finset (Labels n)
abbrev Weight (n : ℕ) := Labels n → ℝ
variable {n : ℕ} {w v : Weight n} {G : Blocks n}

noncomputable section
set_option maxHeartbeats 1200000

def Valid (w : Weight n) := ∀ s, 0 ≤ w s ∧ (w s ≠ 0 → s.card = 4)
def Inside (w : Weight n) (G : Blocks n) := ∀ s, w s ≠ 0 → s ∈ G
def degree (w : Weight n) (x : Fin n) := ∑ s, if x ∈ s then w s else 0
def pair (w : Weight n) (x y : Fin n) := ∑ s, if x ∈ s ∧ y ∈ s then w s else 0
def Same (w v : Weight n) := ∀ x y, x ≠ y → pair w x y = pair v x y
def Recovers (G : Blocks n) :=
  ∀ w v : Weight n, Valid w → Valid v → Inside w G → Same w v → w = v

theorem rows (hw : Valid w) (x : Fin n) :
    ∑ y ∈ Finset.univ.erase x, pair w x y = 3 * degree w x := by
  unfold pair degree
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro s _
  by_cases h : w s = 0
  · simp [h]
  by_cases hx : x ∈ s
  · have key : ((Finset.univ.erase x).filter fun y => y ∈ s) = s.erase x := by
      ext y
      simp [Finset.mem_erase]
    simp only [hx,true_and,↓reduceIte]
    rw [← Finset.sum_filter, key, Finset.sum_const,Finset.card_erase_of_mem hx,(hw s).2 h]
    norm_num
  · simp [hx]

theorem degrees (hw : Valid w) : ∑ x, degree w x = 4 * ∑ s, w s := by
  unfold degree
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro s _
  by_cases h : w s = 0
  · simp [h]
  rw [← Finset.sum_filter, Finset.sum_const]
  simp [(hw s).2 h]

theorem degreeEq (hw : Valid w) (hv : Valid v) (same : Same w v) (x : Fin n) :
    degree w x = degree v x := by
  have h : 3 * degree w x = 3 * degree v x := by
    rw [←rows hw,←rows hv]
    exact Finset.sum_congr rfl fun y hy => same x y (Finset.mem_erase.mp hy).1.symm
  linarith

theorem totalEq (hw : Valid w) (hv : Valid v) (same : Same w v) :
    ∑ s, w s = ∑ s, v s := by
  have h : 4 * ∑ s, w s = 4 * ∑ s, v s := by
    rw [←degrees hw,←degrees hv]
    exact Finset.sum_congr rfl fun x _ => degreeEq hw hv same x
  linarith

/-- Equality in the inclusion bound forces the support to respect it. -/
theorem forced (hv : Valid v) {x a : Fin n} (eq : degree v x = pair v x a)
    {s : Labels n} (pos : v s ≠ 0) (hx : x ∈ s) : a ∈ s := by
  by_contra no
  have strict : pair v x a < degree v x := by
    unfold pair degree
    apply Finset.sum_lt_sum
    · intro u _
      have h := (hv u).1
      by_cases k : x ∈ u <;> by_cases j : a ∈ u <;> simp [k,j,h]
    · exact ⟨s,Finset.mem_univ _,by
        simp only [hx,no,true_and,↓reduceIte]
        exact lt_of_le_of_ne (hv s).1 pos.symm⟩
  exact (ne_of_lt strict) eq.symm

def Star (w : Weight n) (x : Fin n) (T : Labels n) :=
  ∀ s, w s ≠ 0 → x ∈ s → T ⊆ s

theorem starForced (hw : Valid w) (hv : Valid v) (same : Same w v)
    {x : Fin n} {T : Labels n} (star : Star w x T) : Star v x T := by
  intro s pos hx a ha
  by_cases e : x = a
  · exact e ▸ hx
  apply forced hv _ pos hx
  rw [←degreeEq hw hv same,←same x a e]
  unfold degree pair
  refine Finset.sum_congr rfl ?_
  intro u _
  by_cases nz : w u = 0
  · simp [nz]
  by_cases h : x ∈ u
  · simp [h,star u nz h ha]
  · simp [h]

theorem readPair (hw : Valid w) {x y : Fin n} {T : Labels n}
    (star : Star w x T) (hx : x ∈ T) (c : T.card = 3) (hy : y ∉ T) :
    pair w x y = w (insert y T) := by
  unfold pair
  rw [Finset.sum_eq_single_of_mem (insert y T) (Finset.mem_univ _)]
  · simp [hx]
  · intro s _ neq
    by_cases h : x ∈ s ∧ y ∈ s
    · rw [ite_eq_left h]
      by_contra nz
      have sub := Finset.insert_subset h.2 (star s nz h.1)
      have eq := Finset.eq_of_subset_of_card_le sub (by
        rw [(hw s).2 nz,Finset.card_insert_of_notMem hy,c])
      exact neq eq.symm
    · simp [h]

theorem starEq (hw : Valid w) (hv : Valid v) (same : Same w v)
    {x : Fin n} {T : Labels n} (star : Star w x T) (hx : x ∈ T) (c : T.card = 3)
    (s : Labels n) (hit : x ∈ s) : w s = v s := by
  have other := starForced hw hv same star
  by_cases p : w s ≠ 0 ∨ v s ≠ 0
  · obtain ⟨sub,size⟩ : T ⊆ s ∧ s.card = 4 := by
      rcases p with h|h
      · exact ⟨star s h hit,(hw s).2 h⟩
      · exact ⟨other s h hit,(hv s).2 h⟩
    have ex : ∃ y ∈ s, y ∉ T := by
      by_contra! no
      have := Finset.card_le_card (show s ⊆ T from fun i hi => no i hi)
      omega
    obtain ⟨y,hy,ny⟩ := ex
    have eq := Finset.eq_of_subset_of_card_le (Finset.insert_subset hy sub)
      (by rw [size,Finset.card_insert_of_notMem ny,c])
    rw [←eq,←readPair hw star hx c ny,←readPair hv other hx c ny]
    exact same x y (fun e => ny (e ▸ hx))
  · push Not at p
    rw [p.1,p.2]

def drop (x : Fin n) (w : Weight n) : Weight n := fun s => if x ∈ s then 0 else w s

theorem dropValid (hw : Valid w) (x : Fin n) : Valid (drop x w) := by
  intro s
  unfold drop
  split
  · simp
  · exact hw s

theorem dropSame (same : Same w v) {x : Fin n} (hit : ∀ s, x ∈ s → w s = v s) :
    Same (drop x w) (drop x v) := by
  intro a b ne
  apply sub_eq_zero.mp
  apply Eq.trans _ (sub_eq_zero.mpr (same a b ne))
  unfold pair
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro s _
  by_cases hx : x ∈ s
  · simp [drop,hx,hit s hx]
  · simp [drop,hx]

theorem peel {x : Fin n} {T : Labels n} {H : Blocks n} (hx : x ∈ T) (c : T.card = 3)
    (front : ∀ s ∈ G, x ∈ s → T ⊆ s) (tail : ∀ s ∈ G, x ∉ s → s ∈ H)
    (recH : Recovers H) : Recovers G := by
  intro w v hw hv sub same
  have star : Star w x T := fun s nz => front s (sub s nz)
  have hit := starEq hw hv same star hx c
  have kept : Inside (drop x w) H := by
    intro s nz
    by_cases h : x ∈ s
    · simp [drop,h] at nz
    exact tail s (sub s (by simpa [drop,h] using nz)) h
  have eq := recH _ _ (dropValid hw x) (dropValid hv x) kept (dropSame same hit)
  funext s
  by_cases hs : x ∈ s
  · exact hit s hs
  · simpa [drop,hs] using congrFun eq s

#print axioms degreeEq
#print axioms totalEq
#print axioms starEq
#print axioms peel

end
end Paper7Threshold.Pairs
