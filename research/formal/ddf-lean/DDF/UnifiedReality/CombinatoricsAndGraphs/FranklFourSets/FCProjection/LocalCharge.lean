import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.Profiles
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.ChargeCount

/-!
# Half-density from the finite triple configurations

A double edge incident to a cubic vertex leaves one single neighbor.
Following single edges reaches a leaf in at most two steps. A third
step or a double at the wrong point realizes a certified profile.
-/

namespace FCProjection

open Finset

/-- All multiplicities refer to distinct list entries. The residual profiles
in ProfileExclusions exclude every possible completion of these edges. -/
structure ChargeObstructions {α : Type*} (w : α → α → ℕ) : Prop where
  fork : ∀ a b c d, [a,b,c,d].Nodup → w a b=1 → w a c=1 → w a d=1 → False
  touch : ∀ a b c d, [a,b,c,d].Nodup → w a b=2 → w b c=1 → w c d=2 → False
  twoStep : ∀ a b c d e, [a,b,c,d,e].Nodup → w a b=2 → w b c=1 → w c d=1 → w d e=2 → False
  longPath : ∀ a b c d e, [a,b,c,d,e].Nodup → w a b=2 → w b c=1 → w c d=1 → w d e=1 → False
  triangle : ∀ a b c, [a,b,c].Nodup → w a b=2 → w b c=1 → w a c=1 → False
  square : ∀ a b c d, [a,b,c,d].Nodup → w a b=2 → w b c=1 → w c d=1 → w a d=1 → False

section

variable {α : Type*} [Fintype α] [DecidableEq α] (w : α → α → ℕ)

private theorem partialDegree (x : α) (l : List α) (nd : l.Nodup) :
    (l.map (w x)).sum ≤ weightDegree w x := by
  rw [← List.sum_toFinset _ nd]
  exact sum_le_sum_of_subset (subset_univ _)

private theorem another (x a : α) (h : w x a < weightDegree w x) :
    ∃ b, b ≠ a ∧ 0 < w x b := by
  by_contra! hn
  have eq : weightDegree w x = w x a := by
    apply sum_eq_single_of_mem a (mem_univ _)
    intro b _ hba
    simpa using hn b hba
  omega

omit [Fintype α] [DecidableEq α] in
private theorem distinct_weight (diag : ∀ a, w a a = 0) {a b : α}
    (h : 0 < w a b) : a ≠ b := by
  rintro rfl
  rw [diag] at h
  omega

variable (symm : ∀ a b, w a b = w b a) (diag : ∀ a, w a a = 0)
  (unit : ∀ a b, w a b ≤ 2) (cap : ∀ a, weightDegree w a ≤ 3)
  (avoid : ChargeObstructions w)

include diag unit avoid in
private theorem cubic_double (x : α) (hx : weightDegree w x = 3) : ∃ a, w x a = 2 := by
  by_contra! none
  let S := univ.filter fun a => 0 < w x a
  have one (a) (ha : a ∈ S) : w x a = 1 := by
    have pos := (mem_filter.mp ha).2
    have := unit x a
    have := none a
    omega
  have eq : (∑ a ∈ S, w x a) = weightDegree w x := by
    apply sum_subset (filter_subset _ _)
    intro a ha hn
    exact Nat.eq_zero_of_not_pos fun pos => hn (mem_filter.mpr ⟨ha,pos⟩)
  have card : S.card = 3 := by
    have cc : (∑ a ∈ S, w x a) = S.card := by
      calc
        _ = ∑ _a ∈ S, 1 := sum_congr rfl one
        _ = _ := by simp
    omega
  obtain ⟨a,b,c,hab,hac,hbc,e⟩ := card_eq_three.mp card
  have hxa := one a (e ▸ mem_insert_self _ _)
  have hxb := one b (by rw [e]; simp)
  have hxc := one c (by rw [e]; simp)
  have na := distinct_weight w diag (show 0 < w x a by omega)
  have nb := distinct_weight w diag (show 0 < w x b by omega)
  have nc := distinct_weight w diag (show 0 < w x c by omega)
  exact avoid.fork x a b c (by simp_all) hxa hxb hxc

include symm diag cap avoid in
/-- The endpoint of a single edge leaving a doubled pair contains no
further double neighbor. These are exactly the adjacent-double cases. -/
private theorem middle_no_double {x a b : α} (hxa : w x a = 2) (hxb : w x b = 1)
    (hab : a ≠ b) : ∀ c, w b c ≠ 2 := by
  intro c hbc
  have hax := symm a x
  have hbx := symm b x
  have nxa := distinct_weight w diag (show 0 < w x a by omega)
  have nxb := distinct_weight w diag (show 0 < w x b by omega)
  have nbc := distinct_weight w diag (show 0 < w b c by omega)
  have nxc : x ≠ c := by rintro rfl; omega
  have nac : a ≠ c := by
    rintro rfl
    have bounds := partialDegree w a [x,b] (by simp [nxb])
    have := cap a
    have := symm a b
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at bounds
    omega
  exact avoid.touch a x b c (by simp_all; grind) (by omega) hxb hbc

include symm diag unit cap avoid in
theorem cubic_reaches_leaf (x : α) (hx : weightDegree w x = 3) :
    ∃ y, weightDegree w y = 1 ∧ ChargePath w x y := by
  obtain ⟨a,hxa⟩ := cubic_double w diag unit avoid x hx
  obtain ⟨b,hba,hb⟩ := another w x a (by omega)
  have xbudget := partialDegree w x [a,b] (by simp [Ne.symm hba])
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at xbudget
  have hxb : w x b = 1 := by omega
  have nbx : w b x = 1 := (symm b x).trans hxb
  have ax : w a x = 2 := (symm a x).trans hxa
  have nxa := distinct_weight w diag (show 0 < w x a by omega)
  have nxb := distinct_weight w diag hb
  by_cases leaf : weightDegree w b = 1
  · exact ⟨b,leaf,Or.inl hxb⟩
  have nodouble := middle_no_double w symm diag cap avoid hxa hxb (Ne.symm hba)
  have bd : weightDegree w b = 2 := by
    have low := partialDegree w b [x] (by simp)
    simp [nbx] at low
    have high := cap b
    by_contra! ne
    obtain ⟨c,hc⟩ := cubic_double w diag unit avoid b (by omega)
    exact nodouble c hc
  obtain ⟨d,ndx,first⟩ := another w b x (by omega)
  have hd : w b d = 1 := by have := unit b d; have := nodouble d; omega
  have db := (symm d b).trans hd
  have nbd := distinct_weight w diag first
  have nad : a ≠ d := by
    rintro rfl
    exact avoid.triangle a x b (by simp_all; grind) ax hxb ((symm a b).trans hd)
  refine ⟨d,?_,Or.inr ⟨b,hxb,hd,Ne.symm ndx,bd⟩⟩
  by_contra! notleaf
  have low := partialDegree w d [b] (by simp)
  simp [db] at low
  obtain ⟨z,hzb,hz⟩ := another w d b (by omega)
  have ndz := distinct_weight w diag hz
  have nxz : x ≠ z := by
    rintro rfl
    have bound := partialDegree w x [a,b,d] (by simp_all; grind)
    have := symm x d
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at bound
    omega
  have naz : a ≠ z := by
    rintro rfl
    have bound := partialDegree w a [x,d] (by simp [Ne.symm ndx])
    have := cap a
    have da := symm d a
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at bound
    exact avoid.square a x b d (by simp_all; grind) ax hxb hd (by omega)
  have path : [a,x,b,d,z].Nodup := by simp_all; grind
  have max := unit d z
  rcases (show w d z = 1 ∨ w d z = 2 by omega) with one | two
  · exact avoid.longPath a x b d z path ax hxb hd one
  · exact avoid.twoStep a x b d z path ax hxb hd two

include symm diag unit cap avoid in
theorem degree_sum_of_obstructions : (∑ x, weightDegree w x) ≤ 2*Fintype.card α :=
  chargeDegreeBound w symm diag cap (cubic_reaches_leaf w symm diag unit cap avoid)

end


end FCProjection
