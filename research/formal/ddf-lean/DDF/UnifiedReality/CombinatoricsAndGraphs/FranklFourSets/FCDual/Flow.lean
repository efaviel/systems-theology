import DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-!
# Soundness of implication flow and missing-root branches

These are general proof rules for the finite search in RootVerifier.cpp.
Their proofs do not import results of the search.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators

variable {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- A stable family omitting a set has no member below it, or a coordinate
uncovered by all the generators and all members below that set. -/
theorem missing_root {G B : Family α} (hb : StableTest G B) {s : Finset α} (hs : s ∉ B) :
    (∀ t ∈ B, ¬t ⊆ s) ∨
    ∃ i ∈ s, ∀ t ∈ G ∪ B, t ⊆ s → i ∉ t := by
  by_cases he : ∃ t ∈ B, t ⊆ s
  · right
    obtain ⟨u, hu, hus⟩ := he
    obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image (B.filter (· ⊆ s)) Finset.card
      ⟨u, Finset.mem_filter.mpr ⟨hu, hus⟩⟩
    obtain ⟨hbv, hvs⟩ := Finset.mem_filter.mp hv
    have hneq : ¬s ⊆ v := fun h => hs (Finset.Subset.antisymm h hvs ▸ hbv)
    obtain ⟨i, hi, hiv⟩ := Finset.not_subset.mp hneq
    refine ⟨i, hi, fun t ht hts hit => hiv ?_⟩
    have hj : v ∪ t ∈ B := by
      rcases Finset.mem_union.mp ht with ht | ht
      · exact hb.2 v hbv t ht
      · exact hb.1 v hbv t ht
    have hcard := hmax (v ∪ t) (Finset.mem_filter.mpr ⟨hj, Finset.union_subset hvs hts⟩)
    have hEq := Finset.eq_of_subset_of_card_le Finset.subset_union_left hcard
    exact hEq.symm ▸ (Finset.mem_union_right v hit)
  · left
    exact fun t ht hts => he ⟨t, ht, hts⟩

/-! ## Branching and flow bounds for arbitrary stable tests -/

/-- A node fixes the sets in `yes` as present and those in `no` as absent. -/
def NodeBound (G yes no : Family α) (w : α → ℝ) : Prop :=
  ∀ B, StableTest G B → yes ⊆ B → Disjoint no B →
    0 ≤ ∑ i, w i * (frequencyRow B i : ℝ)

def rootedInterval (s : Finset α) (i : α) : Family α :=
  s.powerset.filter (i ∈ ·)

omit [Fintype α] in
/-- The whole interval above a missing root must be omitted. -/
theorem interval_disjoint (s : Finset α) (i : α) (B : Family α)
    (h : ∀ t ∈ B, t ⊆ s → i ∉ t) : Disjoint (rootedInterval s i) B := by
  rw [Finset.disjoint_left]
  intro t ht hb
  obtain ⟨hts, hi⟩ := Finset.mem_filter.mp ht
  exact h t hb (Finset.mem_powerset.mp hts) hi

/-- If `s` has an uncovered point, branch on including it or forbidding a
rooted interval. The first disjunct of `missing_root` allows any such point. -/
theorem branch_on_root {G yes no : Family α} {w : α → ℝ} (s : Finset α)
    (eligible : ∃ i ∈ s, ∀ a ∈ G, a ⊆ s → i ∉ a)
    (pos : NodeBound G (insert s yes) no w)
    (neg : ∀ i ∈ s, (∀ a ∈ G, a ⊆ s → i ∉ a) →
      NodeBound G yes (no ∪ rootedInterval s i) w) :
    NodeBound G yes no w := by
  intro B hb hy hn
  by_cases hs : s ∈ B
  · exact pos B hb (Finset.insert_subset hs hy) hn
  · rcases missing_root hb hs with hempty | ⟨i, hi, h⟩
    · obtain ⟨i, hi, ha⟩ := eligible
      apply neg i hi ha B hb hy
      exact Finset.disjoint_union_left.mpr ⟨hn,
        interval_disjoint s i B (fun t ht hts => (hempty t ht hts).elim)⟩
    · apply neg i hi (fun a ha => h a (Finset.mem_union_left _ ha)) B hb hy
      exact Finset.disjoint_union_left.mpr ⟨hn,
        interval_disjoint s i B (fun t ht => h t (Finset.mem_union_right _ ht))⟩

/-- Signed contribution of one set to the weighted row. -/
def share (w : α → ℝ) (s : Finset α) : ℝ :=
  ∑ i, w i * (if i ∈ s then (1 : ℝ) else -1)

theorem share_exchange (w : α → ℝ) (B : Family α) :
    ∑ s ∈ B, share w s = ∑ i, w i * (frequencyRow B i : ℝ) := by
  unfold share
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  change _ = w i * ((∑ s ∈ B, if i ∈ s then (1 : ℤ) else -1 : ℤ) : ℝ)
  rw [← Finset.mul_sum]
  rw [Int.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : i ∈ u <;> simp [h]

/-- Move share against implications, preserving a lower bound for every feasible test. -/
def adjusted (w : α → ℝ) (f : Finset α → Finset α → ℝ) (s : Finset α) : ℝ :=
  share w s + (∑ t, f s t) - ∑ t, f t s

/-- At an undecided set, use the worse of including it and omitting it. -/
def contribution (yes no : Family α) (g : Finset α → ℝ) (s : Finset α) : ℝ :=
  if s ∈ yes then g s else if s ∈ no then 0 else min 0 (g s)

omit [Fintype α] in
private theorem contribution_le {B yes no : Family α} (hy : yes ⊆ B) (hn : Disjoint no B)
    (g : Finset α → ℝ) (s : Finset α) :
    contribution yes no g s ≤ if s ∈ B then g s else 0 := by
  by_cases h : s ∈ B
  · have hn' : s ∉ no := fun hno => Finset.disjoint_left.mp hn hno h
    by_cases h' : s ∈ yes
    · simp [contribution, h, h']
    · simp [contribution, h, h', hn']
  · have hy' : s ∉ yes := fun hyes => h (hy hyes)
    by_cases h' : s ∈ no <;> simp [contribution, h, h', hy']

/-- A flow on implications gives a certified lower bound. Internal flows
cancel and any flow entering the test from its complement improves the bound.
This proves the leaf rule without assuming an optimizer found a maximum. -/
theorem flow_leaf {G yes no : Family α} {w : α → ℝ} (f : Finset α → Finset α → ℝ)
    (hf : ∀ s t, 0 ≤ f s t)
    (arcs : ∀ s t, 0 < f s t → ∃ a ∈ G ∪ yes, t = s ∪ a)
    (bound : 0 ≤ ∑ s, contribution yes no (adjusted w f) s) :
    NodeBound G yes no w := by
  intro B hb hy hn
  have hclosed (s : Finset α) (hs : s ∈ B) (t : Finset α) (h : 0 < f s t) : t ∈ B := by
    obtain ⟨a, ha, rfl⟩ := arcs s t h
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hb.2 s hs a ha
    · exact hb.1 s hs a (hy ha)
  have hout : (∑ s ∈ B, ∑ t, f s t) = ∑ s ∈ B, ∑ t ∈ B, f s t := by
    apply Finset.sum_congr rfl
    intro s hs
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ ht
    exact le_antisymm (le_of_not_gt fun h => ht (hclosed s hs t h)) (hf s t)
  have hflow : (∑ s ∈ B, ∑ t, f s t) ≤ ∑ t ∈ B, ∑ s, f s t := by
    rw [hout, Finset.sum_comm]
    exact Finset.sum_le_sum fun t _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun s _ _ => hf s t)
  have hp := bound.trans (Finset.sum_le_sum (s := Finset.univ)
    (fun s _ => contribution_le hy hn (adjusted w f) s))
  rw [Finset.sum_ite_mem, Finset.univ_inter] at hp
  unfold adjusted at hp
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, share_exchange] at hp
  linarith

theorem certified_nonnegative {G : Family α} {w : α → ℝ}
    (h : NodeBound G ∅ ∅ w) : TestsNonnegative G w :=
  fun B hb => h B hb (Finset.empty_subset _) (by simp)

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual
