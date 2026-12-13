import DDF.UnifiedReality.HingesAndCalibration.RelativeEvidence
import DDF.FrontierDiscovery.GeneralGoodhartMonotonicityAndLumpableEmergence

/-!
# The finest observable coarsening of a proxy

Fix a finite choice set, a proposed score P, a relation describing
possible observations, and an arbitrary family of candidate value
functions. Keep every cut of P across which records separate the two
sides and all values are ordered. Counting those cuts produces a score
that a single decoder can report. It preserves every strict distinction
possible for any such score under the universal Gibbs monotonicity test.
-/

namespace DDF.UnifiedReality.ObservableProxy

open DDF.UnifiedReality.RelativeEvidence
open DDF.FrontierDiscovery.GeneralGoodhartMonotonicityAndLumpableEmergence
open Finset

noncomputable section
variable {X R W : Type*} [Fintype X]
variable (P : X → ℝ) (fits : X → R → Prop) (V : W → X → ℝ)

def Admissible (Q : X → ℝ) : Prop :=
  (∀ i j, P i ≤ P j → Q i ≤ Q j) ∧ Decodes fits Q ∧
    ∀ w π, IsStrictPrior π → Monotone (expectedTrueValue π Q (V w))

def Cut (t : ℝ) : Prop :=
  ∀ i j, P i ≤ t → t < P j → ¬ Overlap fits i j ∧ ∀ w, V w i ≤ V w j

/-- Count each observed score level once, regardless of multiplicity. -/
def below (i : X) : Finset ℝ := by
  classical
  exact (univ.image P).filter (fun t => Cut P fits V t ∧ t < P i)

def rank (i : X) : ℝ := (below P fits V i).card

theorem mem_below (t : ℝ) (i : X) :
    t ∈ below P fits V i ↔ (∃ k, P k = t) ∧ Cut P fits V t ∧ t < P i := by
  classical
  simp [below]

theorem nested {i j : X} (p : P i ≤ P j) : below P fits V i ⊆ below P fits V j := by
  intro t ht
  rw [mem_below] at ht ⊢
  exact ⟨ht.1, ht.2.1, ht.2.2.trans_le p⟩

theorem rank_mono (i j : X) (p : P i ≤ P j) : rank P fits V i ≤ rank P fits V j := by
  unfold rank
  exact_mod_cast card_le_card (nested P fits V p)

/-- A strict comparison comes with one auditable separating level. -/
theorem rank_lt_iff (i j : X) :
    rank P fits V i < rank P fits V j ↔
      ∃ k, P i ≤ P k ∧ P k < P j ∧ Cut P fits V (P k) := by
  classical
  constructor
  · intro lt
    have ns : ¬ below P fits V j ⊆ below P fits V i := by
      intro sub
      apply lt.not_ge
      unfold rank
      exact_mod_cast card_le_card sub
    obtain ⟨t, hj, hi⟩ := not_subset.mp ns
    obtain ⟨⟨k, rfl⟩, cut, small⟩ := (mem_below P fits V _ _).mp hj
    exact ⟨k, le_of_not_gt fun bad => hi ((mem_below P fits V _ _).mpr
      ⟨⟨k, rfl⟩, cut, bad⟩), small, cut⟩
  · rintro ⟨k, a, b, cut⟩
    have proper : below P fits V i ⊂ below P fits V j := by
      refine ⟨nested P fits V (a.trans b.le), ?_⟩
      intro sub
      have mem := sub ((mem_below P fits V (P k) j).mpr ⟨⟨k, rfl⟩, cut, b⟩)
      exact a.not_gt ((mem_below P fits V _ _).mp mem).2.2
    unfold rank
    exact_mod_cast card_lt_card proper

theorem admissible_rank : Admissible P fits V (rank P fits V) := by
  have pair (i j : X) (lt : rank P fits V i < rank P fits V j) :
      ¬ Overlap fits i j ∧ ∀ w, V w i ≤ V w j := by
    obtain ⟨k, a, b, cut⟩ := (rank_lt_iff P fits V i j).mp lt
    exact cut i j a b
  refine ⟨rank_mono P fits V, (decodes_iff _ _).mpr ?_, ?_⟩
  · rintro i j ⟨r, hi, hj⟩
    exact le_antisymm (le_of_not_gt fun lt => (pair j i lt).1 ⟨r, hj, hi⟩)
      (le_of_not_gt fun lt => (pair i j lt).1 ⟨r, hi, hj⟩)
  · intro w
    apply (goodhart_monotone_for_all_priors_iff_proxy_order_consistent _ _).mpr
    exact fun i j lt => (pair i j lt).2 w

/-- Maximality is by refinement, independent of the units used for Q. -/
theorem finest {Q : X → ℝ} (h : Admissible P fits V Q)
    (i j : X) (lt : Q i < Q j) : rank P fits V i < rank P fits V j := by
  classical
  let s := univ.filter fun k => Q k ≤ Q i
  obtain ⟨k, hk, high⟩ := s.exists_max_image P ⟨i, mem_filter.mpr ⟨mem_univ _, le_rfl⟩⟩
  have low : Q k ≤ Q i := (mem_filter.mp hk).2
  have right (b : X) (hb : P k < P b) : Q i < Q b := by
    by_contra! small
    exact hb.not_ge (high b (mem_filter.mpr ⟨mem_univ _, small⟩))
  refine (rank_lt_iff P fits V i j).mpr ⟨k, high i (by simp [s]), ?_, ?_⟩
  · exact lt_of_not_ge fun bad => lt.not_ge ((h.1 j k bad).trans low)
  · intro a b ha hb
    have strict := lt_of_le_of_lt ((h.1 a k ha).trans low) (right b hb)
    refine ⟨fun ov => strict.ne ((decodes_iff _ _).mp h.2.1 a b ov), fun w => ?_⟩
    exact (goodhart_monotone_for_all_priors_iff_proxy_order_consistent _ _).mp
      (h.2.2 w) a b strict

theorem distinguishable_iff (i j : X) :
    (∃ Q, Admissible P fits V Q ∧ Q i < Q j) ↔
      ∃ k, P i ≤ P k ∧ P k < P j ∧ Cut P fits V (P k) := by
  rw [← rank_lt_iff]
  exact ⟨fun ⟨_, h, lt⟩ => finest P fits V h i j lt,
    fun lt => ⟨_, admissible_rank P fits V, lt⟩⟩

omit [Fintype X] in
/-- In the hidden-offset model the decoder condition becomes a condition
on failure sets. A disagreement about value can independently veto a cut. -/
theorem cut_iff_resilient {I G : Type*} [DecidableEq G] (E : Experiment X I)
    (origin : I → G) (f : ℕ) (t : ℝ) :
    Cut P (E.Reports origin f) V t ↔
      ∀ i j, P i ≤ t → t < P j →
        (∀ D : Finset G, D.card ≤ 2*f → ¬ E.Covers origin i j D) ∧
          ∀ w, V w i ≤ V w j := by
  simp [Cut, E.overlap_iff_cover]

end
end DDF.UnifiedReality.ObservableProxy
