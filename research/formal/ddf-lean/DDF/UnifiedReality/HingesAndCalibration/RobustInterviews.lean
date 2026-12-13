import DDF.UnifiedReality.HingesAndCalibration.RelativeEvidence
import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Interviews whose answers share failure sources

The answer alphabet need not be binary. A failed origin may change all its
answers. We ask only for a target label, which may identify several profiles.
An edge joins profiles admitting a common transcript. Its transitive closure
describes what every reliable label must forget, even if the endpoints of
a long path have no common transcript themselves.
-/

namespace DDF.UnifiedReality.RobustInterviews

open DDF.UnifiedReality.RelativeEvidence

variable {X I G A L : Type*} [Fintype I] [DecidableEq G]
variable (answer : X → I → A) (origin : I → G) (f : ℕ)

/-- The two accounts may attribute a transcript to different failed origins. -/
def Reports (x : X) (r : I → A) : Prop :=
  ∃ D : Finset G, D.card ≤ f ∧ ∀ i, origin i ∉ D → r i = answer x i

/-- Count a common origin once even when several of its answers differ. -/
noncomputable def disagreements (x y : X) : Finset G := by
  classical
  exact (Finset.univ.filter fun i => answer x i ≠ answer y i).image origin

theorem mem_disagreements (x y : X) (g : G) :
    g ∈ disagreements answer origin x y ↔
      ∃ i, answer x i ≠ answer y i ∧ origin i = g := by
  classical
  simp [disagreements]

/-- Necessity follows by union. Sufficiency constructs a hybrid transcript. -/
theorem overlap_iff (x y : X) :
    Overlap (Reports answer origin f) x y ↔
      (disagreements answer origin x y).card ≤ 2 * f := by
  classical
  constructor
  · rintro ⟨r, ⟨a, ha, left⟩, b, hb, right⟩
    have sub : disagreements answer origin x y ⊆ a ∪ b := by
      intro g hg
      obtain ⟨i, ne, rfl⟩ := (mem_disagreements answer origin x y g).mp hg
      by_contra h
      rw [Finset.mem_union, not_or] at h
      exact ne ((left i h.1).symm.trans (right i h.2))
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (by omega))
  · intro bound
    let d := disagreements answer origin x y
    obtain ⟨a, sub, size⟩ := Finset.exists_subset_card_eq (min_le_right f d.card)
    have rest : (d \ a).card ≤ f := by
      change d.card ≤ 2 * f at bound
      rw [Finset.card_sdiff_of_subset sub]
      omega
    refine ⟨fun i => if origin i ∈ a then answer y i else answer x i,
      ⟨a, by omega, fun i hi => by simp [hi]⟩, d \ a, rest, ?_⟩
    intro i hi
    by_cases h : origin i ∈ a
    · simp [h]
    · simp only [h, ite_false]
      by_contra ne
      exact hi (Finset.mem_sdiff.mpr
        ⟨(mem_disagreements answer origin x y _).mpr ⟨i, ne, rfl⟩, h⟩)

theorem recovery_iff [Nonempty L] (label : X → L) :
    Decodes (Reports answer origin f) label ↔
      ∀ x y, label x ≠ label y → 2 * f < (disagreements answer origin x y).card := by
  rw [decodes_iff]
  simp only [overlap_iff]
  exact ⟨fun h x y ne => lt_of_not_ge fun le => ne (h x y le),
    fun h x y le => by_contra fun ne => not_lt_of_ge le (h x y ne)⟩

def Adjacent (x y : X) : Prop :=
  (disagreements answer origin x y).card ≤ 2 * f

/-- One exact recoverability criterion for every claim read from the same panel. -/
theorem recovery_iff_constant_on_components [Nonempty L] (label : X → L) :
    Decodes (Reports answer origin f) label ↔
      ∀ x y, Relation.ReflTransGen (Adjacent answer origin f) x y → label x = label y := by
  rw [decodes_iff]
  constructor
  · intro h x y path
    induction path with
    | refl => rfl
    | tail _ edge ih =>
        exact ih.trans (h _ _ ((overlap_iff answer origin f _ _).mpr edge))
  · intro h x y overlap
    exact h x y (.single ((overlap_iff answer origin f x y).mp overlap))

section Adaptive

variable {Q : Type*} [DecidableEq A]
variable (bit : X → Q → A) (label : X → L) (budget : X → ℕ)
  (prior : (I → A) → I → Q) (last : (I → A) → Q) (decode : (I → A) → A → L)

/-- Replay a proposed prefix of replies through a strategy, retaining each
question that would actually be asked along it. The last reply is still open. -/
def errors (r : I → A) (x : X) : Finset I :=
  Finset.univ.filter fun i => r i ≠ bit x (prior r i)

/-- Necessary guarantee for an adaptive strategy. The prefix replay of a
causal strategy asks each question using only the earlier replies. The bound
does not even need that restriction. Budgets can differ at an internal node. -/
def Sound : Prop :=
  ∀ x r a, (errors bit prior r x).card + (if a = bit x (last r) then 0 else 1) ≤ budget x →
    decode r a = label x

/-- A truthful prefix from a candidate with a spare error must already have
eliminated each differently labelled rival. Otherwise answer the last question
truthfully for the rival and charge at most one error to the first candidate. -/
theorem before_last (sound : Sound bit label budget prior last decode)
    (x y : X) (r : I → A) (spare : (errors bit prior r x).card < budget x)
    (ne : label x ≠ label y) :
    budget y < (errors bit prior r y).card := by
  by_contra! few
  have left := sound x r (bit y (last r)) (by split <;> omega)
  have right := sound y r (bit y (last r)) (by simpa using few)
  exact ne (left.symm.trans right)

/-- For disjoint rival differences the costs add before the final question.
If each candidate can still spend one error, k rivals require at least
2k prefix questions, hence at least 2k+1 questions in all. -/
theorem disjoint_rivals_bound [DecidableEq I]
    (sound : Sound bit label budget prior last decode)
    (x : X) (r : I → A) (spare : (errors bit prior r x).card < budget x)
    (rivals : Finset X) (ne : ∀ y ∈ rivals, label x ≠ label y)
    (disjoint : (rivals : Set X).PairwiseDisjoint (errors bit prior r)) :
    ∑ y ∈ rivals, (budget y + 1) ≤ Fintype.card I := by
  calc
    _ ≤ ∑ y ∈ rivals, (errors bit prior r y).card :=
      Finset.sum_le_sum fun y hy =>
        before_last bit label budget prior last decode sound x y r spare (ne y hy)
    _ = (rivals.biUnion (errors bit prior r)).card := (Finset.card_biUnion disjoint).symm
    _ ≤ _ := Finset.card_le_univ _

end Adaptive

end DDF.UnifiedReality.RobustInterviews
