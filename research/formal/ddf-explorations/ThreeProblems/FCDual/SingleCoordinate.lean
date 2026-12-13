import FCDual.Flow
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

/-!
# Single-coordinate obstructions for four-uniform families

The minimal stable family containing the full cube away from one point gives
a necessary inequality for Poonen weights. Even all ten such inequalities can
hold strictly on the nineteen-block example. Enlarging these test families
can reverse the sign of a weighted sum.
-/

namespace ThreeProblems.FCDual

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
  (blocks10_19 frankl_fc4_10_ge_20_and_recurrence_lifts)
open scoped BigOperators

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

variable {α : Type} [Fintype α] [DecidableEq α]

/-- All sets omitting the pivot, and those containing a whole generator through it. -/
def canonical (G : Family α) (i : α) : Family α :=
  Finset.univ.filter fun s => i ∉ s ∨ ∃ a ∈ G.filter (i ∈ ·), a ⊆ s

@[simp] theorem mem_canonical (G : Family α) (i : α) (s : Finset α) :
    s ∈ canonical G i ↔ i ∉ s ∨ ∃ a ∈ G, i ∈ a ∧ a ⊆ s := by
  simp [canonical, and_assoc]

theorem stable_canonical (G : Family α) (i : α) : StableTest G (canonical G i) := by
  have join (s t : Finset α) (hs : s ∈ canonical G i) (ht : t ∈ canonical G i) :
      s ∪ t ∈ canonical G i := by
    rw [mem_canonical] at *
    rcases hs with hs | ⟨a, ha, hi, hsub⟩
    · rcases ht with ht | ⟨a, ha, hi, hsub⟩
      · exact .inl (by simp [hs, ht])
      · exact .inr ⟨a, ha, hi, hsub.trans Finset.subset_union_right⟩
    · exact .inr ⟨a, ha, hi, hsub.trans Finset.subset_union_left⟩
  refine ⟨fun s hs t ht => join s t hs ht, fun s hs a ha => join s a hs ?_⟩
  rw [mem_canonical]
  by_cases hi : i ∈ a
  · exact .inr ⟨a, ha, hi, Finset.Subset.refl _⟩
  · exact .inl hi

/-- This is the unique least stable test containing every set omitting the pivot. -/
theorem canonical_least {G B : Family α} (i : α) (hb : StableTest G B)
    (base : ∀ s : Finset α, i ∉ s → s ∈ B) : canonical G i ⊆ B := by
  intro s hs
  rcases (mem_canonical _ _ _).mp hs with hi | ⟨a, ha, hi, hsub⟩
  · exact base s hi
  · have h := hb.2 (s \ a) (base _ (by simp [hi])) a ha
    rwa [Finset.sdiff_union_of_subset hsub] at h

/-- Decode simultaneous pivot constraints, with an upward family handling sets
that contain no member of the test. -/
def simultaneous (H U : Family α) : Family α :=
  U.filter fun s => ∀ i, s ∈ canonical H i

def Upward (U : Family α) : Prop :=
  ∀ s ∈ U, ∀ t : Finset α, s ⊆ t → t ∈ U

/-- The intersection description is exact even when the test omits the empty set. -/
theorem stable_iff_simultaneous (G B : Family α) :
    StableTest G B ↔ ∃ H U, G ⊆ H ∧ Upward U ∧ B = simultaneous H U := by
  constructor
  · intro hb
    let U := (Finset.univ : Family α).filter fun s => ∃ t ∈ B, t ⊆ s
    refine ⟨G ∪ B, U, Finset.subset_union_left, ?_, ?_⟩
    · intro s hs u hsu
      obtain ⟨t, ht, hts⟩ := (Finset.mem_filter.mp hs).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht, hts.trans hsu⟩
    · ext s
      constructor
      · intro hs
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, s, hs, Finset.Subset.refl _⟩, ?_⟩
        intro i
        rw [mem_canonical]
        by_cases hi : i ∈ s
        · exact .inr ⟨s, Finset.mem_union_right _ hs, hi, Finset.Subset.refl _⟩
        · exact .inl hi
      · intro hs
        obtain ⟨hu, hh⟩ := Finset.mem_filter.mp hs
        obtain ⟨t, ht, hts⟩ := (Finset.mem_filter.mp hu).2
        by_contra hn
        rcases missing_root hb hn with he | ⟨i, hi, hk⟩
        · exact he t ht hts
        · rcases (mem_canonical _ _ _).mp (hh i) with hi' | ⟨a, ha, hia, has⟩
          · exact hi' hi
          · exact hk a ha has hia
  · rintro ⟨H, U, hg, hu, rfl⟩
    constructor
    · intro s hs t ht
      obtain ⟨hsu, hs'⟩ := Finset.mem_filter.mp hs
      have ht' := (Finset.mem_filter.mp ht).2
      exact Finset.mem_filter.mpr ⟨hu s hsu _ Finset.subset_union_left,
        fun i => (stable_canonical H i).1 s (hs' i) t (ht' i)⟩
    · intro s hs t ht
      obtain ⟨hsu, hs'⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hu s hsu _ Finset.subset_union_left,
        fun i => (stable_canonical H i).2 s (hs' i) t (hg ht)⟩

theorem tests_iff_simultaneous (G : Family α) (w : α → ℝ) :
    TestsNonnegative G w ↔
      ∀ H U, G ⊆ H → Upward U → 0 ≤ ∑ i, w i * (frequencyRow (simultaneous H U) i : ℝ) := by
  constructor
  · exact fun hw H U h u => hw _ ((stable_iff_simultaneous _ _).mpr ⟨H, U, h, u, rfl⟩)
  · intro hw B hb
    obtain ⟨H, U, h, u, rfl⟩ := (stable_iff_simultaneous _ _).mp hb
    exact hw H U h u

/-- A small integral weight vector for checking the necessary inequalities. -/
def weights (i : Fin 10) : ℤ :=
  [2, 2, 1, 1, 15, 11, 12, 9, 11, 11][i.val]?.getD 0

def score (i : Fin 10) : ℤ :=
  ∑ j, weights j * frequencyRow (canonical blocks10_19 i) j

def values (i : Fin 10) : ℤ :=
  [2, 2, 193, 193, 72, 776, 179, 233, 180, 180][i.val]?.getD 0

theorem scores : ∀ i, score i = values i := by decide +kernel

/-- All ten minimal tests can hold with strictly positive weights and slack,
although no nonzero nonnegative weight vector works on all stable tests. -/
theorem canonical_relaxation_strict :
    FourUniform blocks10_19 ∧ blocks10_19.card = 19 ∧ PoonenNonFC blocks10_19 ∧
    ∃ w : Fin 10 → ℝ, (∀ j, 0 < w j) ∧
      ∀ i, 0 < ∑ j, w j * (frequencyRow (canonical blocks10_19 i) j : ℝ) := by
  obtain ⟨hc, hu, _, _, _, hn, _⟩ := frankl_fc4_10_ge_20_and_recurrence_lifts
  refine ⟨hu, hc, hn, fun j => (weights j : ℝ), ?_, ?_⟩
  · have h : ∀ j, 0 < weights j := by decide +kernel
    intro j
    change 0 < (weights j : ℝ)
    exact_mod_cast h j
  · intro i
    have hv : ∀ j, 0 < values j := by decide +kernel
    have hs : 0 < score i := by rw [scores]; exact hv i
    unfold score at hs
    have hcast : 0 < ((∑ j, weights j * frequencyRow (canonical blocks10_19 i) j : ℤ) : ℝ) := by
      exact_mod_cast hs
    push_cast at hcast
    exact hcast

#print axioms canonical_relaxation_strict
#print axioms tests_iff_simultaneous

end ThreeProblems.FCDual

