import DDF.Foundations.ModalAndOntology
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Reliable contrasts with a hidden zero point

A candidate predicts a closed interval for each reliable reading, up to
one real translation for the entire experiment. Reliability and interval
widths may vary by candidate. The observer receives no reliability flags.
All readings must be jointly accessible. There is no distribution on errors.
-/

namespace DDF.UnifiedReality.RelativeEvidence

open DDF.Foundations.ModalAndOntology

variable {X I L : Type*}

/-- A common record is a possible record of each of two candidates. -/
def Overlap {R : Type*} (fits : X → R → Prop) (x y : X) : Prop :=
  ∃ r, fits x r ∧ fits y r

def Decodes {R : Type*} (fits : X → R → Prop) (answer : X → L) : Prop :=
  ∃ decode : R → L, ∀ x r, fits x r → decode r = answer x

theorem decodes_iff {R : Type*} [Nonempty L] (fits : X → R → Prop) (answer : X → L) :
    Decodes fits answer ↔ ∀ x y, Overlap fits x y → answer x = answer y := by
  constructor
  · rintro ⟨d, h⟩ x y ⟨r, u, v⟩
    exact (h x r u).symm.trans (h y r v)
  · intro h
    let S := {p : X × R // fits p.1 p.2}
    have stable : ∀ a b : S, a.val.2 = b.val.2 → answer a.val.1 = answer b.val.1 := by
      rintro ⟨⟨x, r⟩, u⟩ ⟨⟨y, t⟩, v⟩ (e : r = t)
      subst t
      exact h x y ⟨r, u, v⟩
    obtain ⟨d, hd⟩ := (factors_through_fun_iff (fun a : S => a.val.2)
      (fun a => answer a.val.1)).mpr stable
    exact ⟨d, fun x r u => hd ⟨⟨x,r⟩,u⟩⟩

noncomputable section

structure Experiment (X I : Type*) where
  signal : X → I → ℝ
  error : X → I → ℝ
  valid : ∀ x i, 0 ≤ error x i

namespace Experiment

variable (E : Experiment X I)

/-- The offset is fixed within a candidate's account of the record. -/
def Fits (x : X) (good : I → Prop) (r : I → ℝ) : Prop :=
  ∃ b : ℝ, ∀ i, good i → |r i - (E.signal x i + b)| ≤ E.error x i

def lower (x y : X) (i : I) :=
  E.signal x i - E.signal y i - (E.error x i + E.error y i)

def upper (x y : X) (i : I) :=
  E.signal x i - E.signal y i + (E.error x i + E.error y i)

/-- Each ordered edge is a strict contradiction between two proposed
offset intervals. Both endpoints must be reliable under both accounts. -/
def Conflict (x y : X) (i j : I) := E.upper x y j < E.lower x y i

/-- Even an infinite panel needs only two jointly trusted entries to
witness a contradiction. Empty common support gives no constraint. -/
theorem common_iff (x y : X) (g h : I → Prop) :
    (∃ r, E.Fits x g r ∧ E.Fits y h r) ↔
      ∀ i j, g i → h i → g j → h j → E.lower x y i ≤ E.upper x y j := by
  classical
  constructor
  · rintro ⟨r, ⟨a, ha⟩, b, hb⟩ i j gi hi gj hj
    unfold lower upper
    linarith [(abs_le.mp (ha i gi)).1, (abs_le.mp (hb i hi)).2,
      (abs_le.mp (ha j gj)).2, (abs_le.mp (hb j hj)).1]
  · intro compatible
    let A := {v : ℝ | ∃ i, g i ∧ h i ∧ v = E.lower x y i}
    have bounds (i : I) (gi : g i) (hi : h i) :
        E.lower x y i ≤ sSup A ∧ sSup A ≤ E.upper x y i := by
      have upperBound : ∀ v ∈ A, v ≤ E.upper x y i := by
        rintro _ ⟨j, gj, hj, rfl⟩
        exact compatible j i gj hj gi hi
      have mem : E.lower x y i ∈ A := ⟨i, gi, hi, rfl⟩
      exact ⟨le_csSup ⟨_, upperBound⟩ mem, csSup_le ⟨_, mem⟩ upperBound⟩
    let r := fun i => if g i then
        if h i then max (E.signal x i - E.error x i) (E.signal y i + sSup A - E.error y i)
        else E.signal x i
      else E.signal y i + sSup A
    refine ⟨r, ⟨0, ?_⟩, sSup A, ?_⟩
    · intro i gi
      by_cases hi : h i
      · have b := (bounds i gi hi).2
        unfold upper at b
        simp only [r, ite_eq_left gi, ite_eq_left hi, add_zero, abs_le, le_sub_iff_add_le,
          sub_le_iff_le_add, max_le_iff]
        exact ⟨le_max_of_le_left (by linarith), by linarith [E.valid x i], by linarith⟩
      · simpa [r, gi, hi] using E.valid x i
    · intro i hi
      by_cases gi : g i
      · have b := (bounds i gi hi).1
        unfold lower at b
        simp only [r, ite_eq_left gi, ite_eq_left hi, abs_le, le_sub_iff_add_le,
          sub_le_iff_le_add, max_le_iff]
        exact ⟨le_max_of_le_right (by linarith), by linarith, by linarith [E.valid y i]⟩
      · simpa [r, gi] using E.valid y i

variable {G : Type*} [DecidableEq G]

/-- Several entries can share one unreliable origin. A failed origin
can emit any readings. Each candidate has its own failure budget. -/
def Reports (origin : I → G) (f : ℕ) (x : X) (r : I → ℝ) :=
  ∃ D : Finset G, D.card ≤ f ∧ E.Fits x (fun i => origin i ∉ D) r

def Covers (origin : I → G) (x y : X) (D : Finset G) :=
  ∀ i j, E.Conflict x y i j → origin i ∈ D ∨ origin j ∈ D

/-- No finiteness assumption on the universe of origins is needed. -/
theorem overlap_iff_cover (origin : I → G) (f : ℕ) (x y : X) :
    Overlap (E.Reports origin f) x y ↔
      ∃ D : Finset G, D.card ≤ 2*f ∧ E.Covers origin x y D := by
  classical
  constructor
  · rintro ⟨r, ⟨A, ha, u⟩, B, hb, v⟩
    refine ⟨A ∪ B, (Finset.card_union_le A B).trans (by omega), ?_⟩
    intro i j edge
    by_contra! miss
    have hi := not_or.mp (mt Finset.mem_union.mpr miss.1)
    have hj := not_or.mp (mt Finset.mem_union.mpr miss.2)
    exact edge.not_ge ((E.common_iff x y _ _).mp ⟨r, u, v⟩ i j hi.1 hi.2 hj.1 hj.2)
  · rintro ⟨D, hd, cover⟩
    obtain ⟨A, sub, size⟩ := Finset.exists_subset_card_eq (min_le_right f D.card)
    let B := D \ A
    have hb : B.card ≤ f := by unfold B; rw [Finset.card_sdiff_of_subset sub]; omega
    have kept (i : I) (a : origin i ∉ A) (b : origin i ∉ B) : origin i ∉ D :=
      fun mem => b (Finset.mem_sdiff.mpr ⟨mem, a⟩)
    obtain ⟨r, u, v⟩ := (E.common_iff x y (fun i => origin i ∉ A)
      (fun i => origin i ∉ B)).mpr (by
        intro i j ai bi aj bj
        exact le_of_not_gt fun edge =>
          (cover i j edge).elim (kept i ai bi) (kept j aj bj))
    exact ⟨r, ⟨A, by omega, u⟩, B, hb, v⟩

/-- Every pair requiring different answers must survive deletion of ANY
two budgets together. A conflict within one origin becomes a loop. -/
theorem recovery_iff [Nonempty L] (origin : I → G) (f : ℕ) (answer : X → L) :
    Decodes (E.Reports origin f) answer ↔
      ∀ x y, answer x ≠ answer y → ∀ D : Finset G, D.card ≤ 2*f →
        ∃ i j, E.Conflict x y i j ∧ origin i ∉ D ∧ origin j ∉ D := by
  classical
  rw [decodes_iff]
  constructor
  · intro h x y ne D hd
    by_contra! none
    apply ne (h x y ((E.overlap_iff_cover origin f x y).mpr ⟨D, hd, ?_⟩))
    intro i j edge
    exact or_iff_not_imp_left.mpr (none i j edge)
  · intro h x y overlap
    by_contra ne
    obtain ⟨D, hd, cover⟩ := (E.overlap_iff_cover origin f x y).mp overlap
    obtain ⟨i, j, edge, hi, hj⟩ := h x y ne D hd
    exact (cover i j edge).elim hi hj

end Experiment
end
end DDF.UnifiedReality.RelativeEvidence
