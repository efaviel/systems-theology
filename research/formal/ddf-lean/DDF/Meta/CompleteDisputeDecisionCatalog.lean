import DDF.Reality.DisputeResolutionEngine
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.FinEnum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Diagonal
import Mathlib.MeasureTheory.Measure.Count

/-!
# Decisions on a finite catalogue of admissible worlds

A verdict describes which truth values a question attains on the core. A proposed
hinge is exact when both values occur and the hinge predicts the question at every
admissible world. The classifier computes both pieces of information from the
same covering list. The ambient type of worlds can be infinite.
-/

namespace DDF.Meta.CompleteDisputeDecisionCatalog

open DDF.Reality.DisputeResolutionEngine

universe u v

variable {W : Type u} {core core' q h k : W → Prop}

/-- The engine's two-witness semantics. -/
abbrev UnderdeterminedBy (core q : W → Prop) : Prop := Underdetermined core q

/-! ## Restriction, consistency, and uniqueness -/

theorem forcedBy_of_strengthening (restrict : ∀ w, core' w → core w)
    (forced : ForcedBy core q) : ForcedBy core' q :=
  fun w hw => forced w (restrict w hw)

theorem refutedBy_of_strengthening (restrict : ∀ w, core' w → core w)
    (refuted : RefutedBy core q) : RefutedBy core' q :=
  fun w hw => refuted w (restrict w hw)

theorem forcedBy_and_refutedBy_iff :
    ForcedBy core q ∧ RefutedBy core q ↔ ¬ ∃ w, core w := by
  constructor
  · rintro ⟨yes, no⟩ ⟨w, hw⟩
    exact no w hw (yes w hw)
  · intro empty
    exact ⟨fun w hw => (empty ⟨w, hw⟩).elim, fun w hw => (empty ⟨w, hw⟩).elim⟩

/-- Given one exact hinge, agreement with it is necessary and sufficient for any other. -/
theorem exactHinge_iff_agrees_with (known : ExactHinge core q h) :
    ExactHinge core q k ↔ ∀ w, core w → (h w ↔ k w) := by
  refine ⟨exact_hinges_agree known, fun agree => exactHinge_iff.mpr ⟨known.1, ?_⟩⟩
  intro w hw
  exact (agree w hw).symm.trans ((exactHinge_iff.mp known).2 w hw)

/-- Restricting the core preserves an exact hinge precisely when both outcomes survive. -/
theorem exactHinge_restrict_iff (known : ExactHinge core q h)
    (restrict : ∀ w, core' w → core w) :
    ExactHinge core' q h ↔ UnderdeterminedBy core' q := by
  refine ⟨And.left, fun split => exactHinge_iff.mpr ⟨split, ?_⟩⟩
  exact fun w hw => (exactHinge_iff.mp known).2 w (restrict w hw)

/-! ## Simultaneous realizations -/

/-- Every Boolean assignment to the indexed predicates is realized on the core. -/
def RealizesAll {ι : Type v} (core : W → Prop) (p : ι → W → Prop) : Prop :=
  ∀ bits : ι → Bool, ∃ w, core w ∧ ∀ i, p i w ↔ bits i = true

/-- The three predicates realize all eight truth assignments. -/
def MutuallyIndependent (core p₁ p₂ p₃ : W → Prop) : Prop :=
  RealizesAll core ![p₁, p₂, p₃]

section Coordinates

variable {ι : Type v} {p : ι → W → Prop}

/-- Replacing every question by any of its exact hinges preserves joint realization. -/
theorem realizesAll_iff_of_exactHinges {questions : ι → W → Prop}
    (hinges : ∀ i, ExactHinge core (questions i) (p i)) :
    RealizesAll core p ↔ RealizesAll core questions := by
  have agree (i : ι) (w : W) (hw : core w) := (exactHinge_iff.mp (hinges i)).2 w hw
  constructor
  · intro indep bits
    obtain ⟨w, hw, values⟩ := indep bits
    exact ⟨w, hw, fun i => (agree i w hw).symm.trans (values i)⟩
  · intro indep bits
    obtain ⟨w, hw, values⟩ := indep bits
    exact ⟨w, hw, fun i => (agree i w hw).trans (values i)⟩

/-- Fixing every other coordinate still leaves genuine witnesses on both sides of this one. -/
theorem RealizesAll.underdetermined_fiber (indep : RealizesAll core p)
    (i : ι) (bits : ι → Bool) :
    UnderdeterminedBy (fun w => core w ∧ ∀ j, j ≠ i → (p j w ↔ bits j = true)) (p i) := by
  classical
  have realize (b : Bool) : ∃ w, (core w ∧ ∀ j, j ≠ i → (p j w ↔ bits j = true)) ∧
      (p i w ↔ b = true) := by
    obtain ⟨w, hw, values⟩ := indep (Function.update bits i b)
    exact ⟨w, ⟨hw, fun j hj => by simpa [Function.update_of_ne hj] using values j⟩,
      by simpa using values i⟩
  obtain ⟨x, hx, yes⟩ := realize true
  obtain ⟨y, hy, no⟩ := realize false
  exact ⟨⟨x, hx, yes.mpr rfl⟩, ⟨y, hy, fun hyp => Bool.noConfusion (no.mp hyp)⟩⟩

/-- Either polarity of one coordinate is compatible with either polarity of another. -/
theorem RealizesAll.pair_witness (indep : RealizesAll core p) {i j : ι} (hne : i ≠ j)
    (a b : Bool) : ∃ w, core w ∧ (p i w ↔ a = true) ∧ (p j w ↔ b = true) := by
  classical
  obtain ⟨w, hw, values⟩ := indep (fun t => if t = i then a else b)
  exact ⟨w, hw, by simpa using values i, by simpa [hne.symm] using values j⟩

/-- Each ordered pair of distinct coordinates has a counterexample to implication. -/
theorem RealizesAll.no_implication (indep : RealizesAll core p) {i j : ι} (hne : i ≠ j) :
    ¬ ForcedBy core (fun w => p i w → p j w) := by
  obtain ⟨w, hw, yes, no⟩ := indep.pair_witness hne true false
  exact fun law => Bool.noConfusion (no.mp (law w hw (yes.mpr rfl)))

/-- Truth values of the coordinates at a single admissible world. -/
def evaluation (core : W → Prop) (p : ι → W → Prop) [∀ i, DecidablePred (p i)]
    (w : Subtype core) : ι → Bool := fun i => decide (p i w.val)

theorem realizesAll_iff_surjective [∀ i, DecidablePred (p i)] :
    RealizesAll core p ↔ Function.Surjective (evaluation core p) := by
  constructor
  · intro indep bits
    obtain ⟨w, hw, values⟩ := indep bits
    refine ⟨⟨w, hw⟩, funext fun i => ?_⟩
    cases hb : bits i <;> simpa [evaluation, hb] using values i
  · intro onto bits
    obtain ⟨w, hw⟩ := onto bits
    refine ⟨w.val, w.property, fun i => ?_⟩
    cases hb : bits i <;> simpa [evaluation, hb] using congrFun hw i

/-- In the category of types, joint realization is exactly right cancellation by evaluation. -/
theorem realizesAll_iff_epi {J : Type u} (pred : J → W → Prop) [∀ i, DecidablePred (pred i)] :
    RealizesAll core pred ↔ CategoryTheory.Epi (TypeCat.ofHom (evaluation core pred)) :=
  realizesAll_iff_surjective.trans (CategoryTheory.ofHom_epi_iff_surjective _).symm

/-- A finite admissible domain must contain at least one world per assignment. -/
theorem RealizesAll.card_bound [Fintype ι] [Fintype (Subtype core)] (indep : RealizesAll core p) :
    2 ^ Fintype.card ι ≤ Fintype.card (Subtype core) := by
  classical
  simpa using Fintype.card_le_of_surjective _ (realizesAll_iff_surjective.mp indep)

end Coordinates

theorem MutuallyIndependent.no_implication {p₁ p₂ p₃ : W → Prop}
    (indep : MutuallyIndependent core p₁ p₂ p₃) {i j : Fin 3} (hne : i ≠ j) :
    ¬ ForcedBy core (fun w => ![p₁, p₂, p₃] i w → ![p₁, p₂, p₃] j w) :=
  RealizesAll.no_implication indep hne

theorem MutuallyIndependent.eight_le_card [Fintype (Subtype core)] {p₁ p₂ p₃ : W → Prop}
    (indep : MutuallyIndependent core p₁ p₂ p₃) : 8 ≤ Fintype.card (Subtype core) := by
  simpa using RealizesAll.card_bound indep

/-! ## Computing and reflecting the verdict and the hinge test -/

/-- The hinge test concerns one specified candidate. -/
@[ext] structure Decision where
  verdict : Verdict
  hingeExact : Bool
  deriving DecidableEq, Repr

/-- Scan the covering list for the verdict. In the two-sided case, also test agreement
at each admissible entry. Coverage permits duplicates and entries outside the core. -/
def classifyFinite (cat : Catalogue core) (q h : W → Prop)
    [DecidablePred core] [DecidablePred q] [DecidablePred h] : Decision :=
  let v := resolve cat q
  ⟨v, decide (v = .underdetermined) &&
    cat.models.all (fun w => decide (core w → (h w ↔ q w)))⟩

/-- Distinct verdicts have disjoint semantics, including at an empty core. -/
theorem sound_verdict_unique {v v' : Verdict} (hv : v.Sound core q) (hv' : v'.Sound core q) :
    v = v' := by
  cases v <;> cases v' <;> first | rfl | grind [Verdict.Sound, ForcedBy, RefutedBy, Underdetermined]

section Classification

variable (cat : Catalogue core) (q h : W → Prop)
variable [DecidablePred core] [DecidablePred q] [DecidablePred h]

/-- The semantic specification determines the computed verdict in both directions. -/
theorem classifyFinite_verdict_iff (v : Verdict) :
    (classifyFinite cat q h).verdict = v ↔ v.Sound core q := by
  have sound := resolve_correct cat q
  exact ⟨fun eq => eq ▸ sound, sound_verdict_unique sound⟩

theorem classifyFinite_inconsistent_iff :
    (classifyFinite cat q h).verdict = .inconsistent ↔ ¬ ∃ w, core w :=
  classifyFinite_verdict_iff cat q h _

theorem classifyFinite_forced_iff :
    (classifyFinite cat q h).verdict = .forced ↔ (∃ w, core w) ∧ ForcedBy core q :=
  classifyFinite_verdict_iff cat q h _

theorem classifyFinite_refuted_iff :
    (classifyFinite cat q h).verdict = .refuted ↔ (∃ w, core w) ∧ RefutedBy core q :=
  classifyFinite_verdict_iff cat q h _

theorem classifyFinite_underdetermined_iff :
    (classifyFinite cat q h).verdict = .underdetermined ↔ UnderdeterminedBy core q :=
  classifyFinite_verdict_iff cat q h _

/-- A universal assertion also holds at the inconsistent verdict. -/
theorem forcedBy_iff_verdict :
    ForcedBy core q ↔ (classifyFinite cat q h).verdict = .forced ∨
      (classifyFinite cat q h).verdict = .inconsistent := by
  rw [classifyFinite_forced_iff, classifyFinite_inconsistent_iff]
  by_cases existsWorld : ∃ w, core w
  · simp [existsWorld]
  · simp [existsWorld, (forcedBy_and_refutedBy_iff (q := q)).mpr existsWorld |>.1]

theorem refutedBy_iff_verdict :
    RefutedBy core q ↔ (classifyFinite cat q h).verdict = .refuted ∨
      (classifyFinite cat q h).verdict = .inconsistent := by
  rw [classifyFinite_refuted_iff, classifyFinite_inconsistent_iff]
  by_cases existsWorld : ∃ w, core w
  · simp [existsWorld]
  · simp [existsWorld, (forcedBy_and_refutedBy_iff (q := q)).mpr existsWorld |>.2]

theorem classifyFinite_hingeExact_iff :
    (classifyFinite cat q h).hingeExact = true ↔ ExactHinge core q h := by
  rw [exactHinge_iff]
  change (decide ((classifyFinite cat q h).verdict = .underdetermined) &&
    cat.models.all (fun w => decide (core w → (h w ↔ q w)))) = true ↔ _
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    classifyFinite_underdetermined_iff]
  exact and_congr_right fun _ => ⟨fun checked w hw => checked w (cat.covers w hw) hw,
    fun agree w _ => agree w⟩

/-- A negative hinge test on an open question yields an admissible countermodel in the list. -/
theorem classifyFinite_hinge_counterexample
    (split : (classifyFinite cat q h).verdict = .underdetermined) :
    (classifyFinite cat q h).hingeExact = false ↔
      ∃ w ∈ cat.models, core w ∧ ¬ (h w ↔ q w) := by
  have both := (classifyFinite_underdetermined_iff cat q h).mp split
  rw [← Bool.not_eq_true, classifyFinite_hingeExact_iff, exactHinge_iff, and_iff_right both]
  push Not
  exact ⟨fun ⟨w, hw, bad⟩ => ⟨w, cat.covers w hw, hw, bad⟩,
    fun ⟨w, _, hw, bad⟩ => ⟨w, hw, bad⟩⟩

/-- Equality of complete outputs is equivalent to the specification of both fields. -/
theorem classifyFinite_eq_iff (d : Decision) :
    classifyFinite cat q h = d ↔ d.verdict.Sound core q ∧ (d.hingeExact = true ↔ ExactHinge core q h) := by
  constructor
  · rintro rfl
    exact ⟨(classifyFinite_verdict_iff cat q h _).mp rfl, classifyFinite_hingeExact_iff cat q h⟩
  · rintro ⟨sound, exactTest⟩
    apply Decision.ext ((classifyFinite_verdict_iff cat q h _).mpr sound)
    have same := (classifyFinite_hingeExact_iff cat q h).trans exactTest.symm
    cases hx : (classifyFinite cat q h).hingeExact <;> cases hy : d.hingeExact <;>
      simp_all

/-- Reordering, repetition and inadmissible extra entries cannot affect either field. -/
theorem classifyFinite_catalogue_independent (other : Catalogue core) :
    classifyFinite cat q h = classifyFinite other q h :=
  (classifyFinite_eq_iff cat q h _).mpr ((classifyFinite_eq_iff other q h _).mp rfl)

end Classification

/-! ## Counting the supporting and disagreeing worlds -/

/-- Counting measure detects every individual counterexample, even on a space where
singletons need not be measurable. -/
theorem exactHinge_iff_count [MeasurableSpace W] :
    ExactHinge core q h ↔
      MeasureTheory.Measure.count {w | core w ∧ q w} ≠ 0 ∧
      MeasureTheory.Measure.count {w | core w ∧ ¬ q w} ≠ 0 ∧
      MeasureTheory.Measure.count {w | core w ∧ ¬ (h w ↔ q w)} = 0 := by
  rw [exactHinge_iff, MeasureTheory.Measure.count_ne_zero_iff,
    MeasureTheory.Measure.count_ne_zero_iff, MeasureTheory.Measure.count_eq_zero_iff,
    Set.eq_empty_iff_forall_notMem]
  change ((∃ w, core w ∧ q w) ∧ (∃ w, core w ∧ ¬ q w)) ∧
    (∀ w, core w → (h w ↔ q w)) ↔
    (∃ w, core w ∧ q w) ∧ (∃ w, core w ∧ ¬ q w) ∧ ∀ w, ¬ (core w ∧ ¬ (h w ↔ q w))
  grind

/-! ## Three independently damped modes

A world selects the unit-rate modes of a diagonal complex propagator. The other
modes retain unit amplitude. Initial slope and long-time extinction are different
observations of the same scalar evolution.
-/

namespace DampedModes

open Filter DDF.Foundations.DynamicalSystemsAndControl
open scoped Topology

abbrev World := Finset (Fin 3)

def rate (s : World) (i : Fin 3) : ℝ := if i ∈ s then 1 else 0

noncomputable def response (s : World) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun i => (decay 1 (rate s i) t : ℂ)

def Vanishes (i : Fin 3) (s : World) : Prop :=
  Tendsto (fun t => response s t i i) atTop (𝓝 0)

def Falling (i : Fin 3) (s : World) : Prop :=
  deriv (fun t => (response s t i i).re) 0 < 0

theorem vanishes_iff (s : World) (i : Fin 3) : Vanishes i s ↔ i ∈ s := by
  by_cases hi : i ∈ s
  · have limit := (tendsto_decay_atTop 1 (show (0 : ℝ) < 1 by norm_num)).ofReal
    simpa [Vanishes, response, rate, hi] using limit
  · simp [Vanishes, response, rate, hi, decay]

theorem falling_iff (s : World) (i : Fin 3) : Falling i s ↔ i ∈ s := by
  simp only [Falling, response, Matrix.diagonal_apply_eq, Complex.ofReal_re,
    (hasDerivAt_decay 1 (rate s i) 0).deriv, decay_zero]
  by_cases hi : i ∈ s <;> simp [rate, hi]

/-- The analytic questions can be decided by finite membership tests. -/
instance (i : Fin 3) : DecidablePred (Vanishes i) :=
  fun s => decidable_of_iff (i ∈ s) (vanishes_iff s i).symm

instance (i : Fin 3) : DecidablePred (Falling i) :=
  fun s => decidable_of_iff (i ∈ s) (falling_iff s i).symm

theorem vanishing_independent :
    MutuallyIndependent (fun _ => True) (Vanishes 0) (Vanishes 1) (Vanishes 2) := by
  intro bits
  refine ⟨Finset.univ.filter (fun i => bits i = true), trivial, fun i => ?_⟩
  fin_cases i <;> simp [vanishes_iff]

/-- A singleton gives extinction in the selected mode. The empty selection sustains it. -/
theorem extinction_open (i : Fin 3) : UnderdeterminedBy (fun _ => True) (Vanishes i) :=
  ⟨⟨{i}, trivial, (vanishes_iff _ _).mpr (Finset.mem_singleton_self _)⟩,
    ⟨∅, trivial, fun yes => Finset.notMem_empty _ ((vanishes_iff _ _).mp yes)⟩⟩

/-- The initial slope is an exact hinge for eventual extinction precisely in the same mode. -/
theorem slope_exact_iff (i j : Fin 3) :
    ExactHinge (fun _ => True) (Vanishes i) (Falling j) ↔ i = j := by
  constructor
  · intro exactSlope
    have agree := (exactHinge_iff.mp exactSlope).2 {j} trivial
    simpa [vanishes_iff] using agree.mp ((falling_iff _ _).mpr (Finset.mem_singleton_self _))
  · rintro rfl
    exact exactHinge_iff.mpr ⟨extinction_open i,
      fun s _ => (falling_iff s i).trans (vanishes_iff s i).symm⟩

/-- List all subsets of the three indices. The same list covers each restricted core. -/
def catalogue (core : World → Prop) : Catalogue core where
  models := FinEnum.Finset.enum (List.finRange 3)
  covers s _ := (FinEnum.Finset.mem_enum s _).mpr (fun i _ => List.mem_finRange i)

/-- The decision procedure distinguishes every matching slope from the six mismatches. -/
theorem classify_extinction (i j : Fin 3) :
    classifyFinite (catalogue fun _ => True) (Vanishes i) (Falling j) =
      ⟨.underdetermined, decide (i = j)⟩ := by
  apply (classifyFinite_eq_iff ..).mpr
  exact ⟨extinction_open i, by simp [slope_exact_iff]⟩

/-- Tying two distinct switches makes their modes share an exact hinge.
The full selection and the empty selection still give opposite extinction outcomes. -/
theorem classify_tied_modes (i j : Fin 3) :
    classifyFinite (catalogue fun s => i ∈ s ↔ j ∈ s) (Vanishes i) (Falling j) =
      ⟨.underdetermined, true⟩ := by
  have both : UnderdeterminedBy (fun s : World => i ∈ s ↔ j ∈ s) (Vanishes i) := by
    refine ⟨⟨Finset.univ, by simp, ?_⟩, ⟨∅, by simp, ?_⟩⟩ <;> simp [vanishes_iff]
  have hinge := exactHinge_iff.mpr ⟨both, fun s tied =>
    (falling_iff s j).trans (tied.symm.trans (vanishes_iff s i).symm)⟩
  exact (classifyFinite_eq_iff ..).mpr ⟨both, fun _ => hinge, fun _ => rfl⟩

/-- Kernel reduction on three restricted cores gives each remaining verdict.
The candidate agrees with the question on each core, but exactness requires both outcomes. -/
theorem restricted_decisions :
    classifyFinite (catalogue fun s => 0 ∈ s) (Vanishes 0) (Falling 0) = ⟨.forced, false⟩ ∧
    classifyFinite (catalogue fun s => 0 ∉ s) (Vanishes 0) (Falling 0) = ⟨.refuted, false⟩ ∧
    classifyFinite (catalogue fun s => 0 ∈ s ∧ 0 ∉ s) (Vanishes 0) (Falling 0) =
      ⟨.inconsistent, false⟩ := by
  decide

end DampedModes

end DDF.Meta.CompleteDisputeDecisionCatalog
