import DDF.Foundations.CausalGraphsAndProvenance
import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.History.HistoricalSystemsEngine
import Mathlib

/-!
# Stratigraphic order, calendar constraints, and recovery

A Harris edge points from an undisturbed lower deposit to an overlying deposit.
Calendar coordinates increase toward the present. A rank certifies the order but
has no calendar units. Dates of artifacts and samples constrain a deposit only
when their association with that deposit licenses the indicated bound.

Calibrated windows below are closed sets of candidate calendar dates. Combining
constraints by intersection makes no assumption about statistical independence
or the probability content of the resulting set.
-/

namespace DDF.History.ArchaeologyChronologyAndStratigraphy

open DDF.Foundations.CausalGraphsAndProvenance
open DDF.Foundations.ProbabilityAndBayesianInference
open Set MeasureTheory ProbabilityTheory

noncomputable section

/-! ## Superposition -/

abbrev HarrisMatrix (Deposit : Type*) := RankedDAG Deposit

/-- A calendar assignment respects every recorded undisturbed contact. -/
def Chronology {Deposit : Type*} (H : HarrisMatrix Deposit) (date : Deposit → ℝ) : Prop :=
  ∀ a b, H.edges a b → date a < date b

section Superposition

variable {Deposit Label : Type*} {H : HarrisMatrix Deposit} {a b : Deposit}

/-- Rank supplies a realization even when the excavation has infinitely many deposits. -/
theorem chronology_exists (H : HarrisMatrix Deposit) : ∃ date, Chronology H date := by
  refine ⟨fun x ↦ (H.rank x : ℝ), fun x y h ↦ ?_⟩
  change (H.rank x : ℝ) < (H.rank y : ℝ)
  exact_mod_cast H.rank_lt x y h

/-- Every positive chain implies strict calendar precedence. No return chain is possible. -/
theorem superposition {date : Deposit → ℝ} (hc : Chronology H date) (path : H.Pos a b) :
    date a < date b ∧ ¬ H.Reach b a := by
  refine ⟨rank_lt_of_transGen date hc path, ?_⟩
  intro back
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp back with eq | reverse
  · subst b
    exact H.acyclic a path
  · exact (H.rank_lt_of_path path).asymm (H.rank_lt_of_path reverse)

/-- A label that identifies two successive deposits cannot carry a compatible date. -/
theorem collision_forbids_label_chronology (label : Deposit → Label) (path : H.Pos a b)
    (same : label a = label b) : ¬ ∃ byLabel : Label → ℝ, Chronology H (byLabel ∘ label) := by
  rintro ⟨byLabel, hc⟩
  have earlier : byLabel (label a) < byLabel (label b) := (superposition hc path).1
  exact (ne_of_lt earlier) (congrArg byLabel same)

end Superposition

/-! ## Dating evidence -/

/-- Inclusive terminus post quem and terminus ante quem. Reversed endpoints retain a conflict. -/
structure DateWindow where
  tpq : ℝ
  taq : ℝ

namespace DateWindow

def dates (w : DateWindow) : Set ℝ := Icc w.tpq w.taq

def intersect (u v : DateWindow) : DateWindow :=
  ⟨max u.tpq v.tpq, min u.taq v.taq⟩

theorem dates_intersect (u v : DateWindow) :
    (u.intersect v).dates = u.dates ∩ v.dates := by
  ext t
  change (max _ _ ≤ t ∧ t ≤ min _ _) ↔ (_ ≤ t ∧ t ≤ _) ∧ (_ ≤ t ∧ t ≤ _)
  rw [max_le_iff, le_min_iff]
  tauto

theorem empty_iff (w : DateWindow) : w.dates = ∅ ↔ w.taq < w.tpq := by
  simp only [dates, Icc_eq_empty_iff, not_le]

/-- Touching bounds locate one date. Crossing them eliminates every date. -/
theorem touching (u v : DateWindow) (hu : u.tpq ≤ u.taq) (hv : v.tpq ≤ v.taq)
    (touch : u.taq = v.tpq) : (u.intersect v).dates = {u.taq} := by
  have h₁ : u.tpq ≤ v.tpq := touch ▸ hu
  have h₂ : u.taq ≤ v.taq := touch.symm ▸ hv
  change Icc (max u.tpq v.tpq) (min u.taq v.taq) = {u.taq}
  rw [max_eq_right h₁, min_eq_left h₂, ← touch, Icc_self]

/-- Feasibility for two strata with a strict path. The extreme endpoints witness sufficiency. -/
theorem ordered_pair_iff (u v : DateWindow) :
    (∃ x ∈ u.dates, ∃ y ∈ v.dates, x < y) ↔
      u.tpq ≤ u.taq ∧ v.tpq ≤ v.taq ∧ u.tpq < v.taq := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨hx.1.trans hx.2, hy.1.trans hy.2, hx.1.trans_lt (hxy.trans_le hy.2)⟩
  · rintro ⟨hu, hv, huv⟩
    exact ⟨_, ⟨le_rfl, hu⟩, _, ⟨hv, le_rfl⟩, huv⟩

variable {ι : Type*}

/-- Compile a nonempty register of interval reports, retaining their extreme bounds. -/
def pooled (s : Finset ι) (hs : s.Nonempty) (w : ι → DateWindow) : DateWindow :=
  ⟨s.sup' hs (fun i ↦ (w i).tpq), s.inf' hs (fun i ↦ (w i).taq)⟩

theorem mem_pooled {s : Finset ι} (hs : s.Nonempty) (w : ι → DateWindow) (t : ℝ) :
    t ∈ (pooled s hs w).dates ↔ ∀ i ∈ s, t ∈ (w i).dates := by
  change (_ ≤ t ∧ t ≤ _) ↔ ∀ i ∈ s, (w i).tpq ≤ t ∧ t ≤ (w i).taq
  dsimp only [pooled]
  rw [Finset.sup'_le_iff, Finset.le_inf'_iff]
  exact ⟨fun ⟨lo, hi⟩ i h ↦ ⟨lo i h, hi i h⟩,
    fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩⟩

/-- In every finite conflict, one report's TAQ precedes another's TPQ.
The two indices may coincide if a report was already inconsistent. -/
theorem pooled_conflict_iff {s : Finset ι} (hs : s.Nonempty) (w : ι → DateWindow) :
    (pooled s hs w).dates = ∅ ↔ ∃ i ∈ s, ∃ j ∈ s, (w i).taq < (w j).tpq := by
  rw [empty_iff]
  change s.inf' hs _ < s.sup' hs _ ↔ _
  constructor
  · intro h
    obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' hs (fun i ↦ (w i).taq)
    obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ (w j).tpq)
    exact ⟨i, hi, j, hj, hmin ▸ hmax ▸ h⟩
  · rintro ⟨i, hi, j, hj, h⟩
    exact (Finset.inf'_le (fun k ↦ (w k).taq) hi).trans_lt
      (h.trans_le (Finset.le_sup' (fun k ↦ (w k).tpq) hj))

end DateWindow

/-! ## Joint feasibility across a finite site -/

/-- A finite site admits a joint chronology exactly when each deposit has a date and
every positive path leaves room between its initial TPQ and its final TAQ.
The construction takes the latest ancestral TPQ and earliest overlying TAQ, including
the deposit itself in both searches. Interpolation by rank separates successive dates
even when several deposits have the same inherited bounds. -/
theorem finite_chronology_iff {Deposit : Type*} [Finite Deposit] (H : HarrisMatrix Deposit)
    (w : Deposit → DateWindow) :
    (∃ date, Chronology H date ∧ ∀ x, date x ∈ (w x).dates) ↔
      (∀ x, (w x).tpq ≤ (w x).taq) ∧
      (∀ a b, H.Pos a b → (w a).tpq < (w b).taq) := by
  constructor
  · rintro ⟨date, hc, valid⟩
    exact ⟨fun x ↦ (valid x).1.trans (valid x).2, fun a b p ↦
      (valid a).1.trans_lt ((superposition hc p).1.trans_le (valid b).2)⟩
  rintro ⟨localBounds, pathBounds⟩
  choose past hp latest using fun x : Deposit ↦
    Set.exists_max_image {a | H.Reach a x} (fun a ↦ (w a).tpq) (Set.toFinite _) ⟨x, .refl⟩
  choose future hf earliest using fun x : Deposit ↦
    Set.exists_min_image {b | H.Reach x b} (fun b ↦ (w b).taq) (Set.toFinite _) ⟨x, .refl⟩
  let lo x := (w (past x)).tpq
  let hi x := (w (future x)).taq
  have bounds (x : Deposit) : lo x ≤ hi x := by
    have p : H.Reach (past x) x := hp x
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp (p.trans (hf x)) with same | strict
    · change (w (past x)).tpq ≤ (w (future x)).taq
      rw [same]
      exact localBounds _
    · exact (pathBounds _ _ strict).le
  let weight (x : Deposit) : ℝ := 1 - 1 / (1 + (H.rank x : ℝ))
  have nonneg (x) : 0 ≤ weight x := by
    apply sub_nonneg.mpr
    exact (div_le_one (by positivity)).mpr (by simp)
  have atMostOne (x) : weight x ≤ 1 := sub_le_self _ (by positivity)
  let date x := (1 - weight x) * lo x + weight x * hi x
  refine ⟨date, ?_, ?_⟩
  · intro a b edge
    have fromPast : H.Reach (past a) a := hp a
    have toFuture : H.Reach b (future b) := hf b
    have hlo : lo a ≤ lo b := latest b _ (fromPast.tail edge)
    have hhi : hi a ≤ hi b := earliest a _ (toFuture.head edge)
    have cross : lo a < hi b :=
      pathBounds _ _ ((Relation.TransGen.tail' fromPast edge).trans_left toFuture)
    have rankLt : (H.rank a : ℝ) < H.rank b := by exact_mod_cast H.rank_lt a b edge
    have denom : 1 + (H.rank a : ℝ) < 1 + (H.rank b : ℝ) := by linarith only [rankLt]
    have grows : weight a < weight b :=
      sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) denom) 1
    calc
      date a ≤ (1 - weight a) * lo a + weight a * hi b :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hhi (nonneg a))
      _ < (1 - weight b) * lo a + weight b * hi b := by
        nlinarith only [mul_pos (sub_pos.mpr grows) (sub_pos.mpr cross)]
      _ ≤ date b := add_le_add (mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr (atMostOne b))) le_rfl
  · intro x
    have width := sub_nonneg.mpr (bounds x)
    have lower : lo x ≤ date x := by
      dsimp only [date]
      nlinarith only [mul_nonneg (nonneg x) width]
    have upper : date x ≤ hi x := by
      dsimp only [date]
      nlinarith only [mul_nonneg (sub_nonneg.mpr (atMostOne x)) width]
    exact ⟨(latest x x (show H.Reach x x from .refl)).trans lower,
      upper.trans (earliest x x (show H.Reach x x from .refl))⟩

/-- An associated artifact supplies a lower bound, a dated seal an upper bound,
and a calibrated sample a two-sided calendar window for the same event. -/
inductive DatingEvidence where
  | artifact (earliest : ℝ)
  | datedSeal (latest : ℝ)
  | radiocarbon (window : DateWindow)

namespace DatingEvidence

def allowed : DatingEvidence → Set ℝ
  | .artifact t => Ici t
  | .datedSeal t => Iic t
  | .radiocarbon v => v.dates

def refine (w : DateWindow) : DatingEvidence → DateWindow
  | .artifact t => ⟨max w.tpq t, w.taq⟩
  | .datedSeal t => ⟨w.tpq, min w.taq t⟩
  | .radiocarbon v => w.intersect v

theorem dates_refine (w : DateWindow) (e : DatingEvidence) :
    (refine w e).dates = w.dates ∩ e.allowed := by
  cases e with
  | artifact t =>
    ext x
    change (max _ _ ≤ x ∧ x ≤ _) ↔ (_ ≤ x ∧ x ≤ _) ∧ _ ≤ x
    rw [max_le_iff]
    tauto
  | datedSeal t =>
    ext x
    change (_ ≤ x ∧ x ≤ min _ _) ↔ (_ ≤ x ∧ x ≤ _) ∧ x ≤ _
    rw [le_min_iff]
    tauto
  | radiocarbon v => exact w.dates_intersect v

/-- The fold accepts exactly the dates that satisfy every observation, including repetitions. -/
theorem mem_refinements (es : List DatingEvidence) (w : DateWindow) (t : ℝ) :
    t ∈ (es.foldl refine w).dates ↔ t ∈ w.dates ∧ ∀ e ∈ es, t ∈ e.allowed := by
  induction es generalizing w with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih, dates_refine]
    simp only [mem_inter_iff, List.forall_mem_cons]
    tauto

/-- Adding constraints in any order can only shrink the feasible set. -/
theorem refinements_antitone (w : DateWindow) {xs ys : List DatingEvidence}
    (h : ∀ e ∈ xs, e ∈ ys) : (ys.foldl refine w).dates ⊆ (xs.foldl refine w).dates := by
  intro t ht
  obtain ⟨hw, hall⟩ := (mem_refinements ys w t).mp ht
  exact (mem_refinements xs w t).mpr ⟨hw, fun e he ↦ hall e (h e he)⟩

end DatingEvidence

/-! ## Two destruction horizons and a later occupation

This is a constructed site. Negative coordinates denote years before the chosen
era. The illustrative windows and footprint areas are inputs to the example.
-/

namespace ModelSite

inductive Deposit where
  | layerA | layerB | laterOccupation
  deriving DecidableEq

open Deposit

instance : Fintype Deposit where
  elems := {layerA, layerB, laterOccupation}
  complete x := by cases x <;> simp

inductive Contact : Deposit → Deposit → Prop where
  | destructions : Contact layerA layerB
  | rebuilding : Contact layerB laterOccupation

def matrix : HarrisMatrix Deposit where
  edges := Contact
  rank
    | layerA => 0
    | layerB => 1
    | laterOccupation => 2
  rank_lt _ _ h := by cases h <;> decide

def window : Deposit → DateWindow
  | layerA => ⟨-1640, -1630⟩
  | layerB => ⟨-1535, -1525⟩
  | laterOccupation => ⟨-1450, -1400⟩

def date : Deposit → ℝ
  | layerA => -1635
  | layerB => -1530
  | laterOccupation => -1425

/-- Footprint in equal area units. -/
def area : Deposit → ℕ
  | layerA => 8
  | layerB => 6
  | laterOccupation => 2

/-- The three midpoint dates jointly realize the dating and superposition evidence. -/
theorem site_realization : Chronology matrix date ∧ (∀ x, date x ∈ (window x).dates) ∧
    matrix.Pos layerA laterOccupation ∧ area laterOccupation < min (area layerA) (area layerB) := by
  refine ⟨?_, ?_, Relation.TransGen.tail (.single Contact.destructions) Contact.rebuilding, by decide⟩
  · intro a b edge
    cases edge <;> norm_num [date]
  · intro x
    cases x <;> norm_num [date, window, DateWindow.dates]

inductive FieldLabel where
  | destruction | occupation
  deriving DecidableEq

def label : Deposit → FieldLabel
  | layerA | layerB => .destruction
  | laterOccupation => .occupation

/-- An unprovenanced observation can come from any deposit bearing its field label. -/
def candidateDates (k : FieldLabel) : Set ℝ :=
  {t | ∃ x, label x = k ∧ t ∈ (window x).dates}

theorem destruction_candidates :
    candidateDates .destruction = (window layerA).dates ∪ (window layerB).dates := by
  ext t
  constructor
  · rintro ⟨x, hx, ht⟩
    cases x with
    | layerA => exact Or.inl ht
    | layerB => exact Or.inr ht
    | laterOccupation => cases hx
  · rintro (ha | hb)
    · exact ⟨layerA, rfl, ha⟩
    · exact ⟨layerB, rfl, hb⟩

/-- Either destruction date is possible from the field label alone. Pooling both
as measurements of one horizon is inconsistent, and the gap between them is real. -/
theorem conflation_countermodel :
    date layerA ∈ candidateDates .destruction ∧ date layerB ∈ candidateDates .destruction ∧
    (-1580 : ℝ) ∉ candidateDates .destruction ∧
    ((window layerA).intersect (window layerB)).dates = ∅ ∧
    ¬ ∃ byLabel : FieldLabel → ℝ, Chronology matrix (byLabel ∘ label) := by
  refine ⟨⟨layerA, rfl, site_realization.2.1 _⟩, ⟨layerB, rfl, site_realization.2.1 _⟩, ?_, ?_, ?_⟩
  · rw [destruction_candidates]
    norm_num [window, DateWindow.dates]
  · rw [DateWindow.empty_iff]
    norm_num [window, DateWindow.intersect]
  · exact collision_forbids_label_chronology label
      (show matrix.Pos layerA layerB from .single Contact.destructions) rfl

/-- Checking the contacts separately can miss a conflict across a chain. The middle
deposit can satisfy either neighbor individually when both outer deposits are pinned
to the same date. -/
theorem adjacent_pairs_do_not_suffice :
    ∃ w : Deposit → DateWindow,
      (∀ a b, matrix.edges a b → ∃ x ∈ (w a).dates, ∃ y ∈ (w b).dates, x < y) ∧
      ¬ ∃ t, Chronology matrix t ∧ ∀ x, t x ∈ (w x).dates := by
  let w : Deposit → DateWindow
    | layerA | laterOccupation => ⟨0, 0⟩
    | layerB => ⟨-1, 1⟩
  refine ⟨w, ?_, ?_⟩
  · intro a b contact
    rw [DateWindow.ordered_pair_iff]
    cases contact <;> norm_num [w]
  · intro joint
    have cross := ((finite_chronology_iff matrix w).mp joint).2 _ _ site_realization.2.2.1
    exact (lt_irrefl (0 : ℝ)) cross

end ModelSite

/-! ## Recovery under incomplete excavation

The sampling unit is one diagnostic target. Under presence, the probability of
its lying in the excavated footprint is `f`. Equating this with the excavated
area fraction requires representative coverage. Sensitivity `d` is conditional
on the target being covered. Recovery is possible only inside the footprint.
-/

section Recovery

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional multiplication yields the detection probability without an independence premise. -/
theorem recovery_probability (μ : Measure Ω) [IsFiniteMeasure μ]
    {covered found : Set Ω} (hc : MeasurableSet covered) (within : found ⊆ covered)
    {f d : ℝ} (coverage : μ.real covered = f) (sensitivity : (μ[found | covered]).toReal = d) :
    μ.real found = f * d := by
  have h := DDF.History.HistoricalSystemsEngine.nested_chain_mass μ
    (fun k => if k = 0 then covered else found) 1
    (fun k hk => by cases k with | zero => simpa using hc | succ => omega)
    (fun k hk => by cases k with | zero => simpa using within | succ => omega)
  simpa [coverage, sensitivity] using h

/-- Exact likelihood of no find under a probability law for a present target. -/
theorem miss_likelihood (μ : Measure Ω) [IsProbabilityMeasure μ]
    {covered found : Set Ω} (hc : MeasurableSet covered) (hr : MeasurableSet found)
    (within : found ⊆ covered) {f d : ℝ} (coverage : μ.real covered = f)
    (sensitivity : (μ[found | covered]).toReal = d) : μ.real foundᶜ = 1 - f * d := by
  rw [probReal_compl_eq_one_sub hr, recovery_probability μ hc within coverage sensitivity]

/-- The unexcavated share is a lower bound, attained by perfect within-footprint recovery. -/
theorem miss_bounds (f d : unitInterval) :
    1 - (f : ℝ) ≤ 1 - (f : ℝ) * d ∧ 1 - (f : ℝ) * d ≤ 1 ∧
    (0 < (f : ℝ) → (1 - (f : ℝ) * d = 1 - f ↔ (d : ℝ) = 1)) := by
  have upper : (f : ℝ) * d ≤ f := mul_le_of_le_one_right f.2.1 d.2.2
  refine ⟨by linarith, by linarith [mul_nonneg f.2.1 d.2.1], ?_⟩
  intro hf
  constructor
  · intro h
    exact (mul_left_cancel₀ hf.ne' (show (f : ℝ) * d = f * 1 by linarith))
  · intro h
    simp [h]

/-- Zero miss likelihood characterizes complete coverage with perfect detection. -/
theorem miss_zero_iff (f d : unitInterval) :
    (1 - (f : ℝ) * d = 0 ↔ (f : ℝ) * d = 1) ∧
    ((f : ℝ) * d = 1 ↔ (f : ℝ) = 1 ∧ (d : ℝ) = 1) := by
  refine ⟨sub_eq_zero.trans eq_comm, ?_⟩
  constructor
  · intro h
    have hf := mul_le_of_le_one_right f.2.1 d.2.2
    have hd := mul_le_of_le_one_left d.2.1 f.2.2
    exact ⟨le_antisymm f.2.2 (h ▸ hf), le_antisymm d.2.2 (h ▸ hd)⟩
  · rintro ⟨hf, hd⟩
    simp [hf, hd]

/-- Posterior presence-to-absence odds after a miss, with positive prior mass on both
hypotheses and no false positives. Coverage and sensitivity are measured under presence. -/
theorem posterior_odds_after_miss (μ : Measure Ω) [IsProbabilityMeasure μ]
    {present covered found : Set Ω} (hp : MeasurableSet present) (hc : MeasurableSet covered)
    (hr : MeasurableSet found) (within : found ⊆ covered) (genuine : found ⊆ present)
    (pp : μ present ≠ 0) (pa : μ presentᶜ ≠ 0) (f d : unitInterval)
    (coverage : μ[|present].real covered = f)
    (sensitivity : (μ[|present][found | covered]).toReal = d) :
    (μ[present | foundᶜ]).toReal / (μ[presentᶜ | foundᶜ]).toReal =
      (μ.real present / μ.real presentᶜ) * (1 - (f : ℝ) * d) := by
  let _ := cond_isProbabilityMeasure pp
  have miss := miss_likelihood μ[|present] hc hr within coverage sensitivity
  have certain : presentᶜ ⊆ foundᶜ := compl_subset_compl.mpr genuine
  have support : μ (presentᶜ ∩ foundᶜ) ≠ 0 := by rwa [inter_eq_left.mpr certain]
  have absentMiss := cond_eq_one_of_subset μ hr.compl certain pa
  rw [conditional_odds_eq_posteriorOdds μ hp hp.compl hr.compl pp support]
  simpa [PosteriorOdds, finiteEventBayesFactor, BayesFactor, absentMiss, measureReal_def] using
    congrArg (fun x ↦ μ.real present / μ.real presentᶜ * x) miss

/-- With partial coverage and positive prior odds, a miss preserves positive odds of presence.
Positive sensitivity and positive coverage make that update strictly unfavorable. -/
theorem partial_coverage_odds (f d : unitInterval) {odds : ℝ} (prior : 0 < odds)
    (partialCoverage : (f : ℝ) < 1) :
    0 < odds * (1 - (f : ℝ) * d) ∧
      (odds * (1 - (f : ℝ) * d) < odds ↔ 0 < (f : ℝ) ∧ 0 < (d : ℝ)) := by
  refine ⟨mul_pos prior ((sub_pos.mpr partialCoverage).trans_le (miss_bounds f d).1), ?_⟩
  calc
    odds * (1 - (f : ℝ) * d) < odds ↔ odds * (1 - (f : ℝ) * d) < odds * 1 := by rw [mul_one]
    _ ↔ 1 - (f : ℝ) * d < 1 := mul_lt_mul_iff_right₀ prior
    _ ↔ 0 < (f : ℝ) * d := by constructor <;> intro h <;> linarith
    _ ↔ 0 < (f : ℝ) ∧ 0 < (d : ℝ) := by
      exact ⟨fun h ↦ ⟨pos_of_mul_pos_left h d.2.1, pos_of_mul_pos_right h f.2.1⟩,
        fun h ↦ mul_pos h.1 h.2⟩

/-- Two explicit Bernoulli draws realize every positive coverage and every sensitivity,
including both endpoints for sensitivity. The first coordinate records coverage.
Recovery requires both draws to succeed. -/
theorem sampling_witness (f d : unitInterval) (hf : 0 < (f : ℝ)) :
    ∃ μ : Measure (Bool × Bool), IsProbabilityMeasure μ ∧
      ∃ covered found : Set (Bool × Bool), MeasurableSet covered ∧ MeasurableSet found ∧
        found ⊆ covered ∧ μ.real covered = f ∧ (μ[found | covered]).toReal = d ∧
        μ.real foundᶜ = 1 - (f : ℝ) * d := by
  let yes : Set Bool := {true}
  have hy : MeasurableSet yes := measurableSet_singleton _
  let coin (p : unitInterval) := bernoulliMeasure true false p
  have heads (p : unitInterval) : (coin p).real yes = p :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p hy rfl (by decide)
  let μ := (coin f).prod (coin d)
  let covered := yes ×ˢ (univ : Set Bool)
  let found := yes ×ˢ yes
  have hc : MeasurableSet covered := hy.prod MeasurableSet.univ
  have hr : MeasurableSet found := hy.prod hy
  have within : found ⊆ covered := fun _ h ↦ ⟨h.1, trivial⟩
  have coverage : μ.real covered = f := by
    simp only [μ, covered, measureReal_prod_prod, heads, probReal_univ, mul_one]
  have joint : μ.real found = (f : ℝ) * d := by simp [μ, found, heads]
  have chain := recovery_probability μ hc within coverage rfl
  have sensitivity : (μ[found | covered]).toReal = d :=
    mul_left_cancel₀ hf.ne' (chain.symm.trans joint)
  exact ⟨μ, inferInstance, covered, found, hc, hr, within, coverage, sensitivity,
    miss_likelihood μ hc hr within coverage sensitivity⟩

end Recovery

end

end DDF.History.ArchaeologyChronologyAndStratigraphy
