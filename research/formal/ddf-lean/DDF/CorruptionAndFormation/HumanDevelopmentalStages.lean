import DDF.Reality.HumanBecomingAndDevelopment
import DDF.Foundations.DynamicalSystemsAndControl
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Development across the lifespan

A visit records a chronological phase, a history of responsive care and five graded
capacities. Age and acquired capacities have different clocks. A calendar specifies
when phases begin. Effective care accumulates across visits, with greater uptake
per unit in a sensitive period. Each successive capacity needs more accumulated
support before its own response begins.

The thresholds and response law specify a model in dimensionless units. Standing
uses a separate scale of dignity and a set of basic claims to protection. The
standing theorem states its normative calibration explicitly.
-/

namespace DDF.CorruptionAndFormation.HumanDevelopmentalStages

open DDF.Reality.HumanBecomingAndDevelopment
open DDF.Foundations.DynamicalSystemsAndControl
open Filter
open scoped BigOperators NNReal Topology

noncomputable section

/-! ## Chronology and accumulated support -/

/-- Phase indices refer to dates in a person's own calendar. -/
abbrev Phase := Fin 5

namespace Phase

def Infancy : Phase := 0
def Childhood : Phase := 1
def Adolescence : Phase := 2
def Adulthood : Phase := 3
def LateLife : Phase := 4

end Phase

structure Calendar where
  onset : Phase → ℕ
  first : onset Phase.Infancy = 0
  ordered : StrictMono onset

/-- The last phase whose onset has been observed by visit `t`. -/
def Calendar.phaseAt (cal : Calendar) (t : ℕ) : Phase :=
  (Finset.univ.filter fun p => cal.onset p ≤ t).sup id

theorem Calendar.phase_monotone (cal : Calendar) : Monotone cal.phaseAt := by
  intro t u htu
  apply Finset.sup_mono
  intro p hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.trans htu⟩

theorem Calendar.phase_at_onset (cal : Calendar) (p : Phase) :
    cal.phaseAt (cal.onset p) = p := by
  apply le_antisymm
  · apply Finset.sup_le
    intro q hq
    exact cal.ordered.le_iff_le.mp (Finset.mem_filter.mp hq).2
  · exact Finset.le_sup (f := id) (by simp : p ∈ Finset.univ.filter (fun q => cal.onset q ≤ cal.onset p))

/-- At and beyond the last onset the phase persists for arbitrarily many visits. -/
theorem Calendar.late_life_persists (cal : Calendar) {t : ℕ} (ht : cal.onset Phase.LateLife ≤ t) :
    cal.phaseAt t = Phase.LateLife := by
  apply le_antisymm (show cal.phaseAt t ≤ (⊤ : Phase) from le_top)
  exact (cal.phase_at_onset _).symm.le.trans (cal.phase_monotone ht)

/-- The cutoff is the first visit receiving the later, still positive weight. -/
structure Sensitivity where
  cutoff : ℕ
  nonempty : 0 < cutoff
  early : ℝ
  late : ℝ
  late_pos : 0 < late
  sensitive : late < early

def Sensitivity.weight (w : Sensitivity) (t : ℕ) : ℝ :=
  if t < w.cutoff then w.early else w.late

/-- Care is a nonnegative input per encounter. One unit is the secure reference dose. -/
abbrev Care := ℕ → ℝ≥0

def secure : Care := fun _ => 1
def deprived : Care := fun _ => 0

/-- The observation at `t` includes exactly the encounters strictly before `t`. -/
def dose (w : Sensitivity) (c : Care) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.range t, w.weight s * (c s : ℝ)

private theorem weight_pos (w : Sensitivity) (t : ℕ) : 0 < w.weight t := by
  unfold Sensitivity.weight
  split
  · exact w.late_pos.trans w.sensitive
  · exact w.late_pos

theorem dose_nonneg (w : Sensitivity) (c : Care) (t : ℕ) : 0 ≤ dose w c t :=
  Finset.sum_nonneg fun s _ => mul_nonneg (weight_pos w s).le (c s).coe_nonneg

theorem dose_monotone (w : Sensitivity) (c : Care) : Monotone (dose w c) := by
  apply monotone_nat_of_le_succ
  intro t
  simp only [dose, Finset.sum_range_succ, le_add_iff_nonneg_right]
  exact mul_nonneg (weight_pos w t).le (c t).coe_nonneg

/-- A strict input advantage at any observed visit gives a strict cumulative advantage
when no visit favors the other history. Future encounters are unrestricted. -/
theorem dose_lt_of_care_advantage (w : Sensitivity) {a b : Care} {t : ℕ}
    (h : ∀ s < t, a s ≤ b s) (strict : ∃ s < t, a s < b s) :
    dose w a t < dose w b t := by
  obtain ⟨s, hs, hab⟩ := strict
  apply Finset.sum_lt_sum
  · intro u hu
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h u (Finset.mem_range.mp hu))
      (weight_pos w u).le
  · exact ⟨s, Finset.mem_range.mpr hs, mul_lt_mul_of_pos_left (by exact_mod_cast hab) (weight_pos w s)⟩

/-! ## Ordered capacities -/

/-- These are functional coordinates. Chronological phases have a separate type. -/
inductive Capacity
  | AttachmentSecurity | EmotionalRegulation | SymbolicLanguage | MoralAgency | MutualStewardship
  deriving DecidableEq

namespace Capacity

instance : Fintype Capacity where
  elems := {.AttachmentSecurity, .EmotionalRegulation, .SymbolicLanguage, .MoralAgency, .MutualStewardship}
  complete k := by cases k <;> simp

/-- Rank is also the amount of effective support at which this capacity begins to respond. -/
def rank : Capacity → ℕ
  | .AttachmentSecurity => 0
  | .EmotionalRegulation => 1
  | .SymbolicLanguage => 2
  | .MoralAgency => 3
  | .MutualStewardship => 4

instance : LinearOrder Capacity := LinearOrder.lift' rank (by
  intro i j h
  cases i <;> cases j <;> simp_all [rank])

end Capacity

/-- A unit of remaining headroom decays at unit rate in effective support. -/
def response (x : ℝ) : ℝ := 1 - decay 1 1 x

private theorem response_strict : StrictMono response := by
  intro x y h
  exact sub_lt_sub_left (strictAnti_decay zero_lt_one zero_lt_one h) 1

private theorem response_zero : response 0 = 0 := by simp [response]

def level (k : Capacity) (x : ℝ) : ℝ :=
  response (max 0 (x - (k.rank : ℝ)))

/-- Even at large finite exposure there is still some headroom in each coordinate. -/
theorem level_bounds (k : Capacity) (x : ℝ) : level k x ∈ Set.Ico (0 : ℝ) 1 := by
  constructor
  · exact response_zero.ge.trans (response_strict.monotone (le_max_left ..))
  · exact sub_lt_self _ (decay_pos zero_lt_one 1 _)

theorem level_monotone (k : Capacity) : Monotone (level k) := by
  intro x y h
  exact response_strict.monotone (max_le_max le_rfl (sub_le_sub_right h _))

theorem levels_ordered (x : ℝ) : Antitone (fun k : Capacity => level k x) := by
  intro i j hij
  exact response_strict.monotone
    (max_le_max le_rfl (sub_le_sub_left (Nat.cast_le.mpr (show i.rank ≤ j.rank from hij)) x))

/-- Exact onset criterion. Equality with the threshold still gives zero response. -/
theorem level_pos_iff (k : Capacity) (x : ℝ) : 0 < level k x ↔ (k.rank : ℝ) < x := by
  calc
    0 < level k x ↔ response 0 < level k x := by rw [response_zero]
    _ ↔ 0 < max 0 (x - (k.rank : ℝ)) := response_strict.lt_iff_lt
    _ ↔ _ := by simp

/-- A higher capacity can first become positive only after every lower one has
already passed the response to a full unit of effective support. -/
theorem prerequisite_margin {i j : Capacity} (hij : i < j) {x : ℝ} (hj : 0 < level j x) :
    response 1 < level i x := by
  have gap : (i.rank : ℝ) + 1 ≤ (j.rank : ℝ) := by
    exact_mod_cast (show i.rank + 1 ≤ j.rank from hij)
  have onset := (level_pos_iff j x).mp hj
  exact response_strict ((show 1 < x - (i.rank : ℝ) by linarith).trans_le (le_max_right ..))

def adaptiveScore (x : ℝ) : ℝ := ∑ k : Capacity, level k x

/-- The first capacity responds to every positive increment even while later ones
are below onset. Thus summing the five capacities detects every dose difference. -/
theorem adaptiveScore_strict : StrictMonoOn adaptiveScore (Set.Ici 0) := by
  intro x hx y hy hxy
  apply Finset.sum_lt_sum (fun k _ => level_monotone k hxy.le)
  refine ⟨Capacity.AttachmentSecurity, Finset.mem_univ _, ?_⟩
  simpa [level, Capacity.rank, max_eq_right (show 0 ≤ x from hx),
    max_eq_right (show 0 ≤ y from hy)] using response_strict hxy

theorem capacities_accumulate (w : Sensitivity) (c : Care) (k : Capacity) :
    Monotone fun t => level k (dose w c t) :=
  (level_monotone k).comp (dose_monotone w c)

/-! ## Basic standing at every visit -/

/-- The attained repertoire includes capacities with a positive response. -/
def repertoire (x : ℝ) : Set Capacity := {k | 0 < level k x}

/-- Assessments may inspect both the phase and the attained repertoire. -/
abbrev Assessment (Claim : Type*) := Phase × Set Capacity → PersonalStanding Claim

def standingAt {Claim : Type*} (rule : Assessment Claim) (cal : Calendar)
    (w : Sensitivity) (c : Care) (t : ℕ) : PersonalStanding Claim :=
  rule (cal.phaseAt t, repertoire (dose w c t))

/-- If the youngest fully dependent bearer and the oldest fully capable bearer
receive the same basic standing, monotonicity forces this exact dignity and
protection floor at every visit, under every care history. -/
theorem invariant_standing_across_every_stage {Claim : Type*} {rule : Assessment Claim}
    (ordered : Monotone rule) {dignity : ℝ} {protection : Set Claim}
    (dependent : rule ⊥ = (dignity, protection)) (capable : rule ⊤ = (dignity, protection))
    (cal : Calendar) (w : Sensitivity) (c : Care) (t : ℕ) :
    standingAt rule cal w c t = (dignity, protection) := by
  have flat := (endpoint_agreement_iff_constant ordered).mp (dependent.trans capable.symm)
  exact (flat _ ⊥).trans dependent

/-- Every named phase is visited. At its onset dignity equals the anchor value
and the same claims, element for element, belong to the protection floor. -/
theorem every_stage_has_full_protection {Claim : Type*} {rule : Assessment Claim}
    (ordered : Monotone rule) {dignity : ℝ} {protection : Set Claim}
    (dependent : rule ⊥ = (dignity, protection)) (capable : rule ⊤ = (dignity, protection))
    (cal : Calendar) (w : Sensitivity) (c : Care) (p : Phase) :
    ∃ t, cal.phaseAt t = p ∧ (standingAt rule cal w c t).1 = dignity ∧
      ∀ claim, claim ∈ (standingAt rule cal w c t).2 ↔ claim ∈ protection := by
  refine ⟨cal.onset p, cal.phase_at_onset p, ?_⟩
  rw [invariant_standing_across_every_stage ordered dependent capable]
  exact ⟨rfl, fun _ => Iff.rfl⟩

/-! ## Sensitivity, deprivation and repair -/

def pulse (visit : ℕ) (amount : ℝ≥0) : Care := fun t => if t = visit then amount else 0

private theorem dose_pulse (w : Sensitivity) {s t : ℕ} (hs : s < t) (q : ℝ≥0) :
    dose w (pulse s q) t = w.weight s * (q : ℝ) := by
  unfold dose
  rw [Finset.sum_eq_single s]
  · simp [pulse]
  · intro u _ hus
    simp [pulse, hus]
  · simp [Finset.mem_range.mpr hs]

/-- Matched interventions: the same positive quantity of care at an earlier,
more sensitive encounter yields a strictly larger score at a common follow-up. -/
theorem sensitive_period_advantage (w : Sensitivity) {early late t : ℕ}
    (he : early < w.cutoff) (hl : w.cutoff ≤ late) (ht : late < t) {q : ℝ≥0} (hq : 0 < q) :
    adaptiveScore (dose w (pulse late q) t) < adaptiveScore (dose w (pulse early q) t) := by
  apply adaptiveScore_strict (dose_nonneg ..) (dose_nonneg ..)
  rw [dose_pulse w ht, dose_pulse w ((he.trans_le hl).trans ht)]
  simpa [Sensitivity.weight, he, Nat.not_lt.mpr hl] using
    mul_lt_mul_of_pos_right w.sensitive (show (0 : ℝ) < q by exact_mod_cast hq)

/-- Even partial deprivation has a quantitative cost. An upper bound `q < 1`
on care throughout the window gives a lower bound on missing effective support. -/
theorem early_deprivation_deficit (w : Sensitivity) (c : Care) {q : ℝ≥0} (hq : q < 1)
    (low : ∀ s < w.cutoff, c s ≤ q) :
    (w.cutoff : ℝ) * w.early * (1 - (q : ℝ)) ≤ dose w secure w.cutoff - dose w c w.cutoff ∧
      adaptiveScore (dose w c w.cutoff) < adaptiveScore (dose w secure w.cutoff) := by
  have weight_eq (s : ℕ) (hs : s ∈ Finset.range w.cutoff) : w.weight s = w.early :=
    ite_eq_left (Finset.mem_range.mp hs)
  have bound : (∑ s ∈ Finset.range w.cutoff, w.early * (1 - (q : ℝ))) ≤
      dose w secure w.cutoff - dose w c w.cutoff := by
    rw [dose, dose, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro s hs
    rw [weight_eq s hs]
    have hc : (c s : ℝ) ≤ q := by exact_mod_cast low s (Finset.mem_range.mp hs)
    simpa [secure, mul_sub] using
      mul_le_mul_of_nonneg_left (sub_le_sub_left hc 1) (w.late_pos.trans w.sensitive).le
  refine ⟨by simpa [mul_assoc] using bound, ?_⟩
  apply adaptiveScore_strict (dose_nonneg ..) (dose_nonneg ..)
  apply dose_lt_of_care_advantage w
  · exact fun s hs => ((low s hs).trans_lt hq).le
  · exact ⟨0, w.nonempty, (low 0 w.nonempty).trans_lt hq⟩

/-- The encounter at the switch already receives the new input. Its effect first
appears in the observation at the next visit. -/
def switchCare (past : Care) (start : ℕ) (q : ℝ≥0) : Care :=
  fun t => if t < start then past t else q

theorem dose_before_switch (w : Sensitivity) (past : Care) {t start : ℕ} (ht : t ≤ start)
    (q : ℝ≥0) : dose w (switchCare past start q) t = dose w past t := by
  apply Finset.sum_congr rfl
  intro s hs
  simp [switchCare, (Finset.mem_range.mp hs).trans_le ht]

/-- Exact solution after a late switch, for arbitrary earlier exposure. -/
theorem dose_after_switch (w : Sensitivity) (past : Care) {start : ℕ} (hs : w.cutoff ≤ start)
    (q : ℝ≥0) (n : ℕ) :
    dose w (switchCare past start q) (start + n) =
      dose w past start + (n : ℝ) * (w.late * (q : ℝ)) := by
  induction n with
  | zero => simpa using dose_before_switch w past (le_refl start) q
  | succ n ih =>
    have late : ¬ start + n < w.cutoff := by omega
    have after : ¬ start + n < start := by omega
    rw [Nat.add_succ, dose, Finset.sum_range_succ]
    change dose w (switchCare past start q) (start + n) + _ = _
    rw [ih]
    simp [Sensitivity.weight, switchCare, late, after, Nat.cast_succ, add_mul, add_assoc]

/-- After any shared history, including complete early deprivation, a positive
late input strictly beats continued zero input at every positive follow-up. -/
theorem recovery_strictly_beats_continued_deprivation (w : Sensitivity) (past : Care)
    {start n : ℕ} (hs : w.cutoff ≤ start) (hn : 0 < n) {q : ℝ≥0} (hq : 0 < q) :
    adaptiveScore (dose w (switchCare past start 0) (start + n)) <
      adaptiveScore (dose w (switchCare past start q) (start + n)) := by
  apply adaptiveScore_strict (dose_nonneg ..) (dose_nonneg ..)
  rw [dose_after_switch w past hs, dose_after_switch w past hs]
  have gain := mul_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
    (mul_pos w.late_pos (show (0 : ℝ) < q by exact_mod_cast hq))
  simpa using gain

/-- The same follow-up can exhibit both recovery and a residual deficit. Giving
both groups unit care preserves the exact early dose gap at every finite time. -/
theorem recovery_with_residual_deficit (w : Sensitivity) (c : Care) {q : ℝ≥0} (hq : q < 1)
    (low : ∀ s < w.cutoff, c s ≤ q) {n : ℕ} (hn : 0 < n) :
    let followUp := fun past later => dose w (switchCare past w.cutoff later) (w.cutoff + n)
    adaptiveScore (followUp c 0) < adaptiveScore (followUp c 1) ∧
      adaptiveScore (followUp c 1) < adaptiveScore (followUp secure 1) ∧
      followUp secure 1 - followUp c 1 = dose w secure w.cutoff - dose w c w.cutoff := by
  dsimp only
  refine ⟨recovery_strictly_beats_continued_deprivation w c le_rfl hn zero_lt_one, ?_, ?_⟩
  · apply adaptiveScore_strict (dose_nonneg ..) (dose_nonneg ..)
    rw [dose_after_switch w c le_rfl, dose_after_switch w secure le_rfl, add_lt_add_iff_right]
    have bound := (early_deprivation_deficit w c hq low).1
    have frac : (0 : ℝ) < 1 - q := sub_pos.mpr (by exact_mod_cast hq)
    exact sub_pos.mp ((mul_pos (mul_pos (Nat.cast_pos.mpr w.nonempty)
      (w.late_pos.trans w.sensitive)) frac).trans_le bound)
  · rw [dose_after_switch w c le_rfl, dose_after_switch w secure le_rfl]
    abel

/-- With sustained late care, every coordinate approaches its ceiling, even the
highest one and even after a completely deprived prefix of arbitrary length. -/
theorem sustained_recovery_limit (w : Sensitivity) (past : Care) {start : ℕ}
    (hs : w.cutoff ≤ start) {q : ℝ≥0} (hq : 0 < q) (k : Capacity) :
    Tendsto (fun n => level k (dose w (switchCare past start q) (start + n))) atTop (𝓝 1) := by
  have growth : Tendsto (fun n : ℕ => (n : ℝ) * (w.late * (q : ℝ))) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const
      (mul_pos w.late_pos (show (0 : ℝ) < q by exact_mod_cast hq))
  have surplus : Tendsto (fun n : ℕ => dose w (switchCare past start q) (start + n) -
      (k.rank : ℝ)) atTop atTop := by
    simpa only [dose_after_switch w past hs, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
      using tendsto_atTop_add_const_right atTop (dose w past start - (k.rank : ℝ)) growth
  have clipped := tendsto_atTop_mono (fun _ => le_max_right 0 _) surplus
  have ceiling : Tendsto response atTop (𝓝 1) := by
    unfold response
    simpa only [sub_zero] using (tendsto_decay_atTop 1 (k := 1) zero_lt_one).const_sub 1
  exact ceiling.comp clipped

/-! ## Witnesses and countermodels -/

/-- One phase per visit through the onset of late life. -/
def exampleCalendar : Calendar where
  onset := Fin.val
  first := rfl
  ordered := fun _ _ h => h

/-- The sensitive window contains two encounters. Later encounters keep unit weight. -/
def exampleWindow : Sensitivity := ⟨2, by decide, 2, 1, by norm_num, by norm_num⟩

def commonStanding : Assessment Unit := fun _ => (1, Set.univ)

/-- A rival rule grants both basic goods only once moral agency is active. -/
def achievementGate : Assessment Unit := by
  classical
  exact fun observed => if Capacity.MoralAgency ∈ observed.2 then (1, Set.univ) else (0, ∅)

private theorem deprived_dose (w : Sensitivity) (t : ℕ) : dose w deprived t = 0 := by
  simp [dose, deprived]

/-- Full dignity and actual protection are compatible with lifelong deprivation
and an empty repertoire, including in late life. -/
theorem standing_without_attainment (p : Phase) :
    ∃ t, exampleCalendar.phaseAt t = p ∧ repertoire (dose exampleWindow deprived t) = ∅ ∧
      standingAt commonStanding exampleCalendar exampleWindow deprived t = (1, {()}) := by
  refine ⟨exampleCalendar.onset p, exampleCalendar.phase_at_onset p, ?_, ?_⟩
  · ext k
    simp [repertoire, deprived_dose, level_pos_iff]
  · change ((1 : ℝ), (Set.univ : Set Unit)) = (1, {()})
    congr 1
    ext u
    cases u
    simp

/-- An achievement gate is monotone yet assigns different basic standing at the
same late-life visit under two different histories of care. -/
theorem achievement_gate_countermodel :
    Monotone achievementGate ∧ exampleCalendar.phaseAt 4 = Phase.LateLife ∧
      standingAt achievementGate exampleCalendar exampleWindow deprived 4 = (0, ∅) ∧
      standingAt achievementGate exampleCalendar exampleWindow secure 4 = (1, Set.univ) := by
  classical
  have full : dose exampleWindow secure 4 = 6 := by
    norm_num [dose, secure, Finset.sum_range_succ, Sensitivity.weight, exampleWindow]
  refine ⟨?_, exampleCalendar.phase_at_onset Phase.LateLife, ?_, ?_⟩
  · intro a b hab
    by_cases ha : Capacity.MoralAgency ∈ a.2
    · have hb := hab.2 ha
      simp [achievementGate, ha, hb]
    · by_cases hb : Capacity.MoralAgency ∈ b.2
      · simp [achievementGate, ha, hb, Prod.le_def]
      · simp [achievementGate, ha, hb]
  · simp [standingAt, achievementGate, repertoire, deprived_dose, level_pos_iff]
  · norm_num [standingAt, achievementGate, repertoire, full, level_pos_iff, Capacity.rank]

/-- Late care can improve the adaptive score while stewardship is still at zero.
At one effective unit even regulation, the second coordinate, is exactly at onset. -/
theorem first_late_visit_countermodel :
    let start := exampleCalendar.onset Phase.LateLife
    let x := dose exampleWindow (switchCare deprived start 1) (start + 1)
    exampleCalendar.phaseAt (start + 1) = Phase.LateLife ∧
      adaptiveScore (dose exampleWindow deprived (start + 1)) < adaptiveScore x ∧
      0 < level Capacity.AttachmentSecurity x ∧ level Capacity.EmotionalRegulation x = 0 ∧
      level Capacity.MutualStewardship x = 0 := by
  dsimp only
  let start := exampleCalendar.onset Phase.LateLife
  have hs : exampleWindow.cutoff ≤ start := by decide
  have hx : dose exampleWindow (switchCare deprived start 1) (start + 1) = 1 := by
    rw [dose_after_switch _ _ hs, deprived_dose]
    norm_num [exampleWindow]
  change exampleCalendar.phaseAt (start + 1) = _ ∧ _
  rw [hx, deprived_dose]
  refine ⟨exampleCalendar.late_life_persists (Nat.le_add_right _ _),
    adaptiveScore_strict (by norm_num : (0 : ℝ) ∈ Set.Ici 0) (by norm_num) zero_lt_one,
    (level_pos_iff _ _).mpr (by norm_num [Capacity.rank]), ?_, ?_⟩
  · norm_num [level, Capacity.rank, response_zero]
  · norm_num [level, Capacity.rank, response_zero]

end

end DDF.CorruptionAndFormation.HumanDevelopmentalStages
