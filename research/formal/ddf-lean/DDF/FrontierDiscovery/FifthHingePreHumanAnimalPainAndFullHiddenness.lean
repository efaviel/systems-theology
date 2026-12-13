import DDF.Hinges.EvidentialHorrorAndHiddennessHinge
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Hinge 5: Pre-Human Animal Pain, Full Mortal Hiddenness, and the Reserve Weight

## What is this Hinge arguing over?
Hinge 5 isolates two severe "resistant reality" evidential channels where
human free-will defenses and temporary-delay replies do not directly apply,
plus a moral-appraisal separation for non-speaking creatures:
1. **Pre-human animal pain (`PainPanel`):** sustained, incapacitating pain in
   non-human animals occurring strictly after protective biological function
   ends and strictly before human agency begins (`firstHuman`). We compare a
   design/intervention forecast (`design`) against an indifferent biological
   baseline (`biology`).
2. **Full mortal hiddenness (`MortalStudy`):** complete mortal records of
   capable, nonresistant nonbelievers who live and die in willing nonbelief
   (including unheard non-seekers), testing whether positing an unobserved
   post-mortem encounter changes the mortal likelihood ratio.
3. **Endorsement vs. measured welfare (`AppraisedHistory`,
   `animal_welfare_criterion`):** proving that sufferer endorsement cannot be
   read off objective episode facts, and that for animals unable to testify
   (`.silent`), repair must be audited via measured welfare traces rather than
   silence.

## Why does Lean leave Hinge 5 open instead of faking a proof?
The evidential behavior of deep-time animal pain and full mortal hiddenness
turns sharply on a single modeling choice that pure logic cannot dictate: the
**lawful-order reserve weight `w ∈ [0, 1]`** (`reservedForecast`) combined with
the **selective prevention cap `c`** (denoted `q` in `DDF.Kernel.LogicEngine.evalHinge5`)
and the **episode count `n`**:
- **Zero reserve (`w = 0`, pure selective prevention):** If a design hypothesis
  puts zero prior weight on an unrevised lawful biological order and instead
  claims selective prevention with uniform step-ratio cap `q < 1` across `n`
  episodes, then the joint Bayes factor is bounded by `q^n` and collapses
  geometrically toward `0` as `n → ∞` (`PainPanel.selective_prevention_bound`,
  `PainPanel.selective_prevention_tends_to_zero`).
- **Positive reserve (`w > 0`, mixture `w * ν + (1 - w) * other`):** Giving
  weight `w > 0` to a lawful-order sub-policy that prices mortal records
  identically to the biological rival `ν` pins the exact Bayes factor to
  `w + (1 - w) * r` (`reserved_weight_ratio`). Combining the hard lower floor
  `w` (`reserved_weight_floor`) with the selective upper bound `r ≤ q^n`
  confines the Bayes factor to the closed interval `[w, w + (1 - w) * q^n]`,
  blocks collapse to `0` (`PainPanel.reserve_blocks_collapse`,
  `MortalStudy.reserve_blocks_collapse`), and converges exactly to `w` as
  `n → ∞` (`PainPanel.reserved_weight_limit`). Even so, `0 < w < 1` still
  imposes a real finite penalty (and pushes sighting Bayes factors down toward
  `1` as `w → 1`), so neither side gets a free victory.
- **Post-mortem invariance:** Unobserved later restoration or post-mortem
  encounter (modeled by arbitrary Markov kernels) marginalizes out and leaves
  observed mortal likelihood ratios unchanged (`MortalStudy.postmortem_preserves_likelihood_ratio`,
  `later_restoration_preserves_pain_ratio`).

## Inputs and outputs
**Inputs fed into this Hinge:**
- `PainWindow` and `PainPanel`: matched animal exposure windows (at least two
  post-protective readings strictly before `firstHuman`) and measurable
  incapacitating-pain observations.
- `MortalRecord`, `MortalExit`, and `MortalStudy`: full-lifetime census records
  of willing nonbelief through death, refusal, or loss to follow-up.
- Probability measures `design`, `biology` (or `μ`, `ν`) on `Ω`, reserve weight
  `w : unitInterval`, selective cap `c` (`q`), episode count `n`, and Markov
  kernels for unobserved post-mortem extensions.
- `AppraisedHistory`, `ObservationProtocol`, and `DistressTrace` for moral
  endorsement and non-speaking animal welfare audits.

**Main outputs and proved theorems:**
- Exact prefix mass factorization (`prefix_mass`), geometric collapse
  (`PainPanel.selective_prevention_bound`, `PainPanel.selective_prevention_tends_to_zero`),
  duplicate-report invariance (`PainPanel.determined_report`), and a dependent
  two-site witness (`MatchedPair.dependent_second_site`).
- Full-lifetime hiddenness factorization including death
  (`MortalStudy.lifetime_likelihood_ratio`) and post-mortem marginal invariance
  (`MortalStudy.postmortem_preserves_likelihood_ratio`,
  `later_restoration_preserves_pain_ratio`) versus actually observed encounters
  (`MortalStudy.observed_postmortem_encounter`).
- Exact reserve-weight identity `w + (1 - w) * r`, floor `w`, collapse
  blocking, exact limit `→ w`, and incompatibility with any uniform strict cap
  (`reserved_weight_ratio`, `reserved_weight_floor`,
  `reserved_weight_blocks_collapse`, `PainPanel.reserved_weight_limit`,
  `PainPanel.reserve_refutes_uniform_cap`, `MortalStudy.reserve_floor`,
  `MortalStudy.reserve_blocks_collapse`).
- Impossibility of classifying Adams-style endorsement from episode facts alone
  (`AppraisedHistory.no_episode_classifier_general`) or animal repair from
  silence alone (`animal_welfare_criterion`,
  `silence_cannot_classify_animal_repair`).
-/

namespace DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
open DDF.Foundations.ProbabilityAndBayesianInference
open DDF.Hinges.EvidentialHorrorAndHiddennessHinge
open DDF.Reality.GoodPrivationAndSuffering

/-! The observation type, the conditional chance and the two ratios are defined
in the evidential hinge. They keep their former names here. -/
export DDF.Hinges.EvidentialHorrorAndHiddennessHinge
  (Observation chance likelihoodRatio stepRatio)

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Prefix of the first `n` observations intersected together: `prefixEvent obs 0`
is the full space `univ`, and `prefixEvent obs (n + 1)` intersects with `obs n`. -/
def prefixEvent (obs : ℕ → Observation Ω) : ℕ → Set Ω
  | 0 => univ
  | n + 1 => prefixEvent obs n ∩ (obs n).event

/-- Every finite prefix event `prefixEvent obs n` is measurable. -/
theorem measurable_prefixEvent (obs : ℕ → Observation Ω) (n : ℕ) :
    MeasurableSet (prefixEvent obs n) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih => exact ih.inter (obs n).measurable

/-- Sample point `ω` lies in `prefixEvent obs n` iff it satisfies every
observation `obs i` for `i < n`. -/
theorem mem_prefixEvent (obs : ℕ → Observation Ω) (n : ℕ) (ω : Ω) :
    ω ∈ prefixEvent obs n ↔ ∀ i < n, ω ∈ (obs i).event := by
  induction n with
  | zero => simp [prefixEvent]
  | succ n ih =>
    rw [prefixEvent, mem_inter_iff, ih]
    exact ⟨fun ⟨early, last⟩ i hi =>
      (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (early i) (fun eq => eq ▸ last),
      fun all => ⟨fun i hi => all i (Nat.lt_succ_of_lt hi), all n (Nat.lt_succ_self n)⟩⟩

private theorem split_mass (μ : Measure Ω) [IsFiniteMeasure μ]
    {s : Set Ω} (hs : MeasurableSet s) (e : Set Ω) :
    μ.real (s ∩ e) = μ.real s * chance μ s e :=
  mass_split μ hs e

/-- Chain rule for a joint probability law: the probability of `prefixEvent obs n`
equals the product of its step-by-step conditional chances `P_μ(obs i | prefix i)`,
without assuming independence across episodes. -/
theorem prefix_mass (μ : Measure Ω) [IsProbabilityMeasure μ] (obs : ℕ → Observation Ω) (n : ℕ) :
    μ.real (prefixEvent obs n) =
      ∏ i ∈ Finset.range n, chance μ (prefixEvent obs i) (obs i).event := by
  induction n with
  | zero => simp [prefixEvent, measureReal_def]
  | succ n ih =>
    rw [prefixEvent, split_mass μ (measurable_prefixEvent obs n), ih, Finset.prod_range_succ]

private theorem split_ratio (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : Set Ω} (hs : MeasurableSet s) (e : Set Ω) :
    μ.real (s ∩ e) / ν.real (s ∩ e) =
      (μ.real s / ν.real s) * stepRatio μ ν s e :=
  ratio_split μ ν hs e

/-! ## Pre-human animal pain panel -/

/-- A matched pre-human pain sampling window.
`site` fixes the animal, ecological function, and exposure across both models.
Sampling records `extraPeriods + 2` successive dates strictly *after*
`protectiveEnd` (so protective biological warning has already ended) and
strictly *before* `firstHuman` (so human agency cannot be the cause). -/
structure PainWindow (Site : Type*) (firstHuman : ℕ) where
  /-- Identifier fixing the animal, ecological role, and exposure context. -/
  site : Site
  /-- Last date on which pain still serves protective biological function. -/
  protectiveEnd : ℕ
  /-- Additional post-protective sampling periods beyond the required minimum of 2. -/
  extraPeriods : ℕ
  /-- Pre-human guarantee: even the final post-protective reading strictly precedes `firstHuman`. -/
  prehuman : protectiveEnd + (extraPeriods + 2) < firstHuman

/-- A countable panel of pre-human animal pain windows together with the
measurable observation of incapacitating pain at each `(site, date)`. -/
structure PainPanel (Ω Site : Type*) [MeasurableSpace Ω] (firstHuman : ℕ) where
  /-- The `i`-th pre-human post-protective sampling window. -/
  window : ℕ → PainWindow Site firstHuman
  /-- Observable event that incapacitating pain occurs at `site` on `date`. -/
  incapacitatingPain : Site → ℕ → Observation Ω

namespace PainPanel

variable {Site : Type*} {firstHuman : ℕ} (panel : PainPanel Ω Site firstHuman)

/-- The `i`-th pain episode event: sustained incapacitating pain across every
single post-protective date in `panel.window i`. -/
def episode (i : ℕ) : Observation Ω :=
  let w := panel.window i
  let reading := fun j : Fin (w.extraPeriods + 2) =>
    panel.incapacitatingPain w.site (w.protectiveEnd + 1 + j.val)
  ⟨⋂ j, (reading j).event, MeasurableSet.iInter fun j => (reading j).measurable⟩

/-- Every sampling date inside `panel.episode i` lies strictly after protective
function ends (`protectiveEnd`) and strictly before `firstHuman`. -/
theorem sampling_dates (i : ℕ) (j : Fin ((panel.window i).extraPeriods + 2)) :
    let w := panel.window i
    w.protectiveEnd < w.protectiveEnd + 1 + j.val ∧
      w.protectiveEnd + 1 + j.val < firstHuman := by
  dsimp only
  have last := (panel.window i).prehuman
  have index := j.isLt
  omega

/-- Joint history of observing the first `n` pre-human pain episodes. -/
abbrev history (n : ℕ) := prefixEvent panel.episode n

variable (design biology : Measure Ω) [IsProbabilityMeasure design] [IsProbabilityMeasure biology]

/-- Geometric upper bound for pure selective prevention (`w = 0`): if every
episode `i < n` has conditional step Bayes factor `stepRatio design biology ≤ c`
(denoted `q` in `LogicEngine.evalHinge5`), then after `n` episodes the joint
Bayes factor is at most `c ^ n` (`q ^ n`). -/
theorem selective_prevention_bound {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (rival : 0 < biology.real (panel.history n))
    (cap : ∀ i < n, 0 < design.real (panel.history i) →
      stepRatio design biology (panel.history i) (panel.episode i).event ≤ c) :
    likelihoodRatio design biology (panel.history n) rival ≤ c ^ n := by
  change design.real _ / biology.real _ ≤ _
  induction n with
  | zero => simp [history, prefixEvent, measureReal_def]
  | succ n ih =>
    have prev : 0 < biology.real (panel.history n) :=
      rival.trans_le (measureReal_mono (s₁ := panel.history (n + 1)) inter_subset_left)
    have bound := ih prev (fun i hi => cap i (Nat.lt_succ_of_lt hi))
    rw [show panel.history (n + 1) = panel.history n ∩ (panel.episode n).event from rfl,
      split_ratio design biology (measurable_prefixEvent panel.episode n), pow_succ]
    by_cases live : 0 < design.real (panel.history n)
    · exact mul_le_mul bound (cap n (Nat.lt_succ_self n) live)
        (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (pow_nonneg hc n)
    · rw [le_antisymm (le_of_not_gt live) measureReal_nonneg, zero_div, zero_mul]
      exact mul_nonneg (pow_nonneg hc n) hc

/-- Collapse theorem for pure selective prevention (`w = 0`, `c < 1`): under a
uniform strict incidence cap `c < 1`, the joint likelihood ratio of `design`
against `biology` converges to `0` as the episode count `n → ∞`. -/
theorem selective_prevention_tends_to_zero {c : ℝ} (hc : 0 ≤ c) (strict : c < 1)
    (rival : ∀ n, 0 < biology.real (panel.history n))
    (cap : ∀ i, 0 < design.real (panel.history i) →
      stepRatio design biology (panel.history i) (panel.episode i).event ≤ c) :
    Tendsto (fun n => likelihoodRatio design biology (panel.history n) (rival n))
      atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc strict)
    (fun _ => div_nonneg measureReal_nonneg measureReal_nonneg)
    (fun n => panel.selective_prevention_bound design biology hc (rival n) (fun i _ => cap i))

/-- An informative next episode strictly reduces the joint ratio even after earlier pain. -/
theorem strict_update {n : ℕ} (left : 0 < design.real (panel.history n))
    (right : 0 < biology.real (panel.history (n + 1)))
    (adverse : stepRatio design biology (panel.history n) (panel.episode n).event < 1) :
    likelihoodRatio design biology (panel.history (n + 1)) right <
      design.real (panel.history n) / biology.real (panel.history n) := by
  have prev : 0 < biology.real (panel.history n) :=
    right.trans_le (measureReal_mono (s₁ := panel.history (n + 1)) inter_subset_left)
  change design.real (_ ∩ _) / biology.real (_ ∩ _) < _
  rw [split_ratio design biology (measurable_prefixEvent panel.episode n)]
  exact (mul_lt_mul_of_pos_left adverse (div_pos left prev)).trans_eq (mul_one _)

/-- Logical determination by the prefix covers duplicate reports under different names. -/
theorem determined_report {n : ℕ} (report : Observation Ω)
    (forced : panel.history n ⊆ report.event)
    (left : 0 < design.real (panel.history n)) (right : 0 < biology.real (panel.history n)) :
    stepRatio design biology (panel.history n) report.event = 1 ∧
      design.real (panel.history n ∩ report.event) / biology.real (panel.history n ∩ report.event) =
        likelihoodRatio design biology (panel.history n) right := by
  have certain (μ : Measure Ω) [IsProbabilityMeasure μ] (h : 0 < μ.real (panel.history n)) :
      chance μ (panel.history n) report.event = 1 := by
    have nz : μ (panel.history n) ≠ 0 := fun z => by simp [measureReal_def, z] at h
    simp [chance, cond_eq_one_of_subset μ report.measurable forced nz]
  refine ⟨?_, ?_⟩
  · simp [stepRatio, certain design left, certain biology right]
  · rw [inter_eq_left.mpr forced]
    rfl

end PainPanel

namespace MatchedPair

/-- In a paired exposure, the number of affected sites is zero, one (the first),
or two. Protective pain is present at both sites at date zero in every world. -/
def panel : PainPanel ℕ ℕ 3 where
  window i := ⟨i, 0, 0, by decide⟩
  incapacitatingPain site date := ⟨{k | date = 0 ∨ site < k}, .of_discrete⟩

private theorem history_eq (n : ℕ) : panel.history n = {k | n ≤ k} := by
  have one (i k : ℕ) : k ∈ (panel.episode i).event ↔ i < k := by
    change k ∈ ⋂ j : Fin 2, {m : ℕ | 0 + 1 + j.val = 0 ∨ i < m} ↔ _
    simp
  ext k
  rw [PainPanel.history, mem_prefixEvent]
  simp only [one, mem_ofPred_eq]
  exact ⟨fun h => le_of_not_gt (fun short => (Nat.lt_irrefl k) (h k short)),
    fun h i hi => hi.trans_le h⟩

/-- Eight equiprobable ecological exposures. Functional persistence alone leaves
four with pain at both sites and another two with pain only at the first. -/
def functionOnlyCount (row : Fin 8) : ℕ :=
  if row.val < 4 then 2 else if row.val < 6 then 1 else 0

/-- In matched exposures the selective intervention shortens only the
post-protective course. One row retains pain at both sites, three only at the first. -/
def postPreventionCount (row : Fin 8) : ℕ :=
  if row.val < 1 then 2 else if row.val < 4 then 1 else 0

theorem selective_coupling :
    ∀ row, postPreventionCount row ≤ functionOnlyCount row := by decide

def forecast (rows : Fin 8 → ℕ) : Measure ℕ :=
  (Measure.uniformOfFinset (Finset.univ : Finset (Fin 8))).map rows

instance (rows : Fin 8 → ℕ) : IsProbabilityMeasure (forecast rows) where
  measure_univ := by
    rw [forecast, Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
      preimage_univ, Measure.uniformOfFinset_apply]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)

private theorem mass_by_count (rows : Fin 8 → ℕ) (n k : ℕ)
    (count : (Finset.univ.filter (fun row => n ≤ rows row)).card = k) :
    (forecast rows).real (panel.history n) = (k : ℝ) / 8 := by
  rw [history_eq, measureReal_def, forecast,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, Measure.uniformOfFinset_apply]
  classical
  simp [ENNReal.toReal_div, Set.preimage, count]

/-- The second affected site entails the first. On observing it, the ratio
falls again from two thirds to one quarter, with conditional factor three eighths. -/
theorem dependent_second_site :
    let d := forecast postPreventionCount
    let b := forecast functionOnlyCount
    d.real (panel.history 1) / b.real (panel.history 1) = 2 / 3 ∧
      d.real (panel.history 2) / b.real (panel.history 2) = 1 / 4 ∧
      stepRatio d b (panel.history 1) (panel.episode 1).event = 3 / 8 := by
  intro d b
  have d₁ := mass_by_count postPreventionCount 1 4 (by decide)
  have b₁ := mass_by_count functionOnlyCount 1 6 (by decide)
  have d₂ := mass_by_count postPreventionCount 2 1 (by decide)
  have b₂ := mass_by_count functionOnlyCount 2 4 (by decide)
  have chain := split_ratio d b (measurable_prefixEvent panel.episode 1) (panel.episode 1).event
  change d.real (panel.history 2) / b.real (panel.history 2) =
    (d.real (panel.history 1) / b.real (panel.history 1)) * _ at chain
  change (forecast postPreventionCount).real _ / (forecast functionOnlyCount).real _ = _ ∧ _
  dsimp only [d, b] at chain ⊢
  rw [d₁, b₁, d₂, b₂] at chain ⊢
  norm_num at chain ⊢
  linarith

end MatchedPair

/-! ## Full mortal hiddenness study and post-mortem marginal invariance

This section models lifetime census records of nonresistant nonbelief ending in
death (`MortalExit.death`), proves the exact step-by-step likelihood ratio
including the death transition, and proves via Markov-kernel product measures
(`μ ⊗ₘ later`) that unobserved post-mortem encounters integrate out completely
and leave mortal likelihood ratios strictly unchanged. -/

/-- Terminal observation of a mortal follow-up record: distinguishes death in a
recorded final `BeliefSlot`, overt refusal, and censoring/loss to observation. -/
inductive MortalExit where
  /-- Subject died while in recorded final belief state `last`. -/
  | death (last : BeliefSlot)
  /-- Subject exited by active refusal rather than nonresistant death. -/
  | refusal
  /-- Subject was lost to observation before a terminal outcome was recorded. -/
  | lostToObservation

/-- Full mortal follow-up record for one subject. -/
structure MortalRecord where
  /-- Number of periods missed between first capacity and entry into follow-up (`0` = complete follow-up). -/
  entryLag : ℕ
  /-- Sequence of live follow-up `BeliefSlot` observations prior to exit. -/
  live : List BeliefSlot
  /-- How the mortal follow-up ended (`death`, `refusal`, or `lostToObservation`). -/
  exit : MortalExit

instance : MeasurableSpace MortalRecord := ⊤
instance : DiscreteMeasurableSpace MortalRecord := ⟨fun _ => trivial⟩

/-- A measurable random mortal record defined on sample space `Ω`. -/
structure MortalStudy (Ω : Type*) [MeasurableSpace Ω] where
  /-- Maps each sample world `ω` to the subject's observed `MortalRecord`. -/
  record : Ω → MortalRecord
  /-- Measurability of the record map. -/
  measurable_record : Measurable record

namespace MortalStudy

variable (study : MortalStudy Ω)

/-- Event that follow-up starts with `entryLag = 0` and live visit `i` finds
the subject in `WillingNonbelief` satisfying optional filter `select i`. -/
def liveVisit (select : ℕ → BeliefSlot → Prop) (i : ℕ) : Observation Ω :=
  let visits : Set MortalRecord := {r | r.entryLag = 0 ∧
    ∃ s, r.live[i]? = some s ∧ s.WillingNonbelief ∧ select i s}
  ⟨study.record ⁻¹' visits, study.measurable_record (MeasurableSet.of_discrete)⟩

/-- Event that the subject completes exactly `n` live visits with `entryLag = 0`
and then dies in `WillingNonbelief` satisfying `select n`. -/
def deathVisit (select : ℕ → BeliefSlot → Prop) (n : ℕ) : Observation Ω :=
  let deaths : Set MortalRecord := {r | r.entryLag = 0 ∧ r.live.length = n ∧
    ∃ s, r.exit = .death s ∧ s.WillingNonbelief ∧ select n s}
  ⟨study.record ⁻¹' deaths, study.measurable_record (MeasurableSet.of_discrete)⟩

/-- Complete mortal hiddenness event of length `n`: `n` live visits of willing
nonbelief followed by death in willing nonbelief. -/
def completed (select : ℕ → BeliefSlot → Prop) (n : ℕ) : Set Ω :=
  prefixEvent (study.liveVisit select) n ∩ (study.deathVisit select n).event

theorem mem_completed (select : ℕ → BeliefSlot → Prop) (n : ℕ) (ω : Ω) :
    ω ∈ study.completed select n ↔
      (study.record ω).entryLag = 0 ∧ (study.record ω).live.length = n ∧
      (∀ i : Fin (study.record ω).live.length, let s := (study.record ω).live[i.val];
        s.WillingNonbelief ∧ select i.val s) ∧
      ∃ s, (study.record ω).exit = .death s ∧ s.WillingNonbelief ∧ select n s := by
  change (_ ∧ (study.record ω).entryLag = 0 ∧ (study.record ω).live.length = n ∧ _) ↔ _
  rw [mem_prefixEvent]
  constructor
  · rintro ⟨visits, onset, length, death⟩
    refine ⟨onset, length, ?_, death⟩
    intro i
    obtain ⟨_, t, seen, state⟩ := visits i.val (length ▸ i.isLt)
    have same : (study.record ω).live[i.val] = t := by
      simpa only [List.getElem?_eq_getElem i.isLt, Option.some.injEq] using seen
    exact same ▸ state
  · rintro ⟨onset, length, visits, death⟩
    refine ⟨?_, onset, length, death⟩
    intro i hi
    have h : i < (study.record ω).live.length := length ▸ hi
    exact ⟨onset, _, List.getElem?_eq_getElem h, visits ⟨i, h⟩⟩

/-- A subject can have recognizable access and still never seek, hear the question,
or believe. Every period and the death slot of such a record are counted. -/
theorem unheard_nonseeker_included (n : ℕ) (access : Prop) :
    let s : BeliefSlot := ⟨⟨False, True, access, False⟩, True, False, False⟩
    let r : MortalRecord := ⟨0, List.replicate n s, .death s⟩
    let census : MortalStudy MortalRecord := ⟨id, measurable_id⟩
    r ∈ census.completed (fun _ b => ¬ b.heardQuestion ∧ ¬ b.seeking) n := by
  intro s r census
  apply (census.mem_completed _ n r).2
  have state : s.WillingNonbelief ∧ (¬ s.heardQuestion ∧ ¬ s.seeking) :=
    ⟨⟨trivial, trivial, id⟩, id, id⟩
  refine ⟨rfl, List.length_replicate, ?_, s, rfl, state⟩
  intro i
  simpa only [census, r, id_eq, List.getElem_replicate] using state

/-- Support of the completed record supplies every denominator, including death. -/
theorem transitions_supported (ν : Measure Ω) [IsProbabilityMeasure ν]
    (select : ℕ → BeliefSlot → Prop) (n : ℕ) (support : 0 < ν.real (study.completed select n)) :
    let obs := study.liveVisit select
    (∀ i < n, 0 < chance ν (prefixEvent obs i) (obs i).event) ∧
      0 < chance ν (prefixEvent obs n) (study.deathVisit select n).event := by
  intro obs
  have positive {s e : Set Ω} (hs : MeasurableSet s) (sub : study.completed select n ⊆ s ∩ e) :
      0 < chance ν s e := by
    have joint := support.trans_le (measureReal_mono sub)
    rw [split_mass ν hs] at joint
    exact pos_of_mul_pos_right joint measureReal_nonneg
  refine ⟨fun i hi => positive (measurable_prefixEvent obs i) ?_,
    positive (measurable_prefixEvent obs n) Subset.rfl⟩
  intro ω hω
  have visits := (mem_prefixEvent obs n ω).1 hω.1
  exact ⟨(mem_prefixEvent obs i ω).2 (fun j hj => visits j (hj.trans hi)), visits i hi⟩

/-- Death in willing nonbelief has its own conditional factor after all live visits.
The transition probabilities may depend on all preceding observations. -/
theorem lifetime_likelihood_ratio (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (select : ℕ → BeliefSlot → Prop) (n : ℕ) (support : 0 < ν.real (study.completed select n)) :
    let obs := study.liveVisit select
    likelihoodRatio μ ν (study.completed select n) support =
      (∏ i ∈ Finset.range n, stepRatio μ ν (prefixEvent obs i) (obs i).event) *
        stepRatio μ ν (prefixEvent obs n) (study.deathVisit select n).event := by
  intro obs
  change μ.real (_ ∩ _) / ν.real (_ ∩ _) = _
  rw [split_ratio μ ν (measurable_prefixEvent obs n), prefix_mass μ obs, prefix_mass ν obs,
    ← Finset.prod_div_distrib]
  rfl

/-- The extension may depend on the entire mortal world and may differ between
forecasts. Marginalizing its encounter coordinate preserves each mortal mass. -/
theorem postmortem_marginal (μ : Measure Ω) [IsProbabilityMeasure μ]
    (later : Kernel Ω Bool) [IsMarkovKernel later] (select : ℕ → BeliefSlot → Prop) (n : ℕ) :
    (μ ⊗ₘ later).real (Prod.fst ⁻¹' study.completed select n) = μ.real (study.completed select n) := by
  have hm : MeasurableSet (study.completed select n) :=
    (measurable_prefixEvent (study.liveVisit select) n).inter (study.deathVisit select n).measurable
  rw [measureReal_def, ← Measure.fst_apply (ρ := μ ⊗ₘ later) hm, Measure.fst_compProd]
  rfl

/-- Flagship Hinge 2 / Hinge 5 post-mortem invariance theorem:
extending two mortal probability measures `μ` and `ν` with arbitrary (possibly
completely different) Markov kernels `laterμ` and `laterν` predicting post-mortem
encounters leaves the likelihood ratio of the archived mortal record `completed`
strictly unchanged. Unobserved post-mortem repair cannot alter observed mortal odds. -/
theorem postmortem_preserves_likelihood_ratio
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (laterμ laterν : Kernel Ω Bool) [IsMarkovKernel laterμ] [IsMarkovKernel laterν]
    (select : ℕ → BeliefSlot → Prop) (n : ℕ) (support : 0 < ν.real (study.completed select n)) :
    let archived := Prod.fst ⁻¹' study.completed select n
    (μ ⊗ₘ laterμ).real archived / (ν ⊗ₘ laterν).real archived =
      likelihoodRatio μ ν (study.completed select n) support := by
  dsimp only
  rw [study.postmortem_marginal μ, study.postmortem_marginal ν]
  rfl

/-- Contrast with an *observed* post-mortem encounter: if the post-mortem
encounter itself is actually observed (`×ˢ {true}`), a constant forecast of `q`
multiplies the joint probability mass by `q`, while the mortal-only marginal
remains unchanged. -/
theorem observed_postmortem_encounter (μ : Measure Ω) [IsProbabilityMeasure μ] (q : unitInterval)
    (select : ℕ → BeliefSlot → Prop) (n : ℕ) :
    let later := Kernel.const Ω (bernoulliMeasure true false q)
    (μ ⊗ₘ later).real (study.completed select n ×ˢ {true}) =
      μ.real (study.completed select n) * (q : ℝ) := by
  intro later
  have hm : MeasurableSet (study.completed select n) :=
    (measurable_prefixEvent (study.liveVisit select) n).inter (study.deathVisit select n).measurable
  have hit : (bernoulliMeasure true false q).real {true} = (q : ℝ) :=
    bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton _) rfl (by decide)
  rw [measureReal_def, Measure.compProd_apply_prod hm (measurableSet_singleton _)]
  simp only [later, Kernel.const_apply, lintegral_const, Measure.restrict_apply_univ,
    ENNReal.toReal_mul]
  rw [← measureReal_def, hit, mul_comm]
  rfl

end MortalStudy

/-! ## Reserved weight: the floor that matches the collapse

Why does `w = 0` collapse toward `0` while `w > 0` pins the Bayes factor inside
`[w, w + (1 - w) * q^n]`?
Here we form the exact mixture `reservedForecast ν other w = w • ν + (1 - w) • other`,
putting reserve weight `w ∈ [0, 1]` on a lawful-order sub-policy matching the
rival baseline `ν` and remaining weight `1 - w` on a selective-prevention policy
`other` (whose ratio `r` is at most `q^n` under a cap `q`).
- `reserved_weight_ratio` proves `BF = w + (1 - w) * r`.
- `reserved_weight_floor` proves `w ≤ BF` for every event and record length `n`.
- Combining `reserved_weight_floor`, `reserved_weight_ratio`, and
  `PainPanel.selective_prevention_bound` (`r ≤ q^n`) yields the exact bracket
  `BF ∈ [w, w + (1 - w) * q^n]` displayed in `DDF.Kernel.LogicEngine.evalHinge5`.
- `PainPanel.reserved_weight_limit` proves `BF → w` as `n → ∞`, showing collapse
  to `0` occurs if and only if `w = 0`. -/

/-- Mixture forecast giving lawful-order reserve weight `w` to the rival
baseline `ν` (which prices every mortal record identically to `ν`) and weight
`1 - w` to an interventionist policy `other`. -/
def reservedForecast (ν other : Measure Ω) (w : unitInterval) : Measure Ω :=
  ENNReal.ofReal w • ν + ENNReal.ofReal (1 - w) • other

instance (ν other : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure other]
    (w : unitInterval) : IsProbabilityMeasure (reservedForecast ν other w) where
  measure_univ := by
    simp only [reservedForecast, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add w.property.1 (sub_nonneg.mpr w.property.2)]
    simp

/-- Real-valued probability mass of `reservedForecast ν other w` on any event `e`:
exact convex combination `w * ν(e) + (1 - w) * other(e)`. -/
theorem reservedForecast_mass (ν other : Measure Ω) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure other] (w : unitInterval) (e : Set Ω) :
    (reservedForecast ν other w).real e =
      (w : ℝ) * ν.real e + (1 - (w : ℝ)) * other.real e := by
  simp only [reservedForecast, measureReal_def, add_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal w.property.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr w.property.2)]

/-- Flagship Hinge 5 mixture identity: the Bayes factor of `reservedForecast`
against `ν` equals `w + (1 - w) * likelihoodRatio other ν e`. When the other
policy satisfies `r ≤ q^n`, this immediately gives `BF ≤ w + (1 - w) * q^n`. -/
theorem reserved_weight_ratio (ν other : Measure Ω) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure other] (w : unitInterval) (e : Set Ω) (supported : 0 < ν.real e) :
    likelihoodRatio (reservedForecast ν other w) ν e supported =
      (w : ℝ) + (1 - (w : ℝ)) * likelihoodRatio other ν e supported := by
  change (reservedForecast ν other w).real e / ν.real e =
    (w : ℝ) + (1 - (w : ℝ)) * (other.real e / ν.real e)
  rw [reservedForecast_mass, add_div, mul_div_assoc, mul_div_assoc, div_self supported.ne',
    mul_one]

/-- Flagship Hinge 5 lower floor: because `(1 - w) * r ≥ 0`, any forecast with
reserve weight `w` satisfies `w ≤ BF` on every event and every record length `n`. -/
theorem reserved_weight_floor (ν other : Measure Ω) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure other] (w : unitInterval) (e : Set Ω) (supported : 0 < ν.real e) :
    (w : ℝ) ≤ likelihoodRatio (reservedForecast ν other w) ν e supported := by
  rw [reserved_weight_ratio]
  have rest : 0 ≤ (1 - (w : ℝ)) * likelihoodRatio other ν e supported :=
    mul_nonneg (sub_nonneg.mpr w.property.2) (div_nonneg measureReal_nonneg measureReal_nonneg)
  linarith

/-- Any strictly positive reserve weight `w > 0` prevents the joint likelihood
ratio from tending to `0` along any growing sequence of records. -/
theorem reserved_weight_blocks_collapse (ν other : Measure Ω) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure other] (w : unitInterval) (hw : 0 < (w : ℝ)) (record : ℕ → Set Ω)
    (rival : ∀ n, 0 < ν.real (record n)) :
    ¬ Tendsto (fun n => likelihoodRatio (reservedForecast ν other w) ν (record n) (rival n))
      atTop (nhds 0) := by
  intro collapse
  obtain ⟨n, low⟩ := ((tendsto_order.1 collapse).2 _ hw).exists
  exact (not_lt_of_ge (reserved_weight_floor ν other w _ (rival n))) low

/-- On the pre-human animal pain panel, any positive reserve weight `w > 0`
blocks evidential collapse to `0` as episodes accumulate. -/
theorem PainPanel.reserve_blocks_collapse {Site : Type*} {firstHuman : ℕ}
    (panel : PainPanel Ω Site firstHuman) (biology other : Measure Ω)
    [IsProbabilityMeasure biology] [IsProbabilityMeasure other] (w : unitInterval)
    (hw : 0 < (w : ℝ)) (rival : ∀ n, 0 < biology.real (panel.history n)) :
    ¬ Tendsto (fun n => likelihoodRatio (reservedForecast biology other w) biology
        (panel.history n) (rival n)) atTop (nhds 0) :=
  reserved_weight_blocks_collapse biology other w hw _ rival

/-- Exact asymptotic limit for the animal pain panel: when the selective
sub-policy `other` meets a uniform strict incidence cap `c < 1` (`q < 1`), the
joint Bayes factor of the reserved forecast converges exactly to `w`. Thus it
collapses to `0` if and only if `w = 0`. -/
theorem PainPanel.reserved_weight_limit {Site : Type*} {firstHuman : ℕ}
    (panel : PainPanel Ω Site firstHuman) (biology other : Measure Ω)
    [IsProbabilityMeasure biology] [IsProbabilityMeasure other] (w : unitInterval)
    {c : ℝ} (hc : 0 ≤ c) (strict : c < 1) (rival : ∀ n, 0 < biology.real (panel.history n))
    (cap : ∀ i, 0 < other.real (panel.history i) →
      stepRatio other biology (panel.history i) (panel.episode i).event ≤ c) :
    Tendsto (fun n => likelihoodRatio (reservedForecast biology other w) biology
        (panel.history n) (rival n)) atTop (nhds (w : ℝ)) := by
  have zero := panel.selective_prevention_tends_to_zero other biology hc strict rival cap
  have lim := (zero.const_mul (1 - (w : ℝ))).const_add (w : ℝ)
  simpa only [reserved_weight_ratio, mul_zero, add_zero] using lim

/-- Converse structural insight: a forecast with positive reserve weight `w > 0`
cannot obey a uniform strict incidence cap `c < 1` across all episodes. The
uniform-cap premise of `selective_prevention_tends_to_zero` implicitly asserts
`w = 0` (no lawful-order reserve). -/
theorem PainPanel.reserve_refutes_uniform_cap {Site : Type*} {firstHuman : ℕ}
    (panel : PainPanel Ω Site firstHuman) (biology other : Measure Ω)
    [IsProbabilityMeasure biology] [IsProbabilityMeasure other] (w : unitInterval)
    (hw : 0 < (w : ℝ)) {c : ℝ} (hc : 0 ≤ c) (strict : c < 1)
    (rival : ∀ n, 0 < biology.real (panel.history n)) :
    ¬ ∀ i, 0 < (reservedForecast biology other w).real (panel.history i) →
      stepRatio (reservedForecast biology other w) biology (panel.history i)
        (panel.episode i).event ≤ c :=
  fun cap => panel.reserve_blocks_collapse biology other w hw rival
    (panel.selective_prevention_tends_to_zero _ biology hc strict rival cap)

/-- The mortal hiddenness study. With reserved weight `w` the lifetime ratio of
every completed record is at least `w`, whatever its length. -/
theorem MortalStudy.reserve_floor (study : MortalStudy Ω) (ν other : Measure Ω)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure other] (w : unitInterval)
    (select : ℕ → BeliefSlot → Prop) (n : ℕ) (support : 0 < ν.real (study.completed select n)) :
    (w : ℝ) ≤ likelihoodRatio (reservedForecast ν other w) ν (study.completed select n) support :=
  reserved_weight_floor ν other w _ support

/-- The mortal hiddenness study. Positive reserved weight blocks the collapse
along lifetimes of growing length. -/
theorem MortalStudy.reserve_blocks_collapse (study : MortalStudy Ω) (ν other : Measure Ω)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure other] (w : unitInterval) (hw : 0 < (w : ℝ))
    (select : ℕ → BeliefSlot → Prop) (support : ∀ n, 0 < ν.real (study.completed select n)) :
    ¬ Tendsto (fun n => likelihoodRatio (reservedForecast ν other w) ν
        (study.completed select n) (support n)) atTop (nhds 0) :=
  reserved_weight_blocks_collapse ν other w hw _ support

/-! ## Later restoration and the recorded pain -/

/-- Marginalizing any later coordinate preserves the mass of every recorded event. -/
theorem later_marginal {β : Type*} [MeasurableSpace β] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (later : Kernel Ω β) [IsMarkovKernel later] {e : Set Ω} (he : MeasurableSet e) :
    (μ ⊗ₘ later).real (Prod.fst ⁻¹' e) = μ.real e := by
  rw [measureReal_def, ← Measure.fst_apply (ρ := μ ⊗ₘ later) he, Measure.fst_compProd]
  rfl

/-- The animal half of the postmortem result. No later restoration forecast,
even one that differs between the two models, changes the likelihood ratio of
the recorded pain panel. -/
theorem later_restoration_preserves_pain_ratio {β Site : Type*} [MeasurableSpace β]
    {firstHuman : ℕ} (panel : PainPanel Ω Site firstHuman) (design biology : Measure Ω)
    [IsProbabilityMeasure design] [IsProbabilityMeasure biology]
    (laterD laterB : Kernel Ω β) [IsMarkovKernel laterD] [IsMarkovKernel laterB] (n : ℕ)
    (rival : 0 < biology.real (panel.history n)) :
    (design ⊗ₘ laterD).real (Prod.fst ⁻¹' panel.history n) /
        (biology ⊗ₘ laterB).real (Prod.fst ⁻¹' panel.history n) =
      likelihoodRatio design biology (panel.history n) rival := by
  rw [later_marginal design laterD (measurable_prefixEvent panel.episode n),
    later_marginal biology laterB (measurable_prefixEvent panel.episode n)]
  rfl

/-! ## Moral appraisal separation and non-speaking animal welfare

Even when an episode is morally permissible and internally defeated, does the
episode record itself determine whether the sufferer endorses the defeat? And
what happens when the sufferer is a non-human animal unable to speak (`.silent`)?
The theorems below prove both impossibility barriers: no predicate of the
episode alone recovers endorsement (`no_episode_classifier_general`), and
silence cannot distinguish repaired from unrepaired animal distress
(`silence_cannot_classify_animal_repair`), so animal welfare must be audited
directly via baseline-to-review burden traces (`animal_welfare_criterion`). -/

/-- A horror episode paired with the sufferer's own testimony map (`InjuryAppraisal`)
evaluating whether a given good answers a given injury. -/
structure AppraisedHistory (Act Person Receipt Good : Type*) where
  /-- Underlying horror episode (mechanism, standard, sufferer, recovery, and goods). -/
  episode : HorrorEpisode Act Person Receipt Good
  /-- Sufferer's freely expressed testimony (`.endorses`, `.repudiates`, or `.silent`). -/
  testimony : Person → ℕ → Act → Good → HorrorEpisode.InjuryAppraisal

namespace AppraisedHistory

variable {Act Person Receipt Good : Type*}

/-- A freely expressed reply is recorded only at this person's review of this act and good. -/
def atReview (e : HorrorEpisode Act Person Receipt Good) (good : Good)
    (reply : HorrorEpisode.InjuryAppraisal) : AppraisedHistory Act Person Receipt Good := by
  classical
  exact ⟨e, fun person time act g =>
    if (person, time, act, g) = (e.sufferer, e.reviewAt, e.act, good) then reply else .silent⟩

theorem elsewhere_silent (e : HorrorEpisode Act Person Receipt Good) (good : Good)
    (reply : HorrorEpisode.InjuryAppraisal) {person time act g}
    (elsewhere : (person, time, act, g) ≠ (e.sufferer, e.reviewAt, e.act, good)) :
    (atReview e good reply).testimony person time act g = .silent := by
  simp [atReview, elsewhere]

/-- Even when several goods answer the injury, only a good the victim actually
endorsed as answering it can supply the endorsement witness. -/
theorem verdict_at_review {e : HorrorEpisode Act Person Receipt Good} (internal : e.InternalDefeat)
    {good : Good} (personal : good ∈ e.personalGoods) (reply : HorrorEpisode.InjuryAppraisal) :
    e.EndorsedDefeat (atReview e good reply).testimony ↔ reply = .endorses := by
  constructor
  · rintro ⟨_, g, _, said⟩
    by_cases same : g = good
    · subst g
      simpa [atReview] using said
    · simp [atReview, same] at said
  · rintro rfl
    exact ⟨internal, good, personal, by simp [atReview]⟩

/-- Both histories inherit exactly the same permissible, internally defeated
episode. Their replies differ only at its injury-specific review. -/
theorem adams_countermodel :
    let e := delayedEpisode false true 1
    let yes := atReview e () .endorses
    let no := atReview e () .repudiates
    yes.episode = no.episode ∧ yes.episode.Permissible ∧
      yes.episode.InternalDefeat ∧ no.episode.InternalDefeat ∧
      yes.episode.EndorsedDefeat yes.testimony ∧ ¬ no.episode.EndorsedDefeat no.testimony := by
  intro e yes no
  obtain ⟨resolved, good, _⟩ := adams_endorsement_separation
  have internal : e.InternalDefeat := resolved.2.2.2.1
  exact ⟨rfl, resolved.2.2.1, internal, internal,
    (verdict_at_review internal good _).2 rfl,
    fun h => by cases (verdict_at_review internal good _).1 h⟩

/-- Even access to the entire underlying episode cannot recover endorsement on
all permissible histories. The same input would require opposite verdicts. -/
theorem no_episode_classifier :
    ¬ ∃ judge : HorrorEpisode Bool Unit Unit Unit → Prop,
      ∀ h : AppraisedHistory Bool Unit Unit Unit, h.episode.Permissible →
        (judge h.episode ↔ h.episode.EndorsedDefeat h.testimony) := by
  rintro ⟨judge, correct⟩
  let e := delayedEpisode false true 1
  let yes := atReview e () .endorses
  let no := atReview e () .repudiates
  obtain ⟨_, permit, _, _, accepts, rejects⟩ := adams_countermodel
  exact rejects ((correct no permit).1 ((correct yes permit).2 accepts))

/-- The same result on any carriers. Every internally defeated episode admits
both verdicts, so no test of the episode alone recovers endorsement. -/
theorem no_episode_classifier_general (e : HorrorEpisode Act Person Receipt Good)
    (permit : e.Permissible) (internal : e.InternalDefeat) :
    ¬ ∃ judge : HorrorEpisode Act Person Receipt Good → Prop,
      ∀ h : AppraisedHistory Act Person Receipt Good, h.episode.Permissible →
        (judge h.episode ↔ h.episode.EndorsedDefeat h.testimony) := by
  rintro ⟨judge, correct⟩
  obtain ⟨good, personal⟩ := internal.2.2.2
  have yes := (correct (atReview e good .endorses) permit).2
    ((verdict_at_review internal personal _).2 rfl)
  have no := (correct (atReview e good .repudiates) permit).1 yes
  cases (verdict_at_review internal personal _).1 no

end AppraisedHistory

/-- For an animal unable to testify, the measured criterion checks the same
bearer's acute excess burden and its return to the baseline at review. -/
theorem animal_welfare_criterion {Animal : Type*} (p : ObservationProtocol Animal)
    (trace : DistressTrace Animal) :
    classifyAtReview p trace = some .redressedHorror ↔
      trace.Covered p ∧
      p.threshold ≤ (trace.burden p.acute p.key : ℝ) - trace.burden p.baseline p.key ∧
      trace.burden p.review p.key ≤ trace.burden p.baseline p.key := by
  classical
  by_cases covered : trace.Covered p
  · simp [classifyAtReview, DistressTrace.observedWelfare, covered, DistressTrace.welfare,
      WelfareHistory.loss, le_max_iff, p.threshold_pos.not_ge, apply_ite]
    split_ifs <;> simp_all <;> linarith
  · simp [classifyAtReview, DistressTrace.observedWelfare, covered]

/-- With the same animal, acute injury and coverage, welfare turns on the review
reading. Silence can accompany either outcome. -/
theorem silence_cannot_classify_animal_repair :
    ¬ ∃ judge : HorrorEpisode.InjuryAppraisal → Prop, ∀ intensity : ℝ≥0,
      judge .silent ↔ classifyAtReview CommunityMember.animalProtocol
        (CommunityMember.animalTrace intensity) = some .redressedHorror := by
  rintro ⟨judge, correct⟩
  have verdict (i : ℝ≥0) :
      classifyAtReview CommunityMember.animalProtocol (CommunityMember.animalTrace i) =
        some .redressedHorror ↔ i = 0 := by
    rw [animal_welfare_criterion, and_iff_right (CommunityMember.animal_observed i)]
    simp [CommunityMember.animalProtocol,
      ObservationProtocol.threeReadings, CommunityMember.animalTrace, DistressTrace.burden]
  have silent := (correct 0).2 ((verdict 0).2 rfl)
  exact one_ne_zero ((verdict 1).1 ((correct 1).1 silent))

end

end DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness
