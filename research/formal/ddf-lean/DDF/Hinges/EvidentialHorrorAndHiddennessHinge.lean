import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Reality.GoodPrivationAndSuffering
import DDF.Reality.TruthEncounterAndEpistemicLight

/-!
# Hinge 2: Evidential Horrors, Missed Reasons, and Divine Hiddenness

## What is this Hinge arguing over?
Hinge 2 evaluates the evidential challenge of horrific suffering and divine
hiddenness between a relational theistic hypothesis `G` and a rival hypothesis
`N` (such as naturalism or an indifferent ground). Specifically, it separates
and analyzes four questions that are often blurred together:
1. **The noseeum / sighting trade-off:** When we search for a morally justifying
   reason for a horror and find none, does that miss lower the odds of `G`?
2. **Temporal hiddenness:** How should periods of deprived seeking and capable,
   nonresistant nonbelief be counted, and does a later joyful encounter erase
   earlier deprivation?
3. **Moral permission, personal defeat, and endorsement:** What separates an
   act's moral permissibility, an individual victim's internal defeat of horror,
   the victim's own endorsement of that defeat, and a complete date-by-date
   warrant for delayed encounter?
4. **Mortal likelihood ratios vs. unobserved post-mortem repair:** Even when a
   horror is morally permissible and eventually resolved, what happens to the
   observed mortal Bayes factor?

## Why does Lean leave Hinge 2 open instead of faking a proof?
Logic alone cannot invent the predictive probabilities that `G` and `N` assign
to detecting reasons or to observing mortal suffering and hiddenness. All
evidential verdicts depend on explicit, pre-registered forecast inputs
(`DetectionForecast`, finite joint distributions, or probability measures
`G N : Measure Ω`).
- **Why unobserved post-mortem repair cannot alter observed mortal odds:** On a
  common sample space `Ω`, the likelihood ratio of any observed mortal record
  `cost` depends strictly on the mortal marginal probabilities `G.real cost` and
  `N.real cost`. Any *unobserved* post-mortem coordinate integrates out of the
  mortal marginal (formalized explicitly via Markov kernels in Hinge 5's
  `MortalStudy.postmortem_preserves_likelihood_ratio` using the `Observation`,
  `chance`, and `likelihoodRatio` framework defined in the `Sequential` section
  below). Only an *actually observed* resolution event `resolved` enters the
  chain rule (`observed_resolution_factor`, `resolution_offsets_cost_iff`).
- **Why a missing frozen mortal forecast yields `ForecastMissing`:** In the
  downstream kernel evaluator (`DDF.Kernel.LogicEngine.evalHinge2`), when no
  frozen differential mortal forecast is supplied (leaving the declared mortal
  ratio neutral at `1` in mortal-marginal mode), the engine returns
  `ForecastMissing` instead of fabricating an evidential win for either side.

## Inputs and outputs
**Inputs fed into this Hinge:**
- `DetectionForecast`: conditional probabilities `underG` and `underN` in
  `[0, 1]` that a search detects a justifying reason, given the injury and
  search conditions.
- `EncounterSlot` and `BeliefSlot`: per-period records of seeking,
  nonresistance, access, joy, capacity, hearing the question, and belief.
- `DelayAccount` and an external warrant predicate `warrants : ℕ → Ground → Prop`.
- `HorrorEpisode`, `RelationalHistory`, and sufferer testimony `InjuryAppraisal`.
- Common-sample-space measures `G N : Measure Ω` and measurable `Observation Ω`
  events (`record`, `sighting`, `resolved`).

**Main outputs and proved theorems:**
- **Sighting/miss conservation (`sighting_and_miss_balance`,
  `free_miss_iff_worthless_sighting`, `miss_costs_iff_sighting_pays`):** A miss
  is evidentially free for `G` if and only if a sighting would have been
  worthless for `G`; any claim that sightings confirm `G` forces misses to cost `G`.
- **Irreversible temporal records (`later_joy_preserves_deprivation`,
  `unheard_nonseeker_interval`, `ungrounded_slot_refutes_account`):** Later joy
  never wipes out earlier deprived slots, and capable nonresistant nonbelievers
  who never heard the question still register willing-nonbelief time.
- **Independence of moral burdens (`three_burdens_independent`,
  `delayed_full_account`, `adams_endorsement_separation`,
  `aggregate_surplus_without_internal_defeat`):** Permission, individual defeat,
  sufferer endorsement, and delay warrants are mutually independent, and
  bystander surplus never defeats a victim's horror.
- **Persistent evidential penalty (`resolved_history_evidential_penalty`,
  `resolution_with_arbitrary_adverse_factor`):** A fully permissible, internally
  defeated, completely accounted episode can still carry an arbitrarily strong
  adverse Bayes factor on its mortal record and missed searches.
- **Exact sequential Bayes chain rule (`ratio_split`,
  `observed_resolution_factor`, `resolution_offsets_cost_iff`,
  `record_and_miss_odds`, `record_miss_and_resolution_odds`):** Tracks the
  exact product of mortal record, missed-search, and observed-resolution
  likelihood ratios on one shared sample space.
-/

namespace DDF.Hinges.EvidentialHorrorAndHiddennessHinge

open DDF.Foundations.ProbabilityAndBayesianInference
open DDF.Reality.GoodPrivationAndSuffering
open DDF.Reality.TruthEncounterAndEpistemicLight

noncomputable section

/-! ## Detection forecasts: the noseeum and sighting trade-off -/

/-- Conditional probabilities that a search for a justifying reason succeeds
(a "sighting"), given the injury and search conditions, under relational theism
`G` and under rival `N`. -/
structure DetectionForecast where
  /-- Probability of detecting a justifying reason under relational theism `G`. -/
  underG : unitInterval
  /-- Probability of detecting a justifying reason under the rival hypothesis `N`. -/
  underN : unitInterval

namespace DetectionForecast

/-- Bayes factor of a *missed* search ("noseeum"): `(1 - underG) / (1 - underN)`.
Well-defined and finite whenever the rival `N` assigns strictly positive
probability to a miss (`underN < 1`). -/
def noseeumBF (d : DetectionForecast) (hn : (d.underN : ℝ) < 1) : ℝ :=
  BayesFactor (1 - d.underG) (1 - d.underN)
    (sub_nonneg.mpr d.underG.property.2) (sub_pos.mpr hn)

/-- Definitional unfolding of `noseeumBF` as `(1 - underG) / (1 - underN)`. -/
theorem factor_eq (d : DetectionForecast) (hn : (d.underN : ℝ) < 1) :
    d.noseeumBF hn = (1 - (d.underG : ℝ)) / (1 - (d.underN : ℝ)) := rfl

/-- Exact sign of a missed search: a miss counts against `G` (`< 1`) iff `G`
predicted higher detection than `N`, is neutral (`= 1`) iff both predicted the
same detection rate, and favors `G` (`> 1`) iff `N` predicted higher detection.
No minimum gap size is needed for the directional verdict. -/
theorem factor_directions (d : DetectionForecast) (hn : (d.underN : ℝ) < 1) :
    (d.noseeumBF hn < 1 ↔ (d.underN : ℝ) < d.underG) ∧
    (d.noseeumBF hn = 1 ↔ (d.underG : ℝ) = d.underN) ∧
    (1 < d.noseeumBF hn ↔ (d.underG : ℝ) < d.underN) := by
  rw [factor_eq, div_lt_one (sub_pos.mpr hn), div_eq_iff (sub_pos.mpr hn).ne',
    one_lt_div (sub_pos.mpr hn)]
  exact ⟨by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith, by constructor <;> intro h <;> linarith⟩

/-- Exact sensitivity threshold: a miss shrinks `G`'s odds to at most fraction
`c` of their prior value if and only if `underG ≥ 1 - c * (1 - underN)`. -/
theorem factor_le_cutoff_iff (d : DetectionForecast) (hn : (d.underN : ℝ) < 1) (c : ℝ) :
    d.noseeumBF hn ≤ c ↔ 1 - c * (1 - (d.underN : ℝ)) ≤ d.underG := by
  rw [factor_eq, div_le_iff₀ (sub_pos.mpr hn)]
  constructor <;> intro h <;> linarith

/-- Robustness over a whole family of detection forecasts: if a single worst-case
member attains the lowest `G`-detection and highest `N`-detection across the
family, then every forecast in the family meets adverse cutoff `c` iff that
worst-case endpoint does. -/
theorem uniform_cutoff_iff {family : Set DetectionForecast} {worst : DetectionForecast}
    (attained : worst ∈ family) (hn : (worst.underN : ℝ) < 1)
    (bounds : ∀ d ∈ family, (worst.underG : ℝ) ≤ d.underG ∧ (d.underN : ℝ) ≤ worst.underN)
    {c : ℝ} (hc : 0 ≤ c) :
    (∀ d, ∀ hd : d ∈ family, d.noseeumBF ((bounds d hd).2.trans_lt hn) ≤ c) ↔
      1 - c * (1 - (worst.underN : ℝ)) ≤ worst.underG := by
  constructor
  · intro all
    exact (worst.factor_le_cutoff_iff hn c).1 (all worst attained)
  · intro endpoint d hd
    obtain ⟨g, n⟩ := bounds d hd
    apply (d.factor_le_cutoff_iff (n.trans_lt hn) c).2
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_left n 1) hc) 1).trans
      (endpoint.trans g)

/-- Direct Bayes conditioning on prior probability `p` and miss likelihoods
`(1 - underG, 1 - underN)` equals multiplying prior odds `p / (1 - p)` by
`noseeumBF`, including the zero-numerator boundary case. -/
theorem miss_joint_odds (d : DetectionForecast) (hn : (d.underN : ℝ) < 1)
    (p : unitInterval) (hp : (p : ℝ) < 1) :
    (p * (1 - (d.underG : ℝ))) / ((1 - (p : ℝ)) * (1 - (d.underN : ℝ))) =
      PosteriorOdds ((p : ℝ) / (1 - p)) [d.noseeumBF hn] := by
  have supported := mul_pos (sub_pos.mpr hp) (sub_pos.mpr hn)
  apply (div_eq_iff supported.ne').2
  simp only [PosteriorOdds, List.prod_cons, List.prod_nil, mul_one, factor_eq]
  field_simp [(sub_pos.mpr hp).ne', (sub_pos.mpr hn).ne']

/-- For any positive prior odds, a missed search strictly lowers posterior odds
of `G` iff `underN < underG`. -/
theorem odds_decrease_iff (d : DetectionForecast) (hn : (d.underN : ℝ) < 1)
    {prior : ℝ} (positive : 0 < prior) :
    PosteriorOdds prior [d.noseeumBF hn] < prior ↔ (d.underN : ℝ) < d.underG := by
  simpa [PosteriorOdds] using
    (mul_lt_mul_iff_right₀ positive (b := d.noseeumBF hn) (c := 1)).trans
      (d.factor_directions hn).1

/-- For any positive prior odds, a missed search leaves posterior odds unchanged
iff `underG = underN`. -/
theorem odds_unchanged_iff (d : DetectionForecast) (hn : (d.underN : ℝ) < 1)
    {prior : ℝ} (positive : 0 < prior) :
    PosteriorOdds prior [d.noseeumBF hn] = prior ↔ (d.underG : ℝ) = d.underN := by
  have same : prior * d.noseeumBF hn = prior ↔ d.noseeumBF hn = 1 := mul_eq_left₀ positive.ne'
  simpa [PosteriorOdds] using same.trans (d.factor_directions hn).2.1

/-- Detection certainty under G rules G out on a miss. Certainty under N
requires inspecting support directly, including the jointly impossible case. -/
theorem support_at_certainty (d : DetectionForecast) :
    (∀ hn : (d.underN : ℝ) < 1, d.noseeumBF hn = 0 ↔ (d.underG : ℝ) = 1) ∧
    ((d.underN : ℝ) = 1 →
      supportOdds (1 - d.underG) (1 - d.underN)
          (sub_nonneg.mpr d.underG.property.2) (sub_nonneg.mpr d.underN.property.2) =
        if (d.underG : ℝ) < 1 then .leftOnly else .impossible) := by
  constructor
  · intro hn
    rw [factor_eq, div_eq_zero_iff]
    have := (sub_pos.mpr hn).ne'
    constructor
    · rintro (h | h) <;> linarith
    · intro h
      exact Or.inl (by rw [h, sub_self])
  · intro hn
    simp [supportOdds, hn, sub_pos]

/-- Both hypotheses assign a miss positive probability for every interior q.
This family realizes weak and arbitrarily strong adverse factors. -/
def calibrated (q : unitInterval) : DetectionForecast where
  underG := ⟨1 - (q : ℝ) / 2, by constructor <;> linarith [q.property.1, q.property.2]⟩
  underN := ⟨1 / 2, by norm_num⟩

theorem calibrated_factor (q : unitInterval) :
    (calibrated q).noseeumBF (by change (1 : ℝ) / 2 < 1; norm_num) = q := by
  rw [factor_eq]
  change (1 - (1 - (q : ℝ) / 2)) / (1 - 1 / 2) = _
  ring

/-- A finite observer model puts equal weight on each observation state. -/
def detectionRate {n : ℕ} (populated : 0 < n) (detected : Finset (Fin n)) : unitInterval := by
  have pos : (0 : ℝ) < n := by exact_mod_cast populated
  have bound : detected.card ≤ n := by simpa using Finset.card_le_univ detected
  exact ⟨(detected.card : ℝ) / n, div_nonneg (Nat.cast_nonneg _) pos.le,
    (div_le_one pos).2 (by exact_mod_cast bound)⟩

/-- The very same observer state misses under both hypotheses. Counting states
gives three detections against one, so equal prior odds fall to one third. -/
theorem shared_miss_costs_odds :
    ∃ (g n : Finset (Fin 4)) (observer : Fin 4),
      observer ∉ g ∧ observer ∉ n ∧
      let d : DetectionForecast := ⟨detectionRate (by decide) g, detectionRate (by decide) n⟩
      ∃ hn : (d.underN : ℝ) < 1, d.noseeumBF hn = 1 / 3 ∧
        PosteriorOdds 1 [d.noseeumBF hn] = 1 / 3 := by
  let g : Finset (Fin 4) := {0, 1, 2}
  let n : Finset (Fin 4) := {0}
  have gc : g.card = 3 := by decide
  have nc : n.card = 1 := by decide
  let d : DetectionForecast := ⟨detectionRate (by decide) g, detectionRate (by decide) n⟩
  have hn : (d.underN : ℝ) < 1 := by norm_num [d, detectionRate, nc]
  have ratio : d.noseeumBF hn = 1 / 3 := by norm_num [factor_eq, d, detectionRate, gc, nc]
  refine ⟨g, n, 3, by decide, by decide, hn, ratio, ?_⟩
  simpa only [PosteriorOdds, List.prod_cons, List.prod_nil, mul_one, one_mul] using ratio

end DetectionForecast

namespace DetectionForecast

/-- The factor a sighting carries. It is finite when N gives a sighting positive chance. -/
def sightingBF (d : DetectionForecast) (hp : 0 < (d.underN : ℝ)) : ℝ :=
  BayesFactor d.underG d.underN d.underG.property.1 hp

theorem sighting_eq (d : DetectionForecast) (hp : 0 < (d.underN : ℝ)) :
    d.sightingBF hp = (d.underG : ℝ) / (d.underN : ℝ) := rfl

/-- The same two numbers price a sighting and a miss. Weighted by the rival's own
chances of each outcome, the two factors average to one. -/
theorem sighting_and_miss_balance (d : DetectionForecast) (hp : 0 < (d.underN : ℝ))
    (hn : (d.underN : ℝ) < 1) :
    (d.underN : ℝ) * d.sightingBF hp + (1 - (d.underN : ℝ)) * d.noseeumBF hn = 1 := by
  have h0 := hp.ne'
  have h1 := (sub_pos.mpr hn).ne'
  have hit : (d.underN : ℝ) * ((d.underG : ℝ) / d.underN) = d.underG := by field_simp
  have miss : (1 - (d.underN : ℝ)) * ((1 - (d.underG : ℝ)) / (1 - (d.underN : ℝ))) =
      1 - d.underG := by field_simp
  rw [sighting_eq, factor_eq, hit, miss]
  ring

/-- A miss is free exactly when a sighting is worthless. A reply that makes
every miss cost nothing also gives up every claimed sighting. -/
theorem free_miss_iff_worthless_sighting (d : DetectionForecast) (hp : 0 < (d.underN : ℝ))
    (hn : (d.underN : ℝ) < 1) : d.noseeumBF hn = 1 ↔ d.sightingBF hp = 1 := by
  rw [(d.factor_directions hn).2.1, sighting_eq, div_eq_one_iff_eq hp.ne']

/-- A miss costs G exactly when a sighting would have counted for G. -/
theorem miss_costs_iff_sighting_pays (d : DetectionForecast) (hp : 0 < (d.underN : ℝ))
    (hn : (d.underN : ℝ) < 1) : d.noseeumBF hn < 1 ↔ 1 < d.sightingBF hp := by
  rw [(d.factor_directions hn).1, sighting_eq, one_lt_div hp]

end DetectionForecast

/-! ## Temporal hiddenness, deprivation, and moral horror episodes

This section tracks equal-duration time slots to separate active deprived
seeking from passive willing nonbelief, proves that later joy never erases
earlier deprivation, and formalizes the full moral structure of a horror
episode (permission, personal defeat, sufferer endorsement, and delay warrant). -/

/-- State of a person's relational encounter during one equal-duration period. -/
structure EncounterSlot where
  /-- Whether the person is actively seeking encounter during this period. -/
  seeking : Prop
  /-- Whether the person is open and nonresistant to encounter. -/
  nonresistant : Prop
  /-- Whether an adequate opportunity for encounter is actually accessible. -/
  accessible : Prop
  /-- Whether the person experiences joy in encounter during this period. -/
  joy : Prop

/-- Deprived seeking in a single slot: actively seeking and nonresistant, yet
lacking access to encounter. -/
def EncounterSlot.Deprived (x : EncounterSlot) : Prop :=
  x.seeking ∧ x.nonresistant ∧ ¬ x.accessible

/-- Joyful encounter in a single slot: access is present and joy is experienced. -/
def EncounterSlot.JoyfulEncounter (x : EncounterSlot) : Prop := x.accessible ∧ x.joy

/-- Extends `EncounterSlot` with epistemic coordinates so nonresistant nonbelief
can be tracked even when a person has never heard the question or begun active
seeking (the Schellenberg-style nonresistant nonbeliever case). -/
structure BeliefSlot extends EncounterSlot where
  /-- Cognitive and relational capacity for belief or relationship. -/
  capable : Prop
  /-- Whether the person has even encountered the relevant question. -/
  heardQuestion : Prop
  /-- Whether the person currently believes. -/
  believes : Prop

/-- Nonresistant, capable nonbelief in a single slot, regardless of whether the
person is actively searching or has ever heard the question. -/
def BeliefSlot.WillingNonbelief (x : BeliefSlot) : Prop :=
  x.capable ∧ x.nonresistant ∧ ¬ x.believes

/-- In a testimony model, an adequate opportunity supplies the access coordinate.
Seeking, willingness and experienced joy are separate observations. -/
def EncounterSlot.ofContext {W I : Type*} (c : EncounterContext W I)
    (seeking willing joy : Prop) : EncounterSlot := ⟨seeking, willing, AdequateEncounter c, joy⟩

theorem deprived_of_no_light {W I : Type*} {c : EncounterContext W I}
    {seek willing joy : Prop} (hs : seek) (hw : willing) (dark : ¬ AvailableLight c) :
    (EncounterSlot.ofContext c seek willing joy).Deprived :=
  ⟨hs, hw, fun access => dark (adequate_encounter_supplies_truth_and_light access).2⟩

/-- Each natural time indexes one equal-duration period. Endpoints are half open. -/
def deprivedSlots (path : ℕ → EncounterSlot) (start stop : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico start stop).filter fun t => (path t).Deprived

/-- Number of deprived-seeking periods inside `[start, stop)`. -/
def hiddenCost (path : ℕ → EncounterSlot) (start stop : ℕ) : ℕ :=
  (deprivedSlots path start stop).card

/-- Membership characterization for `deprivedSlots`. -/
theorem mem_deprivedSlots {path : ℕ → EncounterSlot} {start stop t : ℕ} :
    t ∈ deprivedSlots path start stop ↔ t ∈ Finset.Ico start stop ∧ (path t).Deprived := by
  classical
  exact Finset.mem_filter

/-- Positive hiddenness cost holds iff at least one date in `[start, stop)` is deprived. -/
theorem hiddenCost_pos_iff {path : ℕ → EncounterSlot} {start stop : ℕ} :
    0 < hiddenCost path start stop ↔ ∃ t, start ≤ t ∧ t < stop ∧ (path t).Deprived := by
  simp only [hiddenCost, Finset.card_pos, Finset.Nonempty, mem_deprivedSlots,
    Finset.mem_Ico, and_assoc]

/-- When deprivation holds across every date in `[start, stop)`, `deprivedSlots`
equals the entire half-open interval `Ico start stop`. -/
theorem deprivedSlots_of_unbroken {path : ℕ → EncounterSlot} {start stop : ℕ}
    (gap : ∀ t ∈ Finset.Ico start stop, (path t).Deprived) :
    deprivedSlots path start stop = Finset.Ico start stop := by
  ext t
  exact mem_deprivedSlots.trans ⟨And.left, fun ht => ⟨ht, gap t ht⟩⟩

/-- An unbroken interval of deprivation has cost equal to its full duration `stop - start`. -/
theorem hiddenCost_of_unbroken {path : ℕ → EncounterSlot} {start stop : ℕ}
    (gap : ∀ t ∈ Finset.Ico start stop, (path t).Deprived) :
    hiddenCost path start stop = stop - start := by
  rw [hiddenCost, deprivedSlots_of_unbroken gap, Nat.card_Ico]

/-- The finite set of dates in `[start, stop)` where the subject is in willing nonbelief. -/
def willingNonbeliefSlots (p : ℕ → BeliefSlot) (start stop : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico start stop).filter fun t => (p t).WillingNonbelief

/-- Separating willing nonbelief from active deprived seeking: a capable,
nonresistant nonbeliever who never heard the question and never actively sought
records full duration `stop - start` in `willingNonbeliefSlots` even while
active-search `hiddenCost` is `0`. -/
theorem unheard_nonseeker_interval {p : ℕ → BeliefSlot} {start stop : ℕ}
    (record : ∀ t ∈ Finset.Ico start stop, (p t).capable ∧ (p t).nonresistant ∧
      ¬ (p t).heardQuestion ∧ ¬ (p t).seeking ∧ ¬ (p t).believes) :
    (willingNonbeliefSlots p start stop).card = stop - start ∧
      hiddenCost (fun t => (p t).toEncounterSlot) start stop = 0 := by
  classical
  constructor
  · rw [willingNonbeliefSlots, Finset.filter_eq_self.mpr, Nat.card_Ico]
    intro t ht
    obtain ⟨capable, willing, _, _, unbelieving⟩ := record t ht
    exact ⟨capable, willing, unbelieving⟩
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨date, deprived⟩ := mem_deprivedSlots.mp ht
    exact (record t date).2.2.2.1 deprived.1

/-- Even a complete revision of future history leaves every earlier deprived
slot untouched if the two trajectories agree on deprivation during `[a, b)`. -/
theorem deprivedSlots_congr {p q : ℕ → EncounterSlot} {a b : ℕ}
    (same : ∀ t ∈ Finset.Ico a b, (p t).Deprived ↔ (q t).Deprived) :
    deprivedSlots p a b = deprivedSlots q a b := by
  ext t
  rw [mem_deprivedSlots, mem_deprivedSlots]
  exact ⟨fun ⟨ht, h⟩ => ⟨ht, (same t ht).1 h⟩, fun ⟨ht, h⟩ => ⟨ht, (same t ht).2 h⟩⟩

/-- Later joy does not rewrite history: inserting a joyful encounter at any
future date `t₂ > t₁` leaves the earlier hiddenness cost on `[t₀, t₁)` strictly
unchanged and strictly positive. -/
theorem later_joy_preserves_deprivation (p : ℕ → EncounterSlot) {t₀ t₁ t₂ : ℕ}
    (nonempty : t₀ < t₁) (later : t₁ < t₂)
    (gap : ∀ t ∈ Finset.Ico t₀ t₁, (p t).Deprived)
    (encounter : EncounterSlot) (joy : encounter.JoyfulEncounter) :
    let q := Function.update p t₂ encounter
    (q t₂).JoyfulEncounter ∧ hiddenCost q t₀ t₁ = hiddenCost p t₀ t₁ ∧
      hiddenCost q t₀ t₁ = t₁ - t₀ ∧ 0 < hiddenCost q t₀ t₁ := by
  intro q
  have same : deprivedSlots q t₀ t₁ = deprivedSlots p t₀ t₁ := by
    apply deprivedSlots_congr
    intro t ht
    have ne := ((Finset.mem_Ico.mp ht).2.trans later).ne
    simp [q, Function.update_of_ne ne]
  have cost := congrArg Finset.card same
  change hiddenCost q t₀ t₁ = hiddenCost p t₀ t₁ at cost
  have measured := cost.trans (hiddenCost_of_unbroken gap)
  exact ⟨by simpa [q] using joy, cost, measured, measured ▸ Nat.sub_pos_of_lt nonempty⟩

/-- A proposed temporal justification for delayed encounter: reports which dates
were deprived and cites candidate justifying grounds for each reported date. -/
structure DelayAccount (Ground : Type*) where
  /-- Set of deprived dates acknowledged by the account. -/
  reported : Finset ℕ
  /-- Set of candidate grounds cited to justify the delay at each date `t`. -/
  cites : ℕ → Set Ground

/-- A `DelayAccount` succeeds on `[start, stop)` iff it acknowledges the exact
set of actual deprived dates and supplies at least one independently warranted
ground for every single one of them. -/
def DelayAccount.AccountsFor {Ground : Type*} (a : DelayAccount Ground)
    (warrants : ℕ → Ground → Prop) (path : ℕ → EncounterSlot) (start stop : ℕ) : Prop :=
  a.reported = deprivedSlots path start stop ∧ ∀ t ∈ a.reported, ∃ g ∈ a.cites t, warrants t g

/-- Even one deprived date lacking any valid warrant refutes every `DelayAccount`
over the interval. -/
theorem ungrounded_slot_refutes_account {Ground : Type*} {warrants : ℕ → Ground → Prop}
    {path : ℕ → EncounterSlot} {start stop t : ℕ} (ht : t ∈ Finset.Ico start stop)
    (deprived : (path t).Deprived) (noGround : ∀ g, ¬ warrants t g) (a : DelayAccount Ground) :
    ¬ a.AccountsFor warrants path start stop := by
  rintro ⟨reports, covers⟩
  obtain ⟨g, _, valid⟩ := covers t (reports.symm ▸ mem_deprivedSlots.mpr ⟨ht, deprived⟩)
  exact noGround g valid

variable {Act Person Receipt Good Ground : Type*}

/-- Relational history separating four distinct observations: the encounter
timeline, which goods a person received, which goods they freely affirmed, and
which goods genuinely answer a particular injury under a particular act. -/
structure RelationalHistory (Act Person Good : Type*) where
  /-- Per-period encounter state for each person. -/
  encounter : Person → ℕ → EncounterSlot
  /-- Goods delivered to `p` by date `t`. -/
  received : Person → ℕ → Set Good
  /-- Goods freely affirmed as good by `p` at date `t`. -/
  affirmed : Person → ℕ → Set Good
  /-- Goods that objectively answer the specific injury caused to `p` by `act`. -/
  answersInjury : Act → Person → Set Good

/-- A complete horror episode bundling causal feasibility, moral permission
standards, the chosen act, the injured sufferer, the horror severity threshold,
the review date, and the relational history. -/
structure HorrorEpisode (Act Person Receipt Good : Type*) where
  /-- Causal mechanism giving feasible acts, welfare courses, and benefits. -/
  mechanism : CausalMechanism Act Person Receipt
  /-- Moral standard specifying required benefit for each person. -/
  standard : PermissionStandard Person
  /-- The act whose permission and aftermath are under review. -/
  act : Act
  /-- The specific injured sufferer whose claim is audited. -/
  sufferer : Person
  /-- Positive severity cutoff classifying a loss as horrific. -/
  threshold : ℝ
  /-- Date at which recovery, encounter, and personal goods are reviewed. -/
  reviewAt : ℕ
  /-- Relational timeline recording encounter, receipts, affirmations, and answers. -/
  relation : RelationalHistory Act Person Good

namespace HorrorEpisode

variable (e : HorrorEpisode Act Person Receipt Good)

/-- Welfare course of the episode's chosen `act`. -/
abbrev course := e.mechanism.course e.act
/-- Encounter timeline of the episode's `sufferer`. -/
abbrev path := e.relation.encounter e.sufferer

/-- Whether the chosen act satisfies `MoralPermissionJustification` (feasible,
adequate, proportionate, and least-harmful among adequate options). -/
def Permissible : Prop := MoralPermissionJustification e.standard e.mechanism e.act e.sufferer

/-- Goods at `reviewAt` that were received by the sufferer, affirmed by the
sufferer, and linked to answering this specific injury. -/
def personalGoods : Set Good :=
  e.relation.received e.sufferer e.reviewAt ∩ e.relation.affirmed e.sufferer e.reviewAt ∩
    e.relation.answersInjury e.act e.sufferer

/-- Internal (personal) defeat of a horror: the injury is genuinely horrific,
the sufferer receives individual welfare redress, enjoys encounter at review,
and possesses at least one personal good answering the wound. Note that this
checks affirmation of the good itself, not yet Adams-style endorsement of its
link to the wound (see `EndorsedDefeat`). -/
def InternalDefeat : Prop :=
  HorrificInjury e.course e.sufferer e.threshold ∧ IndividualRedress e.course e.sufferer ∧
    (e.path e.reviewAt).JoyfulEncounter ∧ e.personalGoods.Nonempty

/-- A sufferer's freely expressed testimony evaluating whether a particular good
genuinely answers their particular wound (Marilyn McCord Adams's endorsement
distinction):
- `endorses`: the sufferer affirms the good as genuinely answering their wound.
- `repudiates`: the sufferer rejects the proposed link between good and wound.
- `silent`: the sufferer offers no testimony (including inability to testify,
  such as non-human animals in Hinge 5). -/
inductive InjuryAppraisal where
  | endorses | repudiates | silent

/-- Endorsed defeat strengthens `InternalDefeat` by requiring the sufferer's
own affirmative endorsement of at least one personal good answering the wound. -/
def EndorsedDefeat (appraisal : Person → ℕ → Act → Good → InjuryAppraisal) : Prop :=
  e.InternalDefeat ∧ ∃ g ∈ e.personalGoods,
    appraisal e.sufferer e.reviewAt e.act g = .endorses

theorem internalDefeat_iff (severe : HorrificInjury e.course e.sufferer e.threshold) :
    e.InternalDefeat ↔
      e.course.loss e.sufferer ≤ e.course.review e.sufferer - e.course.acute e.sufferer ∧
      (e.path e.reviewAt).JoyfulEncounter ∧ e.personalGoods.Nonempty := by
  have lossPos := severe.1.trans_le severe.2
  have injured : e.course.acute e.sufferer < e.course.baseline e.sufferer := by
    simpa [WelfareHistory.loss, lt_max_iff, sub_pos] using lossPos
  simp only [InternalDefeat, severe, true_and, individualRedress_iff_recovery_covers_loss injured]

theorem past_cost_of_internalDefeat (h : e.InternalDefeat) : 0 < e.course.loss e.sufferer :=
  h.1.1.trans_le h.1.2

/-- A safer feasible option delivering the required good challenges permission
even in episodes with personal defeat and a complete temporal account. -/
theorem permissible_iff :
    e.Permissible ↔ e.act ∈ e.mechanism.feasible ∧
      e.standard.required e.sufferer ≤ e.mechanism.benefits.secured e.act e.sufferer ∧
      e.course.loss e.sufferer ≤ e.mechanism.benefits.secured e.act e.sufferer ∧
      ¬ ∃ b ∈ e.mechanism.feasible,
        e.standard.required e.sufferer ≤ e.mechanism.benefits.secured b e.sufferer ∧
        (e.mechanism.course b).loss e.sufferer < e.course.loss e.sufferer := by
  constructor
  · intro h
    refine ⟨h.feasible, h.adequate, h.proportionate, ?_⟩
    rintro ⟨b, hb, adequate, safer⟩
    exact safer.not_ge (h.leastHarm b hb adequate)
  · rintro ⟨feasible, adequate, proportionate, noSafer⟩
    exact ⟨feasible, adequate, proportionate,
      fun b hb ok => le_of_not_gt fun safer => noSafer ⟨b, hb, ok, safer⟩⟩

/-- Every reported period precedes review, including the last period when the
exclusive endpoint is the review date itself. -/
def Resolution (a : DelayAccount Ground) (warrants : ℕ → Ground → Prop) (start stop : ℕ) : Prop :=
  start < stop ∧ stop ≤ e.reviewAt ∧ e.Permissible ∧ e.InternalDefeat ∧
    a.AccountsFor warrants e.path start stop

/-- For a full interval of deprived seeking, this characterizes a resolution by
the sufferer's recovery, relational goods and the reasons covering the actual dates. -/
theorem resolution_iff_of_stop_le_review (a : DelayAccount Ground) (warrants : ℕ → Ground → Prop)
    {start stop : ℕ} (span : start < stop) (byReview : stop ≤ e.reviewAt)
    (severe : HorrificInjury e.course e.sufferer e.threshold)
    (gap : ∀ t ∈ Finset.Ico start stop, (e.path t).Deprived) :
    e.Resolution a warrants start stop ↔ e.Permissible ∧
      e.course.loss e.sufferer ≤ e.course.review e.sufferer - e.course.acute e.sufferer ∧
      (e.path e.reviewAt).JoyfulEncounter ∧ e.personalGoods.Nonempty ∧
      a.reported = Finset.Ico start stop ∧ ∀ t ∈ Finset.Ico start stop, ∃ g ∈ a.cites t, warrants t g := by
  rw [Resolution, e.internalDefeat_iff severe]
  simp only [span, byReview, true_and, DelayAccount.AccountsFor, deprivedSlots_of_unbroken gap]
  constructor
  · rintro ⟨perm, ⟨repair, joy, good⟩, report, reasons⟩
    exact ⟨perm, repair, joy, good, report, report ▸ reasons⟩
  · rintro ⟨perm, repair, joy, good, report, reasons⟩
    exact ⟨perm, ⟨repair, joy, good⟩, report, report.symm ▸ reasons⟩

theorem resolution_iff (a : DelayAccount Ground) (warrants : ℕ → Ground → Prop)
    {start stop : ℕ} (span : start < stop) (later : stop < e.reviewAt)
    (severe : HorrificInjury e.course e.sufferer e.threshold)
    (gap : ∀ t ∈ Finset.Ico start stop, (e.path t).Deprived) :
    e.Resolution a warrants start stop ↔ e.Permissible ∧
      e.course.loss e.sufferer ≤ e.course.review e.sufferer - e.course.acute e.sufferer ∧
      (e.path e.reviewAt).JoyfulEncounter ∧ e.personalGoods.Nonempty ∧
      a.reported = Finset.Ico start stop ∧ ∀ t ∈ Finset.Ico start stop, ∃ g ∈ a.cites t, warrants t g :=
  e.resolution_iff_of_stop_le_review a warrants span later.le severe gap

end HorrorEpisode

/-! ## Witnesses and countermodels -/

/-- One person seeks throughout. At time three that person first enjoys access. -/
def delayedPath (t : ℕ) : EncounterSlot := ⟨True, True, 3 ≤ t, 3 ≤ t⟩

private theorem early_gap {stop : ℕ} (bound : stop ≤ 3) (t : ℕ) (ht : t ∈ Finset.Ico 0 stop) :
    (delayedPath t).Deprived :=
  ⟨trivial, trivial, ((Finset.mem_Ico.mp ht).2.trans_le bound).not_ge⟩

/-- The encounter and receipt occur in every case. The same freely affirmed
good can answer the wound or be unrelated to it. -/
def delayedRelation (Act Person : Type*) (linked : Bool) : RelationalHistory Act Person Unit where
  encounter _ := delayedPath
  received _ t := { _g : Unit | 3 ≤ t }
  affirmed _ t := { _g : Unit | 3 ≤ t }
  answersInjury _ _ := { _g : Unit | linked = true }

def delayedEpisode (safer linked : Bool) (level : ℝ) : HorrorEpisode Bool Unit Unit Unit :=
  ⟨exposureMechanism level safer, protectionStandard, true, (), 1, 3, delayedRelation _ _ linked⟩

/-- In this example a public disclosure would break another person's confidence.
A private meeting becomes feasible at time three. These are the available routes
in the example. Their adequacy as a description of any actual case is a premise. -/
inductive DisclosureRoute where
  | publicNotice | privateMeeting

def DisclosureRoute.available : DisclosureRoute → ℕ → Prop
  | .publicNotice, _ => True
  | .privateMeeting, t => 3 ≤ t

def DisclosureRoute.preservesConfidence : DisclosureRoute → Prop
  | .publicNotice => False
  | .privateMeeting => True

/-- The proposed ground expires as soon as a confidential route becomes feasible. -/
def confidentialityGround (t : ℕ) (_ : Unit) : Prop :=
  ¬ ∃ r : DisclosureRoute, r.available t ∧ r.preservesConfidence

theorem confidentialityGround_iff (t : ℕ) : confidentialityGround t () ↔ t < 3 := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge fun late => h ⟨.privateMeeting, late, trivial⟩
  · rintro early ⟨r, ready, safe⟩
    cases r with
    | publicNotice => exact safe
    | privateMeeting => exact early.not_ge ready

/-- Report each period strictly before the supplied endpoint. -/
def timingReportThrough (stop : ℕ) (cited : Bool) : DelayAccount Unit :=
  ⟨Finset.Ico 0 stop, fun _ => { _g : Unit | cited = true }⟩

theorem timingReportThrough_iff {stop : ℕ} (nonempty : 0 < stop) (bound : stop ≤ 3) (cited : Bool) :
    (timingReportThrough stop cited).AccountsFor confidentialityGround delayedPath 0 stop ↔
      cited = true := by
  constructor
  · intro h
    obtain ⟨g, citedAtZero, _⟩ := h.2 0 (Finset.mem_Ico.mpr ⟨le_rfl, nonempty⟩)
    exact citedAtZero
  · intro h
    refine ⟨(deprivedSlots_of_unbroken (early_gap bound)).symm,
      fun t ht => ⟨(), h, (confidentialityGround_iff t).2 ?_⟩⟩
    exact (Finset.mem_Ico.mp ht).2.trans_le bound

/-- The report for the initial two periods. The complete report runs to three. -/
def timingReport (cited : Bool) : DelayAccount Unit := timingReportThrough 2 cited

theorem timingReport_iff (cited : Bool) :
    (timingReport cited).AccountsFor confidentialityGround delayedPath 0 2 ↔ cited = true :=
  timingReportThrough_iff (by decide) (by decide) cited

/-- Even a cited two-period report omits the last deprived date before access. -/
theorem prefix_report_omits_last_slot (cited : Bool) :
    ¬ (timingReport cited).AccountsFor confidentialityGround delayedPath 0 3 := by
  intro h
  have date : 2 ∈ Finset.Ico 0 3 := by decide
  have deprived := mem_deprivedSlots.mpr ⟨date, early_gap (le_refl 3) 2 date⟩
  rw [← h.1] at deprived
  exact (by decide : 2 ∉ Finset.Ico 0 2) deprived

theorem delayed_internal_iff (safer linked : Bool) (level : ℝ) :
    (delayedEpisode safer linked level).InternalDefeat ↔ 1 ≤ level ∧ linked = true := by
  simp [HorrorEpisode.InternalDefeat, HorrorEpisode.personalGoods, HorrorEpisode.path, HorrificInjury, IndividualRedress,
    WelfareHistory.loss, CausalMechanism.course, delayedEpisode, exposureMechanism, delayedRelation,
    delayedPath, EncounterSlot.JoyfulEncounter, Set.Nonempty]

/-- The initial two periods already separate permission, defeat and accounting. -/
theorem three_burdens_independent (permit defeat account : Bool) :
    ∃ (e : HorrorEpisode Bool Unit Unit Unit) (a : DelayAccount Unit),
      e.course.loss e.sufferer = 1 ∧ hiddenCost e.path 0 2 = 2 ∧
      2 < e.reviewAt ∧ (e.path e.reviewAt).JoyfulEncounter ∧
      (e.Permissible ↔ permit = true) ∧ (e.InternalDefeat ↔ defeat = true) ∧
      (a.AccountsFor confidentialityGround e.path 0 2 ↔ account = true) := by
  refine ⟨delayedEpisode (!permit) defeat 1, timingReport account, ?_,
    hiddenCost_of_unbroken (early_gap (by decide : 2 ≤ 3)), (by decide : 2 < 3),
    ⟨le_rfl, le_rfl⟩, ?_, ?_, timingReport_iff account⟩
  · norm_num [delayedEpisode, CausalMechanism.course, exposureMechanism, WelfareHistory.loss]
  · simpa [HorrorEpisode.Permissible, delayedEpisode] using exposure_justified_iff 1 (!permit)
  · simpa using delayed_internal_iff (!permit) defeat 1

/-- At the first encounter all three actual dates need grounds. The permission,
redress and citation switches remain independent over that complete delay. -/
theorem delayed_full_account (permit defeat cited : Bool) :
    let e := delayedEpisode (!permit) defeat 1
    let a := timingReportThrough 3 cited
    e.reviewAt = 3 ∧ deprivedSlots e.path 0 e.reviewAt = {0, 1, 2} ∧
      hiddenCost e.path 0 e.reviewAt = 3 ∧
      (e.Permissible ↔ permit = true) ∧ (e.InternalDefeat ↔ defeat = true) ∧
      (a.AccountsFor confidentialityGround e.path 0 e.reviewAt ↔ cited = true) ∧
      (e.Resolution a confidentialityGround 0 e.reviewAt ↔
        permit = true ∧ defeat = true ∧ cited = true) := by
  dsimp only
  have dates := deprivedSlots_of_unbroken (early_gap (le_refl 3))
  have permission : (delayedEpisode (!permit) defeat 1).Permissible ↔ permit = true := by
    simpa [HorrorEpisode.Permissible, delayedEpisode] using exposure_justified_iff 1 (!permit)
  have internal : (delayedEpisode (!permit) defeat 1).InternalDefeat ↔ defeat = true := by
    simpa using delayed_internal_iff (!permit) defeat 1
  have timing := timingReportThrough_iff (by decide : 0 < 3) (le_refl 3) cited
  refine ⟨rfl, dates.trans (by decide), hiddenCost_of_unbroken (early_gap (le_refl 3)),
    permission, internal, timing, ?_⟩
  exact ⟨fun h => ⟨permission.mp h.2.2.1, internal.mp h.2.2.2.1, timing.mp h.2.2.2.2⟩,
    fun ⟨p, d, c⟩ => ⟨(by decide : 0 < 3), le_rfl, permission.mpr p, internal.mpr d, timing.mpr c⟩⟩

private theorem delayed_resolution :
    (delayedEpisode false true 1).Resolution (timingReportThrough 3 true) confidentialityGround 0 3 := by
  obtain ⟨_, _, _, _, _, _, criterion⟩ := delayed_full_account true true true
  exact criterion.mpr ⟨rfl, rfl, rfl⟩

/-- The two Adams appraisals concern the same act, bearer, date and good. The
episode, including permission, repair, joy and affirmation of the good itself,
is shared. Only the sufferer's testimony about the proposed connection varies. -/
theorem adams_endorsement_separation :
    let e := delayedEpisode false true 1
    let testimony := fun (reply : HorrorEpisode.InjuryAppraisal) (_ : Unit) (t : ℕ)
      (act : Bool) (_ : Unit) => if t = e.reviewAt ∧ act = e.act then reply else .silent
    e.Resolution (timingReportThrough 3 true) confidentialityGround 0 e.reviewAt ∧
      () ∈ e.personalGoods ∧
      e.EndorsedDefeat (testimony .endorses) ∧ ¬ e.EndorsedDefeat (testimony .repudiates) ∧
      ¬ e.EndorsedDefeat (testimony .silent) := by
  intro e testimony
  have internal : e.InternalDefeat := delayed_resolution.2.2.2.1
  obtain ⟨g, good⟩ := internal.2.2.2
  have verdict (reply : HorrorEpisode.InjuryAppraisal) :
      e.EndorsedDefeat (testimony reply) ↔ reply = .endorses := by
    constructor
    · rintro ⟨_, witness, _, answer⟩
      simpa [testimony] using answer
    · rintro rfl
      exact ⟨internal, g, good, by simp [testimony]⟩
  refine ⟨delayed_resolution, good, (verdict _).mpr rfl, ?_, ?_⟩
  · simp [verdict]
  · simp [verdict]

/-- The observed coordinates are the number of deprived periods before review
and whether the sufferer's actual acute loss meets the episode's positive threshold. -/
def HorrorEpisode.delayAndInjury (e : HorrorEpisode Act Person Receipt Good) : ℕ × Bool := by
  classical
  exact (hiddenCost e.path 0 e.reviewAt, decide (HorrificInjury e.course e.sufferer e.threshold))

namespace DelayInjuryForecast

/-- Each row is an equally likely history under its hypothesis. Both models
forecast three deprived periods half the time and severe injury half the time.
They differ in how often the two occur together. -/
def underG : Fin 4 → ℕ × Bool := ![(0, false), (0, true), (3, false), (3, true)]
def underN : Fin 4 → ℕ × Bool := ![(0, false), (0, false), (3, true), (3, true)]

def rate {α : Type*} [DecidableEq α] (predict : Fin 4 → α) (observed : α) : unitInterval :=
  DetectionForecast.detectionRate (by decide) (Finset.univ.filter fun i => predict i = observed)

private theorem rate_of_count {α : Type*} [DecidableEq α] {predict : Fin 4 → α} {observed : α}
    (k : ℕ) (count : (Finset.univ.filter fun i => predict i = observed).card = k) :
    (rate predict observed : ℝ) = (k : ℝ) / 4 := by
  simp [rate, DetectionForecast.detectionRate, count]

theorem marginal_rates_agree :
    rate (Prod.fst ∘ underG) 3 = rate (Prod.fst ∘ underN) 3 ∧
      rate (Prod.snd ∘ underG) true = rate (Prod.snd ∘ underN) true := by
  constructor <;> apply Subtype.ext <;>
    exact (rate_of_count 2 (by decide)).trans (rate_of_count 2 (by decide)).symm

/-- The full resolved episode selects a row value by its own history. Counting
matching rows gives the joint likelihood under each fixed forecast. -/
theorem resolved_history_evidential_penalty :
    let e := delayedEpisode false true 1
    let g := rate underG e.delayAndInjury
    let n := rate underN e.delayAndInjury
    e.Resolution (timingReportThrough 3 true) confidentialityGround 0 e.reviewAt ∧
      e.delayAndInjury = (3, true) ∧ (g : ℝ) = 1 / 4 ∧ (n : ℝ) = 1 / 2 ∧
      ∃ support : 0 < (n : ℝ), BayesFactor g n g.property.1 support = 1 / 2 ∧
        ∀ prior : PositiveOdds, PosteriorOdds prior [BayesFactor g n g.property.1 support] < prior := by
  intro e g n
  obtain ⟨_, _, cost, _⟩ := delayed_full_account true true true
  have injury : HorrificInjury e.course e.sufferer e.threshold := delayed_resolution.2.2.2.1.1
  have observed : e.delayAndInjury = (3, true) := by
    simp only [HorrorEpisode.delayAndInjury, injury, decide_true]
    exact congrArg (fun d => (d, true)) cost
  have hg : (g : ℝ) = 1 / 4 := by
    dsimp only [g]
    rw [observed]
    exact_mod_cast rate_of_count 1 (predict := underG) (observed := (3, true)) (by decide)
  have hn : (n : ℝ) = 1 / 2 := by
    dsimp only [n]
    rw [observed, rate_of_count 2 (by decide)]
    norm_num
  have support : 0 < (n : ℝ) := by rw [hn]; norm_num
  have factor : BayesFactor g n g.property.1 support = 1 / 2 := by
    rw [BayesFactor, hg, hn]
    norm_num
  refine ⟨delayed_resolution, observed, hg, hn, support, factor, fun prior => ?_⟩
  rw [factor]
  simp only [PosteriorOdds, List.prod_cons, List.prod_nil, mul_one]
  linarith [prior.property]

end DelayInjuryForecast

/-- Redistribute the whole review gain to a bystander. Aggregate surplus can
be arbitrarily high while the actual sufferer remains below baseline. -/
theorem aggregate_surplus_without_internal_defeat (surplus : ℝ) :
    ∃ e : HorrorEpisode Bool Bool Unit Unit,
      HorrificInjury e.course e.sufferer e.threshold ∧
      surplus < populationBalance e.course Finset.univ ∧
      (e.path e.reviewAt).JoyfulEncounter ∧ e.personalGoods.Nonempty ∧ ¬ e.InternalDefeat := by
  let m : CausalMechanism Bool Bool Unit :=
    ⟨⟨fun _ _ => ∅, fun _ => 0⟩, Set.univ, fun s => if s then 0 else 1,
      fun _ _ => 0, fun _ s => if s then 2 + surplus else 0⟩
  let e : HorrorEpisode Bool Bool Unit Unit :=
    ⟨m, ⟨fun _ => 1, fun _ => zero_lt_one⟩, true, false, 1, 3, delayedRelation _ _ true⟩
  have atReview : (3 : ℕ) ≤ 3 := le_rfl
  refine ⟨e, ?_, ?_, ⟨atReview, atReview⟩, ⟨(), ⟨atReview, atReview⟩, rfl⟩, ?_⟩
  · norm_num [e, m, HorrificInjury, WelfareHistory.loss, CausalMechanism.course]
  · simp [e, m, populationBalance, CausalMechanism.course]
    linarith
  · intro h
    have redress := h.2.1
    norm_num [IndividualRedress, e, m, CausalMechanism.course] at redress

/-- A search at `date` turns up a good that the sufferer has received and affirmed
and that answers this injury. At the review date this is exactly the personal goods. -/
def HorrorEpisode.ReasonVisibleAt (e : HorrorEpisode Act Person Receipt Good) (date : ℕ) : Prop :=
  (e.relation.received e.sufferer date ∩ e.relation.affirmed e.sufferer date ∩
    e.relation.answersInjury e.act e.sufferer).Nonempty

theorem HorrorEpisode.reasonVisibleAt_review (e : HorrorEpisode Act Person Receipt Good) :
    e.ReasonVisibleAt e.reviewAt ↔ e.personalGoods.Nonempty := Iff.rfl

theorem delayed_reason_visible_iff (safer linked : Bool) (level : ℝ) (date : ℕ) :
    (delayedEpisode safer linked level).ReasonVisibleAt date ↔ 3 ≤ date ∧ linked = true := by
  simp [HorrorEpisode.ReasonVisibleAt, delayedEpisode, delayedRelation, Set.Nonempty]

/-- The factor the two row forecasts assign to an episode's own delay and injury. -/
def DelayInjuryForecast.recordFactor (e : HorrorEpisode Act Person Receipt Good) : ℝ :=
  (DelayInjuryForecast.rate DelayInjuryForecast.underG e.delayAndInjury : ℝ) /
    (DelayInjuryForecast.rate DelayInjuryForecast.underN e.delayAndInjury : ℝ)

theorem DelayInjuryForecast.delayed_recordFactor :
    DelayInjuryForecast.recordFactor (delayedEpisode false true 1) = 1 / 2 := by
  have h := DelayInjuryForecast.resolved_history_evidential_penalty
  dsimp only at h
  obtain ⟨_, _, hg, hn, _⟩ := h
  rw [DelayInjuryForecast.recordFactor, hg, hn]
  norm_num

/-- One resolved episode supplies every observation. Each search before review
misses, and the miss is read off the episode's own relation. The delay and
injury record is read off the same episode and already costs one half. The
miss multiplies that cost, so each discriminating calibration lowers every
prior further. The calibration itself remains an input. -/
theorem resolution_with_arbitrary_adverse_factor :
    ∃ (e : HorrorEpisode Bool Unit Unit Unit) (a : DelayAccount Unit),
      e.Resolution a confidentialityGround 0 2 ∧ 0 < e.course.loss e.sufferer ∧
      0 < hiddenCost e.path 0 2 ∧
      (∀ date < e.reviewAt, ¬ e.ReasonVisibleAt date) ∧ e.ReasonVisibleAt e.reviewAt ∧
      DelayInjuryForecast.recordFactor e = 1 / 2 ∧
      ∀ (q : unitInterval), 0 < (q : ℝ) → (q : ℝ) < 1 →
        ∃ (d : DetectionForecast) (hn : (d.underN : ℝ) < 1),
          (d.underG : ℝ) < 1 ∧ (d.underN : ℝ) < d.underG ∧ d.noseeumBF hn = q ∧
          ∀ prior : PositiveOdds,
            PosteriorOdds prior [DelayInjuryForecast.recordFactor e, d.noseeumBF hn] =
              prior * (q / 2) ∧
            PosteriorOdds prior [DelayInjuryForecast.recordFactor e, d.noseeumBF hn] <
              PosteriorOdds prior [DelayInjuryForecast.recordFactor e] ∧
            PosteriorOdds prior [d.noseeumBF hn] < prior := by
  let e := delayedEpisode false true 1
  have defeat : e.InternalDefeat := (delayed_internal_iff false true 1).mpr ⟨le_rfl, rfl⟩
  have permit : e.Permissible := (exposure_justified_iff 1 false).mpr rfl
  have record := DelayInjuryForecast.delayed_recordFactor
  refine ⟨e, timingReport true,
    ⟨by decide, by decide, permit, defeat, (timingReport_iff true).mpr rfl⟩,
    e.past_cost_of_internalDefeat defeat, ?_, ?_, defeat.2.2.2, record, ?_⟩
  · have cost : hiddenCost e.path 0 2 = 2 := hiddenCost_of_unbroken (early_gap (by decide))
    rw [cost]
    decide
  · intro date early seen
    exact Nat.not_le.mpr early ((delayed_reason_visible_iff false true 1 date).1 seen).1
  · intro q hq interior
    let d := DetectionForecast.calibrated q
    have hn : (d.underN : ℝ) < 1 := by change (1 : ℝ) / 2 < 1; norm_num
    have value : d.noseeumBF hn = q := DetectionForecast.calibrated_factor q
    have adverse := (d.factor_directions hn).1.mp (value ▸ interior)
    refine ⟨d, hn, ?_, adverse, value, fun prior => ?_⟩
    · change 1 - (q : ℝ) / 2 < 1
      linarith
    · have pos := prior.property
      change DelayInjuryForecast.recordFactor e = 1 / 2 at record
      simp only [PosteriorOdds, List.prod_cons, List.prod_nil, mul_one, record, value]
      refine ⟨by ring, ?_, ?_⟩ <;> nlinarith

/-! ## One sample space for the record, the search, and the resolution

Here we unify all Hinge 2 evidential channels onto a single measurable sample
space `Ω` carrying two probability measures `G` (relational theism) and `N`
(rival). This proves the exact sequential Bayes chain rule:
- Any *observed* mortal record `cost` updates odds by `G.real cost / N.real cost`.
- Any *unobserved* post-mortem coordinate is not intersected with `cost`, so
  marginalizing over it leaves the mortal likelihood ratio untouched (a fact
  proved directly for Markov kernels in Hinge 5's `MortalStudy`).
- Only when a later `resolved` event is itself *observed* does its conditional
  factor `stepRatio G N cost resolved` multiply the mortal odds, and it offsets
  the mortal penalty iff `stepRatio G N cost resolved ≥ N.real cost / G.real cost`
  (`resolution_offsets_cost_iff`). -/

section Sequential

open MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An observable event in the shared sample space `Ω`, bundled with a proof
of measurability so conditional probabilities are well-defined. -/
structure Observation (Ω : Type*) [MeasurableSpace Ω] where
  /-- Subset of sample outcomes where this observation holds. -/
  event : Set Ω
  /-- Measurability proof for `event`. -/
  measurable : MeasurableSet event

/-- Conditional probability `P_μ(next | history)` expressed as a real number. -/
def chance (μ : Measure Ω) (history next : Set Ω) : ℝ :=
  (μ[next | history]).toReal

/-- Conditional chance is always nonnegative. -/
theorem chance_nonneg (μ : Measure Ω) (history next : Set Ω) : 0 ≤ chance μ history next :=
  ENNReal.toReal_nonneg

/-- Multiplication rule for probability mass when extending record `s` by a
new observation `e`: `μ(s ∩ e) = μ(s) * P_μ(e | s)`. -/
theorem mass_split (μ : Measure Ω) [IsFiniteMeasure μ]
    {s : Set Ω} (hs : MeasurableSet s) (e : Set Ω) :
    μ.real (s ∩ e) = μ.real s * chance μ s e := by
  simpa only [measureReal_def, chance, ENNReal.toReal_mul, mul_comm] using
    congrArg ENNReal.toReal (cond_mul_eq_inter hs e μ).symm

/-- Conditional chance never exceeds `1` for any finite measure. -/
theorem chance_le_one (μ : Measure Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet s)
    (e : Set Ω) : chance μ s e ≤ 1 := by
  by_cases live : 0 < μ.real s
  · have split := mass_split μ hs e
    have part : μ.real (s ∩ e) ≤ μ.real s := measureReal_mono inter_subset_left
    by_contra over
    nlinarith [not_le.mp over]
  · have zero : μ s = 0 := by
      by_contra pos
      exact live (ENNReal.toReal_pos pos (measure_ne_top μ s))
    have dead : μ.restrict s = 0 := Measure.restrict_eq_zero.mpr zero
    simp [chance, ProbabilityTheory.cond, dead]

/-- Unconditional likelihood ratio (Bayes factor) `μ(e) / ν(e)` for event `e`,
requiring strictly positive support under the rival measure `ν`. -/
def likelihoodRatio (μ ν : Measure Ω) (e : Set Ω) (supported : 0 < ν.real e) : ℝ :=
  BayesFactor (μ.real e) (ν.real e) measureReal_nonneg supported

/-- Incremental conditional Bayes factor `P_μ(next | history) / P_ν(next | history)`
contributed by observing `next` on top of an already observed `history`. -/
def stepRatio (μ ν : Measure Ω) (history next : Set Ω) : ℝ :=
  chance μ history next / chance ν history next

/-- Sequential Bayes chain rule: extending an observed record `s` with event `e`
multiplies the joint likelihood ratio by `stepRatio μ ν s e`. -/
theorem ratio_split (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : Set Ω} (hs : MeasurableSet s) (e : Set Ω) :
    μ.real (s ∩ e) / ν.real (s ∩ e) = (μ.real s / ν.real s) * stepRatio μ ν s e := by
  rw [mass_split μ hs, mass_split ν hs, mul_div_mul_comm, stepRatio]

/-- Complement rule on a live record: the conditional probability of a miss
`eᶜ` equals `1 - P_μ(e | s)`. -/
theorem chance_compl (μ : Measure Ω) [IsFiniteMeasure μ] {s e : Set Ω} (he : MeasurableSet e)
    (live : 0 < μ.real s) : chance μ s eᶜ = 1 - chance μ s e := by
  have nz : μ s ≠ 0 := fun z => by simp [measureReal_def, z] at live
  have := cond_isProbabilityMeasure (μ := μ) nz
  rw [chance, prob_compl_eq_one_sub he,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  rfl

/-- An *observed* resolution multiplies the mortal cost likelihood ratio by its
own conditional factor `stepRatio G N cost resolved`. (By contrast, an
unobserved post-mortem resolution never enters the intersection and leaves the
mortal likelihood ratio completely unchanged.) -/
theorem observed_resolution_factor (G N : Measure Ω) [IsProbabilityMeasure G]
    [IsProbabilityMeasure N] (cost resolved : Observation Ω)
    (support : 0 < N.real (cost.event ∩ resolved.event)) :
    likelihoodRatio G N (cost.event ∩ resolved.event) support =
      likelihoodRatio G N cost.event (support.trans_le (measureReal_mono inter_subset_left)) *
        stepRatio G N cost.event resolved.event :=
  ratio_split G N cost.measurable resolved.event

/-- Exact offset threshold for an observed resolution: observing `resolved`
brings the joint likelihood ratio back to at least `1` if and only if its
conditional step ratio reaches at least `N(cost) / G(cost)`. -/
theorem resolution_offsets_cost_iff (G N : Measure Ω) [IsProbabilityMeasure G]
    [IsProbabilityMeasure N] (cost resolved : Observation Ω)
    (live : 0 < G.real cost.event) (support : 0 < N.real (cost.event ∩ resolved.event)) :
    1 ≤ likelihoodRatio G N (cost.event ∩ resolved.event) support ↔
      N.real cost.event / G.real cost.event ≤ stepRatio G N cost.event resolved.event := by
  have base : 0 < N.real cost.event := support.trans_le (measureReal_mono inter_subset_left)
  rw [observed_resolution_factor G N cost resolved support]
  change 1 ≤ G.real cost.event / N.real cost.event * _ ↔ _
  rw [div_le_iff₀ live, div_mul_eq_mul_div, le_div_iff₀ base, one_mul, mul_comm]

/-- The detection forecast the two models induce on one sample space: each
model's chance that the search turns up the reason, given the observed record. -/
def inducedDetection (G N : Measure Ω) [IsFiniteMeasure G] [IsFiniteMeasure N]
    (record sighting : Observation Ω) : DetectionForecast :=
  ⟨⟨chance G record.event sighting.event, chance_nonneg ..,
      chance_le_one G record.measurable _⟩,
    ⟨chance N record.event sighting.event, chance_nonneg ..,
      chance_le_one N record.measurable _⟩⟩

/-- On a supported record the conditional factor of a missed search is the miss
factor of the induced detection forecast. -/
theorem miss_stepRatio (G N : Measure Ω) [IsProbabilityMeasure G] [IsProbabilityMeasure N]
    (record sighting : Observation Ω) (live : 0 < G.real record.event)
    (support : 0 < N.real (record.event ∩ sighting.eventᶜ)) :
    ∃ hn : ((inducedDetection G N record sighting).underN : ℝ) < 1,
      stepRatio G N record.event sighting.eventᶜ =
        (inducedDetection G N record sighting).noseeumBF hn := by
  have base : 0 < N.real record.event := support.trans_le (measureReal_mono inter_subset_left)
  have missN := chance_compl N sighting.measurable base
  have missG := chance_compl G sighting.measurable live
  have positive : 0 < chance N record.event sighting.eventᶜ := by
    have joint := support
    rw [mass_split N record.measurable] at joint
    exact pos_of_mul_pos_right joint measureReal_nonneg
  have hn : ((inducedDetection G N record sighting).underN : ℝ) < 1 := by
    change chance N record.event sighting.event < 1
    linarith
  refine ⟨hn, ?_⟩
  rw [stepRatio, missG, missN]
  rfl

/-- Inputs (a) and (b) on one sample space. After the observed record and a
search that misses, the odds are the prior odds times the record factor times
the miss factor of the induced detection forecast. -/
theorem record_and_miss_odds (G N : Measure Ω) [IsProbabilityMeasure G] [IsProbabilityMeasure N]
    (record sighting : Observation Ω) (prior : ℝ) (live : 0 < G.real record.event)
    (support : 0 < N.real (record.event ∩ sighting.eventᶜ)) :
    ∃ hn : ((inducedDetection G N record sighting).underN : ℝ) < 1,
      prior * likelihoodRatio G N (record.event ∩ sighting.eventᶜ) support =
        PosteriorOdds prior
          [likelihoodRatio G N record.event
              (support.trans_le (measureReal_mono inter_subset_left)),
            (inducedDetection G N record sighting).noseeumBF hn] := by
  obtain ⟨hn, miss⟩ := miss_stepRatio G N record sighting live support
  refine ⟨hn, ?_⟩
  simp only [PosteriorOdds, List.prod_cons, List.prod_nil, mul_one, ← miss]
  exact congrArg (prior * ·) (ratio_split G N record.measurable _)

/-- All three observations in order: the record, the missed search, and a later
resolution. The posterior odds are the prior odds times the three factors. -/
theorem record_miss_and_resolution_odds (G N : Measure Ω) [IsProbabilityMeasure G]
    [IsProbabilityMeasure N] (record sighting resolved : Observation Ω) (prior : ℝ)
    (live : 0 < G.real record.event)
    (support : 0 < N.real (record.event ∩ sighting.eventᶜ ∩ resolved.event)) :
    ∃ hn : ((inducedDetection G N record sighting).underN : ℝ) < 1,
      prior * likelihoodRatio G N (record.event ∩ sighting.eventᶜ ∩ resolved.event) support =
        PosteriorOdds prior
          [likelihoodRatio G N record.event
              (support.trans_le (measureReal_mono
                (inter_subset_left.trans inter_subset_left))),
            (inducedDetection G N record sighting).noseeumBF hn,
            stepRatio G N (record.event ∩ sighting.eventᶜ) resolved.event] := by
  have missed : 0 < N.real (record.event ∩ sighting.eventᶜ) :=
    support.trans_le (measureReal_mono inter_subset_left)
  obtain ⟨hn, miss⟩ := miss_stepRatio G N record sighting live missed
  refine ⟨hn, ?_⟩
  have first := ratio_split G N record.measurable sighting.eventᶜ
  have second := ratio_split G N (record.measurable.inter sighting.measurable.compl)
    resolved.event
  simp only [PosteriorOdds, List.prod_cons, List.prod_nil, mul_one, ← miss]
  change prior * (G.real _ / N.real _) = prior * (G.real _ / N.real _ * _)
  rw [second, first]
  ring

end Sequential

end

end DDF.Hinges.EvidentialHorrorAndHiddennessHinge
