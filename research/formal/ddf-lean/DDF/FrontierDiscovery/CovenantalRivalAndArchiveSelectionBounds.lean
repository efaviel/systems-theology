import DDF.Hinges.CreatorVsCommissionedAgentHinge
import DDF.History.HistoricalInferenceAndBayesianTestimony

/-!
# Selective preservation and creator identification

An archive records the sign of a surviving report and a single missing outcome
for either sign of a lost report. The selection bounds use conditional probabilities
under each hypothesis and allow dependence between content and preservation.

The covenantal comparison assigns the two readings equal prior mass. Each affirms
a personal Creator and mercy through Torah and covenant. A report identifying
the bearer with the Creator has its own forecast after the shared evidence.
-/

namespace DDF.FrontierDiscovery.CovenantalRivalAndArchiveSelectionBounds

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

section Selection

variable {Ω : Type*} [MeasurableSpace Ω] (H K : Measure Ω)
  [IsProbabilityMeasure H] [IsProbabilityMeasure K] {E : Set Ω} (S : Set Ω)

/-- The probability chain rule in each arm gives the selected likelihood ratio.
The identity extends to null cells with Lean's totalized real division. -/
theorem selective_archive_factorization (hE : MeasurableSet E) :
    H.real (E ∩ S) / K.real (E ∩ S) =
      (H.real E / K.real E) * ((H[S | E]).toReal / (K[S | E]).toReal) := by
  have chain (P : Measure Ω) [IsProbabilityMeasure P] :
      P.real (E ∩ S) = P.real E * (P[S | E]).toReal := by
    simpa only [measureReal_def, ENNReal.toReal_mul, mul_comm] using
      (congrArg ENNReal.toReal (cond_mul_eq_inter hE S P)).symm
  rw [chain H, chain K, div_mul_div_comm]

/-- Positive selection bounds invert in reverse order when recovering the report ratio. -/
theorem selective_archive_likelihood_bounds (hE : MeasurableSet E) {l u : ℝ} (hl : 0 < l)
    (selection : (H[S | E]).toReal / (K[S | E]).toReal ∈ Icc l u) :
    H.real E / K.real E ∈ Icc ((H.real (E ∩ S) / K.real (E ∩ S)) / u)
      ((H.real (E ∩ S) / K.real (E ∩ S)) / l) := by
  rw [selective_archive_factorization H K S hE]
  have hu := hl.trans_le (selection.1.trans selection.2)
  have report : 0 ≤ H.real E / K.real E := div_nonneg measureReal_nonneg measureReal_nonneg
  exact ⟨(div_le_iff₀ hu).2 (mul_le_mul_of_nonneg_left selection.2 report),
    (le_div_iff₀ hl).2 (mul_le_mul_of_nonneg_left selection.1 report)⟩

end Selection

/-- A completion of a visible archive. The unobserved favorable mass is the
prevalence less the retained favorable mass. The other missing mass is its complement. -/
structure ArchiveTable where
  keptYes : ℝ
  keptNo : ℝ
  prevalence : ℝ
  yes_nonneg : 0 ≤ keptYes
  no_nonneg : 0 ≤ keptNo
  covers_yes : keptYes ≤ prevalence
  covers_no : prevalence + keptNo ≤ 1

namespace ArchiveTable

abbrev Record := Bool × Bool

def favorable : Set Record := {x | x.1 = true}
def retained : Set Record := {x | x.2 = true}

/-- The public record distinguishes a missing report, a retained negative, and
a retained positive, respectively. -/
def readout (x : Record) : Fin 3 := if x.2 then (if x.1 then 2 else 1) else 0

def law (A : ArchiveTable) : Measure Record :=
  ENNReal.ofReal A.keptYes • Measure.dirac (true, true) +
  ENNReal.ofReal A.keptNo • Measure.dirac (false, true) +
  ENNReal.ofReal (A.prevalence - A.keptYes) • Measure.dirac (true, false) +
  ENNReal.ofReal (1 - A.prevalence - A.keptNo) • Measure.dirac (false, false)

instance law_isProbabilityMeasure (A : ArchiveTable) : IsProbabilityMeasure A.law where
  measure_univ := by
    have hiddenYes := sub_nonneg.mpr A.covers_yes
    have hiddenNo : 0 ≤ 1 - A.prevalence - A.keptNo := by linarith [A.covers_no]
    simp only [law, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add A.yes_nonneg A.no_nonneg,
      ← ENNReal.ofReal_add (add_nonneg A.yes_nonneg A.no_nonneg) hiddenYes,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg A.yes_nonneg A.no_nonneg) hiddenYes) hiddenNo]
    rw [show A.keptYes + A.keptNo + (A.prevalence - A.keptYes) +
      (1 - A.prevalence - A.keptNo) = 1 by ring, ENNReal.ofReal_one]

theorem report_mass (A : ArchiveTable) : A.law.real favorable = A.prevalence := by
  simp [measureReal_def, law, favorable, Set.indicator,
    ENNReal.toReal_add, ENNReal.toReal_ofReal A.yes_nonneg,
    ENNReal.toReal_ofReal (sub_nonneg.mpr A.covers_yes)]

theorem retained_report_mass (A : ArchiveTable) :
    A.law.real (favorable ∩ retained) = A.keptYes := by
  simp [measureReal_def, law, favorable, retained, Set.indicator,
    ENNReal.toReal_ofReal A.yes_nonneg]

theorem retention_given_favorable (A : ArchiveTable) :
    (A.law[retained | favorable]).toReal = A.keptYes / A.prevalence := by
  rw [cond_apply (.of_discrete : MeasurableSet favorable), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, report_mass, retained_report_mass]
  ring

/-- Pushing the four latent cells forward merges the two missing cells. -/
theorem observed_law (A : ArchiveTable) :
    A.law.map readout =
      ENNReal.ofReal A.keptYes • Measure.dirac 2 +
      ENNReal.ofReal A.keptNo • Measure.dirac 1 +
      ENNReal.ofReal (1 - A.keptYes - A.keptNo) • Measure.dirac 0 := by
  have hm : Measurable readout := .of_discrete
  have missing : 0 ≤ 1 - A.prevalence - A.keptNo := by linarith [A.covers_no]
  have total : (A.prevalence - A.keptYes) + (1 - A.prevalence - A.keptNo) =
      1 - A.keptYes - A.keptNo := by ring
  simp only [law, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac' hm]
  dsimp [readout]
  rw [add_assoc (_ + _), ← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr A.covers_yes) missing,
    total]

/-- Normalize a count table with one retained negative in a population of weight w. -/
private def ofCounts (a p w : ℝ) (ha : 0 ≤ a) (hap : a ≤ p) (hpw : p + 1 ≤ w) :
    ArchiveTable :=
  have hw : 0 < w := by linarith
  { keptYes := a / w, keptNo := 1 / w, prevalence := p / w
    yes_nonneg := div_nonneg ha hw.le, no_nonneg := (one_div_pos.mpr hw).le
    covers_yes := div_le_div_of_nonneg_right hap hw.le
    covers_no := by rw [← add_div, div_le_one hw]; exact hpw }

/-- Fix the observed ratio and both complete public laws before choosing a
selection ratio. Every permitted selection ratio, including both endpoints,
has a completion with precisely the predicted underlying likelihood ratio. -/
theorem selective_archive_bounds_sharp {r l u : ℝ} (hr : 0 < r) (hl : 0 < l) (hlu : l ≤ u) :
    ∃ (K : ArchiveTable) (visibleH : Measure (Fin 3)), ∀ s ∈ Icc l u, ∃ H : ArchiveTable,
      H.law.map readout = visibleH ∧
      H.law.real (favorable ∩ retained) / K.law.real (favorable ∩ retained) = r ∧
      (H.law[retained | favorable]).toReal / (K.law[retained | favorable]).toReal = s ∧
      H.law.real favorable / K.law.real favorable = r / s := by
  let q := 1 + u
  let w := 2 + (1 + r / l) * q
  have hu := hl.trans_le hlu
  have hq : 0 < q := by dsimp [q]; linarith
  have hrq := mul_pos (div_pos hr hl) hq
  have hw : 0 < w := by dsimp [w]; positivity
  let K := ofCounts 1 q w zero_le_one (by dsimp [q]; linarith)
    (by dsimp [w]; nlinarith only [hrq])
  let visibleH : Measure (Fin 3) :=
    ENNReal.ofReal (r / w) • Measure.dirac 2 + ENNReal.ofReal (1 / w) • Measure.dirac 1 +
      ENNReal.ofReal (1 - r / w - 1 / w) • Measure.dirac 0
  refine ⟨K, visibleH, ?_⟩
  intro s hs
  have hs₀ := hl.trans_le hs.1
  have hrs := div_pos hr hs₀
  have hsle : r / s ≤ r / l := div_le_div_of_nonneg_left hr.le hl hs.1
  have cap := mul_le_mul_of_nonneg_right hsle hq.le
  have need : r ≤ r / s * q := by
    calc r = r / s * s := (div_mul_cancel₀ _ hs₀.ne').symm
         _ ≤ r / s * q := mul_le_mul_of_nonneg_left (by dsimp [q]; linarith [hs.2]) hrs.le
  let H := ofCounts r (r / s * q) w hr.le need (by dsimp [w]; nlinarith only [cap, hq])
  refine ⟨H, H.observed_law, ?_, ?_, ?_⟩
  · simp only [retained_report_mass, H, K, ofCounts]
    field_simp
  · simp only [retention_given_favorable, H, K, ofCounts]
    field_simp
  · simp only [report_mass, H, K, ofCounts]
    field_simp

/-- One rival law suffices for both completions. Even the full distribution of
retained positives, retained negatives and losses agrees across the completions. -/
theorem same_archive_opposite_directions :
    ∃ H₁ H₂ K : ArchiveTable, H₁.law.map readout = H₂.law.map readout ∧
      H₁.law.real (favorable ∩ retained) / K.law.real (favorable ∩ retained) = 2 ∧
      1 < H₁.law.real favorable / K.law.real favorable ∧
      H₂.law.real favorable / K.law.real favorable < 1 := by
  let H₁ : ArchiveTable := ⟨1/4, 1/8, 3/4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let H₂ : ArchiveTable := ⟨1/4, 1/8, 3/8, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let K : ArchiveTable := ⟨1/8, 1/4, 1/2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  refine ⟨H₁, H₂, K, ?_, ?_⟩
  · rw [observed_law, observed_law]
  · norm_num [report_mass, retained_report_mass, H₁, H₂, K]

end ArchiveTable

open DDF.Foundations.ProbabilityAndBayesianInference (Likelihood positive_ratio_realizable)
open DDF.Reality.WorldviewComparisonEngine (BinaryForecast)
open DDF.Rivals.IslamicClassicalKalamAndTawhid (Reading Commitment commitments outcomeLikelihood)
open DDF.Hinges.CreatorVsCommissionedAgentHinge (H_creator H_agent)
open DDF.History.HistoricalInferenceAndBayesianTestimony

/-- The covenantal account includes the received teaching of mercy through Torah. -/
inductive Article
  | ontology (c : Commitment)
  | torahCovenantMercy
  deriving DecidableEq

def doctrine (r : Reading) : Finset Article :=
  insert .torahCovenantMercy ((commitments r).image Article.ontology)

/-- Removing the disputed identity leaves exactly the same two commitments in either reading. -/
theorem common_covenantal_doctrine (r : Reading) :
    (doctrine r).erase (.ontology .incarnateIdentity) =
      {.ontology .personalCreator, .torahCovenantMercy} := by
  cases r <;> decide

theorem incarnate_commitment_iff (r : Reading) :
    Article.ontology .incarnateIdentity ∈ doctrine r ↔ r = H_creator := by
  cases r <;> decide

/-- The second forecast conditions on the source observation. The historical
likelihood is for the specified event given both preceding observations. -/
structure BackgroundForecast where
  source : BinaryForecast
  mercy : Bool → BinaryForecast
  history : Bool → Bool → Likelihood

def BackgroundForecast.mass (b : BackgroundForecast) (x y : Bool) : ℝ :=
  (outcomeLikelihood b.source x).val * (outcomeLikelihood (b.mercy x) y).val * (b.history x y).val

private theorem BackgroundForecast.mass_pos (b : BackgroundForecast) (x y : Bool) :
    0 < b.mass x y :=
  mul_pos (mul_pos (outcomeLikelihood _ _).property.1 (outcomeLikelihood _ _).property.1)
    (b.history x y).property.1

/-- The identification trial asks whether a report attributes the bearer's act
to the Creator in person. Its forecast conditions on the preceding record,
including occurrence of the historical event. -/
structure CovenantalStudy where
  background : Finset Article → BackgroundForecast
  identification : Reading → Bool → Bool → BinaryForecast

namespace CovenantalStudy

def shared (T : CovenantalStudy) (r : Reading) : BackgroundForecast :=
  T.background ((doctrine r).erase (.ontology .incarnateIdentity))

theorem shared_forecasts (T : CovenantalStudy) : T.shared H_creator = T.shared H_agent := by
  simp only [shared, common_covenantal_doctrine]

/-- The prior is one half for each reading. Multiplication follows the order in
which the forecasts condition on the observations. -/
def weight (T : CovenantalStudy) (r : Reading) (source mercy identity : Bool) : ℝ :=
  (1 / 2) * (T.shared r).mass source mercy *
    (outcomeLikelihood (T.identification r source mercy) identity).val

private theorem weight_pos (T : CovenantalStudy) (r : Reading) (x y z : Bool) :
    0 < T.weight r x y z :=
  mul_pos (mul_pos (by norm_num) ((T.shared r).mass_pos x y)) (outcomeLikelihood _ _).property.1

def posterior (T : CovenantalStudy) (r : Reading) (x y z : Bool) : ℝ :=
  T.weight r x y z / (T.weight H_creator x y z + T.weight H_agent x y z)

private theorem posterior_pos (T : CovenantalStudy) (r : Reading) (x y z : Bool) :
    0 < T.posterior r x y z :=
  div_pos (weight_pos ..) (add_pos (weight_pos ..) (weight_pos ..))

/-- Normalization, prior mass, and every shared conditional forecast cancel. -/
theorem posterior_odds (T : CovenantalStudy) (x y z : Bool) :
    T.posterior H_creator x y z / T.posterior H_agent x y z =
      (outcomeLikelihood (T.identification H_creator x y) z).val /
      (outcomeLikelihood (T.identification H_agent x y) z).val := by
  have denom := add_pos (T.weight_pos H_creator x y z) (T.weight_pos H_agent x y z)
  rw [posterior, posterior, div_div_div_cancel_right₀ denom.ne']
  simp only [weight, T.shared_forecasts]
  apply mul_div_mul_left
  exact (mul_pos (by norm_num) ((T.shared H_agent).mass_pos x y)).ne'

end CovenantalStudy

/-- For any reporting margin, in particular any m greater than one, the exact
cutoff is the likelihood ratio for the observed answer to the identification trial. -/
theorem covenantal_rival_cancellation_iff (T : CovenantalStudy) (x y z : Bool) (m : ℝ) :
    m * T.posterior H_agent x y z < T.posterior H_creator x y z ↔
      m < (outcomeLikelihood (T.identification H_creator x y) z).val /
        (outcomeLikelihood (T.identification H_agent x y) z).val := by
  rw [← lt_div_iff₀ (T.posterior_pos H_agent x y z), T.posterior_odds]

/-- Keeping all background forecasts fixed, an affirmative identification can hit
any prescribed margin exactly while a negative answer favors the commissioned bearer. -/
theorem identification_margin_attainable (background : Finset Article → BackgroundForecast)
    {m : ℝ} (hm : 1 < m) :
    ∃ T : CovenantalStudy, T.background = background ∧ ∀ x y : Bool,
      T.posterior H_creator x y true = m * T.posterior H_agent x y true ∧
      T.posterior H_creator x y false < T.posterior H_agent x y false := by
  obtain ⟨p, q, hp, hq, _, ratio⟩ := positive_ratio_realizable ⟨m, zero_lt_one.trans hm⟩
  change p.val / q.val = m at ratio
  have lead := (one_lt_div q.property.1).mp (hm.trans_eq ratio.symm)
  let forecast : Reading → BinaryForecast
    | .selfRevelation => ⟨p.val, p.property.1, hp⟩
    | .commissioned => ⟨q.val, q.property.1, hq⟩
  let T : CovenantalStudy := ⟨background, fun r _ _ => forecast r⟩
  refine ⟨T, rfl, ?_⟩
  intro x y
  constructor
  · apply (div_eq_iff (T.posterior_pos H_agent x y true).ne').mp
    exact (T.posterior_odds x y true).trans ratio
  · apply (div_lt_one (T.posterior_pos H_agent x y false)).mp
    rw [T.posterior_odds]
    exact (div_lt_one (sub_pos.mpr hq)).2 (sub_lt_sub_left lead 1)

theorem equal_identification_tie (T : CovenantalStudy) (x y z : Bool)
    (same : T.identification H_creator x y = T.identification H_agent x y) :
    T.posterior H_creator x y z = T.posterior H_agent x y z := by
  apply (div_eq_one_iff_eq (T.posterior_pos H_agent x y z).ne').mp
  rw [T.posterior_odds, same, div_self (outcomeLikelihood _ _).property.1.ne']

local notation "threeQuarters" => (⟨3 / 4, by norm_num⟩ : unitInterval)

/-- Both covenantal readings give each independent interview the same calibration.
The event observed is unanimity across the whole panel. -/
def interviewStudy (b : BinaryForecast) (mercy : Bool → BinaryForecast)
    (idForecast : Bool → Bool → BinaryForecast)
    (n : ℕ) : CovenantalStudy where
  background := fun _ => {
    source := b
    mercy := mercy
    history := fun _ _ => ⟨(interviewLaw threeQuarters n).real (allAffirm n),
      by rw [interview_likelihood]; exact pow_pos (by norm_num) _,
      by rw [interview_likelihood]; exact pow_le_one₀ (by norm_num) (by norm_num)⟩ }
  identification := fun _ => idForecast

/-- Against a reference interview law with complementary calibration, unanimity
can have arbitrarily large evidential strength. For the very same panel and
identification outcome the two covenantal posteriors are equal. -/
theorem arbitrarily_strong_shared_history_tie (b : BinaryForecast)
    (mercy : Bool → BinaryForecast) (idForecast : Bool → Bool → BinaryForecast)
    (x y z : Bool) (bound : ℝ) :
    ∃ n : ℕ, let T := interviewStudy b mercy idForecast n
      bound < ((T.shared H_creator).history x y).val /
        (interviewLaw (unitInterval.symm threeQuarters) n).real (allAffirm n) ∧
      T.posterior H_creator x y z = T.posterior H_agent x y z := by
  have growth := (corroboration_growth threeQuarters (by norm_num) (by norm_num)).2
  obtain ⟨n, hn⟩ := (growth.eventually_gt_atTop bound).exists
  exact ⟨n, hn, equal_identification_tie _ x y z rfl⟩

end

end DDF.FrontierDiscovery.CovenantalRivalAndArchiveSelectionBounds
