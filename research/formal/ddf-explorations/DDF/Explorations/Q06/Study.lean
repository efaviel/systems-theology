import DDF.UnifiedReality.QuantumAndRelativity.QuantumPersonalRecords
import DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement
import DDF.Theology.ClassicalAttributesCoherence
import Lean.Util.CollectAxioms

/-!
# Q06. The witness whom darkness cannot hide

Psalm 139. If God observes everything, why does interference exist at all?
If God perfectly knows every event and every possible path, why does His
knowledge not distinguish every alternative? What must differ about knowing,
grounding and acquiring a physical record?

## Answer

The singer's unspoken word is already known (vv. 1 to 6). Flight and
darkness cannot evade the guiding hand (vv. 7 to 12). The one who saw the
unformed child is also the one who formed the child (vv. 13 to 16).
The book in v. 16 is the strongest apparent objection. Even if it names
a definite history known before its days unfold, the text supplies no
rule for copying an arm index from every superposition into an independent
memory. The prayer for examination at the end (vv. 23 to 24) makes sense
as an invitation to expose and redirect a life already known to God.

My systems theology reading is that the Creator can know the complete
created act in sustaining it. That is a theological proposal. It gives
God no information deficit for the photon to remedy. A dark output can
itself be an object of perfect knowledge. Knowing why it stays dark
includes knowing the relative phase on which the cancellation depends.
Replacing that relation with a list of exclusive arm occurrences would
lose a truth the experiment reveals.

Two possible preparations can certainly be distinguished in thought.
Knowing the truth of "if this arm alone were prepared" for each arm
does not establish that one of those preparations actually occurred.
On a reading with no unique path fact, omniscience adds no fictitious
fact. On a reading with a real trajectory, the path too would be known.
The question for the latter reading is how the other open arm still
changes output statistics. Both readings allow knowledge of every actual
click. Predicting a click or remembering it afterward need not encode
an intermediate path.

## What the mathematics decides

Take a balanced, coherent two-arm input with pure normalized finite complex
conditional kets t₀ and t₁ for everything left outside the recombiner.
All reported visibilities here are unconditional, with phase scanned and
the same tags held fixed. From a Born projection on DDF's reduced state,
`port_law` and `scan_extrema` give the extrema (1 ± V)/2 with V the modulus
of the tag overlap. A half-intensity
reading at one setting fits both a shifted full fringe and full dephasing.

Let p and q be the output laws of one fixed complete quantum instrument
applied to the two single-arm tags. Include failed and inconclusive trials.
With equal calibration priors, `optimal_guess` gives success (1 + D)/2 for
the best relabeling, D being total variation. The instrument may be wholly
private. From its Kraus amplitudes, `private_reader_bound` gives D² + V² ≤ 1.
`attainable_arc` reaches equality. More tightly, `calibration_iff` realizes
exactly the interval 0 ≤ V ≤ ∑ᵢ √pᵢ √qᵢ when only these two laws are fixed.
A residual qubit suffices. For identical laws the entire interval [0,1]
remains possible. Even flawless agreement of two public histograms cannot
certify coherence. Conversely, a perfectly legible secret arm record kills
local fringes without any person looking at it.

The missing bridge is explicit in `Encodes`. Require that the answers of
an omniscient witness in two distinct calibration worlds be recoverable
without error from a common physical device operating on the tags alone.
`physical_encoding_iff` says precisely when such a device exists. For
distinct worlds this is equivalent to V = 0. The forward obstruction works
for any finite outcome and residual dimensions. The converse constructs
the projector test. This is representability of answers on two worlds.
It makes no claim that a device produces awareness, or that the worlds
are already exclusive histories within the coherent trial. A rule that
the fitted instrument and tags also describe that trial is essential.

A distant quantum memory offers no loophole. `untouched_reference` proves
that even entanglement cannot update its marginal by a local isometry
from a common input. A distinction may still exist in joint correlations,
as the Bell check shows. Preexisting arm correlations would violate the
common-input premise. In DDF's grounding relation even different sustained
dependents entail the same presence of their common source. A sensor of
that one fact has full visibility by `presence_alone`. The source's entire
knowledge is plainly richer than the sensor. `full_fringe_witness` checks
a small consistency model. No theorem here derives the divine mode of
knowing from the grounding relation.

Finally `path_model_iff` measures the cost of the trajectory alternative.
With any fixed path prior, a classical mixture of conditional responses
can fit the scan exactly iff it may deviate by at least V/2 from the
single-arm calibration in uniform error. For V = 1 a bright port forces
a shift from 1/2 to certainty for every populated path. A path label
with responses sensitive to the whole apparatus is statistically possible.
The construction provides no trajectory law. Transplanting the single-arm
responses unchanged would force V = 0.

## Limits and tests

Calibrate both arms separately, scan phase with both open, and compare
the full histograms with their affinity bound, allowing for sampling
error. A violation challenges the common tag model or calibration.
The experiment cannot identify a nonphysical knower. Zero contrast alone
also fits ordinary phase noise. Conditional subensembles, changed tags,
and coherent recombination of the discarded systems are different tests.
A useful extension would link the interval proof to DDF's noisy reference
protocols and quantify calibration drift and mixed, inaccessible records.

Primary texts and experiments checked for this study

* Psalm 139, https://bible.usccb.org/bible/psalms/139
* B.-G. Englert, Phys. Rev. Lett. 77 (1996), 2154,
  https://doi.org/10.1103/PhysRevLett.77.2154
* P. D. D. Schwindt, P. G. Kwiat and B.-G. Englert, single-photon tests,
  https://arxiv.org/abs/quant-ph/9908072
-/

namespace DDF.Explorations.Q06

open DDF.Physics.QuantumDecoherenceAndMeasurement
open DDF.UnifiedReality.QuantumAndRelativity.QuantumPersonalRecords
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement (Device)
open DDF.Theology.ClassicalAttributesCoherence (OmniscientAt omniscientAt_iff)
open DDF.Foundations.ModalAndOntology (KripkeFrame)
open DDF.Reality.GroundAndContingency (GroundingFrame GroundingAdequacy)
open Matrix Finset
open scoped Matrix

noncomputable section

variable {E W R : Type*} [Fintype E] [Fintype W] [Fintype R]

def Normalized (t : Bool → E → ℂ) : Prop := ∀ b, t b ⬝ᵥ star (t b) = 1

def overlap (t : Bool → E → ℂ) := t false ⬝ᵥ star (t true)

def visibility (t : Bool → E → ℂ) := ‖overlap t‖

private lemma absSq (x : ℂ) : x * star x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma selfMass (x : E → ℂ) :
    x ⬝ᵥ star x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, absSq, Complex.ofReal_sum]

private lemma cs (x y : E → ℂ) :
    ‖x ⬝ᵥ star y‖ ≤ Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ i, ‖y i‖ ^ 2) := by
  unfold dotProduct
  refine (norm_sum_le _ _).trans ?_
  simp only [Pi.star_apply, norm_mul, norm_star]
  exact Real.sum_mul_le_sqrt_mul_sqrt univ _ _

theorem visibility_le_one {t : Bool → E → ℂ} (h : Normalized t) :
    visibility t ≤ 1 := by
  have mass (b) : ∑ i, ‖t b i‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    rw [← selfMass, h, Complex.ofReal_one]
  simpa [visibility, overlap, mass] using cs (t false) (t true)

section Fringe

/-- A balanced output ket with an adjustable relative phase. -/
def analyzer (z : ℂ) (b : Bool) := (if b then z else 1) * qubitKet false b

lemma analyzer_entry (z : ℂ) (i j : Bool) :
    projector (analyzer z) i j =
      (if i then z else 1) * star (if j then z else 1) * (1/2 : ℂ) := by
  have e : qubitKet false i * star (qubitKet false j) = 1/2 := plus_entry _ _
  simp only [projector, vecMulVec_apply, Pi.star_apply, analyzer, star_mul]
  rw [← e]
  ring

lemma analyzer_normalized {z : ℂ} (hz : ‖z‖ = 1) :
    analyzer z ⬝ᵥ star (analyzer z) = 1 := by
  rw [← trace_vecMulVec]
  change (projector (analyzer z)).trace = 1
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_bool, analyzer_entry,
    ↓reduceIte, absSq, hz]
  norm_num

/-- Born probability for one output, with the other systems traced out. -/
def port (t : Bool → E → ℂ) (z : ℂ) : ℝ :=
  ((projector (analyzer z) * tagState t).trace).re

theorem port_law {t : Bool → E → ℂ} (h : Normalized t) {z : ℂ} (hz : ‖z‖ = 1) :
    port t z = (1 + (z * overlap t).re) / 2 := by
  have diag (i) : tagState t i i = 1/2 := by
    unfold tagState
    rw [partialTrace_tagged, h, mul_one]
    exact plus_entry i i
  have rev : tagState t true false = 1/2 * star (overlap t) := by
    unfold tagState
    rw [partialTrace_tagged, show qubitKet false true * star (qubitKet false false) = 1/2
      from plus_entry _ _]
    simp [overlap, dotProduct, mul_comm]
  have fwd : tagState t false true = 1/2 * overlap t := tag_coherence _
  have tr : (projector (analyzer z) * tagState t).trace =
      (2 + z * overlap t + star (z * overlap t)) / 4 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_bool,
      analyzer_entry, diag, rev, fwd, ↓reduceIte, absSq, hz, star_mul]
    norm_num
    ring
  rw [port, tr]
  simp
  ring

/-- The scan has an upper and lower envelope with sum one. Their difference
is visibility. A relative phase can move the bright port without washing it out. -/
theorem scan_extrema {t : Bool → E → ℂ} (h : Normalized t) :
    (∀ z : ℂ, ‖z‖ = 1 → |2 * port t z - 1| ≤ visibility t) ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ port t z = (1 + visibility t) / 2 ∧
        port t (-z) = (1 - visibility t) / 2 := by
  constructor
  · intro z hz
    rw [port_law h hz, show 2 * ((1 + (z * overlap t).re) / 2) - 1 =
      (z * overlap t).re by ring]
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hz, one_mul]; rfl)
  · have align : ∃ z : ℂ, ‖z‖ = 1 ∧ z * overlap t = (visibility t : ℂ) := by
      by_cases he : overlap t = 0
      · exact ⟨1, norm_one, by simp [visibility, he]⟩
      have hn : (‖overlap t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr he
      refine ⟨star (overlap t) / (‖overlap t‖ : ℂ), ?_, ?_⟩
      · rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr he)]
      · rw [div_mul_eq_mul_div, mul_comm (star _), absSq, Complex.ofReal_pow, visibility]
        field_simp
    obtain ⟨z, hz, ok⟩ := align
    refine ⟨z, hz, ?_, ?_⟩
    · rw [port_law h hz, ok, Complex.ofReal_re]
    · rw [port_law h (show ‖-z‖ = 1 by rwa [norm_neg]), neg_mul, ok, Complex.neg_re,
        Complex.ofReal_re, sub_eq_add_neg]

end Fringe

section Readouts

/-- W is an instrument outcome and R comprises everything left over. -/
def law (x : W × R → ℂ) (w : W) := ∑ r, ‖x (w,r)‖ ^ 2

def affinity (p q : W → ℝ) := ∑ w, Real.sqrt (p w) * Real.sqrt (q w)

def variation (p q : W → ℝ) := (∑ w, |p w - q w|) / 2

def Probability (p : W → ℝ) : Prop := (∀ w, 0 ≤ p w) ∧ ∑ w, p w = 1

theorem law_probability {x : W × R → ℂ} (hx : x ⬝ᵥ star x = 1) :
    Probability (law x) := by
  refine ⟨fun w => sum_nonneg fun r _ => sq_nonneg _, ?_⟩
  apply Complex.ofReal_injective
  rw [selfMass, Fintype.sum_prod_type] at hx
  rw [Complex.ofReal_one]
  exact hx

theorem report_bound (t : Bool → W × R → ℂ) :
    visibility t ≤ affinity (law (t false)) (law (t true)) := by
  unfold visibility overlap dotProduct
  rw [Fintype.sum_prod_type]
  refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
  exact cs (fun r => t false (w,r)) (fun r => t true (w,r))

lemma isometry_overlap [DecidableEq E] (U : Matrix R E ℂ) (h : Uᴴ * U = 1)
    (x y : E → ℂ) : (U *ᵥ x) ⬝ᵥ star (U *ᵥ y) = x ⬝ᵥ star y := by
  rw [dotProduct_comm, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h,
    one_mulVec, dotProduct_comm]

def readout [DecidableEq E] (M : Device E R W) (t : Bool → E → ℂ) (b : Bool) :=
  M.dilation *ᵥ t b

theorem readout_born [DecidableEq E] (M : Device E R W)
    {t : Bool → E → ℂ} (h : Normalized t) (b : Bool) (w : W) :
    law (readout M t b) w = M.prob (pureState (t b) (h b)) w := by
  apply Complex.ofReal_injective
  rw [← M.branch_trace, Device.branch]
  change _ = (M.K w * vecMulVec (t b) (star (t b)) * (M.K w)ᴴ).trace
  rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, trace_vecMulVec, selfMass]
  rfl

theorem readout_invariant [DecidableEq E] (M : Device E R W)
    {t : Bool → E → ℂ} (h : Normalized t) :
    Normalized (readout M t) ∧ visibility (readout M t) = visibility t := by
  unfold Normalized visibility overlap readout
  simp only [isometry_overlap _ M.isometry, and_true]
  exact h

theorem variation_bound {p q : W → ℝ} (hp : Probability p) (hq : Probability q) :
    variation p q ^ 2 + affinity p q ^ 2 ≤ 1 := by
  let a (w) := Real.sqrt (p w)
  let b (w) := Real.sqrt (q w)
  have ap (w) : a w ^ 2 = p w := Real.sq_sqrt (hp.1 _)
  have bq (w) : b w ^ 2 = q w := Real.sq_sqrt (hq.1 _)
  have sub (w) : |a w - b w| ^ 2 = p w + q w - 2 * (a w * b w) := by
    rw [sq_abs]
    linear_combination ap w + bq w
  have add (w) : (a w + b w) ^ 2 = p w + q w + 2 * (a w * b w) := by
    linear_combination ap w + bq w
  have diff (w) : |a w - b w| * (a w + b w) = |p w - q w| := by
    have nonneg : 0 ≤ a w + b w := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← abs_of_nonneg nonneg, ← abs_mul, mul_comm, ← sq_sub_sq, ap, bq]
  have bound := sum_mul_sq_le_sq_mul_sq univ (fun w => |a w - b w|) (fun w => a w + b w)
  simp only [diff, sub, add, sum_sub_distrib, sum_add_distrib, hp.2, hq.2, ← mul_sum] at bound
  change (∑ w, |p w - q w|) ^ 2 ≤
    (1 + 1 - 2 * affinity p q) * (1 + 1 + 2 * affinity p q) at bound
  unfold variation
  nlinarith

/-- Guess the calibration arm from the instrument outcome, with equal priors. -/
def score (p q : W → ℝ) (guess : W → Bool) :=
  (∑ w, if guess w then q w else p w) / 2

theorem optimal_guess {p q : W → ℝ} (hp : Probability p) (hq : Probability q) :
    IsGreatest (Set.range (score p q)) ((1 + variation p q) / 2) := by
  have identity : (∑ w, max (p w) (q w)) / 2 = (1 + variation p q) / 2 := by
    have point (w) : 2 * max (p w) (q w) = p w + q w + |p w - q w| := by
      rcases le_total (p w) (q w) with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    have eq := sum_congr (s₁ := univ) rfl fun w _ => point w
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, hp.2, hq.2] at eq
    unfold variation
    linarith
  rw [← identity]
  constructor
  · refine ⟨fun w => decide (p w ≤ q w), ?_⟩
    simp [score, max_def]
  · rintro _ ⟨g, rfl⟩
    unfold score
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun w _ => by split <;> first | apply le_max_left | apply le_max_right)
      (by norm_num)

/-- Every finite quantum device, including one only a private witness can use.
The two laws are from single-arm calibrations of that same device. -/
theorem private_reader_bound [DecidableEq E] (M : Device E R W)
    {t : Bool → E → ℂ} (h : Normalized t) :
    variation (law (readout M t false)) (law (readout M t true)) ^ 2 +
      visibility t ^ 2 ≤ 1 := by
  obtain ⟨n, e⟩ := readout_invariant M h
  have a := report_bound (readout M t)
  rw [e] at a
  exact (add_le_add_right (sq_le_sq₀ (norm_nonneg (overlap t))
    ((norm_nonneg _).trans a) |>.mpr a) _).trans
      (variation_bound (law_probability (n false)) (law_probability (n true)))

end Readouts

section Sharpness

/-- Conditional amplitudes give the requested public law. A residual qubit
holds a further, potentially inaccessible, distinction. -/
def liftLaw (p : Bool → W → ℝ) (s : ℝ) (b : Bool) (wr : W × Bool) : ℂ :=
  (Real.sqrt (p b wr.1) : ℂ) * environment s b wr.2

omit [Fintype W] in
private lemma row_inner (p : Bool → W → ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (a b : Bool) (w : W) :
    (fun i => liftLaw p s a (w,i)) ⬝ᵥ star (fun i => liftLaw p s b (w,i)) =
      ((Real.sqrt (p a w) * Real.sqrt (p b w) : ℝ) : ℂ) *
        (if a = b then 1 else (s : ℂ)) := by
  rw [← environment_overlap hs a b]
  simp only [dotProduct, liftLaw, Pi.star_apply, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.ofReal_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem liftLaw_law {p : Bool → W → ℝ} (hp : ∀ b, Probability (p b))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    law (liftLaw p s b) = p b := by
  funext w
  have h := row_inner p hs b b w
  rw [selfMass, Real.mul_self_sqrt ((hp b).1 w), ite_eq_left rfl, mul_one] at h
  exact Complex.ofReal_injective h

theorem liftLaw_normalized {p : Bool → W → ℝ} (hp : ∀ b, Probability (p b))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : Normalized (liftLaw p s) := by
  intro b
  rw [selfMass, Fintype.sum_prod_type]
  change ((∑ w, law (liftLaw p s b) w : ℝ) : ℂ) = 1
  rw [liftLaw_law hp hs, (hp b).2, Complex.ofReal_one]

lemma affinity_nonneg (p q : W → ℝ) : 0 ≤ affinity p q :=
  sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem liftLaw_visibility (p : Bool → W → ℝ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    visibility (liftLaw p s) = affinity (p false) (p true) * s := by
  have e : overlap (liftLaw p s) = ((affinity (p false) (p true) * s : ℝ) : ℂ) := by
    unfold overlap affinity dotProduct
    rw [Fintype.sum_prod_type, sum_mul, Complex.ofReal_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [Complex.ofReal_mul]
    exact (row_inner p hs false true w).trans (by rw [ite_eq_right Bool.false_ne_true])
  rw [visibility, e, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (affinity_nonneg _ _) hs.1)]

/-- Sharp identification from all outcome frequencies, including rare and
inconclusive reports. Necessity allows any residual dimension via report_bound.
Sufficiency needs only a qubit in addition to the visible record. -/
theorem calibration_iff (p : Bool → W → ℝ) (hp : ∀ b, Probability (p b)) (v : ℝ) :
    (∃ t : Bool → W × Bool → ℂ, Normalized t ∧
      (∀ b, law (t b) = p b) ∧ visibility t = v) ↔
      0 ≤ v ∧ v ≤ affinity (p false) (p true) := by
  constructor
  · rintro ⟨t, _, same, rfl⟩
    refine ⟨norm_nonneg _, ?_⟩
    simpa only [same] using report_bound t
  · rintro ⟨hv, bound⟩
    let f := affinity (p false) (p true)
    have ratio : ∃ s ∈ Set.Icc (0 : ℝ) 1, f * s = v := by
      rcases (affinity_nonneg (p false) (p true)).eq_or_lt with h | h
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [mul_zero]; exact le_antisymm hv (bound.trans h.ge)⟩
      · exact ⟨v / f, ⟨div_nonneg hv h.le, (div_le_one h).mpr bound⟩, mul_div_cancel₀ v h.ne'⟩
    obtain ⟨s, hs, eq⟩ := ratio
    exact ⟨liftLaw p s, liftLaw_normalized hp hs, liftLaw_law hp hs,
      (liftLaw_visibility p hs).trans eq⟩

/-- The symmetric binary experiment attains the entire duality arc.
Single-arm identification with error e gives variation 1-2e. -/
theorem attainable_arc (e : ℝ) (he : e ∈ Set.Icc (0 : ℝ) (1/2)) :
    ∃ t : Bool → Bool × Bool → ℂ, Normalized t ∧
      (∀ b w, law (t b) w = if b = w then 1-e else e) ∧
      variation (law (t false)) (law (t true)) = 1-2*e ∧
      (1-2*e)^2 + visibility t ^ 2 = 1 := by
  let p (b w : Bool) := if b = w then 1-e else e
  have hp (b) : Probability (p b) := by
    constructor
    · intro w
      unfold p
      split <;> linarith [he.1, he.2]
    · cases b <;> simp [p]
  have one : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨liftLaw p 1, liftLaw_normalized hp one, fun b w => congrFun (liftLaw_law hp one b) w,
    ?_, ?_⟩
  · rw [liftLaw_law hp one, liftLaw_law hp one]
    simp only [variation, p, Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    rw [abs_of_nonpos (by linarith [he.2] : e - (1-e) ≤ 0),
      abs_of_nonneg (by linarith [he.2] : 0 ≤ 1-e-e)]
    ring
  · rw [liftLaw_visibility p one, mul_one]
    have f : affinity (p false) (p true) = 2 * (Real.sqrt e * Real.sqrt (1-e)) := by
      simp [affinity, p]
      ring
    rw [f, mul_pow, mul_pow, Real.sq_sqrt he.1, Real.sq_sqrt (by linarith [he.2] : 0 ≤ 1-e)]
    ring

end Sharpness

section Reference

/-- The W system is untouched. A local isometry acts only on E, with any
discarded environment retained among its outputs R. The input may be entangled. -/
def actLocally (x : W × E → ℂ) (U : Matrix R E ℂ) (wr : W × R) : ℂ :=
  (U *ᵥ fun i => x (wr.1,i)) wr.2

omit [Fintype W] in
theorem untouched_reference [DecidableEq E] (x : W × E → ℂ)
    (U : Matrix R E ℂ) (hU : Uᴴ * U = 1) :
    partialTrace (projector (actLocally x U)) = partialTrace (projector x) := by
  ext w v
  rw [partialTrace_apply, partialTrace_apply]
  exact isometry_overlap U hU (fun i => x (w,i)) (fun i => x (v,i))

/-- With a common input the remote marginal cannot carry a new arm bit.
As a check on the scope, a Bell phase bit defeats both individual marginals. -/
theorem invisible_joint_record :
    partialTrace (projector (bellKet false)) = partialTrace (projector (bellKet true)) ∧
    probeMarginal (projector (bellKet false)) = probeMarginal (projector (bellKet true)) ∧
    visibility bellKet = 0 := by
  obtain ⟨m, orth, _⟩ := distributed_record
  exact ⟨(m false).1.trans (m true).1.symm, (m false).2.trans (m true).2.symm,
    by rw [visibility, overlap, orth, norm_zero]⟩

end Reference

section Knowledge

variable {Ω : Type*}

/-- A strong bridge proposal, open to rejection. For every proposition, some
report about what is known must be correct on every positive-probability
outcome in both calibration worlds. No public access or actual report is required. -/
def Encodes (I : KripkeFrame Ω) (world : Bool → Ω) (x : Bool → W × R → ℂ) : Prop :=
  ∀ P : Set Ω, ∃ report : W → Prop, ∀ b w, 0 < law (x b) w →
    (world b ∈ I.box P ↔ report w)

/-- A shared outcome would have to answer the same question both ways.
One separating proposition already suffices. -/
theorem private_copy_obstruction [DecidableEq E] (M : Device E R W)
    {t : Bool → E → ℂ} (h : Normalized t) {I : KripkeFrame Ω} {world : Bool → Ω}
    (omn : ∀ b, OmniscientAt I (world b)) (sep : world false ≠ world true)
    (copy : Encodes I world (readout M t)) :
    visibility t = 0 ∧ tagState t = mixedQubit ∧ plusReturn (coupled (tagState t)) = 1/2 := by
  obtain ⟨n, e⟩ := readout_invariant M h
  obtain ⟨report, ok⟩ := copy {world false}
  have disjoint (w : W) :
      law (readout M t false) w = 0 ∨ law (readout M t true) w = 0 := by
    by_contra! hh
    have pos (b) (ne : law (readout M t b) w ≠ 0) :=
      lt_of_le_of_ne ((law_probability (n b)).1 w) ne.symm
    have yes := (ok false w (pos false hh.1)).mp
      ((omn false _).mpr (Set.mem_singleton (world false)))
    exact sep ((omn true _).mp ((ok true w (pos true hh.2)).mpr yes) :
      world true = world false).symm
  have zero : affinity (law (readout M t false)) (law (readout M t true)) = 0 := by
    refine sum_eq_zero fun w _ => ?_
    rcases disjoint w with z | z <;> simp [z]
  have lost : visibility t = 0 := le_antisymm
    (e ▸ (report_bound (readout M t)).trans_eq zero) (norm_nonneg _)
  have orth : overlap t = 0 := norm_eq_zero.mp lost
  obtain ⟨mix, _, back⟩ := remaining_record t h orth
  exact ⟨lost, mix, back⟩

/-- A complete two-outcome device constructed from the first tag alone. -/
def testFirst [DecidableEq E] (x : E → ℂ) (hx : x ⬝ᵥ star x = 1) : Device E E Bool where
  K b := if b then 1 - projector x else projector x
  complete := by
    have herm : (projector x)ᴴ = projector x := by simp [projector]
    have idem : projector x * projector x = projector x := by
      rw [projector, vecMulVec_mul_vecMulVec, dotProduct_comm (star x) x, hx, one_smul]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, conjTranspose_sub, conjTranspose_one, herm,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, idem]
    abel

theorem testFirst_correct [DecidableEq E] {t : Bool → E → ℂ} (h : Normalized t)
    (lost : visibility t = 0) (b w : Bool)
    (pos : 0 < law (readout (testFirst (t false) (h false)) t b) w) : b = w := by
  have orth : overlap t = 0 := norm_eq_zero.mp lost
  have rev : star (t false) ⬝ᵥ t true = 0 := by
    simpa [overlap, dotProduct, mul_comm] using congrArg star orth
  by_contra ne
  let M := testFirst (t false) (h false)
  have no : M.K w *ᵥ t b = 0 := by
    cases b <;> cases w
    · exact (ne rfl).elim
    · change (1 - projector (t false)) *ᵥ t false = 0
      rw [sub_mulVec, one_mulVec, projector, vecMulVec_mulVec, dotProduct_comm _ (t false),
        h false]
      simp
    · change projector (t false) *ᵥ t true = 0
      rw [projector, vecMulVec_mulVec, rev]
      simp
    · exact (ne rfl).elim
  change 0 < ∑ i, ‖(M.K w *ᵥ t b) i‖ ^ 2 at pos
  simp [no] at pos

/-- Exact criterion. Epistemic separation costs no visibility until one
requires its contents to be recoverable from a surviving physical readout. -/
theorem physical_encoding_iff [DecidableEq E] {t : Bool → E → ℂ} (h : Normalized t)
    {I : KripkeFrame Ω} {world : Bool → Ω} (omn : ∀ b, OmniscientAt I (world b)) :
    (∃ M : Device E E Bool, Encodes I world (readout M t)) ↔
      world false = world true ∨ visibility t = 0 := by
  constructor
  · rintro ⟨M, encoded⟩
    exact or_iff_not_imp_left.mpr fun sep => (private_copy_obstruction M h omn sep encoded).1
  · intro alt
    refine ⟨testFirst (t false) (h false), fun P => ?_⟩
    rcases alt with eq | lost
    · refine ⟨fun _ => world false ∈ I.box P, ?_⟩
      intro b _ _
      cases b <;> simp [eq]
    · refine ⟨fun w => world w ∈ I.box P, ?_⟩
      intro b w pos
      rw [testFirst_correct h lost b w pos]

end Knowledge

section Grounding

variable {Ω A : Type*}

/-- Suppose a putative sensor registers solely whether the common source
exists. The dependents can differ. Even so, adequacy already forces the same
source-presence value on both arms. The restriction on the sensor is explicit. -/
theorem presence_alone [DecidableEq E] (G : GroundingFrame Ω A)
    (adequate : GroundingAdequacy G) (g : A) (dependent : Bool → A)
    (world : Bool → Ω) (edge : ∀ b, G.sustains g (dependent b))
    (present : ∀ b, G.existsAt (world b) (dependent b))
    (sensor : Prop → E → ℂ) (norm : sensor True ⬝ᵥ star (sensor True) = 1)
    (I : KripkeFrame Ω) (omn : ∀ b, OmniscientAt I (world b))
    (sep : world false ≠ world true) :
    let t := fun b => sensor (G.existsAt (world b) g)
    tagState t = (qubitState false).matrix ∧ visibility t = 1 ∧
      ¬ ∃ M : Device E E Bool, Encodes I world (readout M t) := by
  have active (b) : G.existsAt (world b) g :=
    adequate.supports (edge b) (world b) (present b)
  have same : (fun b => sensor (G.existsAt (world b) g)) = fun _ => sensor True := by
    funext b
    rw [eq_true (active b)]
  dsimp only
  rw [same]
  have full : visibility (fun _ => sensor True) = 1 := by
    rw [visibility, overlap, norm, norm_one]
  refine ⟨unchanged_tag _ norm, full, ?_⟩
  rw [physical_encoding_iff (t := fun _ => sensor True) (fun _ => norm) omn, full]
  simp [sep]

/-- A common source supports a different dependent in each world.
The source has no predecessor. Knowledge ranges over every predicate.
This witness is deliberately small so that the premises can be tested. -/
def twoWorlds : GroundingFrame Bool (Option Bool) where
  actual := false
  existsAt b x := x = none ∨ x = some b
  sustains g x := g = none ∧ x ≠ none

theorem twoWorlds_adequate : GroundingAdequacy twoWorlds := by
  constructor
  · rintro x ⟨_, b, absent⟩
    exact ⟨none, rfl, fun e => absent (Or.inl e)⟩
  · rintro g x edge w _
    exact Or.inl edge.1

/-- Full factivity and completeness at both worlds coexist with a bright
port, a dark port, and no physical encoding of that epistemic distinction. -/
theorem full_fringe_witness :
    let I : KripkeFrame Bool := ⟨Eq⟩
    let t : Bool → Bool → ℂ := fun _ => qubitKet false
    (∀ b, OmniscientAt I b) ∧
      DDF.Reality.GroundAndContingency.SelfExistentGround twoWorlds none ∧
      port t 1 = 1 ∧ port t (-1) = 0 ∧
      ¬ ∃ M : Device Bool Bool Bool, Encodes I id (readout M t) := by
  let I : KripkeFrame Bool := ⟨Eq⟩
  let t : Bool → Bool → ℂ := fun _ => qubitKet false
  have omn (b) : OmniscientAt I b := (omniscientAt_iff _ _).mpr fun _ => eq_comm
  have h : Normalized t := fun _ => qubitKet_normalized false
  have plain : overlap t = 1 := qubitKet_normalized false
  have no := presence_alone twoWorlds twoWorlds_adequate none some id
    (fun _ => ⟨rfl, by simp⟩) (fun _ => Or.inr rfl)
    (fun _ => qubitKet false) (qubitKet_normalized false) I omn Bool.false_ne_true
  refine ⟨omn, ⟨fun _ => Or.inl rfl, fun _ e => e.2 rfl⟩, ?_, ?_, no.2.2⟩
  · rw [port_law h norm_one, plain]
    norm_num
  · rw [port_law h (by simp : ‖(-1 : ℂ)‖ = 1), plain]
    norm_num

end Grounding

section Alternative

/-- With one arm open, the same balanced analyzer gives probability one half
at every phase. The unblocked one-arm input is renormalized. -/
theorem arm_calibration (b : Bool) {z : ℂ} (hz : ‖z‖ = 1) :
    ((projector (analyzer z) *
      diagonal (fun i => if i = b then (1 : ℂ) else 0)).trace).re = 1/2 := by
  cases b <;> simp only [Matrix.trace, Matrix.diag, Fintype.sum_bool, Matrix.mul_diagonal,
    analyzer_entry, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, absSq, hz] <;> norm_num

/-- A possible definite path with prior p on the first arm. A classical
conditional output law is allowed to change when the other arm is opened.
δ bounds its largest absolute shift from the single-arm calibration. -/
def PathModel (t : Bool → E → ℂ) (p δ : ℝ) : Prop :=
  ∃ response : Bool → ℂ → ℝ,
    (∀ b z, ‖z‖ = 1 → response b z ∈ Set.Icc (0 : ℝ) 1 ∧ |response b z - 1/2| ≤ δ) ∧
    ∀ z, ‖z‖ = 1 → port t z = p * response false z + (1-p) * response true z

/-- Exact cost of keeping an actual path label in this statistical model.
At the boundary the two responses can agree with the full two-arm fringe.
This construction supplies no independent dynamics for a trajectory. -/
theorem path_model_iff {t : Bool → E → ℂ} (h : Normalized t)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (δ : ℝ) :
    PathModel t p δ ↔ visibility t / 2 ≤ δ := by
  obtain ⟨bound, z, hz, bright, _⟩ := scan_extrema h
  constructor
  · rintro ⟨r, close, mix⟩
    have top (b) := (abs_le.mp (close b z hz).2).2
    rw [mix z hz] at bright
    nlinarith [mul_le_mul_of_nonneg_left (top false) hp.1,
      mul_le_mul_of_nonneg_left (top true) (sub_nonneg.mpr hp.2)]
  · intro enough
    refine ⟨fun _ => port t, ?_, fun _ _ => by ring⟩
    intro _ w hw
    obtain ⟨lo, hi⟩ := abs_le.mp (bound w hw)
    have one := visibility_le_one h
    exact ⟨⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end Alternative

end
end DDF.Explorations.Q06

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
