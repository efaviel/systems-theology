/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.History.HistoricalInferenceAndBayesianTestimony
import DDF.FrontierDiscovery.LatentCopyNonMonotoneUnanimityTestimony
import DDF.History.CanonFormationAndTextualTransmission
import DDF.Extensions.HistoricalTestimonyAndChainOfWitness
import DDF.Meta.KernelHygieneAndVacuityAudit

/-!
# Early creedal anchoring, multi-stream testimony and symmetric rival accounting

This module belongs to **systems theology**,
which is a different discipline from systematic theology.

It has five coupled parts.

0. **Primary witnesses.** Ten primary texts are listed with the transmission
   stream each belongs to, the job each does in the argument (a baseline notice
   that there was a crucified Jesus and an early movement, or a fact that
   discriminates between accounts of Easter), a conservative upper bound on the
   years between the crucifixion and the text, and two yes-or-no flags. This
   layer contains dates and flags only. It assigns no probabilities.

1. **Early creedal anchoring against legend drift.** A tradition is copied once per
   year through a binary channel from `HistoricalTestimonyAndChainOfWitness`. Each
   year it drifts with hazard `lam`. While the eyewitness generation is alive
   (`T` years), a living witness corrects a drifted retelling at rate `c`, so the
   yearly hazard is `lam * (1 - c)`. The pre-Pauline formulas in `1 Cor 15:3-8`
   and `Phil 2:6-11` sit inside that window (`1 Cor 15:6` says most of the five
   hundred were still alive). The fidelity of a chain is the exact factor by which
   it shrinks the contrast between two source readings. The whole chain is itself
   one drift channel, so a longer chain strictly lowers the Bayes factor of an
   affirmative reading and not only the additive contrast. The section proves the
   exact ratio between an early anchored chain and a late one, the exact fast
   hazard at which early mythologizing cancels the advantage, and the exact
   condition under which that hazard is a probability at all.

2. **Independent streams against copied unanimity.** The latent-copy panel of
   `LatentCopyNonMonotoneUnanimityTestimony` covers pure copying (weight `1`),
   pure independence (weight `0`) and partial contamination `rho`. The section
   proves when `k` independent streams beat `n` copies, the exact contamination
   penalty, and the decline of a contaminated unanimous panel. A stemma from
   `CanonFormationAndTextualTransmission` supplies the source map that the
   distinct-source theorem of `HistoricalInferenceAndBayesianTestimony` counts:
   Matthew and Luke copying Mark, plus Paul's creed, are two sources. The same
   stemma module shows that horizontal mixing of Mark with a sayings source
   breaks the source map and can do so without leaving a trace.

3. **Criteria of authenticity and rival accounting.** Costly testimony raises
   the likelihood ratio by an exact factor, and a theologically useful motif
   lowers it by an exact amount that is proved as an equality, with a countermodel
   in which the ratio drops below one. Rival historical hypotheses are scored by
   one function: prior weight, times a penalty per auxiliary clause, times the
   likelihood of each fact. The same penalty is charged to every hypothesis,
   including bodily resurrection (Rules 4, 5 and 9 of systems theology). The
   tipping theorems show both that a low enough prior outweighs any finite
   likelihood ratio and that a rival patched with one auxiliary clause per
   independent fact pays an exact geometric price. Outside notices (Tacitus,
   Josephus, Pliny) are kept apart from the Easter facts: they count against the
   view that Jesus never existed, and they are proved neutral between the four
   accounts of what happened after the crucifixion.

4. **Master theorem, witnesses and audit.**

All numerical calibrations in this file are illustrations of the structure of
the inference. They are not estimates of historical probabilities.
-/

namespace DDF.History.EarlyChurchCreedalAnchoringAndMultiStreamWitness

open DDF.Foundations.ProbabilityAndBayesianInference
open DDF.Extensions.HistoricalTestimonyAndChainOfWitness
open DDF.History.HistoricalInferenceAndBayesianTestimony
open DDF.FrontierDiscovery.LatentCopyNonMonotoneUnanimityTestimony
open DDF.History.CanonFormationAndTextualTransmission
open DDF.Foundations.CausalGraphsAndProvenance
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

noncomputable section

local notation "uQuarter" => (⟨1 / 4, by norm_num⟩ : unitInterval)
local notation "uHalf" => (⟨1 / 2, by norm_num⟩ : unitInterval)
local notation "uTwoThirds" => (⟨2 / 3, by norm_num⟩ : unitInterval)
local notation "uThreeQuarters" => (⟨3 / 4, by norm_num⟩ : unitInterval)

/-! ## Section 0: primary witnesses, streams, roles and dating bounds -/

/-- The primary texts the module reasons about. -/
inductive PrimaryWitness where
  | cor15Creed
  | phil2Hymn
  | mark
  | matthew
  | luke
  | john
  | tacitusAnn15
  | josephusAnt18Core
  | josephusAnt20
  | plinyEp10
  deriving DecidableEq

instance : Fintype PrimaryWitness where
  elems := {.cor15Creed, .phil2Hymn, .mark, .matthew, .luke, .john, .tacitusAnn15,
    .josephusAnt18Core, .josephusAnt20, .plinyEp10}
  complete w := by cases w <;> decide

/-- A line of transmission. Two texts in one stream are not independent sources. -/
inductive WitnessStream where
  | paulinePreCreed
  | markanSynoptic
  | johannine
  | romanHostile
  | jewishNonChristian
  deriving DecidableEq

/-- What a text is used for. A baseline notice shows that there was a crucified
Jesus and an early movement. An Easter-discriminating text bears on which account
of the events after the crucifixion is right. -/
inductive EvidentialRole where
  | nonMythicismBaseline
  | easterDiscriminating
  deriving DecidableEq

/-- The stream of each text. Matthew and Luke are placed with Mark because in the
triple tradition they copy Mark. -/
def PrimaryWitness.stream : PrimaryWitness → WitnessStream
  | .cor15Creed => .paulinePreCreed
  | .phil2Hymn => .paulinePreCreed
  | .mark => .markanSynoptic
  | .matthew => .markanSynoptic
  | .luke => .markanSynoptic
  | .john => .johannine
  | .tacitusAnn15 => .romanHostile
  | .josephusAnt18Core => .jewishNonChristian
  | .josephusAnt20 => .jewishNonChristian
  | .plinyEp10 => .romanHostile

/-- The role of each text. `Tacitus Ann. 15.44`, `Josephus Ant. 18.63-64` (core)
and `20.200`, and `Pliny Ep. 10.96` are baseline notices. -/
def PrimaryWitness.role : PrimaryWitness → EvidentialRole
  | .cor15Creed => .easterDiscriminating
  | .phil2Hymn => .easterDiscriminating
  | .mark => .easterDiscriminating
  | .matthew => .easterDiscriminating
  | .luke => .easterDiscriminating
  | .john => .easterDiscriminating
  | .tacitusAnn15 => .nonMythicismBaseline
  | .josephusAnt18Core => .nonMythicismBaseline
  | .josephusAnt20 => .nonMythicismBaseline
  | .plinyEp10 => .nonMythicismBaseline

/-- Conservative scholarly upper bound, in years after a crucifixion near AD 30,
on the gap to each text: the creed received by Paul within five years, the hymn
by the date of Philippians, Mark by 75, Matthew by 90, Luke by 95, John by 100,
Josephus in 93 or 94, Pliny near 112 and Tacitus near 117. These are dating
bounds. They are not probabilities. -/
def traditionGapUpper : PrimaryWitness → ℕ
  | .cor15Creed => 5
  | .phil2Hymn => 32
  | .mark => 45
  | .matthew => 60
  | .luke => 65
  | .john => 70
  | .tacitusAnn15 => 87
  | .josephusAnt18Core => 64
  | .josephusAnt20 => 64
  | .plinyEp10 => 82

/-- Whether the text carries a detail that was costly to the people who passed it
on (a crucified Messiah, the flight and denial, women as first witnesses). -/
def costlyDetail : PrimaryWitness → Bool
  | .cor15Creed => true
  | .phil2Hymn => true
  | .mark => true
  | .matthew => true
  | .luke => true
  | .john => true
  | .tacitusAnn15 => false
  | .josephusAnt18Core => false
  | .josephusAnt20 => false
  | .plinyEp10 => false

/-- Whether the text presents that detail as fulfilling scripture (for example
"according to the scriptures" in `1 Cor 15:3-4`), which makes the detail useful to
an inventor. -/
def propheticallyUseful : PrimaryWitness → Bool
  | .cor15Creed => true
  | .phil2Hymn => true
  | .mark => true
  | .matthew => true
  | .luke => true
  | .john => true
  | .tacitusAnn15 => false
  | .josephusAnt18Core => false
  | .josephusAnt20 => false
  | .plinyEp10 => false

/-- The baseline notices are exactly the texts in the two outside streams. -/
theorem baseline_role_iff_outside_stream (w : PrimaryWitness) :
    w.role = .nonMythicismBaseline ↔
      w.stream = .romanHostile ∨ w.stream = .jewishNonChristian := by
  cases w <;> decide

/-- There are four baseline notices, and none of them carries either flag. -/
theorem four_baseline_notices_carry_no_flags :
    (Finset.univ.filter fun w : PrimaryWitness => w.role = .nonMythicismBaseline).card = 4 ∧
      ∀ w : PrimaryWitness, w.role = .nonMythicismBaseline →
        costlyDetail w = false ∧ propheticallyUseful w = false := by
  decide

/-! ## Section 1: early creedal anchoring against legend drift -/

/-- One year of retelling. With probability `h` the reading is replaced by legend
output, which affirms with probability `g` whatever the source said. Otherwise the
reading is passed on unchanged. -/
def driftChannel (h g : unitInterval) : Channel :=
  ⟨unitInterval.symm (h * unitInterval.symm g), h * g⟩

/-- The yearly channel keeps exactly the fraction `1 - h` of any source contrast. -/
theorem driftChannel_slope (h g : unitInterval) : (driftChannel h g).slope = 1 - h.val := by
  simp only [driftChannel, Channel.slope, unitInterval.coe_symm_eq, Set.Icc.coe_mul]
  ring

/-- Closed form of one year of retelling. -/
theorem driftChannel_transmit_val (h g p : unitInterval) :
    ((driftChannel h g).transmit p).val = (1 - h.val) * p.val + h.val * g.val := by
  simp only [driftChannel, Channel.transmit, Set.Icc.coe_convexComb, unitInterval.coe_symm_eq,
    Set.Icc.coe_mul]
  ring

/-- A reading that already equals the legend bias is left where it is. -/
theorem driftChannel_fixes_bias (h g : unitInterval) : (driftChannel h g).transmit g = g :=
  Subtype.ext (by rw [driftChannel_transmit_val]; ring)

/-- A tradition observed after `elapsed` years. For the first `T` years living
eyewitnesses correct drift at rate `c`. After that the chain runs unguarded. -/
def traditionChain (lam c g : unitInterval) (T elapsed : ℕ) : List Channel :=
  List.replicate (min elapsed T) (driftChannel (lam * unitInterval.symm c) g) ++
    List.replicate (elapsed - T) (driftChannel lam g)

/-- Fraction of a source contrast that survives `elapsed` years of transmission. -/
def fidelity (lam c : ℝ) (T elapsed : ℕ) : ℝ :=
  (1 - lam * (1 - c)) ^ (min elapsed T) * (1 - lam) ^ (elapsed - T)

/-- The fidelity is the exact contrast multiplier of the yearly channel chain,
for every legend bias `g` and every pair of source readings. -/
theorem tradition_contrast_eq_fidelity (lam c g : unitInterval) (T elapsed : ℕ)
    (p q : unitInterval) :
    (transmitChain (traditionChain lam c g T elapsed) p).val -
        (transmitChain (traditionChain lam c g T elapsed) q).val =
      fidelity lam.val c.val T elapsed * (p.val - q.val) := by
  rw [chain_contrast]
  simp only [traditionChain, fidelity, List.map_append, List.map_replicate, List.prod_append,
    List.prod_replicate, driftChannel_slope, Set.Icc.coe_mul, unitInterval.coe_symm_eq]

/-- A year of drift with positive legend bias strictly lowers the likelihood ratio
of an affirmative reading, and a year with no false affirmations preserves it. -/
theorem legend_drift_strictly_lowers_factor (h g s r : unitInterval) (hr : 0 < r.val)
    (lead : r.val < s.val) (seen : 0 < ((driftChannel h g).transmit r).val) :
    factor ((driftChannel h g).transmit s) ((driftChannel h g).transmit r) seen < factor s r hr ↔
      0 < h.val * g.val := by
  obtain ⟨bound, tie⟩ := readout_ceiling (driftChannel h g) s r hr lead seen
  constructor
  · intro strict
    exact lt_of_le_of_ne (mul_nonneg h.property.1 g.property.1)
      (fun e => strict.ne (tie.mpr e.symm))
  · intro pos
    exact lt_of_le_of_ne bound (fun e => pos.ne' (tie.mp e))

theorem fidelity_of_le {lam c : ℝ} {T elapsed : ℕ} (h : elapsed ≤ T) :
    fidelity lam c T elapsed = (1 - lam * (1 - c)) ^ elapsed := by
  unfold fidelity
  rw [min_eq_left h, Nat.sub_eq_zero_of_le h, pow_zero, mul_one]

theorem fidelity_of_ge {lam c : ℝ} {T elapsed : ℕ} (h : T ≤ elapsed) :
    fidelity lam c T elapsed = (1 - lam * (1 - c)) ^ T * (1 - lam) ^ (elapsed - T) := by
  unfold fidelity
  rw [min_eq_right h]

/-- For a hazard and a correction rate that are probabilities, the fidelity is a
fraction between zero and one. -/
theorem fidelity_mem_unitInterval {lam c : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (T elapsed : ℕ) :
    0 ≤ fidelity lam c T elapsed ∧ fidelity lam c T elapsed ≤ 1 := by
  have hg0 : 0 ≤ lam * (1 - c) := mul_nonneg hlam0 (sub_nonneg.2 hc1)
  have hlc : 0 ≤ lam * c := mul_nonneg hlam0 hc0
  have ha0 : 0 ≤ 1 - lam * (1 - c) := by linarith
  have ha1 : 1 - lam * (1 - c) ≤ 1 := by linarith
  have hb0 : 0 ≤ 1 - lam := sub_nonneg.2 hlam1
  have hb1 : 1 - lam ≤ 1 := by linarith
  unfold fidelity
  exact ⟨mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hb0 _),
    (mul_le_mul (pow_le_one₀ ha0 ha1) (pow_le_one₀ hb0 hb1) (pow_nonneg hb0 _)
      zero_le_one).trans (mul_one 1).le⟩

/-- With a hazard strictly between zero and one and imperfect correction, every
further year of transmission strictly lowers the fidelity. -/
theorem fidelity_strictAnti {lam c : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1) (hc0 : 0 ≤ c)
    (hc1 : c < 1) (T : ℕ) : StrictAnti (fidelity lam c T) := by
  have hb0 : 0 < 1 - lam := sub_pos.2 hlam1
  have hb1 : 1 - lam < 1 := by linarith
  have hg : 0 < lam * (1 - c) := mul_pos hlam (sub_pos.2 hc1)
  have hlc : 0 ≤ lam * c := mul_nonneg hlam.le hc0
  have ha0 : 0 < 1 - lam * (1 - c) := by linarith
  have ha1 : 1 - lam * (1 - c) < 1 := by linarith
  refine strictAnti_nat_of_succ_lt fun n => ?_
  rcases Nat.lt_or_ge n T with h | h
  · rw [fidelity_of_le (Nat.succ_le_of_lt h), fidelity_of_le h.le, pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos ha0 n) ha1
  · rw [fidelity_of_ge h, fidelity_of_ge (h.trans n.le_succ), Nat.succ_sub h, pow_succ,
      ← mul_assoc]
    exact mul_lt_of_lt_one_right (mul_pos (pow_pos ha0 T) (pow_pos hb0 _)) hb1

private theorem transmitChain_fixed (links : List Channel) (g : unitInterval)
    (fix : ∀ k ∈ links, k.transmit g = g) : transmitChain links g = g := by
  induction links with
  | nil => rfl
  | cons k ks ih =>
    change transmitChain ks (k.transmit g) = g
    rw [fix k (by simp), ih fun j hj => fix j (List.mem_cons_of_mem _ hj)]

/-- The legend bias is a fixed point of the whole tradition chain. -/
theorem traditionChain_fixes_bias (lam c g : unitInterval) (T elapsed : ℕ) :
    transmitChain (traditionChain lam c g T elapsed) g = g := by
  refine transmitChain_fixed _ _ fun k hk => ?_
  simp only [traditionChain, List.mem_append, List.mem_replicate] at hk
  rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact driftChannel_fixes_bias _ _

/-- Closed form of the reading delivered by the chain: the fidelity weights the
source reading and the rest of the weight falls on the legend bias. -/
theorem transmitChain_traditionChain_val (lam c g : unitInterval) (T elapsed : ℕ)
    (p : unitInterval) :
    (transmitChain (traditionChain lam c g T elapsed) p).val =
      fidelity lam.val c.val T elapsed * p.val +
        (1 - fidelity lam.val c.val T elapsed) * g.val := by
  have contrast := tradition_contrast_eq_fidelity lam c g T elapsed p g
  rw [traditionChain_fixes_bias] at contrast
  linear_combination contrast

/-- The total hazard accumulated by a chain: the fraction of the source contrast
that it has lost. -/
def chainHazard (lam c : unitInterval) (T elapsed : ℕ) : unitInterval :=
  ⟨1 - fidelity lam.val c.val T elapsed,
    sub_nonneg.2 (fidelity_mem_unitInterval lam.property.1 lam.property.2 c.property.1
      c.property.2 T elapsed).2,
    sub_le_self _ (fidelity_mem_unitInterval lam.property.1 lam.property.2 c.property.1
      c.property.2 T elapsed).1⟩

/-- **A chain of years is one drift channel.** Transmitting a reading through the
whole tradition chain is the same as one retelling whose hazard is the chain's
accumulated hazard, with the same legend bias. -/
theorem transmitChain_traditionChain_eq_driftChannel (lam c g : unitInterval) (T elapsed : ℕ)
    (p : unitInterval) :
    transmitChain (traditionChain lam c g T elapsed) p =
      (driftChannel (chainHazard lam c T elapsed) g).transmit p := by
  apply Subtype.ext
  rw [transmitChain_traditionChain_val, driftChannel_transmit_val]
  change _ = (1 - (1 - fidelity lam.val c.val T elapsed)) * p.val +
    (1 - fidelity lam.val c.val T elapsed) * g.val
  ring

/-- **Multi-year decay of the Bayes factor.** Let the legend bias be positive and
let the source reading be likelier under the historical hypothesis (`r < s`). Then
the same tradition read after more years (`early < late`) gives a strictly smaller
likelihood ratio for an affirmative reading, and even the early reading never
exceeds the ratio at the source. Length of transmission costs evidential weight
itself, and not only the additive contrast. -/
theorem longer_chain_strictly_lowers_bayes_factor (lam c g s r : unitInterval)
    (hlam : 0 < lam.val) (hlam1 : lam.val < 1) (hc1 : c.val < 1) (hg : 0 < g.val)
    (hr : 0 < r.val) (lead : r.val < s.val) {T early late : ℕ} (hEL : early < late) :
    ∃ (seenE : 0 < (transmitChain (traditionChain lam c g T early) r).val)
      (seenL : 0 < (transmitChain (traditionChain lam c g T late) r).val),
      factor (transmitChain (traditionChain lam c g T late) s)
          (transmitChain (traditionChain lam c g T late) r) seenL <
        factor (transmitChain (traditionChain lam c g T early) s)
          (transmitChain (traditionChain lam c g T early) r) seenE ∧
      factor (transmitChain (traditionChain lam c g T early) s)
          (transmitChain (traditionChain lam c g T early) r) seenE ≤ factor s r hr := by
  have decay := fidelity_strictAnti hlam hlam1 c.property.1 hc1 T hEL
  have unit (n : ℕ) :=
    fidelity_mem_unitInterval hlam.le hlam1.le c.property.1 c.property.2 T n
  have val (n : ℕ) (p : unitInterval) := transmitChain_traditionChain_val lam c g T n p
  have pos (n : ℕ) : 0 < (transmitChain (traditionChain lam c g T n) r).val := by
    rw [val]
    rcases le_total r.val g.val with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 (unit n).2) (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg (unit n).1 (sub_nonneg.2 h)]
  refine ⟨pos early, pos late, ?_, ?_⟩
  · change _ / _ < _ / _
    rw [div_lt_div_iff₀ (pos late) (pos early), val, val, val, val]
    nlinarith [mul_pos (mul_pos hg (sub_pos.2 lead)) (sub_pos.2 decay)]
  · change _ / _ ≤ _ / _
    rw [div_le_div_iff₀ (pos early) hr, val, val]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (unit early).2) hg.le)
      (sub_nonneg.2 lead.le)]

/-- **Early anchoring decay separation.** A formula fixed within five years, inside
an eyewitness window of `T` years, is compared with the same tradition read at
sixty years or more, at or after the close of the eyewitness window.

* The late fidelity equals the early fidelity times an exact product of yearly
  retention factors.
* That product is at most the fifty-fifth power of the guarded retention.
* The late chain is strictly less faithful than the early one.
* The early chain loses at most five guarded hazards.
* A late chain with no eyewitness window at all is strictly worse still. -/
theorem early_creedal_anchoring_beats_late_legend_drift {lam c : ℝ}
    (hlam : 0 < lam) (hlam1 : lam < 1) (hc : 0 < c) (hc1 : c < 1)
    {T early late : ℕ} (hEarly : early ≤ 5) (hAlive : 5 ≤ T) (hDead : T ≤ 60)
    (hLate : 60 ≤ late) :
    fidelity lam c T late = fidelity lam c T early *
        ((1 - lam * (1 - c)) ^ (T - early) * (1 - lam) ^ (late - T)) ∧
      fidelity lam c T late ≤ (1 - lam * (1 - c)) ^ 55 * fidelity lam c T early ∧
      fidelity lam c T late < fidelity lam c T early ∧
      1 - 5 * (lam * (1 - c)) ≤ fidelity lam c T early ∧
      fidelity lam c 0 late < fidelity lam c T late := by
  have hg : 0 < lam * (1 - c) := mul_pos hlam (sub_pos.2 hc1)
  have hlc : 0 < lam * c := mul_pos hlam hc
  have hb0 : 0 < 1 - lam := sub_pos.2 hlam1
  have hba : 1 - lam < 1 - lam * (1 - c) := by linarith
  have ha0 : 0 < 1 - lam * (1 - c) := hb0.trans hba
  have ha1 : 1 - lam * (1 - c) < 1 := by linarith
  have hET : early ≤ T := hEarly.trans hAlive
  have hTL : T ≤ late := hDead.trans hLate
  have eE := fidelity_of_le (lam := lam) (c := c) hET
  have eL := fidelity_of_ge (lam := lam) (c := c) hTL
  have hEpos : 0 < fidelity lam c T early := by
    rw [eE]
    exact pow_pos ha0 _
  have ratio : fidelity lam c T late = fidelity lam c T early *
      ((1 - lam * (1 - c)) ^ (T - early) * (1 - lam) ^ (late - T)) := by
    rw [eL, eE, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hET]
  have hR : (1 - lam * (1 - c)) ^ (T - early) * (1 - lam) ^ (late - T) ≤
      (1 - lam * (1 - c)) ^ 55 := by
    calc (1 - lam * (1 - c)) ^ (T - early) * (1 - lam) ^ (late - T)
        ≤ (1 - lam * (1 - c)) ^ (T - early) * (1 - lam * (1 - c)) ^ (late - T) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0.le hba.le _) (pow_nonneg ha0.le _)
      _ = (1 - lam * (1 - c)) ^ (late - early) := by
          rw [← pow_add]
          congr 1
          omega
      _ ≤ (1 - lam * (1 - c)) ^ 55 := pow_le_pow_of_le_one ha0.le ha1.le (by omega)
  have bound : fidelity lam c T late ≤ (1 - lam * (1 - c)) ^ 55 * fidelity lam c T early :=
    ratio.le.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right hR hEpos.le))
  have shrink : (1 - lam * (1 - c)) ^ 55 < 1 := pow_lt_one₀ ha0.le ha1 (by norm_num)
  refine ⟨ratio, bound, ?_, ?_, ?_⟩
  · calc fidelity lam c T late ≤ (1 - lam * (1 - c)) ^ 55 * fidelity lam c T early := bound
      _ < 1 * fidelity lam c T early := mul_lt_mul_of_pos_right shrink hEpos
      _ = fidelity lam c T early := one_mul _
  · rw [eE]
    calc 1 - 5 * (lam * (1 - c)) = 1 + ((5 : ℕ) : ℝ) * (-(lam * (1 - c))) := by
          push_cast
          ring
      _ ≤ (1 + -(lam * (1 - c))) ^ 5 := one_add_mul_le_pow (by linarith) 5
      _ = (1 - lam * (1 - c)) ^ 5 := by ring
      _ ≤ (1 - lam * (1 - c)) ^ early := pow_le_pow_of_le_one ha0.le ha1.le hEarly
  · have unguarded : fidelity lam c 0 late = (1 - lam) ^ late := by simp [fidelity]
    rw [unguarded, eL]
    calc (1 - lam) ^ late = (1 - lam) ^ T * (1 - lam) ^ (late - T) := by
          rw [← pow_add, Nat.add_sub_cancel' hTL]
      _ < (1 - lam * (1 - c)) ^ T * (1 - lam) ^ (late - T) :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hba hb0.le (by omega)) (pow_pos hb0 _)

/-- **The creed's own date feeds the anchoring theorem.** The dating bound for the
formula in `1 Cor 15:3-8` is five years, so it satisfies the early hypothesis of
`early_creedal_anchoring_beats_late_legend_drift`. Every text whose bound is sixty
years or more (Matthew, Luke, John, Josephus, Pliny, Tacitus) stands on the late
side of that theorem. -/
theorem cor15_anchors_within_five_years {lam c : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1)
    (hc : 0 < c) (hc1 : c < 1) {T : ℕ} (hAlive : 5 ≤ T) (hDead : T ≤ 60) (w : PrimaryWitness)
    (hw : 60 ≤ traditionGapUpper w) :
    traditionGapUpper .cor15Creed ≤ 5 ∧
      fidelity lam c T (traditionGapUpper w) <
        fidelity lam c T (traditionGapUpper .cor15Creed) ∧
      fidelity lam c T (traditionGapUpper w) ≤
        (1 - lam * (1 - c)) ^ 55 * fidelity lam c T (traditionGapUpper .cor15Creed) ∧
      1 - 5 * (lam * (1 - c)) ≤ fidelity lam c T (traditionGapUpper .cor15Creed) := by
  have gap : traditionGapUpper .cor15Creed ≤ 5 := by decide
  have h := early_creedal_anchoring_beats_late_legend_drift hlam hlam1 hc hc1 gap hAlive
    hDead hw
  exact ⟨gap, h.2.2.1, h.2.1, h.2.2.2.1⟩

/-- The fast early hazard at which an early chain, corrected at rate `cFast`, is
exactly as faithful as the late slow chain it is compared with. The early
correction rate may differ from the later rate `c`. Setting `cFast = 0` is the
strongest skeptical scenario: nobody corrected the earliest retellings. -/
def criticalFastHazardAt (lam c cFast : ℝ) (T early late : ℕ) : ℝ :=
  (1 - fidelity lam c T late ^ ((early : ℝ)⁻¹)) / (1 - cFast)

/-- The critical fast hazard when the early and late correction rates agree. -/
def criticalFastHazard (lam c : ℝ) (T early late : ℕ) : ℝ :=
  criticalFastHazardAt lam c c T early late

private theorem late_fidelity_nonneg {lam c : ℝ} (hlam1 : lam ≤ 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (T late : ℕ) : 0 ≤ fidelity lam c T late := by
  have hc' : 0 < 1 - c := sub_pos.2 hc1
  have ha0 : 0 ≤ 1 - lam * (1 - c) := by
    have := mul_le_mul_of_nonneg_right hlam1 hc'.le
    linarith
  unfold fidelity
  exact mul_nonneg (pow_nonneg ha0 _) (pow_nonneg (sub_nonneg.2 hlam1) _)

private theorem fast_core {lam lamFast c cFast : ℝ} (hlam1 : lam ≤ 1) (hFast1 : lamFast ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hcF0 : 0 ≤ cFast) (hcF1 : cFast < 1) {T early late : ℕ}
    (hne : early ≠ 0) (hET : early ≤ T) :
    fidelity lam c T late < fidelity lamFast cFast T early ↔
      lamFast < criticalFastHazardAt lam c cFast T early late := by
  have hc' : 0 < 1 - cFast := sub_pos.2 hcF1
  have hx0 : 0 ≤ 1 - lamFast * (1 - cFast) := by
    have := mul_le_mul_of_nonneg_right hFast1 hc'.le
    linarith
  have hL := late_fidelity_nonneg hlam1 hc0 hc1 T late
  have hr0 : 0 ≤ fidelity lam c T late ^ ((early : ℝ)⁻¹) := Real.rpow_nonneg hL _
  have hrpow : (fidelity lam c T late ^ ((early : ℝ)⁻¹)) ^ early = fidelity lam c T late :=
    Real.rpow_inv_natCast_pow hL hne
  have key : fidelity lam c T late < (1 - lamFast * (1 - cFast)) ^ early ↔
      fidelity lam c T late ^ ((early : ℝ)⁻¹) < 1 - lamFast * (1 - cFast) := by
    rw [← pow_lt_pow_iff_left₀ hr0 hx0 hne, hrpow]
  unfold criticalFastHazardAt
  rw [fidelity_of_le (lam := lamFast) hET, key, lt_div_iff₀ hc']
  constructor <;> intro h <;> linarith

/-- **Exact boundary for rapid early mythologizing.** Suppose the early tradition
drifted at its own hazard `lamFast`, which may be far above the later hazard `lam`,
and was corrected at its own rate `cFast`, which may be below the later rate `c` or
zero. All four are probabilities, with `c` and `cFast` below one.

* The early chain stays strictly more faithful than the late one exactly when
  `lamFast` is below the critical hazard.
* At or above the critical hazard the advantage is gone.
* The critical hazard is never negative.
* Weaker early correction (`cFast ≤ c`) can only hurt the early chain, and it
  lowers the critical hazard, so the skeptical scenario is the harder test. -/
theorem fast_early_mythologizing_boundary {lam lamFast c cFast : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) (hFast0 : 0 ≤ lamFast) (hFast1 : lamFast ≤ 1) (hc0 : 0 ≤ c)
    (hc1 : c < 1) (hcF0 : 0 ≤ cFast) (hcF1 : cFast < 1) {T early late : ℕ} (hne : early ≠ 0)
    (hET : early ≤ T) :
    (fidelity lam c T late < fidelity lamFast cFast T early ↔
        lamFast < criticalFastHazardAt lam c cFast T early late) ∧
      (fidelity lamFast cFast T early ≤ fidelity lam c T late ↔
        criticalFastHazardAt lam c cFast T early late ≤ lamFast) ∧
      0 ≤ criticalFastHazardAt lam c cFast T early late ∧
      (cFast ≤ c →
        fidelity lamFast cFast T early ≤ fidelity lamFast c T early ∧
          criticalFastHazardAt lam c cFast T early late ≤
            criticalFastHazard lam c T early late) := by
  have strict := fast_core (lamFast := lamFast) (late := late) hlam1 hFast1 hc0 hc1 hcF0 hcF1
    hne hET
  have hcF' : 0 < 1 - cFast := sub_pos.2 hcF1
  have hc' : 0 < 1 - c := sub_pos.2 hc1
  have hF := fidelity_mem_unitInterval hlam0 hlam1 hc0 hc1.le T late
  have hnum : 0 ≤ 1 - fidelity lam c T late ^ ((early : ℝ)⁻¹) :=
    sub_nonneg.2 (Real.rpow_le_one hF.1 hF.2 (inv_nonneg.2 (Nat.cast_nonneg early)))
  refine ⟨strict, by rw [← not_lt, ← not_lt, strict], div_nonneg hnum hcF'.le, fun hle => ?_⟩
  constructor
  · have hx0 : 0 ≤ 1 - lamFast * (1 - cFast) := by
      have := mul_le_mul_of_nonneg_right hFast1 hcF'.le
      linarith
    have step : 1 - lamFast * (1 - cFast) ≤ 1 - lamFast * (1 - c) := by
      have := mul_nonneg hFast0 (sub_nonneg.2 hle)
      linarith
    rw [fidelity_of_le hET, fidelity_of_le hET]
    exact pow_le_pow_left₀ hx0 step early
  · unfold criticalFastHazard criticalFastHazardAt
    rw [div_le_div_iff₀ hcF' hc']
    nlinarith [mul_nonneg hnum (sub_nonneg.2 hle)]

/-- **When the critical hazard is a probability.** The critical fast hazard is at
most one exactly when the early correction rate, raised to the number of early
years, does not exceed the late fidelity. -/
theorem criticalFastHazardAt_le_one_iff {lam c cFast : ℝ} (hlam1 : lam ≤ 1) (hc0 : 0 ≤ c)
    (hc1 : c < 1) (hcF0 : 0 ≤ cFast) (hcF1 : cFast < 1) (T : ℕ) {early : ℕ} (late : ℕ)
    (hne : early ≠ 0) :
    criticalFastHazardAt lam c cFast T early late ≤ 1 ↔
      cFast ^ early ≤ fidelity lam c T late := by
  have hL := late_fidelity_nonneg hlam1 hc0 hc1 T late
  have hr0 : 0 ≤ fidelity lam c T late ^ ((early : ℝ)⁻¹) := Real.rpow_nonneg hL _
  have hrpow : (fidelity lam c T late ^ ((early : ℝ)⁻¹)) ^ early = fidelity lam c T late :=
    Real.rpow_inv_natCast_pow hL hne
  have key : cFast ^ early ≤ fidelity lam c T late ↔
      cFast ≤ fidelity lam c T late ^ ((early : ℝ)⁻¹) := by
    rw [← pow_le_pow_iff_left₀ hcF0 hr0 hne, hrpow]
  unfold criticalFastHazardAt
  rw [div_le_one (sub_pos.2 hcF1), key]
  constructor <;> intro h <;> linarith

/-- The same characterization when early and late correction rates agree:
the critical hazard is a probability exactly when `c ^ early` is at most the late
fidelity. -/
theorem criticalFastHazard_le_one_iff {lam c : ℝ} (hlam1 : lam ≤ 1) (hc0 : 0 ≤ c)
    (hc1 : c < 1) (T : ℕ) {early : ℕ} (late : ℕ) (hne : early ≠ 0) :
    criticalFastHazard lam c T early late ≤ 1 ↔ c ^ early ≤ fidelity lam c T late :=
  criticalFastHazardAt_le_one_iff hlam1 hc0 hc1 hc0 hc1 T late hne

/-- **The two regimes.**

* *Eyewitness floor.* The critical hazard exceeds one exactly when no hazard in
  `[0, 1]` closes the gap. Even certain yearly drift, corrected at rate `cFast`,
  leaves the early chain strictly more faithful than the late one.
* *Closable.* The critical hazard is at most one exactly when some hazard in
  `[0, 1]` does close the gap. In this regime earliness alone proves nothing and
  the early hazard has to be argued for. -/
theorem fast_hazard_probability_regimes {lam c cFast : ℝ} (hlam1 : lam ≤ 1) (hc0 : 0 ≤ c)
    (hc1 : c < 1) (hcF0 : 0 ≤ cFast) (hcF1 : cFast < 1) {T early late : ℕ} (hne : early ≠ 0)
    (hET : early ≤ T) :
    (1 < criticalFastHazardAt lam c cFast T early late ↔
        ∀ lamFast : ℝ, 0 ≤ lamFast → lamFast ≤ 1 →
          fidelity lam c T late < fidelity lamFast cFast T early) ∧
      (criticalFastHazardAt lam c cFast T early late ≤ 1 ↔
        ∃ lamFast : ℝ, 0 ≤ lamFast ∧ lamFast ≤ 1 ∧
          fidelity lamFast cFast T early ≤ fidelity lam c T late) := by
  have floor : 1 < criticalFastHazardAt lam c cFast T early late ↔
      ∀ lamFast : ℝ, 0 ≤ lamFast → lamFast ≤ 1 →
        fidelity lam c T late < fidelity lamFast cFast T early := by
    constructor
    · intro big lamFast _ h1
      exact (fast_core hlam1 h1 hc0 hc1 hcF0 hcF1 hne hET).2 (h1.trans_lt big)
    · intro all
      exact (fast_core hlam1 le_rfl hc0 hc1 hcF0 hcF1 hne hET).1 (all 1 zero_le_one le_rfl)
  refine ⟨floor, ?_, ?_⟩
  · intro small
    by_contra none
    exact absurd (floor.2 fun lamFast h0 h1 =>
      lt_of_not_ge fun closes => none ⟨lamFast, h0, h1, closes⟩) (not_lt.2 small)
  · rintro ⟨lamFast, h0, h1, closes⟩
    by_contra big
    exact absurd (floor.1 (not_le.1 big) lamFast h0 h1) (not_lt.2 closes)

/-- **The gap can close.** With correction at one half, a single year at hazard
nine tenths leaves a tradition less faithful than sixty years at hazard one in
twelve hundred. Earliness alone therefore proves nothing: the argument needs the
early hazard to be below the critical value. -/
theorem rapid_early_mythologizing_closes_gap :
    fidelity (9 / 10) (1 / 2) 5 1 < fidelity (1 / 1200) (1 / 2) 5 60 ∧
      criticalFastHazard (1 / 1200) (1 / 2) 5 1 60 ≤ 9 / 10 := by
  have closes : fidelity (9 / 10) (1 / 2) 5 1 < fidelity (1 / 1200) (1 / 2) 5 60 := by
    rw [fidelity_of_le (by norm_num), fidelity_of_ge (by norm_num)]
    norm_num
  exact ⟨closes, (fast_early_mythologizing_boundary (lam := 1 / 1200) (lamFast := 9 / 10)
    (c := 1 / 2) (cFast := 1 / 2) (T := 5) (early := 1) (late := 60) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) one_ne_zero (by norm_num)).2.1.1 closes.le⟩

/-- **Both regimes at a realistic window.** Take an eyewitness window of thirty
years, a creed fixed at five years and a late reading at sixty years.

* With a slow later hazard (one in twelve hundred) the gap is closable: five years
  at hazard nine tenths, corrected at one half, already fall below the late chain.
* In the strongest skeptical scenario, with no early correction at all, a hazard
  of one half closes it.
* With a later hazard of one tenth the late chain has decayed so far that the
  critical hazard exceeds one, and no early hazard in `[0, 1]` closes the gap. -/
theorem realistic_window_fast_hazard_regimes :
    (fidelity (9 / 10) (1 / 2) 30 5 < fidelity (1 / 1200) (1 / 2) 30 60 ∧
        criticalFastHazard (1 / 1200) (1 / 2) 30 5 60 ≤ 9 / 10) ∧
      (fidelity (1 / 2) 0 30 5 < fidelity (1 / 1200) (1 / 2) 30 60 ∧
        criticalFastHazardAt (1 / 1200) (1 / 2) 0 30 5 60 ≤ 1 / 2) ∧
      (1 < criticalFastHazard (1 / 10) (1 / 2) 30 5 60 ∧
        ∀ lamFast : ℝ, 0 ≤ lamFast → lamFast ≤ 1 →
          fidelity (1 / 10) (1 / 2) 30 60 < fidelity lamFast (1 / 2) 30 5) := by
  have closes : fidelity (9 / 10) (1 / 2) 30 5 < fidelity (1 / 1200) (1 / 2) 30 60 := by
    rw [fidelity_of_le (by norm_num), fidelity_of_ge (by norm_num)]
    norm_num
  have skeptic : fidelity (1 / 2) 0 30 5 < fidelity (1 / 1200) (1 / 2) 30 60 := by
    rw [fidelity_of_le (by norm_num), fidelity_of_ge (by norm_num)]
    norm_num
  have floor : (1 : ℝ) < criticalFastHazard (1 / 10) (1 / 2) 30 5 60 := by
    refine not_le.1 fun small => ?_
    have h := (criticalFastHazard_le_one_iff (lam := 1 / 10) (c := 1 / 2) (early := 5)
      (by norm_num) (by norm_num) (by norm_num) 30 60 (by norm_num)).1 small
    rw [fidelity_of_ge (by norm_num)] at h
    norm_num at h
  refine ⟨⟨closes, ?_⟩, ⟨skeptic, ?_⟩, floor, ?_⟩
  · exact (fast_early_mythologizing_boundary (lam := 1 / 1200) (lamFast := 9 / 10)
      (c := 1 / 2) (cFast := 1 / 2) (T := 30) (early := 5) (late := 60) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).2.1.1 closes.le
  · exact (fast_early_mythologizing_boundary (lam := 1 / 1200) (lamFast := 1 / 2)
      (c := 1 / 2) (cFast := 0) (T := 30) (early := 5) (late := 60) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
      (by norm_num) (by norm_num) (by norm_num)).2.1.1 skeptic.le
  · exact (fast_hazard_probability_regimes (lam := 1 / 10) (c := 1 / 2) (cFast := 1 / 2)
      (T := 30) (early := 5) (late := 60) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1.1 floor

/-! ## Section 2: independent streams against copied unanimity -/

/-- With copying weight zero the panel is `k` independent streams and its factor
is the `k`-th power of the single factor. -/
theorem independent_factor_eq (t f : unitInterval) {k : ℕ} (hk : 0 < k) :
    unanimityFactor 0 t f k = (t.val / f.val) ^ k := by
  rw [unanimity_factor_eq 0 t f hk]
  simp [div_pow]

/-- With copying weight one, any number of documents carries one factor. -/
theorem dependent_factor_eq (t f : unitInterval) {n : ℕ} (hn : 0 < n) :
    unanimityFactor 1 t f n = t.val / f.val := by
  rw [unanimity_factor_eq 1 t f hn]
  simp

private theorem cross_gap_pos {t f : ℝ} (hf : 0 < f) (hft : f < t) {k : ℕ} (hk : 2 ≤ k) :
    f ^ k * t < t ^ k * f := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hp : f ^ j < t ^ j := pow_lt_pow_left₀ hft hf.le (by omega)
  have := mul_pos (mul_pos hf (hf.trans hft)) (sub_pos.2 hp)
  rw [pow_succ, pow_succ]
  linarith

private theorem mixed_denominator_pos (rho f : unitInterval) (hf : 0 < f.val) {k : ℕ}
    (hk : k ≠ 0) : 0 < rho.val * f.val + (1 - rho.val) * f.val ^ k := by
  have hfk : f.val ^ k ≤ f.val := pow_le_of_le_one f.property.1 f.property.2 hk
  have := mul_nonneg rho.property.1 (sub_nonneg.2 hfk)
  have := pow_pos hf k
  linarith

/-- Exact loss of evidential weight when a fraction `rho` of the dossier's mass
comes from one shared source instead of `k` separate streams. -/
theorem contamination_penalty_exact (rho t f : unitInterval) (hf : 0 < f.val) {k : ℕ}
    (hk : 0 < k) :
    unanimityFactor 0 t f k - unanimityFactor rho t f k =
      rho.val * (t.val ^ k * f.val - f.val ^ k * t.val) /
        (f.val ^ k * (rho.val * f.val + (1 - rho.val) * f.val ^ k)) := by
  have hD := (mixed_denominator_pos rho f hf hk.ne').ne'
  have hfk := (pow_pos hf k).ne'
  rw [independent_factor_eq t f hk, unanimity_factor_eq rho t f hk, div_pow,
    div_sub_div _ _ hfk hD]
  congr 1
  ring

/-- **Independent streams against dependent unanimity.** Let a single affirmative
report have likelihoods `f < t` under the rival and the historical hypothesis.

* Any number `n` of pure copies of one source is strictly beaten by `k ≥ 2`
  independent streams.
* A dossier with contamination `rho` lies strictly between one report and `k`
  clean streams, and its shortfall is the exact penalty of
  `contamination_penalty_exact`.
* From a finite size onward, each further unanimous report lowers the
  contaminated factor, since unanimity exposes the shared source.
* Two clean streams beat every sufficiently large contaminated panel. -/
theorem independent_streams_strictly_outperform_dependent_unanimity
    (rho t f : unitInterval) (hrho : 0 < rho.val) (hrho1 : rho.val < 1)
    (hf : 0 < f.val) (hft : f.val < t.val) (ht : t.val < 1) {k n : ℕ} (hk : 2 ≤ k)
    (hn : 0 < n) :
    unanimityFactor 1 t f n < unanimityFactor 0 t f k ∧
      (t.val / f.val < unanimityFactor rho t f k ∧
        unanimityFactor rho t f k < unanimityFactor 0 t f k) ∧
      unanimityFactor 0 t f k - unanimityFactor rho t f k =
        rho.val * (t.val ^ k * f.val - f.val ^ k * t.val) /
          (f.val ^ k * (rho.val * f.val + (1 - rho.val) * f.val ^ k)) ∧
      (∃ N : ℕ, 2 ≤ N ∧
        ∀ m ≥ N, unanimityFactor rho t f (m + 1) < unanimityFactor rho t f m) ∧
      ∃ N : ℕ, ∀ m ≥ N, unanimityFactor rho t f m < unanimityFactor 0 t f 2 := by
  have hk0 : 0 < k := by omega
  have base : 1 < t.val / f.val := (one_lt_div hf).2 hft
  have grows := pow_right_strictMono₀ base
  have single (j : ℕ) (hj : 1 < j) : t.val / f.val < (t.val / f.val) ^ j := by
    simpa only [pow_one] using grows hj
  have penalty := contamination_penalty_exact rho t f hf hk0
  have positive : 0 < unanimityFactor 0 t f k - unanimityFactor rho t f k := by
    rw [penalty]
    exact div_pos (mul_pos hrho (sub_pos.2 (cross_gap_pos hf hft hk)))
      (mul_pos (pow_pos hf k) (mixed_denominator_pos rho f hf hk0.ne'))
  refine ⟨?_, ⟨unanimity_factor_exceeds_single rho t f hrho1 hf hft hk, sub_pos.1 positive⟩,
    penalty, exists_unanimity_decrease rho t f hrho hrho1 hf hft ht, ?_⟩
  · rw [dependent_factor_eq t f hn, independent_factor_eq t f hk0]
    exact single k (by omega)
  · have lim := latent_copy_unanimity_factor_returns_to_single rho t f hrho ht hf (hft.trans ht)
    have gap : t.val / f.val < unanimityFactor 0 t f 2 := by
      rw [independent_factor_eq t f (by norm_num)]
      exact single 2 (by norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds gap))
    exact ⟨N, hN⟩

/-- The same comparison inside the explicit sampling laws. A literary tradition of
any positive length `n` carries one factor. Interviews of `k` separate witnesses
beat it exactly when there are at least two of them. -/
theorem independent_streams_beat_copies_protocol (p : unitInterval) (better : 1 / 2 < p.val)
    (hp : p.val < 1) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∃ support : 0 < (literaryLaw (unitInterval.symm p) n).real (allAffirm n),
      protocolFactor literaryLaw p n support = p.val / (1 - p.val) ∧
      (protocolFactor literaryLaw p n support <
        protocolFactor interviewLaw p k (interview_support p hp k) ↔ 1 < k) := by
  obtain ⟨support, single, _⟩ := group_claim_vs_interviews p better hp hn
  refine ⟨support, single, ?_⟩
  rw [single, interview_factor p hp]
  have base : 1 < p.val / (1 - p.val) := (one_lt_div (sub_pos.mpr hp)).2 (by linarith)
  simpa only [pow_one] using (pow_right_strictMono₀ base).lt_iff_lt (a := 1) (b := k)

/-- The exemplar behind each of three extant documents in the pure-copy stemma of
`MixedCopy`. Documents zero and one are Matthew and Luke in the triple tradition,
where both copy Mark, so they share the first exemplar. Document two is Paul's
received creed, an independent stream that descends from the other exemplar. Mark
is the shared exemplar here and is not counted as a third copy. If Mark is counted
as a document of its own, the four documents Mark, Matthew, Luke and Paul still
collapse to two streams (`triple_tradition_plus_paul_counts_two_streams`). -/
def synopticSource (i : Fin 3) : Bool := decide (i = 2)

/-- The source map is read off the stemma. Each document descends from its assigned
exemplar, and it carries the first exemplar's indicative marker exactly when that
exemplar is its source. -/
theorem synoptic_marker_traces_exemplar (i : Fin 3) :
    (MixedCopy.network {false}).Reach (.exemplar (synopticSource i)) (.copy i) ∧
      ((MixedCopy.error {false} false).carries (.copy i) = true ↔ synopticSource i = false) := by
  refine ⟨((MixedCopy.error {false} (synopticSource i)).carries_iff (.copy i)).mp ?_, ?_⟩
  · revert i
    decide
  · revert i
    decide

/-- **Horizontal mixing of Mark with a sayings source.** Read the two exemplars as
Mark and the sayings source Q, and read copy one as a Gospel that draws on both.

* The collation of the mixed network cannot be produced by any tree, on any set
  of ancestors (`MixedCopy.mixed_table_excludes_stemma`). When both innovations
  are collated, the mixing is detected.
* If only Mark's innovation is collated, the mixed network and the pure tree give
  the same table (`MixedCopy.undetected_transfer`), although the mixed network
  has an edge from Q into copy one that the tree lacks.
* The edge that `synopticSource` assigns to copy one is still present in the
  mixed network. The source map therefore remains a lower bound on what copy one
  used, and the two-source count is exact only when there is no mixing. -/
theorem synoptic_horizontal_mixing_breaks_source_map {W : Type} {G : RankedDAG W}
    (T : Stemma G) (tip : Fin 3 → W) (E : Bool → ConjunctiveError G) :
    collation tip E ≠ collation MixedCopy.Node.copy (MixedCopy.error Finset.univ) ∧
      collation MixedCopy.Node.copy (fun _ : Unit => MixedCopy.error Finset.univ false) =
        collation MixedCopy.Node.copy (fun _ : Unit => MixedCopy.error {false} false) ∧
      (MixedCopy.network Finset.univ).edges (.exemplar true) (.copy 1) ∧
      ¬ (MixedCopy.network {false}).edges (.exemplar true) (.copy 1) ∧
      (MixedCopy.network Finset.univ).edges (.exemplar (synopticSource 1)) (.copy 1) :=
  ⟨MixedCopy.mixed_table_excludes_stemma T tip E, MixedCopy.undetected_transfer.1,
    MixedCopy.undetected_transfer.2.1, MixedCopy.undetected_transfer.2.2, rfl⟩

/-- The record in which all three documents of the stemma affirm. -/
def synopticEvidence {Ω : Type} (report : Bool → Set Ω) : Set Ω :=
  unanimous Finset.univ fun i : Fin 3 => report (synopticSource i)

/-- Three unanimous documents with two exemplars carry the factor of two sources.
With measurable reports, the unanimous record is a genuine binary observation under
both hypotheses, with the probabilities of two sources. Counting documents instead
of sources overstates the evidence by one full factor. -/
theorem synoptic_dossier_counts_two_sources {Ω : Type} [MeasurableSpace Ω]
    (T F : Measure Ω) {report : Bool → Set Ω} (indT : iIndepSet report T)
    (indF : iIndepSet report F) (meas : ∀ j, MeasurableSet (report j)) {p : ℝ}
    (better : 1 / 2 < p) (hp : p < 1)
    (sens : ∀ j, T.real (report j) = p) (err : ∀ j, F.real (report j) = 1 - p) :
    BinaryObservation T (synopticEvidence report) (p ^ 2) ∧
      BinaryObservation F (synopticEvidence report) ((1 - p) ^ 2) ∧
      ∃ support : 0 < F.real (synopticEvidence report),
        BayesFactor (T.real (synopticEvidence report)) (F.real (synopticEvidence report))
            ENNReal.toReal_nonneg support = (p / (1 - p)) ^ 2 ∧
          BayesFactor (T.real (synopticEvidence report)) (F.real (synopticEvidence report))
            ENNReal.toReal_nonneg support < (p / (1 - p)) ^ 3 := by
  have card : ((Finset.univ : Finset (Fin 3)).image synopticSource).card = 2 := by decide
  have h := observable_factor_by_distinct_sources T F indT indF Finset.univ synopticSource
    (fun j _ => meas j) better hp (fun j _ => sens j) (fun j _ => err j)
  dsimp only at h
  rw [card] at h
  obtain ⟨obsT, obsF, support, formula, _, _⟩ := h
  have base : 1 < p / (1 - p) := (one_lt_div (sub_pos.mpr hp)).2 (by linarith)
  exact ⟨obsT, obsF, support, formula,
    formula.trans_lt (pow_right_strictMono₀ base (by norm_num : (2 : ℕ) < 3))⟩

/-- The four documents of the triple tradition together with Paul's creed. -/
def tripleTraditionPlusPaul : Finset PrimaryWitness :=
  {PrimaryWitness.mark, PrimaryWitness.matthew, PrimaryWitness.luke, PrimaryWitness.cor15Creed}

/-- **Four documents, two streams.** The stream map sends Mark, Matthew, Luke and
Paul's creed to two streams. With independent, measurable stream reports, their
unanimous record is a binary observation with the probabilities of two sources,
its factor is the square of the single factor, and that is strictly below the
fourth power a count of documents would give. -/
theorem triple_tradition_plus_paul_counts_two_streams {Ω : Type} [MeasurableSpace Ω]
    (T F : Measure Ω) {report : WitnessStream → Set Ω} (indT : iIndepSet report T)
    (indF : iIndepSet report F) (meas : ∀ j, MeasurableSet (report j)) {p : ℝ}
    (better : 1 / 2 < p) (hp : p < 1)
    (sens : ∀ j, T.real (report j) = p) (err : ∀ j, F.real (report j) = 1 - p) :
    (tripleTraditionPlusPaul.image PrimaryWitness.stream).card = 2 ∧
      tripleTraditionPlusPaul.card = 4 ∧
      BinaryObservation T (unanimous tripleTraditionPlusPaul fun w => report w.stream)
        (p ^ 2) ∧
      BinaryObservation F (unanimous tripleTraditionPlusPaul fun w => report w.stream)
        ((1 - p) ^ 2) ∧
      ∃ support : 0 < F.real (unanimous tripleTraditionPlusPaul fun w => report w.stream),
        BayesFactor (T.real (unanimous tripleTraditionPlusPaul fun w => report w.stream))
            (F.real (unanimous tripleTraditionPlusPaul fun w => report w.stream))
            ENNReal.toReal_nonneg support = (p / (1 - p)) ^ 2 ∧
          BayesFactor (T.real (unanimous tripleTraditionPlusPaul fun w => report w.stream))
            (F.real (unanimous tripleTraditionPlusPaul fun w => report w.stream))
            ENNReal.toReal_nonneg support < (p / (1 - p)) ^ 4 := by
  have image : (tripleTraditionPlusPaul.image PrimaryWitness.stream).card = 2 := by decide
  have h := observable_factor_by_distinct_sources T F indT indF tripleTraditionPlusPaul
    PrimaryWitness.stream (fun j _ => meas j) better hp (fun j _ => sens j) (fun j _ => err j)
  dsimp only at h
  rw [image] at h
  obtain ⟨obsT, obsF, support, formula, _, _⟩ := h
  have base : 1 < p / (1 - p) := (one_lt_div (sub_pos.mpr hp)).2 (by linarith)
  exact ⟨image, by decide, obsT, obsF, support, formula,
    formula.trans_lt (pow_right_strictMono₀ base (by norm_num : (2 : ℕ) < 4))⟩

/-- Two streams that report independently: a Bernoulli product on `Bool → Bool`. -/
def twoStreamLaw (p : unitInterval) : Measure (Bool → Bool) :=
  Measure.pi fun _ => bernoulliMeasure true false p

/-- The event that stream `j` affirms. -/
def streamAffirms (j : Bool) : Set (Bool → Bool) := {record | record j = true}

/-- The product law makes the two stream reports independent and measurable, each
with affirmative probability `p`. -/
theorem twoStreamLaw_spec (p : unitInterval) :
    iIndepSet streamAffirms (twoStreamLaw p) ∧ (∀ j, MeasurableSet (streamAffirms j)) ∧
      ∀ j, (twoStreamLaw p).real (streamAffirms j) = p.val := by
  have meas (j : Bool) : MeasurableSet (streamAffirms j) :=
    (measurableSet_singleton true).preimage (measurable_pi_apply j)
  have cyl (s : Finset Bool) :
      twoStreamLaw p (⋂ i ∈ s, streamAffirms i) = (unitInterval.toNNReal p : ℝ≥0∞) ^ s.card := by
    have shape : (⋂ i ∈ s, streamAffirms i) = (s : Set Bool).pi fun _ => {true} := by
      ext x
      simp [streamAffirms, Set.mem_pi]
    rw [twoStreamLaw, shape, Measure.pi_pi_finset]
    simp
  have marg (j : Bool) : twoStreamLaw p (streamAffirms j) = (unitInterval.toNNReal p : ℝ≥0∞) := by
    simpa using cyl {j}
  refine ⟨(iIndepSet_iff_meas_biInter meas).2 fun s => ?_, meas, fun j => ?_⟩
  · simp [cyl, marg]
  · rw [measureReal_def, marg]
    rfl

/-! ## Section 3: criteria of authenticity and symmetric rival accounting -/

theorem printed_val (d : Disclosure) :
    d.printed.val = d.opportunity.val * (1 - d.suppression.val) := by
  simp only [Disclosure.printed, Set.Icc.coe_mul, unitInterval.coe_symm_eq]

/-- A fabricator who would bear a social or persecution cost for the detail. The
detail reaches print only if it survives both the baseline suppression and the
deterrent, which acts with probability `cost`. -/
def deterred (r : Disclosure) (cost : unitInterval) : Disclosure :=
  ⟨r.opportunity, unitInterval.symm (unitInterval.symm r.suppression * unitInterval.symm cost)⟩

theorem deterred_printed (r : Disclosure) (cost : unitInterval) :
    (deterred r cost).printed.val = r.printed.val * (1 - cost.val) := by
  simp only [deterred, Disclosure.printed, Set.Icc.coe_mul, unitInterval.coe_symm_eq]
  ring

/-- A fabricator for whom the detail is theologically useful. Usefulness `use`
removes that fraction of the reluctance to print it. -/
def motivated (r : Disclosure) (use : unitInterval) : Disclosure :=
  ⟨r.opportunity, r.suppression * unitInterval.symm use⟩

theorem motivated_printed (r : Disclosure) (use : unitInterval) :
    (motivated r use).printed.val =
      r.opportunity.val * (1 - r.suppression.val * (1 - use.val)) := by
  simp only [motivated, Disclosure.printed, Set.Icc.coe_mul, unitInterval.coe_symm_eq]

/-- An even-handed baseline used in the witnesses: an occasion to report arises
half the time and the detail is withheld half the time. -/
def illustrativeDisclosure : Disclosure := ⟨uHalf, uHalf⟩

/-- How an inventor of the detail in text `w` would behave, read off the two flags
of Section 0. A costly detail deters the inventor. A prophetically useful detail
motivates the inventor. The rates `cost` and `use` stay free parameters. -/
def fabricatorProfile (w : PrimaryWitness) (r : Disclosure) (cost use : unitInterval) :
    Disclosure :=
  match costlyDetail w, propheticallyUseful w with
  | true, true => motivated (deterred r cost) use
  | true, false => deterred r cost
  | false, true => motivated r use
  | false, false => r

/-- Every Easter-discriminating text carries a detail that is both costly and
prophetically useful, so its inventor is deterred and motivated at once and the
criterion has to be checked motif by motif. A baseline notice carries neither
flag and leaves the inventor's baseline unchanged. -/
theorem fabricatorProfile_by_role (w : PrimaryWitness) (r : Disclosure)
    (cost use : unitInterval) :
    (w.role = .easterDiscriminating →
        fabricatorProfile w r cost use = motivated (deterred r cost) use) ∧
      (w.role = .nonMythicismBaseline → fabricatorProfile w r cost use = r) := by
  cases w <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    first
      | rfl
      | exact absurd h (by decide)

/-- **Criterion of embarrassment as costly testimony.** Take a detail such as a
death counted as cursed under `Deut 21:23`, women as the first witnesses of the
empty tomb, or the disciples' flight and denial. If a cost-bearing inventor
prints it less often than a historical reporter does, then

* its likelihood ratio is strictly above one,
* the cost multiplies the ratio by exactly `1 / (1 - cost)`, and
* the posterior still passes one half only when the ratio exceeds the reciprocal
  prior odds, so the criterion never settles the question without the prior. -/
theorem costly_testimony_likelihood_ratio_gt_one (q : unitInterval) (h r : Disclosure)
    (cost : unitInterval) (hq : 0 < q.val) (seen : 0 < (deterred r cost).printed.val)
    (rarer : (deterred r cost).printed.val < h.printed.val) :
    1 < factor h.printed (deterred r cost).printed seen ∧
      factor h.printed (deterred r cost).printed seen * (1 - cost.val) =
        h.printed.val / r.printed.val ∧
      ∃ mass : 0 < publicationMass q h (deterred r cost),
        (1 / 2 < (publicationPosterior q h (deterred r cost) mass).val ↔
          (1 - q.val) / q.val < factor h.printed (deterred r cost).printed seen) := by
  have hpos : 0 < r.printed.val * (1 - cost.val) := deterred_printed r cost ▸ seen
  have hrp : 0 < r.printed.val := pos_of_mul_pos_left hpos (sub_nonneg.2 cost.property.2)
  have mass : 0 < publicationMass q h (deterred r cost) := by
    have := mul_nonneg q.property.1 (sub_nonneg.2 rarer.le)
    unfold publicationMass
    linarith
  have threshold := costly_report_threshold q h (deterred r cost) hq seen mass
  refine ⟨threshold.1.mpr rarer, ?_, mass, threshold.2⟩
  change h.printed.val / (deterred r cost).printed.val * (1 - cost.val) = _
  rw [deterred_printed, div_mul_eq_mul_div, div_eq_div_iff hpos.ne' hrp.ne']
  ring

/-- With the same baseline under both hypotheses, the detail favors authenticity
exactly when inventing it carries a positive cost. -/
theorem cost_alone_gain_iff (r : Disclosure) (cost : unitInterval)
    (seen : 0 < (deterred r cost).printed.val) :
    1 < factor r.printed (deterred r cost).printed seen ↔ 0 < cost.val := by
  have hpos : 0 < r.printed.val * (1 - cost.val) := deterred_printed r cost ▸ seen
  have hrp : 0 < r.printed.val := pos_of_mul_pos_left hpos (sub_nonneg.2 cost.property.2)
  change 1 < r.printed.val / (deterred r cost).printed.val ↔ _
  rw [one_lt_div seen, deterred_printed]
  constructor
  · intro h
    by_contra hk
    have zero : cost.val = 0 := le_antisymm (not_lt.1 hk) cost.property.1
    rw [zero] at h
    linarith
  · intro hk
    have := mul_pos hrp hk
    linarith

/-- **Useful embarrassment.** If the awkward detail also serves the inventor, for
instance as an inversion that fulfils prophecy, the inventor prints it more often.

* The likelihood ratio falls strictly.
* The size of the fall is exact: it is the historical reporter's print rate times
  the inventor's opportunity, baseline suppression and usefulness, divided by the
  product of the inventor's print rates before and after.
* The ratio drops below one exactly when the motivated inventor prints the detail
  more often than a historical reporter. -/
theorem theologically_useful_motif_reduces_factor (h r : Disclosure) (use : unitInterval)
    (authentic : 0 < h.printed.val) (seen : 0 < r.printed.val) (useful : 0 < use.val)
    (withheld : 0 < r.suppression.val) :
    ∃ seen' : 0 < (motivated r use).printed.val,
      factor h.printed (motivated r use).printed seen' < factor h.printed r.printed seen ∧
      factor h.printed r.printed seen - factor h.printed (motivated r use).printed seen' =
        h.printed.val * r.opportunity.val * r.suppression.val * use.val /
          (r.printed.val * (motivated r use).printed.val) ∧
      (factor h.printed (motivated r use).printed seen' < 1 ↔
        h.printed.val < (motivated r use).printed.val) := by
  have ho : 0 < r.opportunity.val := (r.printed_pos_iff.mp seen).1
  have growth : r.printed.val < (motivated r use).printed.val := by
    have := mul_pos ho (mul_pos withheld useful)
    rw [printed_val, motivated_printed]
    linarith
  have seen' := seen.trans growth
  have drop : h.printed.val / r.printed.val - h.printed.val / (motivated r use).printed.val =
      h.printed.val * r.opportunity.val * r.suppression.val * use.val /
        (r.printed.val * (motivated r use).printed.val) := by
    rw [div_sub_div _ _ seen.ne' seen'.ne']
    congr 1
    rw [motivated_printed r use, printed_val r]
    ring
  exact ⟨seen', (div_lt_div_iff₀ seen' seen).2 (mul_lt_mul_of_pos_left growth authentic),
    drop, div_lt_one seen'⟩

/-- **Countermodel.** One baseline is used under both hypotheses. A cost of two
thirds gives the detail a factor of three. If the same detail is also useful to the
inventor at four fifths, its factor is three fifths and it counts against
authenticity. The criterion must be checked motif by motif. -/
theorem prophetic_inversion_countermodel :
    ∃ (d : Disclosure) (cost use : unitInterval)
      (s₁ : 0 < (deterred d cost).printed.val)
      (s₂ : 0 < (motivated (deterred d cost) use).printed.val),
      factor d.printed (deterred d cost).printed s₁ = 3 ∧
      factor d.printed (motivated (deterred d cost) use).printed s₂ = 3 / 5 := by
  refine ⟨⟨⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩⟩, ⟨2 / 3, by norm_num⟩,
    ⟨4 / 5, by norm_num⟩, ?_, ?_, ?_⟩ <;>
    norm_num [deterred, motivated, Disclosure.printed, Set.Icc.coe_mul, factor, BayesFactor,
      unitInterval.coe_symm_eq]

/-- A historical hypothesis scored against `m` facts. The prior weight carries the
background judgment, including any naturalistic one. Each auxiliary clause is a
separate assumption the hypothesis needs beyond its core claim. -/
structure HistoricalHypothesis (m : ℕ) where
  prior : ℝ
  prior_pos : 0 < prior
  likelihood : Fin m → ℝ
  likelihood_pos : ∀ i, 0 < likelihood i
  likelihood_le_one : ∀ i, likelihood i ≤ 1
  auxClauses : ℕ

namespace HistoricalHypothesis

variable {m : ℕ}

/-- Joint likelihood of the independent facts. -/
def fit (H : HistoricalHypothesis m) : ℝ := ∏ i, H.likelihood i

theorem fit_pos (H : HistoricalHypothesis m) : 0 < H.fit :=
  Finset.prod_pos fun i _ => H.likelihood_pos i

theorem fit_le_one (H : HistoricalHypothesis m) : H.fit ≤ 1 :=
  (Finset.prod_induction H.likelihood (fun x => 0 ≤ x ∧ x ≤ 1)
    (fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1, (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans (mul_one 1).le⟩)
    ⟨zero_le_one, le_rfl⟩ fun i _ => ⟨(H.likelihood_pos i).le, H.likelihood_le_one i⟩).2

/-- The one scoring rule applied to every hypothesis. The clause penalty `delta`
is the same for all of them. -/
def score (delta : ℝ) (H : HistoricalHypothesis m) : ℝ :=
  H.prior * delta ^ H.auxClauses * H.fit

theorem score_pos {delta : ℝ} (hdelta : 0 < delta) (H : HistoricalHypothesis m) :
    0 < score delta H :=
  mul_pos (mul_pos H.prior_pos (pow_pos hdelta _)) H.fit_pos

/-- No set of facts can lift a score above the penalized prior weight, since the
joint likelihood is at most one. -/
theorem score_le_penalized_prior {delta : ℝ} (hdelta : 0 ≤ delta) (H : HistoricalHypothesis m) :
    score delta H ≤ H.prior * delta ^ H.auxClauses :=
  mul_le_of_le_one_right (mul_nonneg H.prior_pos.le (pow_nonneg hdelta _)) H.fit_le_one

/-- The cumulative likelihood ratio is the Bayes factor of the two joint fits. -/
theorem fit_ratio_eq_bayesFactor (A B : HistoricalHypothesis m) :
    (∏ i, A.likelihood i / B.likelihood i) = BayesFactor A.fit B.fit A.fit_pos.le B.fit_pos :=
  Finset.prod_div_distrib _ _

/-- The same hypothesis held with a different prior weight. -/
def withPrior (H : HistoricalHypothesis m) (π : ℝ) (hπ : 0 < π) : HistoricalHypothesis m :=
  { H with prior := π, prior_pos := hπ }

/-- The same hypothesis with one added auxiliary clause per fact, each clause
written so that it makes its fact certain. -/
def patched (H : HistoricalHypothesis m) : HistoricalHypothesis m :=
  { H with
    likelihood := fun _ => 1
    likelihood_pos := fun _ => one_pos
    likelihood_le_one := fun _ => le_rfl
    auxClauses := H.auxClauses + m }

/-- A hypothesis that gives every fact the same likelihood. -/
def uniform (m : ℕ) (π : ℝ) (hπ : 0 < π) (ℓ : ℝ) (h0 : 0 < ℓ) (h1 : ℓ ≤ 1) (aux : ℕ) :
    HistoricalHypothesis m :=
  ⟨π, hπ, fun _ => ℓ, fun _ => h0, fun _ => h1, aux⟩

/-- The same hypothesis with the likelihood of fact `i` replaced by `ℓ`. This is
how a likelihood computed in Section 1 or Section 3 enters the scoring rule. -/
def setFact (H : HistoricalHypothesis m) (i : Fin m) (ℓ : ℝ) (h0 : 0 < ℓ) (h1 : ℓ ≤ 1) :
    HistoricalHypothesis m :=
  { H with
    likelihood := Function.update H.likelihood i ℓ
    likelihood_pos := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]
        exact h0
      · rw [Function.update_of_ne hj]
        exact H.likelihood_pos j
    likelihood_le_one := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]
        exact h1
      · rw [Function.update_of_ne hj]
        exact H.likelihood_le_one j }

/-- The same hypothesis scored against `k` further facts with likelihoods `b`. -/
def withBaseline (H : HistoricalHypothesis m) (k : ℕ) (b : Fin k → ℝ) (hb0 : ∀ j, 0 < b j)
    (hb1 : ∀ j, b j ≤ 1) : HistoricalHypothesis (m + k) where
  prior := H.prior
  prior_pos := H.prior_pos
  likelihood := Fin.append H.likelihood b
  likelihood_pos := fun i => by
    induction i using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact H.likelihood_pos j
    | right j =>
      rw [Fin.append_right]
      exact hb0 j
  likelihood_le_one := fun i => by
    induction i using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact H.likelihood_le_one j
    | right j =>
      rw [Fin.append_right]
      exact hb1 j
  auxClauses := H.auxClauses

theorem score_uniform (delta : ℝ) (m : ℕ) (π : ℝ) (hπ : 0 < π) (ℓ : ℝ) (h0 : 0 < ℓ)
    (h1 : ℓ ≤ 1) (aux : ℕ) :
    score delta (uniform m π hπ ℓ h0 h1 aux) = π * delta ^ aux * ℓ ^ m := by
  simp [score, fit, uniform]

theorem score_patched (delta : ℝ) (H : HistoricalHypothesis m) :
    score delta H.patched = H.prior * delta ^ (H.auxClauses + m) := by
  simp [score, fit, patched]

/-- Replacing one likelihood rescales the joint fit by the new value over the old. -/
theorem fit_setFact (H : HistoricalHypothesis m) (i : Fin m) (ℓ : ℝ) (h0 : 0 < ℓ)
    (h1 : ℓ ≤ 1) : (H.setFact i ℓ h0 h1).fit * H.likelihood i = H.fit * ℓ := by
  change (∏ j, Function.update H.likelihood i ℓ j) * H.likelihood i =
    (∏ j, H.likelihood j) * ℓ
  rw [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.mul_prod_erase Finset.univ H.likelihood (Finset.mem_univ i)]
  ring

/-- Added facts multiply the joint fit by their own likelihoods. -/
theorem fit_withBaseline (H : HistoricalHypothesis m) (k : ℕ) (b : Fin k → ℝ)
    (hb0 : ∀ j, 0 < b j) (hb1 : ∀ j, b j ≤ 1) :
    (H.withBaseline k b hb0 hb1).fit = H.fit * ∏ j, b j := by
  unfold fit
  rw [Fin.prod_univ_add]
  simp only [withBaseline, Fin.append_left, Fin.append_right]

/-- Added facts multiply the score by their own likelihoods. -/
theorem score_withBaseline (delta : ℝ) (H : HistoricalHypothesis m) (k : ℕ) (b : Fin k → ℝ)
    (hb0 : ∀ j, 0 < b j) (hb1 : ∀ j, b j ≤ 1) :
    score delta (H.withBaseline k b hb0 hb1) = score delta H * ∏ j, b j := by
  change H.prior * delta ^ H.auxClauses * (H.withBaseline k b hb0 hb1).fit =
    H.prior * delta ^ H.auxClauses * H.fit * ∏ j, b j
  rw [fit_withBaseline]
  ring

end HistoricalHypothesis

open HistoricalHypothesis

/-- **Symmetric rival accounting.** For any two hypotheses `A` and `B` about the
same facts, scored by the same rule:

* `A` beats `B`, loses to `B`, or ties with `B` exactly as the penalized prior
  weight of `B` is below, above, or equal to the penalized prior weight of `A`
  times the cumulative likelihood ratio. The three statements are mirror images,
  so neither side receives a bonus.
* (a) For fixed facts, `A` loses exactly when its prior weight is below an explicit
  positive threshold. A low enough background prior therefore outweighs any
  finite likelihood ratio.
* (b) A rival that explains every fact by adding one clause per fact scores
  exactly its prior weight times `delta ^ (auxClauses + m)`. It beats `A` only
  under the stated inequality, and patching helps the rival itself exactly when
  its unpatched fit was below `delta ^ m`. -/
theorem symmetric_historical_rival_tipping_iff {m : ℕ} {delta : ℝ} (hdelta : 0 < delta)
    (A B : HistoricalHypothesis m) :
    (score delta B < score delta A ↔
        B.prior * delta ^ B.auxClauses <
          A.prior * delta ^ A.auxClauses * (∏ i, A.likelihood i / B.likelihood i)) ∧
      (score delta A < score delta B ↔
        A.prior * delta ^ A.auxClauses * (∏ i, A.likelihood i / B.likelihood i) <
          B.prior * delta ^ B.auxClauses) ∧
      (score delta A = score delta B ↔
        A.prior * delta ^ A.auxClauses * (∏ i, A.likelihood i / B.likelihood i) =
          B.prior * delta ^ B.auxClauses) ∧
      (∀ (π : ℝ) (hπ : 0 < π), score delta (A.withPrior π hπ) < score delta B ↔
        π < score delta B / (delta ^ A.auxClauses * A.fit)) ∧
      (score delta B.patched < score delta A ↔
        B.prior * delta ^ (B.auxClauses + m) < A.prior * delta ^ A.auxClauses * A.fit) ∧
      (score delta B < score delta B.patched ↔ B.fit < delta ^ m) := by
  have key : (∏ i, A.likelihood i / B.likelihood i) = A.fit / B.fit :=
    Finset.prod_div_distrib _ _
  have hB := B.fit_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold score
    rw [key, ← mul_div_assoc, lt_div_iff₀ hB]
  · unfold score
    rw [key, ← mul_div_assoc, div_lt_iff₀ hB]
  · unfold score
    rw [key, ← mul_div_assoc, div_eq_iff hB.ne']
  · intro π hπ
    change π * delta ^ A.auxClauses * A.fit < _ ↔ _
    rw [lt_div_iff₀ (mul_pos (pow_pos hdelta _) A.fit_pos), mul_assoc]
  · rw [score_patched]
    exact Iff.rfl
  · have hc : 0 < B.prior * delta ^ B.auxClauses := mul_pos B.prior_pos (pow_pos hdelta _)
    rw [score_patched, pow_add, ← mul_assoc]
    exact ⟨fun h => lt_of_mul_lt_mul_left h hc.le, fun h => mul_lt_mul_of_pos_left h hc⟩

/-- **Bridge from one likelihood to the tipping condition.** Replace the likelihood
of fact `i` by `p` under hypothesis `A` and by `q` under hypothesis `B`.

* The cumulative likelihood ratio is rescaled by the new coordinate factor
  `factor p q` over the old coordinate ratio.
* The rescaled cumulative ratio is the Bayes factor of the two joint fits.
* The tipping condition of `symmetric_historical_rival_tipping_iff` holds with the
  rescaled ratio. One coordinate therefore moves the verdict by exactly its own
  likelihood ratio and by nothing else. -/
theorem coordinate_factor_scales_cumulative_ratio {m : ℕ} {delta : ℝ} (hdelta : 0 < delta)
    (A B : HistoricalHypothesis m) (i : Fin m) (p q : unitInterval) (hp : 0 < p.val)
    (hq : 0 < q.val) :
    (∏ j, (A.setFact i p.val hp p.property.2).likelihood j /
          (B.setFact i q.val hq q.property.2).likelihood j) =
        (∏ j, A.likelihood j / B.likelihood j) *
          (factor p q hq / (A.likelihood i / B.likelihood i)) ∧
      (∏ j, (A.setFact i p.val hp p.property.2).likelihood j /
          (B.setFact i q.val hq q.property.2).likelihood j) =
        BayesFactor (A.setFact i p.val hp p.property.2).fit
          (B.setFact i q.val hq q.property.2).fit
          (A.setFact i p.val hp p.property.2).fit_pos.le
          (B.setFact i q.val hq q.property.2).fit_pos ∧
      (score delta (B.setFact i q.val hq q.property.2) <
          score delta (A.setFact i p.val hp p.property.2) ↔
        B.prior * delta ^ B.auxClauses <
          A.prior * delta ^ A.auxClauses *
            ((∏ j, A.likelihood j / B.likelihood j) *
              (factor p q hq / (A.likelihood i / B.likelihood i)))) := by
  have ai := (A.likelihood_pos i).ne'
  have bi := (B.likelihood_pos i).ne'
  have bf := B.fit_pos.ne'
  have hq' := hq.ne'
  have eA : (A.setFact i p.val hp p.property.2).fit = A.fit * p.val / A.likelihood i :=
    eq_div_of_mul_eq ai (A.fit_setFact i p.val hp p.property.2)
  have eB : (B.setFact i q.val hq q.property.2).fit = B.fit * q.val / B.likelihood i :=
    eq_div_of_mul_eq bi (B.fit_setFact i q.val hq q.property.2)
  have ratio : (∏ j, (A.setFact i p.val hp p.property.2).likelihood j /
        (B.setFact i q.val hq q.property.2).likelihood j) =
      (∏ j, A.likelihood j / B.likelihood j) *
        (factor p q hq / (A.likelihood i / B.likelihood i)) := by
    rw [fit_ratio_eq_bayesFactor, fit_ratio_eq_bayesFactor]
    change _ / _ = _ / _ * (_ / _ / _)
    rw [eA, eB]
    field_simp
  have tip := (symmetric_historical_rival_tipping_iff hdelta
    (A.setFact i p.val hp p.property.2) (B.setFact i q.val hq q.property.2)).1
  rw [ratio] at tip
  exact ⟨ratio, fit_ratio_eq_bayesFactor _ _, tip⟩

/-- **A text's flags enter the tipping condition.** Let fact `i` be a detail in
text `w`. The historical reporter prints it at the rate of `h`, and the inventor
prints it at the rate fixed by the text's flags through `fabricatorProfile`
(deterred, motivated, both, or neither). Then the rival loses exactly when its
penalized prior weight is below that of the compared hypothesis times the
cumulative ratio rescaled by this one disclosure factor. -/
theorem witness_disclosure_coordinate_scales_tipping {m : ℕ} {delta : ℝ} (hdelta : 0 < delta)
    (A B : HistoricalHypothesis m) (i : Fin m) (w : PrimaryWitness) (h r : Disclosure)
    (cost use : unitInterval) (auth : 0 < h.printed.val)
    (seen : 0 < (fabricatorProfile w r cost use).printed.val) :
    score delta (B.setFact i (fabricatorProfile w r cost use).printed.val seen
          (fabricatorProfile w r cost use).printed.property.2) <
        score delta (A.setFact i h.printed.val auth h.printed.property.2) ↔
      B.prior * delta ^ B.auxClauses <
        A.prior * delta ^ A.auxClauses *
          ((∏ j, A.likelihood j / B.likelihood j) *
            (factor h.printed (fabricatorProfile w r cost use).printed seen /
              (A.likelihood i / B.likelihood i))) :=
  (coordinate_factor_scales_cumulative_ratio hdelta A B i h.printed
    (fabricatorProfile w r cost use).printed auth seen).2.2

/-- **A transmitted reading enters the tipping condition.** Let fact `i` be an
affirmative reading delivered by the tradition chain of Section 1 after `elapsed`
years, from source readings `s` under the compared hypothesis and `r` under the
rival. Its coordinate factor has the closed form given by the fidelity, and the
rival loses exactly when its penalized prior weight is below that of the compared
hypothesis times the cumulative ratio rescaled by this one transmitted factor. -/
theorem transmitted_coordinate_scales_tipping {m : ℕ} {delta : ℝ} (hdelta : 0 < delta)
    (A B : HistoricalHypothesis m) (i : Fin m) (lam c g s r : unitInterval) (T elapsed : ℕ)
    (hs : 0 < (transmitChain (traditionChain lam c g T elapsed) s).val)
    (hr : 0 < (transmitChain (traditionChain lam c g T elapsed) r).val) :
    factor (transmitChain (traditionChain lam c g T elapsed) s)
          (transmitChain (traditionChain lam c g T elapsed) r) hr =
        (fidelity lam.val c.val T elapsed * s.val +
            (1 - fidelity lam.val c.val T elapsed) * g.val) /
          (fidelity lam.val c.val T elapsed * r.val +
            (1 - fidelity lam.val c.val T elapsed) * g.val) ∧
      (score delta (B.setFact i (transmitChain (traditionChain lam c g T elapsed) r).val hr
            (transmitChain (traditionChain lam c g T elapsed) r).property.2) <
          score delta (A.setFact i (transmitChain (traditionChain lam c g T elapsed) s).val hs
            (transmitChain (traditionChain lam c g T elapsed) s).property.2) ↔
        B.prior * delta ^ B.auxClauses <
          A.prior * delta ^ A.auxClauses *
            ((∏ j, A.likelihood j / B.likelihood j) *
              (factor (transmitChain (traditionChain lam c g T elapsed) s)
                  (transmitChain (traditionChain lam c g T elapsed) r) hr /
                (A.likelihood i / B.likelihood i)))) := by
  refine ⟨?_, (coordinate_factor_scales_cumulative_ratio hdelta A B i _ _ hs hr).2.2⟩
  change _ / _ = _
  rw [transmitChain_traditionChain_val, transmitChain_traditionChain_val]

/-- **Auxiliary-clause price across independent facts.** A rival explains each of
`m` independent facts by its own added clause. The compared hypothesis explains
each fact natively with likelihood `a` and carries its own `auxA` clauses.

* The rival loses exactly when the ratio of penalized prior weights is below
  `(a / delta) ^ m`.
* If `a` exceeds the clause penalty, the rival loses for every large enough `m`,
  whatever the priors.
* If `a` is below the clause penalty, the patched rival wins for every large
  enough `m`. The accounting is the same in both directions. -/
theorem cross_stream_auxiliary_penalty_tipping {delta πA πB a : ℝ} (hdelta : 0 < delta)
    (hA : 0 < πA) (hB : 0 < πB) (ha0 : 0 < a) (ha1 : a ≤ 1) (auxA auxB : ℕ) :
    (∀ m : ℕ, score delta (uniform m πB hB 1 one_pos le_rfl (auxB + m)) <
          score delta (uniform m πA hA a ha0 ha1 auxA) ↔
        πB * delta ^ auxB / (πA * delta ^ auxA) < (a / delta) ^ m) ∧
      (delta < a → ∃ M : ℕ, ∀ m ≥ M, score delta (uniform m πB hB 1 one_pos le_rfl (auxB + m)) <
        score delta (uniform m πA hA a ha0 ha1 auxA)) ∧
      (a < delta → ∃ M : ℕ, ∀ m ≥ M, score delta (uniform m πA hA a ha0 ha1 auxA) <
        score delta (uniform m πB hB 1 one_pos le_rfl (auxB + m))) := by
  have hAc : 0 < πA * delta ^ auxA := mul_pos hA (pow_pos hdelta _)
  have fwd (m : ℕ) : score delta (uniform m πB hB 1 one_pos le_rfl (auxB + m)) <
        score delta (uniform m πA hA a ha0 ha1 auxA) ↔
      πB * delta ^ auxB / (πA * delta ^ auxA) < (a / delta) ^ m := by
    rw [score_uniform, score_uniform, div_pow, div_lt_div_iff₀ hAc (pow_pos hdelta m), pow_add,
      one_pow, mul_one]
    constructor <;> intro h <;> linarith
  have rev (m : ℕ) : score delta (uniform m πA hA a ha0 ha1 auxA) <
        score delta (uniform m πB hB 1 one_pos le_rfl (auxB + m)) ↔
      (a / delta) ^ m < πB * delta ^ auxB / (πA * delta ^ auxA) := by
    rw [score_uniform, score_uniform, div_pow, div_lt_div_iff₀ (pow_pos hdelta m) hAc, pow_add,
      one_pow, mul_one]
    constructor <;> intro h <;> linarith
  refine ⟨fwd, fun hlt => ?_, fun hlt => ?_⟩
  · have lim := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hdelta).2 hlt)
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (lim.eventually_gt_atTop (πB * delta ^ auxB / (πA * delta ^ auxA)))
    exact ⟨M, fun m hm => (fwd m).2 (hM m hm)⟩
  · have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos ha0 hdelta).le
      ((div_lt_one hdelta).2 hlt)
    have cpos : 0 < πB * delta ^ auxB / (πA * delta ^ auxA) :=
      div_pos (mul_pos hB (pow_pos hdelta _)) hAc
    obtain ⟨M, hM⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds cpos))
    exact ⟨M, fun m hm => (rev m).2 (hM m hm)⟩

/-- Four serious accounts of the Easter and early-church data. All four accept
that Jesus lived and was crucified. They differ on what happened afterwards. -/
inductive EasterHypothesis where
  | bodilyResurrection
  | bereavementVisionDisplacedTomb
  | legendMythogenesis
  | deliberateConspiracy
  deriving DecidableEq

/-- A hypothesis leads when it strictly outscores every rival. -/
def Leads {m : ℕ} (delta : ℝ) (model : EasterHypothesis → HistoricalHypothesis m)
    (h : EasterHypothesis) : Prop :=
  ∀ r, r ≠ h → score delta (model r) < score delta (model h)

/-- Leading the field is exactly the conjunction of the pairwise tipping conditions. -/
theorem easter_bundle_leader_iff {m : ℕ} {delta : ℝ} (hdelta : 0 < delta)
    (model : EasterHypothesis → HistoricalHypothesis m) (h : EasterHypothesis) :
    Leads delta model h ↔ ∀ r, r ≠ h →
      (model r).prior * delta ^ (model r).auxClauses <
        (model h).prior * delta ^ (model h).auxClauses *
          (∏ i, (model h).likelihood i / (model r).likelihood i) := by
  unfold Leads
  exact forall_congr' fun r => imp_congr_right fun _ =>
    (symmetric_historical_rival_tipping_iff hdelta (model h) (model r)).1

/-- **Baseline notices are neutral between the Easter accounts.** Append any `k`
further facts that every one of the four accounts explains equally well, as the
notices in Tacitus, Josephus and Pliny are, since all four accounts accept a
crucified Jesus and an early movement. Then

* every pairwise strict comparison of scores is unchanged,
* every tie is unchanged, and
* the hypothesis that leads is unchanged.

The notices therefore add nothing for or against bodily resurrection relative to
its rivals after the crucifixion. -/
theorem baseline_notices_neutral_across_easter_rivals {m k : ℕ} (delta : ℝ)
    (model : EasterHypothesis → HistoricalHypothesis m) (b : Fin k → ℝ)
    (hb0 : ∀ j, 0 < b j) (hb1 : ∀ j, b j ≤ 1) :
    (∀ A B : EasterHypothesis,
        score delta ((model A).withBaseline k b hb0 hb1) <
            score delta ((model B).withBaseline k b hb0 hb1) ↔
          score delta (model A) < score delta (model B)) ∧
      (∀ A B : EasterHypothesis,
        score delta ((model A).withBaseline k b hb0 hb1) =
            score delta ((model B).withBaseline k b hb0 hb1) ↔
          score delta (model A) = score delta (model B)) ∧
      ∀ h : EasterHypothesis,
        Leads delta (fun r => (model r).withBaseline k b hb0 hb1) h ↔ Leads delta model h := by
  have P : 0 < ∏ j, b j := Finset.prod_pos fun j _ => hb0 j
  have lt (A B : EasterHypothesis) :
      score delta ((model A).withBaseline k b hb0 hb1) <
          score delta ((model B).withBaseline k b hb0 hb1) ↔
        score delta (model A) < score delta (model B) := by
    rw [score_withBaseline, score_withBaseline]
    exact ⟨fun h => lt_of_mul_lt_mul_right h P.le, fun h => mul_lt_mul_of_pos_right h P⟩
  refine ⟨lt, fun A B => ?_, fun h => ?_⟩
  · rw [score_withBaseline, score_withBaseline]
    exact mul_left_inj' P.ne'
  · unfold Leads
    exact forall_congr' fun r => imp_congr_right fun _ => lt r h

/-- **What the baseline notices do discriminate.** Let `M` be a hypothesis on which
Jesus never existed, so that each outside notice is strictly less likely on `M`
than on a hypothesis `H` with a historical Jesus. With at least one notice, adding
the notices moves the odds strictly toward `H` and against `M`, whatever the two
scores were before. This is the job of the notices: they bear on mythicism and
not on the choice between Easter accounts. -/
theorem baseline_notices_discriminate_against_mythicism {m k : ℕ} {delta : ℝ}
    (hdelta : 0 < delta) (H M : HistoricalHypothesis m) (hk : 0 < k) (b μ : Fin k → ℝ)
    (hb0 : ∀ j, 0 < b j) (hb1 : ∀ j, b j ≤ 1) (hμ0 : ∀ j, 0 < μ j) (hμ1 : ∀ j, μ j ≤ 1)
    (sharp : ∀ j, μ j < b j) :
    score delta (M.withBaseline k μ hμ0 hμ1) * score delta H <
      score delta (H.withBaseline k b hb0 hb1) * score delta M := by
  have gap : ∏ j, μ j < ∏ j, b j :=
    Finset.prod_lt_prod_of_nonempty₀ (fun j _ => hμ0 j) (fun j _ => sharp j)
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have scaled := mul_lt_mul_of_pos_left gap (mul_pos (score_pos hdelta H) (score_pos hdelta M))
  rw [score_withBaseline, score_withBaseline]
  linarith

/-- The three facts that discriminate between the Easter accounts. -/
inductive EasterFact where
  | earlyAppearanceCreed
  | emptyTombAndFemaleWitnesses
  | hostileOutsiderConversionAndCostlyPersistence
  deriving DecidableEq

/-- The Easter fact held at each of the three coordinates of the bundle. -/
def EasterFact.ofIndex (i : Fin 3) : EasterFact :=
  match i.val with
  | 0 => .earlyAppearanceCreed
  | 1 => .emptyTombAndFemaleWitnesses
  | _ => .hostileOutsiderConversionAndCostlyPersistence

private theorem ofIndex_zero : EasterFact.ofIndex 0 = .earlyAppearanceCreed := rfl

private theorem ofIndex_one : EasterFact.ofIndex 1 = .emptyTombAndFemaleWitnesses := rfl

private theorem ofIndex_two :
    EasterFact.ofIndex 2 = .hostileOutsiderConversionAndCostlyPersistence := rfl

/-- An illustrative likelihood for each account and each fact. The profile is not
uniform, so that each rival's real strengths and failures show. The vision account
does well on the appearance creed and poorly on the conversion of hostile
outsiders. The legend account does acceptably on a tomb story and fails on a creed
fixed within five years. The conspiracy account explains an empty tomb and fails
on costly persistence. -/
def easterLikelihood : EasterHypothesis → EasterFact → ℝ
  | .bodilyResurrection, .earlyAppearanceCreed => 9 / 10
  | .bodilyResurrection, .emptyTombAndFemaleWitnesses => 9 / 10
  | .bodilyResurrection, .hostileOutsiderConversionAndCostlyPersistence => 4 / 5
  | .bereavementVisionDisplacedTomb, .earlyAppearanceCreed => 7 / 10
  | .bereavementVisionDisplacedTomb, .emptyTombAndFemaleWitnesses => 2 / 5
  | .bereavementVisionDisplacedTomb, .hostileOutsiderConversionAndCostlyPersistence => 3 / 10
  | .legendMythogenesis, .earlyAppearanceCreed => 1 / 10
  | .legendMythogenesis, .emptyTombAndFemaleWitnesses => 1 / 2
  | .legendMythogenesis, .hostileOutsiderConversionAndCostlyPersistence => 2 / 5
  | .deliberateConspiracy, .earlyAppearanceCreed => 3 / 5
  | .deliberateConspiracy, .emptyTombAndFemaleWitnesses => 7 / 10
  | .deliberateConspiracy, .hostileOutsiderConversionAndCostlyPersistence => 1 / 20

theorem easterLikelihood_pos (h : EasterHypothesis) (f : EasterFact) :
    0 < easterLikelihood h f := by
  cases h <;> cases f <;> norm_num [easterLikelihood]

theorem easterLikelihood_le_one (h : EasterHypothesis) (f : EasterFact) :
    easterLikelihood h f ≤ 1 := by
  cases h <;> cases f <;> norm_num [easterLikelihood]

/-- Each rival's best and worst fact, as a likelihood ratio against bodily
resurrection. No rival is weak everywhere and none is strong everywhere. -/
theorem easter_fact_profiles_show_strengths_and_failures :
    easterLikelihood .bereavementVisionDisplacedTomb .earlyAppearanceCreed /
          easterLikelihood .bodilyResurrection .earlyAppearanceCreed = 7 / 9 ∧
      easterLikelihood .bereavementVisionDisplacedTomb
            .hostileOutsiderConversionAndCostlyPersistence /
          easterLikelihood .bodilyResurrection
            .hostileOutsiderConversionAndCostlyPersistence = 3 / 8 ∧
      easterLikelihood .legendMythogenesis .emptyTombAndFemaleWitnesses /
          easterLikelihood .bodilyResurrection .emptyTombAndFemaleWitnesses = 5 / 9 ∧
      easterLikelihood .legendMythogenesis .earlyAppearanceCreed /
          easterLikelihood .bodilyResurrection .earlyAppearanceCreed = 1 / 9 ∧
      easterLikelihood .deliberateConspiracy .emptyTombAndFemaleWitnesses /
          easterLikelihood .bodilyResurrection .emptyTombAndFemaleWitnesses = 7 / 9 ∧
      easterLikelihood .deliberateConspiracy .hostileOutsiderConversionAndCostlyPersistence /
          easterLikelihood .bodilyResurrection
            .hostileOutsiderConversionAndCostlyPersistence = 1 / 16 := by
  norm_num [easterLikelihood]

/-- Prior weights normalized on the simplex. Bodily resurrection holds a free
weight `π` and the three rivals share the remainder equally. -/
def easterPrior (π : ℝ) : EasterHypothesis → ℝ
  | .bodilyResurrection => π
  | .bereavementVisionDisplacedTomb => (1 - π) / 3
  | .legendMythogenesis => (1 - π) / 3
  | .deliberateConspiracy => (1 - π) / 3

/-- The four prior weights sum to one. -/
theorem easterPrior_normalized (π : ℝ) :
    easterPrior π .bodilyResurrection + easterPrior π .bereavementVisionDisplacedTomb +
        easterPrior π .legendMythogenesis + easterPrior π .deliberateConspiracy = 1 := by
  simp only [easterPrior]
  ring

/-- Auxiliary clauses charged to each account. Bodily resurrection is charged one
(a divine act). The vision account is charged two (shared visions and a displaced
body). Legend is charged one. Conspiracy is charged two (a theft and a sustained
agreement to lie). -/
def easterAux : EasterHypothesis → ℕ
  | .bodilyResurrection => 1
  | .bereavementVisionDisplacedTomb => 2
  | .legendMythogenesis => 1
  | .deliberateConspiracy => 2

/-- An illustrative bundle of the three Easter-discriminating facts, with the
non-uniform profile of `easterLikelihood`, the normalized prior weights of
`easterPrior` and the clause counts of `easterAux`. The outside notices are not
among these facts. They are added separately in `easterModelWithNotices`. -/
def easterModel (π : ℝ) (hπ : 0 < π) (hπ1 : π < 1) (h : EasterHypothesis) :
    HistoricalHypothesis 3 where
  prior := easterPrior π h
  prior_pos := by
    cases h <;>
      first
        | exact hπ
        | exact div_pos (sub_pos.2 hπ1) (by norm_num)
  likelihood := fun i => easterLikelihood h (EasterFact.ofIndex i)
  likelihood_pos := fun _ => easterLikelihood_pos _ _
  likelihood_le_one := fun _ => easterLikelihood_le_one _ _
  auxClauses := easterAux h

/-- Closed-form scores of the four accounts at clause penalty one half. -/
theorem easterModel_scores (π : ℝ) (hπ : 0 < π) (hπ1 : π < 1) :
    score (1 / 2) (easterModel π hπ hπ1 .bodilyResurrection) = 81 / 250 * π ∧
      score (1 / 2) (easterModel π hπ hπ1 .bereavementVisionDisplacedTomb) =
        7 / 1000 * (1 - π) ∧
      score (1 / 2) (easterModel π hπ hπ1 .legendMythogenesis) = 1 / 300 * (1 - π) ∧
      score (1 / 2) (easterModel π hπ hπ1 .deliberateConspiracy) = 7 / 4000 * (1 - π) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [score, fit, easterModel, Fin.prod_univ_three, ofIndex_zero, ofIndex_one,
      ofIndex_two, easterLikelihood, easterPrior, easterAux] <;>
    ring

/-- **Prior tipping in the illustrative bundle.** With every likelihood and clause
count held fixed and the prior weights normalized, bodily resurrection leads
exactly when its prior weight exceeds `7 / 331`, and the vision account leads
exactly when that weight is below `7 / 331`. The facts move the odds by a finite
factor, and the background prior decides which side of the boundary a reader
stands on. -/
theorem easter_bundle_prior_tipping (π : ℝ) (hπ : 0 < π) (hπ1 : π < 1) :
    (Leads (1 / 2) (easterModel π hπ hπ1) .bodilyResurrection ↔ 7 / 331 < π) ∧
      (Leads (1 / 2) (easterModel π hπ hπ1) .bereavementVisionDisplacedTomb ↔
        π < 7 / 331) := by
  obtain ⟨sR, sV, sL, sC⟩ := easterModel_scores π hπ hπ1
  constructor
  · constructor
    · intro lead
      have h := lead .bereavementVisionDisplacedTomb (by decide)
      rw [sR, sV] at h
      linarith
    · intro hbig r hr
      cases r
      · exact absurd rfl hr
      · rw [sR, sV]
        linarith
      · rw [sR, sL]
        linarith
      · rw [sR, sC]
        linarith
  · constructor
    · intro lead
      have h := lead .bodilyResurrection (by decide)
      rw [sR, sV] at h
      linarith
    · intro hsmall r hr
      cases r
      · rw [sR, sV]
        linarith
      · exact absurd rfl hr
      · rw [sV, sL]
        linarith
      · rw [sV, sC]
        linarith

/-- The bundle with the four baseline notices of Section 0 appended. Every Easter
account gives each notice the same likelihood, since all four accept a crucified
Jesus and an early movement. -/
def easterModelWithNotices (π : ℝ) (hπ : 0 < π) (hπ1 : π < 1) (h : EasterHypothesis) :
    HistoricalHypothesis (3 + 4) :=
  (easterModel π hπ hπ1 h).withBaseline 4 (fun _ => 9 / 10) (fun _ => by norm_num)
    (fun _ => by norm_num)

/-- Appending the four notices leaves both tipping points where they were. -/
theorem easter_bundle_prior_tipping_with_notices (π : ℝ) (hπ : 0 < π) (hπ1 : π < 1) :
    (Leads (1 / 2) (easterModelWithNotices π hπ hπ1) .bodilyResurrection ↔ 7 / 331 < π) ∧
      (Leads (1 / 2) (easterModelWithNotices π hπ hπ1) .bereavementVisionDisplacedTomb ↔
        π < 7 / 331) := by
  have neutral := (baseline_notices_neutral_across_easter_rivals (1 / 2)
    (easterModel π hπ hπ1) (fun _ : Fin 4 => (9 / 10 : ℝ)) (fun _ => by norm_num)
    (fun _ => by norm_num)).2.2
  have tip := easter_bundle_prior_tipping π hπ hπ1
  exact ⟨(neutral _).trans tip.1, (neutral _).trans tip.2⟩

/-! ## Section 4: master theorem, witnesses and audit -/

/-- The results of this module, stated without universe parameters. -/
structure EarlyChurchWitnessResults : Prop where
  baselineRole : type_of% (@baseline_role_iff_outside_stream)
  baselineFlags : type_of% (@four_baseline_notices_carry_no_flags)
  chainContrast : type_of% (@tradition_contrast_eq_fidelity)
  legendFactor : type_of% (@legend_drift_strictly_lowers_factor)
  chainIsDrift : type_of% (@transmitChain_traditionChain_eq_driftChannel)
  bayesDecay : type_of% (@longer_chain_strictly_lowers_bayes_factor)
  earlyAnchoring : type_of% (@early_creedal_anchoring_beats_late_legend_drift)
  creedAnchors : type_of% (@cor15_anchors_within_five_years)
  fastBoundary : type_of% (@fast_early_mythologizing_boundary)
  hazardCeiling : type_of% (@criticalFastHazard_le_one_iff)
  hazardCeilingAt : type_of% (@criticalFastHazardAt_le_one_iff)
  hazardRegimes : type_of% (@fast_hazard_probability_regimes)
  rapidCloses : type_of% (@rapid_early_mythologizing_closes_gap)
  realisticWindow : type_of% (@realistic_window_fast_hazard_regimes)
  contamination : type_of% (@contamination_penalty_exact)
  streamsBeatCopies : type_of% (@independent_streams_strictly_outperform_dependent_unanimity)
  protocolStreams : type_of% (@independent_streams_beat_copies_protocol)
  synopticMarker : type_of% (@synoptic_marker_traces_exemplar)
  synopticMixing : type_of% (@synoptic_horizontal_mixing_breaks_source_map)
  synopticDossier : type_of% (@synoptic_dossier_counts_two_sources)
  tripleTradition : type_of% (@triple_tradition_plus_paul_counts_two_streams)
  fabricatorByRole : type_of% (@fabricatorProfile_by_role)
  costlyTestimony : type_of% (@costly_testimony_likelihood_ratio_gt_one)
  costAlone : type_of% (@cost_alone_gain_iff)
  usefulMotif : type_of% (@theologically_useful_motif_reduces_factor)
  propheticInversion : type_of% (@prophetic_inversion_countermodel)
  scoreBound : type_of% (@HistoricalHypothesis.score_le_penalized_prior)
  rivalTipping : type_of% (@symmetric_historical_rival_tipping_iff)
  coordinateBridge : type_of% (@coordinate_factor_scales_cumulative_ratio)
  disclosureBridge : type_of% (@witness_disclosure_coordinate_scales_tipping)
  transmittedBridge : type_of% (@transmitted_coordinate_scales_tipping)
  auxiliaryPenalty : type_of% (@cross_stream_auxiliary_penalty_tipping)
  easterLeader : type_of% (@easter_bundle_leader_iff)
  baselineNeutral : type_of% (@baseline_notices_neutral_across_easter_rivals)
  baselineMythicism : type_of% (@baseline_notices_discriminate_against_mythicism)
  easterProfiles : type_of% (@easter_fact_profiles_show_strengths_and_failures)
  easterPrior : type_of% (@easter_bundle_prior_tipping)
  easterPriorWithNotices : type_of% (@easter_bundle_prior_tipping_with_notices)

/-- Monomorphic master theorem (`levelParams = []`). -/
theorem early_church_creedal_anchoring_and_multi_stream_witness_master :
    EarlyChurchWitnessResults where
  baselineRole := @baseline_role_iff_outside_stream
  baselineFlags := @four_baseline_notices_carry_no_flags
  chainContrast := @tradition_contrast_eq_fidelity
  legendFactor := @legend_drift_strictly_lowers_factor
  chainIsDrift := @transmitChain_traditionChain_eq_driftChannel
  bayesDecay := @longer_chain_strictly_lowers_bayes_factor
  earlyAnchoring := @early_creedal_anchoring_beats_late_legend_drift
  creedAnchors := @cor15_anchors_within_five_years
  fastBoundary := @fast_early_mythologizing_boundary
  hazardCeiling := @criticalFastHazard_le_one_iff
  hazardCeilingAt := @criticalFastHazardAt_le_one_iff
  hazardRegimes := @fast_hazard_probability_regimes
  rapidCloses := @rapid_early_mythologizing_closes_gap
  realisticWindow := @realistic_window_fast_hazard_regimes
  contamination := @contamination_penalty_exact
  streamsBeatCopies := @independent_streams_strictly_outperform_dependent_unanimity
  protocolStreams := @independent_streams_beat_copies_protocol
  synopticMarker := @synoptic_marker_traces_exemplar
  synopticMixing := @synoptic_horizontal_mixing_breaks_source_map
  synopticDossier := @synoptic_dossier_counts_two_sources
  tripleTradition := @triple_tradition_plus_paul_counts_two_streams
  fabricatorByRole := @fabricatorProfile_by_role
  costlyTestimony := @costly_testimony_likelihood_ratio_gt_one
  costAlone := @cost_alone_gain_iff
  usefulMotif := @theologically_useful_motif_reduces_factor
  propheticInversion := @prophetic_inversion_countermodel
  scoreBound := @HistoricalHypothesis.score_le_penalized_prior
  rivalTipping := @symmetric_historical_rival_tipping_iff
  coordinateBridge := @coordinate_factor_scales_cumulative_ratio
  disclosureBridge := @witness_disclosure_coordinate_scales_tipping
  transmittedBridge := @transmitted_coordinate_scales_tipping
  auxiliaryPenalty := @cross_stream_auxiliary_penalty_tipping
  easterLeader := @easter_bundle_leader_iff
  baselineNeutral := @baseline_notices_neutral_across_easter_rivals
  baselineMythicism := @baseline_notices_discriminate_against_mythicism
  easterProfiles := @easter_fact_profiles_show_strengths_and_failures
  easterPrior := @easter_bundle_prior_tipping
  easterPriorWithNotices := @easter_bundle_prior_tipping_with_notices

-- Concrete Bernoulli product witness on `Bool → Bool`: with stream reliability
-- three quarters, the three-document dossier carries the factor nine of two sources.
#ddf_witness synoptic_dossier_counts_two_sources :
    ∃ support : 0 < (twoStreamLaw uQuarter).real (synopticEvidence streamAffirms),
      BayesFactor ((twoStreamLaw uThreeQuarters).real (synopticEvidence streamAffirms))
        ((twoStreamLaw uQuarter).real (synopticEvidence streamAffirms))
        ENNReal.toReal_nonneg support = (3 / 4 / (1 - 3 / 4)) ^ 2 := by
  obtain ⟨indT, meas, sens⟩ := twoStreamLaw_spec uThreeQuarters
  obtain ⟨indF, _, err⟩ := twoStreamLaw_spec uQuarter
  obtain ⟨_, _, support, formula, _⟩ := synoptic_dossier_counts_two_sources
    (twoStreamLaw uThreeQuarters) (twoStreamLaw uQuarter) indT indF meas (p := 3 / 4)
    (by norm_num) (by norm_num) sens (fun j => (err j).trans (by norm_num))
  exact ⟨support, formula⟩

#ddf_witness costly_testimony_likelihood_ratio_gt_one :
    ∃ seen : 0 < (deterred illustrativeDisclosure uTwoThirds).printed.val,
      1 < factor illustrativeDisclosure.printed
        (deterred illustrativeDisclosure uTwoThirds).printed seen := by
  have seen : 0 < (deterred illustrativeDisclosure uTwoThirds).printed.val := by
    norm_num [illustrativeDisclosure, deterred, Disclosure.printed, Set.Icc.coe_mul,
      unitInterval.coe_symm_eq]
  have rarer : (deterred illustrativeDisclosure uTwoThirds).printed.val <
      illustrativeDisclosure.printed.val := by
    norm_num [illustrativeDisclosure, deterred, Disclosure.printed, Set.Icc.coe_mul,
      unitInterval.coe_symm_eq]
  exact ⟨seen, (costly_testimony_likelihood_ratio_gt_one uHalf illustrativeDisclosure
    illustrativeDisclosure uTwoThirds (by norm_num) seen rarer).1⟩

#ddf_witness cross_stream_auxiliary_penalty_tipping :
    score (1 / 2) (uniform 3 (3 / 10) (by norm_num) 1 one_pos le_rfl (2 + 3)) <
      score (1 / 2) (uniform 3 (1 / 10) (by norm_num) (9 / 10) (by norm_num) (by norm_num) 1) :=
  ((cross_stream_auxiliary_penalty_tipping (delta := 1 / 2) (πA := 1 / 10) (πB := 3 / 10)
    (a := 9 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 2).1
    3).2 (by norm_num)

#ddf_witness early_church_creedal_anchoring_and_multi_stream_witness_master :
    fidelity (1 / 2) (1 / 2) 5 60 < fidelity (1 / 2) (1 / 2) 5 5 ∧
    fidelity (9 / 10) (1 / 2) 5 1 < fidelity (1 / 1200) (1 / 2) 5 60 ∧
    (∃ N : ℕ, ∀ m ≥ N,
      unanimityFactor uHalf uThreeQuarters uQuarter m <
        unanimityFactor 0 uThreeQuarters uQuarter 2) ∧
    Leads (1 / 2) (easterModel (1 / 10) (by norm_num) (by norm_num)) .bodilyResurrection ∧
    Leads (1 / 2) (easterModel (1 / 100) (by norm_num) (by norm_num))
      .bereavementVisionDisplacedTomb ∧
    Leads (1 / 2) (easterModelWithNotices (1 / 10) (by norm_num) (by norm_num))
      .bodilyResurrection ∧
    (transmitChain (traditionChain uHalf uHalf uHalf 5 60) 1).val -
        (transmitChain (traditionChain uHalf uHalf uHalf 5 60) 0).val =
      fidelity (1 / 2) (1 / 2) 5 60 * ((1 : unitInterval).val - (0 : unitInterval).val) ∧
    (MixedCopy.network {false}).Reach (.exemplar (synopticSource 0)) (.copy 0) ∧
    (∃ support : 0 < (twoStreamLaw uQuarter).real (synopticEvidence streamAffirms),
      BayesFactor ((twoStreamLaw uThreeQuarters).real (synopticEvidence streamAffirms))
        ((twoStreamLaw uQuarter).real (synopticEvidence streamAffirms))
        ENNReal.toReal_nonneg support = (3 / 4 / (1 - 3 / 4)) ^ 2) ∧
    (∃ seen : 0 < (deterred illustrativeDisclosure uTwoThirds).printed.val,
      1 < factor illustrativeDisclosure.printed
        (deterred illustrativeDisclosure uTwoThirds).printed seen) ∧
    (∃ (d : Disclosure) (cost use : unitInterval)
      (s₁ : 0 < (deterred d cost).printed.val)
      (s₂ : 0 < (motivated (deterred d cost) use).printed.val),
      factor d.printed (deterred d cost).printed s₁ = 3 ∧
      factor d.printed (motivated (deterred d cost) use).printed s₂ = 3 / 5) ∧
    (∃ M : ℕ, ∀ m ≥ M,
      score (1 / 2) (uniform m (3 / 10) (by norm_num) 1 one_pos le_rfl (2 + m)) <
        score (1 / 2)
          (uniform m (1 / 10) (by norm_num) (9 / 10) (by norm_num) (by norm_num) 1)) ∧
    (1 < criticalFastHazard (1 / 10) (1 / 2) 30 5 60 ∧
      criticalFastHazard (1 / 1200) (1 / 2) 30 5 60 ≤ 9 / 10) := by
  have hM := early_church_creedal_anchoring_and_multi_stream_witness_master
  have anchored := hM.earlyAnchoring (lam := 1 / 2) (c := 1 / 2) (T := 5) (early := 5)
    (late := 60) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl
    (by norm_num) le_rfl
  have streams := hM.streamsBeatCopies uHalf uThreeQuarters uQuarter (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (k := 2) (n := 1) le_rfl one_pos
  obtain ⟨indT, meas, sens⟩ := twoStreamLaw_spec uThreeQuarters
  obtain ⟨indF, _, err⟩ := twoStreamLaw_spec uQuarter
  obtain ⟨_, _, support, formula, _⟩ := hM.synopticDossier
    (twoStreamLaw uThreeQuarters) (twoStreamLaw uQuarter) indT indF meas (p := 3 / 4)
    (by norm_num) (by norm_num) sens (fun j => (err j).trans (by norm_num))
  have seen : 0 < (deterred illustrativeDisclosure uTwoThirds).printed.val := by
    norm_num [illustrativeDisclosure, deterred, Disclosure.printed, Set.Icc.coe_mul,
      unitInterval.coe_symm_eq]
  have rarer : (deterred illustrativeDisclosure uTwoThirds).printed.val <
      illustrativeDisclosure.printed.val := by
    norm_num [illustrativeDisclosure, deterred, Disclosure.printed, Set.Icc.coe_mul,
      unitInterval.coe_symm_eq]
  exact ⟨anchored.2.2.1, hM.rapidCloses.1, streams.2.2.2.2,
    (hM.easterPrior (1 / 10) (by norm_num) (by norm_num)).1.2 (by norm_num),
    (hM.easterPrior (1 / 100) (by norm_num) (by norm_num)).2.2 (by norm_num),
    (hM.easterPriorWithNotices (1 / 10) (by norm_num) (by norm_num)).1.2 (by norm_num),
    hM.chainContrast uHalf uHalf uHalf 5 60 1 0,
    (hM.synopticMarker 0).1,
    ⟨support, formula⟩,
    ⟨seen, (hM.costlyTestimony uHalf illustrativeDisclosure illustrativeDisclosure uTwoThirds
      (by norm_num) seen rarer).1⟩,
    hM.propheticInversion,
    (hM.auxiliaryPenalty (delta := 1 / 2) (πA := 1 / 10) (πB := 3 / 10) (a := 9 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 2).2.1
      (by norm_num),
    hM.realisticWindow.2.2.1, hM.realisticWindow.1.2⟩

end

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "H-7"
  master := some ``early_church_creedal_anchoring_and_multi_stream_witness_master
  requireMasterWitness := true
  auditNonVacuous := true
  checkAllLocalStructures := true
}

end DDF.History.EarlyChurchCreedalAnchoringAndMultiStreamWitness
