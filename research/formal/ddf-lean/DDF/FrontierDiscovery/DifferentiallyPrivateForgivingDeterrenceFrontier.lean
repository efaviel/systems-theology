import DDF.DeepReality.DifferentialPrivacyAndConfidentDisclosure
import DDF.DeepReality.RepeatedGamesForgivenessAndDeterrence

/-!
# Private public audits with one round of punishment

An alarm in trust triggers one round of stage Nash play. Restoration is certain
after that round. Privacy compares the laws of the public bit under compliance
and unilateral breach. A false alarm both spends part of the audit budget and
reduces the continuation loss from a subsequent alarm.
-/

namespace DDF.FrontierDiscovery.DifferentiallyPrivateForgivingDeterrenceFrontier

open DDF.DeepReality.RepeatedGamesForgivenessAndDeterrence
open DDF.DeepReality.DifferentialPrivacyAndConfidentDisclosure (Mechanism DifferentiallyPrivate)

noncomputable section

/-- Payoffs against the prescribed opponent in a symmetric two-player game.
The alternative move during punishment can have any payoff at most `P`. -/
structure TrustGame where
  R : ℝ
  P : ℝ
  punishment_lt_reward : P < R
  alternative : ℝ
  punishment_nash : alternative ≤ P
  discount : Discount

/-- Conditional alarm probabilities under compliance and unilateral breach. -/
structure BinaryAudit where
  α : Set.Icc (0 : ℝ) 1
  β : Set.Icc (0 : ℝ) 1

/-- In trust a breach pays `R + g`. Either move in punishment restores trust. -/
def auditedGame (G : TrustGame) (A : BinaryAudit) (g : ℝ) : PublicRepairGame where
  R := fun _ => G.R
  P := fun _ => G.P
  gain := fun _ => g
  alternative := fun _ => G.alternative
  punishment_nash := fun _ => G.punishment_nash
  discount := fun _ => G.discount
  α := A.α
  β := fun _ => A.β

/-- The public strategy withstands all unilateral behavioral deviations after
every history exactly when the temptation is covered by the continuation loss. -/
theorem one_period_repair_ppe_iff (G : TrustGame) (A : BinaryAudit) (g : ℝ) :
    OnePeriodRepairPPE (auditedGame G A g) ↔
      g * (1 + G.discount.rate * A.α) ≤
        G.discount.rate * ((A.β : ℝ) - A.α) * (G.R - G.P) := by
  rw [DDF.DeepReality.RepeatedGamesForgivenessAndDeterrence.one_period_repair_ppe_iff]
  exact ⟨fun h => h 0, fun h _ => h⟩

/-- `true` is an alarm. Each subset of public bits is an observable event. -/
def BinaryAudit.eventLaw (A : BinaryAudit) : Mechanism Move (Set Bool) := by
  classical
  exact fun m E =>
    let p : ℝ := match m with
      | .cooperate => A.α
      | .defect => A.β
    (if true ∈ E then p else 0) + (if false ∈ E then 1 - p else 0)

/-- Pure privacy with multiplicative factor `s ≥ 1` for the two neighboring moves. -/
def BinaryAudit.PureDP (A : BinaryAudit) (s : ℝ) : Prop :=
  DifferentiallyPrivate (· ≠ ·) A.eventLaw (Real.log s) 0

/-- Singleton tests suffice for all events, including events of probability zero. -/
theorem pureDP_iff (A : BinaryAudit) {s : ℝ} (hs : 1 ≤ s) :
    A.PureDP s ↔
      (A.β : ℝ) ≤ s * A.α ∧ (A.α : ℝ) ≤ s * A.β ∧
      1 - (A.α : ℝ) ≤ s * (1 - A.β) ∧ 1 - (A.β : ℝ) ≤ s * (1 - A.α) := by
  classical
  unfold BinaryAudit.PureDP DifferentiallyPrivate
  rw [Real.exp_log (zero_lt_one.trans_le hs)]
  constructor
  · intro h
    exact ⟨by simpa [BinaryAudit.eventLaw] using h .defect .cooperate {true} (by decide),
      by simpa [BinaryAudit.eventLaw] using h .cooperate .defect {true} (by decide),
      by simpa [BinaryAudit.eventLaw] using h .cooperate .defect {false} (by decide),
      by simpa [BinaryAudit.eventLaw] using h .defect .cooperate {false} (by decide)⟩
  · rintro ⟨hβ, hα, hsil, hrev⟩ m n E hmn
    cases m <;> cases n <;> try exact (hmn rfl).elim
    all_goals
      by_cases ht : true ∈ E <;> by_cases hf : false ∈ E <;>
        simp [BinaryAudit.eventLaw, ht, hf] <;> linarith

/-- Cap the alarm rate at the crossing of the alarm and silence privacy bounds. -/
def optimalAlarm (s a : ℝ) : ℝ := min a (1 / (s + 1))

private theorem optimalAlarm_nonneg {s a : ℝ} (hs : 1 ≤ s) (ha : 0 ≤ a) :
    0 ≤ optimalAlarm s a :=
  le_min ha (by have : 0 < s := zero_lt_one.trans_le hs; positivity)

private theorem scaled_alarm_le_silence {s a : ℝ} (hs : 1 ≤ s) :
    s * optimalAlarm s a ≤ 1 - optimalAlarm s a := by
  have h := (le_div_iff₀ (show 0 < s + 1 by linarith)).mp
    (show optimalAlarm s a ≤ 1 / (s + 1) from min_le_right ..)
  linarith only [h]

/-- The attaining audit has compliance alarm rate `r` and breach alarm rate `s*r`. -/
def cappedResponse (s : ℝ) (hs : 1 ≤ s) (a : Set.Icc (0 : ℝ) 1) : BinaryAudit :=
  let r := optimalAlarm s a
  have hr : 0 ≤ r := optimalAlarm_nonneg hs a.property.1
  { α := ⟨r, hr, (min_le_left ..).trans a.property.2⟩
    β := ⟨s * r, mul_nonneg (zero_le_one.trans hs) hr,
      (scaled_alarm_le_silence hs).trans (sub_le_self _ hr)⟩ }

/-- The capped response respects both directions of privacy for each public bit. -/
theorem cappedResponse_private {s : ℝ} (hs : 1 ≤ s) (a : Set.Icc (0 : ℝ) 1) :
    (cappedResponse s hs a).PureDP s := by
  apply (pureDP_iff _ hs).2
  let r := optimalAlarm s a
  change s * r ≤ s * r ∧ r ≤ s * (s * r) ∧
    1 - r ≤ s * (1 - s * r) ∧ 1 - s * r ≤ s * (1 - r)
  have hr : 0 ≤ r := optimalAlarm_nonneg hs a.property.1
  have hmass : s * r ≤ 1 - r := scaled_alarm_le_silence hs
  have hr1 : r ≤ 1 := (min_le_left ..).trans a.property.2
  have hsr : r ≤ s * r := by simpa using mul_le_mul_of_nonneg_right hs hr
  refine ⟨le_rfl, hsr.trans ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left hsr (zero_le_one.trans hs)
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hmass)]
  · linarith only [hsr, mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hr1)]

private theorem den_pos (d : Discount) {x : ℝ} (hx : 0 ≤ x) : 0 < 1 + d.rate * x :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg d.pos.le hx)

/-- An audit's incentive ceiling, allowing negative values for perverse signals. -/
def BinaryAudit.capacity (A : BinaryAudit) (G : TrustGame) : ℝ :=
  G.discount.rate * (G.R - G.P) * (((A.β : ℝ) - A.α) / (1 + G.discount.rate * A.α))

theorem ppe_iff_le_capacity (G : TrustGame) (A : BinaryAudit) (g : ℝ) :
    OnePeriodRepairPPE (auditedGame G A g) ↔ g ≤ A.capacity G := by
  rw [one_period_repair_ppe_iff, BinaryAudit.capacity, ← mul_div_assoc,
    le_div_iff₀ (den_pos G.discount A.α.property.1)]
  ring_nf

/-- At false alarm rates up to `r`, use privacy of the alarm. Above `r`, the
cap forces `r = 1/(s+1)`, and privacy of silence bounds the incentive gap. -/
private theorem normalized_gap_le (d : Discount) (A : BinaryAudit) {s : ℝ}
    (hs : 1 ≤ s) (a : Set.Icc (0 : ℝ) 1) (hp : A.PureDP s) (hcap : (A.α : ℝ) ≤ a) :
    ((A.β : ℝ) - A.α) / (1 + d.rate * A.α) ≤
      (s - 1) * optimalAlarm s a / (1 + d.rate * optimalAlarm s a) := by
  let r := optimalAlarm s a
  have hr : 0 ≤ r := optimalAlarm_nonneg hs a.property.1
  have hd := den_pos d hr
  apply (div_le_div_iff₀ (den_pos d A.α.property.1) hd).2
  obtain ⟨halarm, _, hsilence, _⟩ := (pureDP_iff _ hs).1 hp
  by_cases h : (A.α : ℝ) ≤ r
  · calc
      _ ≤ ((s - 1) * A.α) * (1 + d.rate * r) :=
        mul_le_mul_of_nonneg_right (by linarith only [halarm]) hd.le
      _ ≤ (s - 1) * r * (1 + d.rate * A.α) := by
        nlinarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs)]
  · have hcross : 1 / (s + 1) ≤ (a : ℝ) := by
      by_contra! ha
      apply h
      change (A.α : ℝ) ≤ min (a : ℝ) (1 / (s + 1))
      rw [min_eq_left ha.le]
      exact hcap
    have heq : r * (s + 1) = 1 := by
      dsimp [r, optimalAlarm]
      rw [min_eq_right hcross, div_mul_cancel₀ _ (show s + 1 ≠ 0 by linarith)]
    have hcomp : 1 - r = s * r := by linarith only [heq]
    have hα : r ≤ (A.α : ℝ) := (lt_of_not_ge h).le
    have hgap : (A.β : ℝ) - A.α ≤ (s - 1) * r := by
      apply le_of_mul_le_mul_left (a := s) ?_ (zero_lt_one.trans_le hs)
      calc
        _ ≤ (s - 1) * (1 - A.α) := by linarith only [hsilence]
        _ ≤ (s - 1) * (1 - r) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left hα 1) (sub_nonneg.mpr hs)
        _ = _ := by rw [hcomp]; ring
    exact (mul_le_mul_of_nonneg_right hgap hd.le).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hα d.pos.le) _)
        (mul_nonneg (sub_nonneg.mpr hs) hr))

theorem cappedResponse_capacity {s : ℝ} (hs : 1 ≤ s) (a : Set.Icc (0 : ℝ) 1)
    (G : TrustGame) :
    let r := optimalAlarm s a
    (cappedResponse s hs a).capacity G =
      G.discount.rate * (G.R - G.P) * (s - 1) * r / (1 + G.discount.rate * r) := by
  dsimp [BinaryAudit.capacity, cappedResponse]
  ring

/-- The explicit audit supports the frontier gain itself, with equality allowed. -/
theorem cappedResponse_ppe_iff (G : TrustGame) {s : ℝ} (hs : 1 ≤ s)
    (a : Set.Icc (0 : ℝ) 1) (g : ℝ) :
    let r := optimalAlarm s a
    OnePeriodRepairPPE (auditedGame G (cappedResponse s hs a) g) ↔
      g ≤ G.discount.rate * (G.R - G.P) * (s - 1) * r / (1 + G.discount.rate * r) := by
  rw [ppe_iff_le_capacity, cappedResponse_capacity]

/-- No private audit under the cap can exceed the capacity of the capped response. -/
theorem capacity_le_cappedResponse (G : TrustGame) (A : BinaryAudit) {s : ℝ}
    (hs : 1 ≤ s) (a : Set.Icc (0 : ℝ) 1) (hp : A.PureDP s) (hcap : (A.α : ℝ) ≤ a) :
    A.capacity G ≤ (cappedResponse s hs a).capacity G := by
  calc
    _ ≤ G.discount.rate * (G.R - G.P) *
        ((s - 1) * optimalAlarm s a / (1 + G.discount.rate * optimalAlarm s a)) :=
      mul_le_mul_of_nonneg_left (normalized_gap_le G.discount A hs a hp hcap)
        (mul_pos G.discount.pos (sub_pos.mpr G.punishment_lt_reward)).le
    _ = _ := by rw [cappedResponse_capacity]; ring

/-- Gains range over nonnegative reals so a zero-deterrence endpoint can be attained. -/
def sustainableGains (G : TrustGame) (s : ℝ) (a : Set.Icc (0 : ℝ) 1) : Set ℝ :=
  {g | 0 ≤ g ∧ ∃ A : BinaryAudit, A.PureDP s ∧ (A.α : ℝ) ≤ a ∧
    OnePeriodRepairPPE (auditedGame G A g)}

/-- Every gain up to the optimal capacity is realized by the same explicit audit. -/
theorem sustainableGains_eq (G : TrustGame) {s : ℝ} (hs : 1 ≤ s) (a : Set.Icc (0 : ℝ) 1) :
    sustainableGains G s a = Set.Icc 0 ((cappedResponse s hs a).capacity G) := by
  ext g
  constructor
  · rintro ⟨hg, A, hp, hc, he⟩
    exact ⟨hg, ((ppe_iff_le_capacity G A g).1 he).trans (capacity_le_cappedResponse G A hs a hp hc)⟩
  · rintro ⟨hg, hle⟩
    exact ⟨hg, cappedResponse s hs a, cappedResponse_private hs a, min_le_left ..,
      (ppe_iff_le_capacity ..).2 hle⟩

/-- The upper endpoint is a maximum, witnessed by the explicit capped response. -/
theorem cappedResponse_attains (G : TrustGame) {s : ℝ} (hs : 1 ≤ s) (a : Set.Icc (0 : ℝ) 1) :
    IsGreatest (sustainableGains G s a) ((cappedResponse s hs a).capacity G) := by
  rw [sustainableGains_eq G hs a]
  apply isGreatest_Icc
  rw [cappedResponse_capacity]
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg G.discount.pos.le
    (sub_nonneg.mpr G.punishment_lt_reward.le)) (sub_nonneg.mpr hs)) (optimalAlarm_nonneg hs a.2.1))
    (den_pos G.discount (optimalAlarm_nonneg hs a.2.1)).le

/-- Exact supremum over every private binary audit obeying the false-alarm cap. -/
theorem private_audit_deterrence_frontier (G : TrustGame) {s : ℝ} (hs : 1 ≤ s)
    (a : Set.Icc (0 : ℝ) 1) :
    let r := min (a : ℝ) (1 / (s + 1))
    sSup (sustainableGains G s a) =
      G.discount.rate * (G.R - G.P) * (s - 1) * r / (1 + G.discount.rate * r) :=
  (cappedResponse_attains G hs a).csSup_eq.trans (cappedResponse_capacity hs a G)

/-- At perfect privacy the sustainable set consists of zero alone. -/
theorem perfect_privacy_sustainableGains (G : TrustGame) (a : Set.Icc (0 : ℝ) 1) :
    sustainableGains G 1 a = {0} := by
  rw [sustainableGains_eq G le_rfl a, cappedResponse_capacity]
  simp

/-- A strictly profitable breach can be deterred exactly when both the privacy
factor and the false-alarm allowance leave room for informative alarms. -/
theorem exists_positive_sustainable_gain_iff (G : TrustGame) {s : ℝ} (hs : 1 ≤ s)
    (a : Set.Icc (0 : ℝ) 1) :
    (∃ g ∈ sustainableGains G s a, 0 < g) ↔ 1 < s ∧ 0 < (a : ℝ) := by
  constructor
  · rintro ⟨g, hmem, hg⟩
    rw [sustainableGains_eq G hs a] at hmem
    have hpos := hg.trans_le hmem.2
    rw [cappedResponse_capacity] at hpos
    constructor
    · by_contra! h
      simp [le_antisymm h hs] at hpos
    · by_contra! h
      have hr : optimalAlarm s a = 0 :=
        le_antisymm ((min_le_left ..).trans h) (optimalAlarm_nonneg hs a.property.1)
      simp [hr] at hpos
  · rintro ⟨hstrict, ha⟩
    refine ⟨_, (cappedResponse_attains G hs a).1, ?_⟩
    rw [cappedResponse_capacity]
    have hr : 0 < optimalAlarm s a := lt_min ha (by positivity)
    exact div_pos (mul_pos (mul_pos (mul_pos G.discount.pos
      (sub_pos.mpr G.punishment_lt_reward)) (sub_pos.mpr hstrict)) hr)
      (den_pos G.discount hr.le)

open Lean in
run_cmd
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (decl, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms decl do
      unless allowed.contains dep do
        throwError "{decl} depends on {dep}"

end

end DDF.FrontierDiscovery.DifferentiallyPrivateForgivingDeterrenceFrontier
