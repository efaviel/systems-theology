import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.Foundations.CoalitionRigidity
import DDF.Foundations.ProbabilityAndBayesianInference
import Mathlib

/-!
# Verification signals in a program Prisoner's Dilemma

The players submit source before the random audit. A conditional program cooperates
exactly on a positive certificate. The true and false acceptance rates describe
single inspections. They leave the dependence between the two inspections open.
The analysis starts with the two designated programs and then allows deviations
to any Boolean action table on the three verifier outputs.
-/

namespace DDF.FrontierDiscovery.OpenSourceGameTheoryPartialTransparency

noncomputable section

abbrev Rate := Set.Icc (0 : ℝ) 1

structure Dilemma where
  T : ℝ
  R : ℝ
  P : ℝ
  S : ℝ
  temptation : R < T
  reward : P < R
  punishment : S < P

def Dilemma.toShared (g : Dilemma) : DDF.Foundations.CoalitionRigidity.Dilemma ℝ :=
  ⟨g.T, g.R, g.P, g.S, g.temptation, g.reward, g.punishment⟩

inductive Signal where
  | VerifiedCoop | VerifiedDefect | Unknown
  deriving DecidableEq

instance : Fintype Signal where
  elems := {.VerifiedCoop, .VerifiedDefect, .Unknown}
  complete s := by cases s <;> simp

abbrev Action := DDF.Foundations.CoalitionRigidity.StageAction

@[match_pattern] abbrev Action.cooperate : Action :=
  DDF.Foundations.CoalitionRigidity.StageAction.cooperate

@[match_pattern] abbrev Action.defect : Action :=
  DDF.Foundations.CoalitionRigidity.StageAction.defect

inductive Program where
  | conditional | alwaysDefect
  deriving DecidableEq

open Signal Program
open DDF.Foundations.CoalitionRigidity.StageAction (cooperate defect)

def Program.run : Program → Signal → Action
  | conditional, VerifiedCoop => cooperate
  | _, _ => defect

def Dilemma.stage (g : Dilemma) (a b : Action) : ℝ :=
  g.toShared.payoff a b

/-- The free coordinate of a pair of Bernoulli acceptances with equal marginals.
The fields are exactly nonnegativity of the four atomic masses. -/
structure Coupling (q : Rate) where
  both : ℝ
  both_nonneg : 0 ≤ both
  both_le : both ≤ q.val
  neither_nonneg : 0 ≤ 1 - 2 * q.val + both

def shared (q : Rate) : Coupling q :=
  ⟨q.val, q.property.1, le_rfl, by linarith [q.property.2]⟩

def independent (q : Rate) : Coupling q :=
  ⟨q.val ^ 2, sq_nonneg _, by nlinarith [mul_nonneg q.property.1 (sub_nonneg.mpr q.property.2)],
    by nlinarith [sq_nonneg (1 - q.val)]⟩

def leastOverlap (q : Rate) : Coupling q where
  both := max 0 (2 * q.val - 1)
  both_nonneg := le_max_left _ _
  both_le := max_le q.property.1 (by linarith [q.property.2])
  neither_nonneg := by linarith [le_max_right (0 : ℝ) (2 * q.val - 1)]

theorem feasible_overlap_iff (q : Rate) (j : ℝ) :
    (∃ c : Coupling q, c.both = j) ↔ max 0 (2 * q.val - 1) ≤ j ∧ j ≤ q.val := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨max_le c.both_nonneg (by linarith [c.neither_nonneg]), c.both_le⟩
  · rintro ⟨hl, hu⟩
    exact ⟨⟨j, (le_max_left _ _).trans hl, hu,
      by linarith [(le_max_right (0 : ℝ) (2 * q.val - 1)).trans hl]⟩, rfl⟩

/-- A missed positive certificate yields a timeout. The negative-source channel
returns a negative certificate unless it makes a false positive. -/
def readOne (q η : Rate) (src : Program) (f : Signal → ℝ) : ℝ :=
  match src with
  | conditional => q.val * f VerifiedCoop + (1 - q.val) * f Unknown
  | alwaysDefect => η.val * f VerifiedCoop + (1 - η.val) * f VerifiedDefect

/-- The first signal describes the second source. Outside conditional self-play
the two reads use independent randomness. -/
def observe {q : Rate} (η : Rate) (c : Coupling q) (a b : Program)
    (f : Signal → Signal → ℝ) : ℝ :=
  match a, b with
  | conditional, conditional =>
      c.both * f VerifiedCoop VerifiedCoop +
      (q.val - c.both) * (f VerifiedCoop Unknown + f Unknown VerifiedCoop) +
      (1 - 2 * q.val + c.both) * f Unknown Unknown
  | _, _ => readOne q η b fun s => readOne q η a (f s)

theorem observe_left {q : Rate} (η : Rate) (c : Coupling q) (a b : Program)
    (f : Signal → ℝ) :
    observe η c a b (fun s _ => f s) = readOne q η b f := by
  cases a <;> cases b <;> unfold observe readOne <;> ring

theorem observe_swap {q : Rate} (η : Rate) (c : Coupling q) (a b : Program)
    (f : Signal → Signal → ℝ) :
    observe η c a b f = observe η c b a (fun t s => f s t) := by
  cases a <;> cases b <;> unfold observe readOne <;> ring

theorem observe_one {q : Rate} (η : Rate) (c : Coupling q) (a b : Program) :
    observe η c a b (fun _ _ => 1) = 1 := by
  rw [observe_left]
  cases b <;> unfold readOne <;> ring

theorem readOne_mono (q η : Rate) (src : Program) {f h : Signal → ℝ}
    (le : ∀ s, f s ≤ h s) : readOne q η src f ≤ readOne q η src h := by
  cases src <;> apply add_le_add <;> apply mul_le_mul_of_nonneg_left (le _)
  · exact q.property.1
  · exact sub_nonneg.mpr q.property.2
  · exact η.property.1
  · exact sub_nonneg.mpr η.property.2

theorem observe_mono {q : Rate} (η : Rate) (c : Coupling q) (a b : Program)
    {f h : Signal → Signal → ℝ} (le : ∀ s t, f s t ≤ h s t) :
    observe η c a b f ≤ observe η c a b h := by
  cases a <;> cases b
  · apply add_le_add
    · exact add_le_add (mul_le_mul_of_nonneg_left (le _ _) c.both_nonneg)
        (mul_le_mul_of_nonneg_left (add_le_add (le _ _) (le _ _)) (sub_nonneg.mpr c.both_le))
    · exact mul_le_mul_of_nonneg_left (le _ _) c.neither_nonneg
  all_goals
    unfold observe
    apply readOne_mono
    intro s
    exact readOne_mono q η _ (le s)

/-- Expected utility is the integral of the stage payoff after executing both sources. -/
def utility (g : Dilemma) {q : Rate} (η : Rate) (c : Coupling q) (a b : Program) : ℝ :=
  observe η c a b fun s t => g.stage (a.run s) (b.run t)

def mutualMass {q : Rate} (η : Rate) (c : Coupling q) (a b : Program) : ℝ :=
  observe η c a b fun s t => if a.run s = cooperate ∧ b.run t = cooperate then 1 else 0

theorem mutual_mass_self {q : Rate} (η : Rate) (c : Coupling q) :
    mutualMass η c conditional conditional = c.both := by
  simp [mutualMass, observe, Program.run]

/-- With aligned audit outcomes, mismatch payoffs drop out of self-play. -/
theorem shared_mutual_certain_iff (q η : Rate) :
    mutualMass η (shared q) conditional conditional = 1 ↔ q.val = 1 := by
  rw [mutual_mass_self]
  simp [shared]

def margin (g : Dilemma) (q η j : ℝ) : ℝ :=
  q * (g.T + g.S - 2 * g.P) + j * (g.R + g.P - g.T - g.S) - η * (g.T - g.P)

theorem self_gain (g : Dilemma) {q : Rate} (η : Rate) (c : Coupling q) :
    utility g η c conditional conditional - utility g η c alwaysDefect conditional =
      margin g q.val η.val c.both := by
  unfold utility observe readOne Program.run Dilemma.stage margin
  simp only [DDF.Foundations.CoalitionRigidity.Dilemma.payoff_cooperate_cooperate,
    DDF.Foundations.CoalitionRigidity.Dilemma.payoff_cooperate_defect,
    DDF.Foundations.CoalitionRigidity.Dilemma.payoff_defect_cooperate,
    DDF.Foundations.CoalitionRigidity.Dilemma.payoff_defect_defect, Dilemma.toShared]
  ring

theorem against_defector (g : Dilemma) {q : Rate} (η : Rate) (c : Coupling q) :
    utility g η c alwaysDefect alwaysDefect - utility g η c conditional alwaysDefect =
      η.val * (g.P - g.S) := by
  unfold utility observe readOne Program.run Dilemma.stage
  simp only [DDF.Foundations.CoalitionRigidity.Dilemma.payoff_cooperate_cooperate,
    DDF.Foundations.CoalitionRigidity.Dilemma.payoff_cooperate_defect,
    DDF.Foundations.CoalitionRigidity.Dilemma.payoff_defect_cooperate,
    DDF.Foundations.CoalitionRigidity.Dilemma.payoff_defect_defect, Dilemma.toShared]
  ring

/-- In a symmetric game each participant uses the own-first payoff. The same
unilateral comparison therefore covers both players at a symmetric profile. -/
def StrictSelf {α : Type*} (u : α → α → ℝ) (a : α) : Prop :=
  ∀ b, b ≠ a → u b a < u a a

def NashSelf {α : Type*} (u : α → α → ℝ) (a : α) : Prop :=
  ∀ b, u b a ≤ u a a

abbrev Dominates (u : Program → Program → ℝ) (a : Program) : Prop :=
  DDF.Foundations.AgencyChoiceAndIncentives.StrictDominance u a

theorem strict_conditional_iff (u : Program → Program → ℝ) :
    StrictSelf u conditional ↔ u alwaysDefect conditional < u conditional conditional := by
  constructor
  · exact fun h => h alwaysDefect (by decide)
  · intro h b hb
    cases b with
    | conditional => exact (hb rfl).elim
    | alwaysDefect => exact h

theorem strict_self_iff_margin (g : Dilemma) {q : Rate} (η : Rate) (c : Coupling q) :
    StrictSelf (utility g η c) conditional ↔ 0 < margin g q.val η.val c.both := by
  rw [strict_conditional_iff, ← self_gain, sub_pos]

theorem nash_self_iff_margin (g : Dilemma) {q : Rate} (η : Rate) (c : Coupling q) :
    NashSelf (utility g η c) conditional ↔ 0 ≤ margin g q.val η.val c.both := by
  rw [← self_gain]
  constructor
  · exact fun h => sub_nonneg.mpr (h alwaysDefect)
  · intro h b
    cases b with
    | conditional => exact le_rfl
    | alwaysDefect => exact sub_nonneg.mp h

theorem dominance_iff_margin (g : Dilemma) {q : Rate} (η : Rate) (c : Coupling q) :
    Dominates (utility g η c) alwaysDefect ↔
      margin g q.val η.val c.both < 0 ∧ 0 < η.val := by
  have hs := self_gain g η c
  have hd := against_defector g η c
  have hp := sub_pos.mpr g.punishment
  constructor
  · intro h
    have hx := h conditional conditional (by decide)
    have hy := h alwaysDefect conditional (by decide)
    exact ⟨by linarith, by
      by_contra! hn
      linarith [mul_nonpos_of_nonpos_of_nonneg hn hp.le]⟩
  · rintro ⟨hm, he⟩ b a ha
    cases a with
    | alwaysDefect => exact (ha rfl).elim
    | conditional =>
      cases b with
      | conditional => linarith
      | alwaysDefect => linarith [mul_pos he hp]

def qCrit (g : Dilemma) (η : ℝ) : ℝ :=
  η * (g.T - g.P) / (g.R - g.P)

theorem shared_margin (g : Dilemma) (q η : Rate) :
    margin g q.val η.val (shared q).both = (q.val - qCrit g η.val) * (g.R - g.P) := by
  unfold margin shared qCrit
  field_simp [ne_of_gt (sub_pos.mpr g.reward)]
  ring

/-- The complete phase diagram for a common audit. When the threshold exceeds
one, defection strictly dominates at every feasible true acceptance rate. -/
theorem partial_transparency_threshold_iff (g : Dilemma) (q η : Rate) :
    (StrictSelf (utility g η (shared q)) conditional ↔ qCrit g η.val < q.val) ∧
    (NashSelf (utility g η (shared q)) conditional ↔ qCrit g η.val ≤ q.val) ∧
    (Dominates (utility g η (shared q)) alwaysDefect ↔ q.val < qCrit g η.val) := by
  have hr := sub_pos.mpr g.reward
  rw [strict_self_iff_margin, nash_self_iff_margin, dominance_iff_margin, shared_margin]
  refine ⟨by simp [hr], by simp [hr], ?_⟩
  constructor
  · rintro ⟨h, _⟩
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr hn) hr.le)) h
  · intro h
    refine ⟨mul_neg_of_neg_of_pos (sub_neg.mpr h) hr, ?_⟩
    by_contra! hn
    have hz : η.val = 0 := le_antisymm hn η.property.1
    simp [qCrit, hz, not_lt_of_ge q.property.1] at h

theorem equality_boundary (g : Dilemma) (q η : Rate) (h : q.val = qCrit g η.val) :
    NashSelf (utility g η (shared q)) conditional ∧
    ¬ StrictSelf (utility g η (shared q)) conditional ∧
    utility g η (shared q) conditional conditional = utility g η (shared q) alwaysDefect conditional := by
  obtain ⟨hs, hw, _⟩ := partial_transparency_threshold_iff g q η
  refine ⟨hw.mpr h.ge, fun hn => (hs.mp hn).ne h.symm, ?_⟩
  have he := self_gain g η (shared q)
  rw [shared_margin, h, sub_self, zero_mul] at he
  linarith

theorem feasible_strict_iff (g : Dilemma) (η : Rate) :
    (∃ q : Rate, StrictSelf (utility g η (shared q)) conditional) ↔
      η.val < (g.R - g.P) / (g.T - g.P) := by
  have hr := sub_pos.mpr g.reward
  have ht : 0 < g.T - g.P := sub_pos.mpr g.toShared.hPT
  rw [lt_div_iff₀ ht]
  constructor
  · rintro ⟨q, h⟩
    have hcut := ((partial_transparency_threshold_iff g q η).1.mp h).trans_le q.property.2
    simpa [qCrit, div_lt_iff₀ hr] using hcut
  · intro h
    let one : Rate := ⟨1, by constructor <;> norm_num⟩
    refine ⟨one, (partial_transparency_threshold_iff g one η).1.mpr ?_⟩
    simpa [one, qCrit, div_lt_iff₀ hr] using h

/-! ## Dependence between inspections -/

/-- An adversary who controls only signal dependence needs one of the two
extreme overlaps. Both are actual signal laws, including at the degenerate rates. -/
theorem strict_for_every_coupling_iff (g : Dilemma) (q η : Rate) :
    (∀ c : Coupling q, StrictSelf (utility g η c) conditional) ↔
      0 < min (margin g q.val η.val (max 0 (2 * q.val - 1)))
        (margin g q.val η.val q.val) := by
  constructor
  · intro h
    exact lt_min ((strict_self_iff_margin g η _).mp (h (leastOverlap q)))
      ((strict_self_iff_margin g η _).mp (h (shared q)))
  · intro h c
    apply (strict_self_iff_margin g η c).mpr
    obtain ⟨hl, hu⟩ := lt_min_iff.mp h
    obtain ⟨hlo, hhi⟩ := (feasible_overlap_iff q c.both).mp ⟨c, rfl⟩
    by_cases hs : 0 ≤ g.R + g.P - g.T - g.S
    · unfold margin at hl ⊢
      linarith only [hl, mul_le_mul_of_nonneg_right hlo hs]
    · unfold margin at hu ⊢
      linarith only [hu, mul_le_mul_of_nonpos_right hhi (le_of_not_ge hs)]

/-- A single coupling supports strict cooperation exactly when the better of
the two attainable endpoint margins is positive. -/
theorem strict_for_some_coupling_iff (g : Dilemma) (q η : Rate) :
    (∃ c : Coupling q, StrictSelf (utility g η c) conditional) ↔
      0 < max (margin g q.val η.val (max 0 (2 * q.val - 1)))
        (margin g q.val η.val q.val) := by
  constructor
  · rintro ⟨c, hc⟩
    have hm := (strict_self_iff_margin g η c).mp hc
    obtain ⟨hlo, hhi⟩ := (feasible_overlap_iff q c.both).mp ⟨c, rfl⟩
    apply lt_max_iff.mpr
    by_cases hs : 0 ≤ g.R + g.P - g.T - g.S
    · right
      unfold margin at hm ⊢
      linarith only [hm, mul_le_mul_of_nonneg_right hhi hs]
    · left
      unfold margin at hm ⊢
      linarith only [hm, mul_le_mul_of_nonpos_right hlo (le_of_not_ge hs)]
  · intro h
    rcases lt_max_iff.mp h with hl | hu
    · exact ⟨leastOverlap q, (strict_self_iff_margin g η _).mpr hl⟩
    · exact ⟨shared q, (strict_self_iff_margin g η _).mpr hu⟩

/-- For independent reads the expected incentive is a quadratic in accuracy.
The ordering of the four stage payoffs permits either sign of curvature. -/
theorem independent_strict_iff (g : Dilemma) (q η : Rate) :
    StrictSelf (utility g η (independent q)) conditional ↔
      η.val * (g.T - g.P) < q.val * (g.T + g.S - 2 * g.P) +
        q.val ^ 2 * (g.R + g.P - g.T - g.S) := by
  rw [strict_self_iff_margin]
  exact sub_pos

/-- Under the stated ordinal dilemma assumptions, increasing recognition from
two thirds to certainty can destroy a strict equilibrium with independent reads.
At the intermediate rate changing only dependence also reverses the comparison. -/
theorem independence_reversal :
    ∃ (g : Dilemma) (q η : Rate), q.val = 2 / 3 ∧ η.val = 1 / 4 ∧
      StrictSelf (utility g η (independent q)) conditional ∧
      Dominates (utility g η (shared q)) alwaysDefect ∧
      ∀ r : Rate, r.val = 1 → Dominates (utility g η (independent r)) alwaysDefect := by
  let g : Dilemma := ⟨10, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
  let q : Rate := ⟨2 / 3, by constructor <;> norm_num⟩
  let η : Rate := ⟨1 / 4, by constructor <;> norm_num⟩
  refine ⟨g, q, η, rfl, rfl, ?_, ?_, ?_⟩
  · rw [independent_strict_iff]
    norm_num [g, q, η]
  · rw [dominance_iff_margin]
    norm_num [g, q, η, shared, margin]
  · intro r hr
    rw [dominance_iff_margin]
    norm_num [g, η, independent, margin, hr]

/-- Loss per unit of disagreement in the worst coupling. -/
def disagreementCost (g : Dilemma) : ℝ := max 0 (g.R + g.P - g.T - g.S)

/-- The robust cutoff has two branches because the least possible overlap
changes slope at one half. Equality in the branch test uses the second formula,
which also covers a zero slope throughout the lower half. -/
def robustQCrit (g : Dilemma) (η : ℝ) : ℝ :=
  let a := g.R - g.P
  let b := η * (g.T - g.P)
  let d := disagreementCost g
  if 2 * b < a - d then b / (a - d) else (b + d) / (a + d)

private theorem endpoint_envelope (a k b x : ℝ) (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    min (x * a + (max 0 (2 * x - 1) - x) * k - b) (x * a - b) =
      max (x * (a - max 0 k) - b) (x * (a + max 0 k) - max 0 k - b) := by
  have hlo : max 0 (2 * x - 1) ≤ x := max_le hx (by linarith)
  by_cases hk : k ≤ 0
  · rw [max_eq_left hk, min_eq_right (by
      linarith only [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlo) hk])]
    simp
  · have hk' := le_of_not_ge hk
    rw [max_eq_right hk', min_eq_left (by
      linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlo) hk'])]
    rcases le_total (2 * x - 1) 0 with hl | hu
    · rw [max_eq_left hl, max_eq_left (by
        nlinarith only [mul_nonpos_of_nonpos_of_nonneg hl hk'])]
      ring
    · rw [max_eq_right hu, max_eq_right (by nlinarith only [mul_nonneg hu hk'])]
      ring

private theorem envelope_cut_iff (a d b x : ℝ) (ha : 0 < a) (hd : 0 ≤ d)
    (hb : 0 ≤ b) (hx : 0 ≤ x) :
    0 < max (x * (a - d) - b) (x * (a + d) - d - b) ↔
      (if 2 * b < a - d then b / (a - d) else (b + d) / (a + d)) < x := by
  rw [lt_max_iff]
  by_cases h : 2 * b < a - d
  · have hpos : 0 < a - d := by linarith
    simp only [h, ↓reduceIte, div_lt_iff₀ hpos]
    constructor
    · rintro (hl | hu)
      · linarith
      · rcases le_or_gt (2 * x - 1) 0 with hleft | hright
        · nlinarith only [hu, mul_nonpos_of_nonpos_of_nonneg hleft hd]
        · nlinarith only [h, mul_pos hright hpos]
    · intro hl
      exact Or.inl (by linarith)
  · simp only [h, ↓reduceIte, div_lt_iff₀ (show 0 < a + d by linarith)]
    constructor
    · rintro (hl | hu)
      · rcases le_or_gt (2 * x - 1) 0 with hleft | hright
        · by_cases hs : 0 ≤ a - d
          · nlinarith only [hl, le_of_not_gt h, mul_nonpos_of_nonpos_of_nonneg hleft hs]
          · nlinarith only [hl, hb, mul_nonpos_of_nonneg_of_nonpos hx (le_of_not_ge hs)]
        · nlinarith only [hl, mul_nonneg hright.le hd]
      · linarith
    · intro hu
      exact Or.inr (by linarith)

/-- Exact dependence-robust transparency threshold for every ordered dilemma.
Failure has an attaining witness among the two extreme verification channels. -/
theorem robust_partial_transparency_threshold_iff (g : Dilemma) (q η : Rate) :
    (∀ c : Coupling q, StrictSelf (utility g η c) conditional) ↔ robustQCrit g η.val < q.val := by
  rw [strict_for_every_coupling_iff]
  have rewriteMargin (j : ℝ) : margin g q.val η.val j =
      q.val * (g.R - g.P) + (j - q.val) * (g.R + g.P - g.T - g.S) - η.val * (g.T - g.P) := by
    unfold margin
    ring
  simp only [rewriteMargin, sub_self, zero_mul, add_zero]
  rw [endpoint_envelope _ _ _ _ q.property.1 q.property.2]
  exact envelope_cut_iff _ _ _ _ (sub_pos.mpr g.reward) (le_max_left _ _)
    (mul_nonneg η.property.1 (sub_nonneg.mpr (g.toShared.hPT : g.P < g.T).le)) q.property.1

/-! ## Deviations to arbitrary signal policies -/

abbrev Table := Signal → Action

/-- The verifier recognizes the designated conditional truth table. Every other
table has the same false acceptance channel. This models source identification
in a finite language where a program is its three table entries. -/
def classify (a : Table) : Program :=
  if a = conditional.run then conditional else alwaysDefect

theorem defector_distinct : alwaysDefect.run ≠ conditional.run := by
  intro h
  have he := congrFun h VerifiedCoop
  contradiction

@[simp] theorem classify_run (a : Program) : classify a.run = a := by
  cases a <;> simp [classify, defector_distinct]

def tableUtility (g : Dilemma) {q : Rate} (η : Rate) (c : Coupling q) (a b : Table) : ℝ :=
  observe η c (classify a) (classify b) fun s t => g.stage (a s) (b t)

@[simp] theorem tableUtility_run (g : Dilemma) {q : Rate} (η : Rate) (c : Coupling q)
    (a b : Program) : tableUtility g η c a.run b.run = utility g η c a b := by
  simp [tableUtility, utility]

/-- Switching every response of an unrecognized table to defection preserves the
opponent's signal law and can only improve the deviator's stage payoff. -/
theorem best_table_deviation (g : Dilemma) {q : Rate} (η : Rate) (c : Coupling q)
    {a : Table} (ha : a ≠ conditional.run) :
    tableUtility g η c a conditional.run ≤ utility g η c alwaysDefect conditional := by
  unfold tableUtility
  rw [classify_run, show classify a = alwaysDefect by simp [classify, ha]]
  unfold utility
  apply observe_mono
  intro s t
  change g.toShared.payoff (a s) (conditional.run t) ≤
    g.toShared.payoff defect (conditional.run t)
  cases a s with
  | cooperate => exact (g.toShared.defect_strictly_dominates (conditional.run t)).le
  | defect => exact le_rfl

theorem strict_all_tables_iff (g : Dilemma) {q : Rate} (η : Rate) (c : Coupling q) :
    StrictSelf (tableUtility g η c) conditional.run ↔ 0 < margin g q.val η.val c.both := by
  rw [← strict_self_iff_margin]
  constructor
  · intro ht a ha
    cases a with
    | conditional => exact (ha rfl).elim
    | alwaysDefect => simpa using ht alwaysDefect.run defector_distinct
  · intro h a ha
    rw [tableUtility_run]
    exact (best_table_deviation g η c ha).trans_lt (h alwaysDefect (by decide))

theorem nash_all_tables_iff (g : Dilemma) {q : Rate} (η : Rate) (c : Coupling q) :
    NashSelf (tableUtility g η c) conditional.run ↔ 0 ≤ margin g q.val η.val c.both := by
  rw [← nash_self_iff_margin]
  constructor
  · intro h a
    simpa using h a.run
  · intro h a
    by_cases ha : a = conditional.run
    · subst a
      exact le_rfl
    · rw [tableUtility_run]
      exact (best_table_deviation g η c ha).trans (h alwaysDefect)

/-- Dominance in the two-source menu need not survive expansion of the opponent
menu. The witness cooperates on a timeout but defects on a negative certificate. -/
theorem dominance_menu_counterexample :
    ∃ (g : Dilemma) (q η : Rate), Dominates (utility g η (shared q)) alwaysDefect ∧
      ∃ b : Table, tableUtility g η (shared q) alwaysDefect.run b <
        tableUtility g η (shared q) conditional.run b := by
  let g : Dilemma := ⟨4, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
  let p : Rate := ⟨1 / 4, by constructor <;> norm_num⟩
  let b : Table := fun s => if s = VerifiedDefect then defect else cooperate
  have hb : b ≠ conditional.run := by
    intro eq
    have he := congrFun eq Unknown
    contradiction
  refine ⟨g, p, p, (partial_transparency_threshold_iff g p p).2.2.mpr ?_, b, ?_⟩
  · norm_num [qCrit, g, p]
  · unfold tableUtility
    rw [classify_run, classify_run, show classify b = alwaysDefect by simp [classify, hb]]
    norm_num [observe, readOne, Program.run, Dilemma.stage, Dilemma.toShared, b, p, g]

/-! ## A verifier with a finite inspection budget -/

/-- A positive probe short-circuits. Exhaustion returns the source channel's
fallback signal. A tape of length n permits at most n probe inspections. -/
def scanTape (fallback : Signal) : List Bool → Signal
  | [] => fallback
  | true :: _ => VerifiedCoop
  | false :: tail => scanTape fallback tail

/-- Product Bernoulli expectation on tapes of exactly n independent probes. -/
def tapeAverage (p : Rate) : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n + 1, f => p.val * tapeAverage p n (fun xs => f (true :: xs)) +
      (1 - p.val) * tapeAverage p n (fun xs => f (false :: xs))

theorem tapeAverage_const (p : Rate) (x : ℝ) (n : ℕ) :
    tapeAverage p n (fun _ => x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tapeAverage, ih]; ring

def hitRate (p : Rate) (n : ℕ) : Rate :=
  ⟨1 - (1 - p.val) ^ n, sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p.property.2)
    (by linarith [p.property.1]) : (1 - p.val) ^ n ≤ 1),
    by linarith [pow_nonneg (sub_nonneg.mpr p.property.2) n]⟩

theorem scan_law (p : Rate) (n : ℕ) (fallback : Signal) (f : Signal → ℝ) :
    tapeAverage p n (fun xs => f (scanTape fallback xs)) =
      (hitRate p n).val * f VerifiedCoop + (1 - (hitRate p n).val) * f fallback := by
  induction n with
  | zero => simp [tapeAverage, scanTape, hitRate]
  | succ n ih =>
    simp only [tapeAverage, scanTape, tapeAverage_const, ih]
    simp only [hitRate, pow_succ]
    ring

theorem bounded_source_law (p f : Rate) (n : ℕ) (src : Program) (v : Signal → ℝ) :
    readOne (hitRate p n) (hitRate f n) src v =
      match src with
      | conditional => tapeAverage p n (fun xs => v (scanTape Unknown xs))
      | alwaysDefect => tapeAverage f n (fun xs => v (scanTape VerifiedDefect xs)) := by
  cases src <;> simp [readOne, scan_law]

/-- With a fixed positive false-hit probability per probe, any sufficiently
large budget makes defection strictly dominant even with perfect true acceptance. -/
theorem excessive_budget_dominance (g : Dilemma) (f : Rate) (hf : 0 < f.val) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ q : Rate,
      Dominates (utility g (hitRate f n) (shared q)) alwaysDefect := by
  have ht : 0 < g.T - g.P := sub_pos.mpr g.toShared.hPT
  have hr := sub_pos.mpr g.reward
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr g.temptation) ht)
    (show 1 - f.val < 1 by linarith)
  refine ⟨N, fun n hn q => (partial_transparency_threshold_iff g q _).2.2.mpr ?_⟩
  have hpow := (pow_le_pow_of_le_one (sub_nonneg.mpr f.property.2)
    (show 1 - f.val ≤ 1 by linarith) hn).trans_lt hN
  rw [lt_div_iff₀ ht] at hpow
  apply lt_of_le_of_lt q.property.2
  unfold qCrit hitRate
  apply (lt_div_iff₀ hr).mpr
  linarith

/-- The same detector supports cooperation at one probe and loses it at four.
The one-probe false acceptance rate also gives an interior break-even accuracy. -/
theorem finite_budget_reversal :
    ∃ (g : Dilemma) (p f q : Rate),
      StrictSelf (utility g (hitRate f 1) (shared (hitRate p 1))) conditional ∧
      Dominates (utility g (hitRate f 4) (shared (hitRate p 4))) alwaysDefect ∧
      0 < q.val ∧ q.val < 1 ∧ q.val = qCrit g f.val := by
  let g : Dilemma := ⟨4, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
  let p : Rate := ⟨1 / 2, by constructor <;> norm_num⟩
  let f : Rate := ⟨1 / 4, by constructor <;> norm_num⟩
  let q : Rate := ⟨3 / 8, by constructor <;> norm_num⟩
  refine ⟨g, p, f, q, (partial_transparency_threshold_iff g _ _).1.mpr ?_,
    (partial_transparency_threshold_iff g _ _).2.2.mpr ?_, ?_⟩ <;>
    norm_num [qCrit, hitRate, g, p, f, q]

/-! ## Third-party welfare and a compensating transfer -/

/-- On a joint cooperative act the outsider loses `harm` and receives one fee
from each insider. Negative harm represents a beneficial external effect. -/
def outsider {q : Rate} (η : Rate) (c : Coupling q) (w harm fee : ℝ) (a b : Program) : ℝ :=
  w + mutualMass η c a b * (2 * fee - harm)

def afterFee (g : Dilemma) {q : Rate} (η : Rate) (c : Coupling q) (fee : ℝ)
    (a b : Program) : ℝ :=
  utility g η c a b - fee * mutualMass η c a b

theorem defector_mutual_mass {q : Rate} (η : Rate) (c : Coupling q) (b : Program) :
    mutualMass η c alwaysDefect b = 0 := by
  cases b <;> simp [mutualMass, observe, readOne, Program.run]

theorem insider_gain (g : Dilemma) (q η : Rate) :
    utility g η (shared q) conditional conditional - utility g η (shared q) alwaysDefect alwaysDefect =
      q.val * (g.R - g.P) := by
  unfold utility shared observe readOne Program.run Dilemma.stage
  simp only [DDF.Foundations.CoalitionRigidity.Dilemma.payoff_cooperate_cooperate,
    DDF.Foundations.CoalitionRigidity.Dilemma.payoff_cooperate_defect,
    DDF.Foundations.CoalitionRigidity.Dilemma.payoff_defect_cooperate,
    DDF.Foundations.CoalitionRigidity.Dilemma.payoff_defect_defect, Dilemma.toShared]
  ring

/-- Holding both insiders' entire game fixed, either sign and any magnitude of
outsider impact can accompany the same strictly profitable equilibrium. -/
theorem collusion_coordination_separation (g : Dilemma) (q η : Rate)
    (h : qCrit g η.val < q.val) (w H : ℝ) (hH : 0 < H) :
    StrictSelf (tableUtility g η (shared q)) conditional.run ∧
    utility g η (shared q) alwaysDefect alwaysDefect < utility g η (shared q) conditional conditional ∧
    ∃ scale : ℝ, 0 < scale ∧
      outsider η (shared q) w scale 0 alwaysDefect alwaysDefect = w ∧
      outsider η (shared q) w (-scale) 0 conditional conditional = w + H ∧
      outsider η (shared q) w scale 0 conditional conditional = w - H := by
  have hr := sub_pos.mpr g.reward
  have hc : 0 ≤ qCrit g η.val := div_nonneg
    (mul_nonneg η.property.1 (sub_nonneg.mpr (g.toShared.hPT : g.P < g.T).le)) hr.le
  have hq := hc.trans_lt h
  refine ⟨(strict_all_tables_iff g η _).mpr ((strict_self_iff_margin g η _).mp
    ((partial_transparency_threshold_iff g q η).1.mpr h)), ?_, H / q.val, div_pos hH hq, ?_, ?_, ?_⟩
  · apply sub_pos.mp
    rw [insider_gain]
    exact mul_pos hq hr
  · simp [outsider, defector_mutual_mass]
  all_goals simp [outsider, mutual_mass_self, shared, field, sub_eq_add_neg]

/-- A fee on mutual cooperation consumes exactly its probability times the fee
in the incentive budget. A defecting deviator pays zero. -/
theorem strict_after_fee_iff (g : Dilemma) (q η : Rate) (fee : ℝ) :
    StrictSelf (afterFee g η (shared q) fee) conditional ↔
      q.val * fee < margin g q.val η.val (shared q).both := by
  rw [strict_conditional_iff, ← self_gain g η (shared q)]
  simp only [afterFee, mutual_mass_self, defector_mutual_mass, mul_zero, sub_zero, shared]
  constructor <;> intro h <;> linarith

theorem outsider_floor_iff (q η : Rate) (hq : 0 < q.val) (w harm fee : ℝ) :
    w ≤ outsider η (shared q) w harm fee conditional conditional ↔ harm ≤ 2 * fee := by
  simp only [outsider, mutual_mass_self, shared, le_add_iff_nonneg_right]
  simp [hq]

/-- A nonnegative transfer preserving both the outsider's baseline and strict
private incentives exists exactly below twice the pre-transfer deviation margin.
Equal cost sharing at half the harm attains the least feasible fee. -/
theorem safety_floor_financeable_iff (g : Dilemma) (q η : Rate) (hq : 0 < q.val)
    (w harm : ℝ) (hh : 0 ≤ harm) :
    (∃ fee : ℝ, 0 ≤ fee ∧ StrictSelf (afterFee g η (shared q) fee) conditional ∧
      w ≤ outsider η (shared q) w harm fee conditional conditional) ↔
    q.val * harm < 2 * margin g q.val η.val (shared q).both := by
  constructor
  · rintro ⟨fee, _, he, hs⟩
    have hb := (strict_after_fee_iff g q η fee).mp he
    have hf := (outsider_floor_iff q η hq w harm fee).mp hs
    linarith only [hb, mul_le_mul_of_nonneg_left hf hq.le]
  · intro h
    refine ⟨harm / 2, by linarith, (strict_after_fee_iff g q η _).mpr ?_,
      (outsider_floor_iff q η hq w harm _).mpr (by linarith)⟩
    linarith only [h]

/- Check the transitive kernel dependencies of every theorem in this module. -/
open Lean Elab Command in
run_cmd
  let mut count : Nat := 0
  for (name, info) in (← getEnv).constants.map₂.toList do
    if let .thmInfo _ := info then
      for dep in ← collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
          throwError "{name} depends on an unexpected foundation {dep}"
      count := count + 1
  if count == 0 then throwError "No local theorems found"
  logInfo m!"Verified standard foundations for {count} local theorem declarations."

end

end DDF.FrontierDiscovery.OpenSourceGameTheoryPartialTransparency
