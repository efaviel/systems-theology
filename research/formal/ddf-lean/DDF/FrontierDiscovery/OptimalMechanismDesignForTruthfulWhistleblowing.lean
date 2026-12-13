import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Optimal escrow for verified whistleblowing

A risk-neutral insider knows whether abuse occurred. Silence pays zero. Filing
against an actual abuser costs the insider `R` regardless of the verdict. A
confirmation releases the award. A finding of fabrication costs `F`. Failure
to confirm a genuine complaint leaves it unresolved and carries no fine.
The verifier is correct with probability `q` in either state.

Strategies specify a reporting probability at each type. Incentives compare
all such probabilities, conditional on type and in expectation over verification.
There is no prior on types and no convention for breaking indifference.
The design objective is to maximize the smaller payoff loss from reversing
either type's truthful action. A separate result gives the infimal escrow.
-/

namespace DDF.FrontierDiscovery.OptimalMechanismDesignForTruthfulWhistleblowing

noncomputable section

structure Environment where
  q : ℝ
  R : ℝ
  F : ℝ
  informative : 1 / 2 < q
  atMostOne : q ≤ 1
  retaliation_pos : 0 < R
  penalty_pos : 0 < F

variable (e : Environment)

theorem accuracy_pos : 0 < e.q := by linarith [e.informative]

/-- Effective payouts conditional on confirmation. These agree for an independent
escrow. A veto exercised only by implicated leadership can make them differ. -/
structure Awards where
  genuine : ℝ
  mistaken : ℝ

def independent (B : ℝ) : Awards := ⟨B, B⟩

inductive Finding where
  | confirmed | unresolved | fabrication

/-- A mistaken verdict can pay a false reporter or miss genuine abuse. -/
def finding : Bool → Bool → Finding
  | true, true => .confirmed
  | true, false => .unresolved
  | false, true => .fabrication
  | false, false => .confirmed

def settlement (a : Awards) (abuse : Bool) : Finding → ℝ
  | .confirmed => if abuse then a.genuine else a.mistaken
  | .unresolved => 0
  | .fabrication => -e.F

/-- Expected gain from a certain report, relative to silence. -/
def reportGain (a : Awards) (abuse : Bool) : ℝ :=
  e.q * settlement e a abuse (finding abuse true) +
    (1 - e.q) * settlement e a abuse (finding abuse false) -
    (if abuse then e.R else 0)

@[simp] theorem gain_genuine (a : Awards) :
    reportGain e a true = e.q * a.genuine - e.R := by
  simp [reportGain, finding, settlement]

@[simp] theorem gain_mistaken (a : Awards) :
    reportGain e a false = (1 - e.q) * a.mistaken - e.q * e.F := by
  simp [reportGain, finding, settlement]
  ring

abbrev Chance := Set.Icc (0 : ℝ) 1
abbrev Strategy := Bool → Chance

def silence : Chance := ⟨0, le_rfl, zero_le_one⟩
def report : Chance := ⟨1, zero_le_one, le_rfl⟩

theorem report_ne_silence : report ≠ silence := fun h =>
  one_ne_zero (congrArg Subtype.val h)

def rates (clean abuse : Chance) : Strategy
  | false => clean
  | true => abuse

def truthful : Strategy := rates silence report

/-- At each type, all alternative reporting probabilities are available. -/
def BestResponse (gain : ℝ) (p : Chance) : Prop :=
  ∀ alt : Chance, alt.val * gain ≤ p.val * gain

def DSIC (a : Awards) (s : Strategy) : Prop :=
  ∀ θ, BestResponse (reportGain e a θ) (s θ)

def IndividuallyRational (a : Awards) (s : Strategy) : Prop :=
  ∀ θ, 0 ≤ (s θ).val * reportGain e a θ

def Equilibrium (a : Awards) (s : Strategy) : Prop :=
  DSIC e a s ∧ IndividuallyRational e a s

def UniqueTruthful (a : Awards) : Prop :=
  Equilibrium e a truthful ∧ ∀ s, Equilibrium e a s → s = truthful

theorem equilibrium_iff_dsic (a : Awards) (s : Strategy) :
    Equilibrium e a s ↔ DSIC e a s := by
  refine ⟨And.left, fun h => ⟨h, fun θ => ?_⟩⟩
  simpa [silence] using h θ silence

/-- At zero gain the entire probability interval consists of best responses. -/
theorem bestResponse_iff (g : ℝ) (p : Chance) :
    BestResponse g p ↔ (0 < g → p = report) ∧ (g < 0 → p = silence) := by
  constructor
  · intro h
    constructor
    · intro hg
      apply Subtype.ext
      have hr : 1 * g ≤ p.val * g := h report
      exact le_antisymm p.property.2 ((mul_le_mul_iff_left₀ hg).mp hr)
    · intro hg
      apply Subtype.ext
      have hs : 0 * g ≤ p.val * g := h silence
      have hp : p.val ≤ 0 := by
        by_contra! hp
        linarith [mul_neg_of_pos_of_neg hp hg]
      exact le_antisymm hp p.property.1
  · rintro ⟨up, down⟩ alt
    rcases lt_trichotomy g 0 with hg | hg | hg
    · rw [down hg]
      exact mul_le_mul_of_nonpos_right alt.property.1 hg.le
    · simp [hg]
    · rw [up hg]
      exact mul_le_mul_of_nonneg_right alt.property.2 hg.le

@[simp] theorem silence_best_iff (g : ℝ) : BestResponse g silence ↔ g ≤ 0 := by
  simp [bestResponse_iff, Ne.symm report_ne_silence, not_lt]

@[simp] theorem report_best_iff (g : ℝ) : BestResponse g report ↔ 0 ≤ g := by
  simp [bestResponse_iff, report_ne_silence, not_lt]

theorem equilibrium_rates_iff (a : Awards) (p t : Chance) :
    Equilibrium e a (rates p t) ↔
      BestResponse (reportGain e a false) p ∧ BestResponse (reportGain e a true) t := by
  rw [equilibrium_iff_dsic]
  exact ⟨fun h => ⟨h false, h true⟩, fun ⟨hc, ha⟩ θ => by cases θ <;> assumption⟩

theorem weak_truthful_iff (a : Awards) :
    Equilibrium e a truthful ↔
      e.R ≤ e.q * a.genuine ∧ (1 - e.q) * a.mistaken ≤ e.q * e.F := by
  simp [truthful, equilibrium_rates_iff, sub_nonneg, and_comm]

/-- This is the precise strategic meaning of a weak coverage bound and strict
false-report deterrence. All optimal strategies stay silent in the clean state. -/
theorem truthful_and_no_false_reports_iff (a : Awards) :
    (Equilibrium e a truthful ∧ ∀ s, Equilibrium e a s → s false = silence) ↔
      e.R ≤ e.q * a.genuine ∧ (1 - e.q) * a.mistaken < e.q * e.F := by
  constructor
  · rintro ⟨ht, clean⟩
    obtain ⟨hr, hf⟩ := (weak_truthful_iff e a).mp ht
    refine ⟨hr, lt_of_le_of_ne hf fun tie => ?_⟩
    apply report_ne_silence
    apply clean (rates report report)
    simp [equilibrium_rates_iff, tie, sub_nonneg.mpr hr]
  · rintro ⟨hr, hf⟩
    refine ⟨(weak_truthful_iff e a).mpr ⟨hr, hf.le⟩, fun s hs => ?_⟩
    apply ((bestResponse_iff _ _).mp (hs.1 false)).2
    simpa using sub_neg.mpr hf

theorem unique_truthful_awards_iff (a : Awards) :
    UniqueTruthful e a ↔
      e.R < e.q * a.genuine ∧ (1 - e.q) * a.mistaken < e.q * e.F := by
  constructor
  · rintro ⟨ht, uniq⟩
    have clean := (truthful_and_no_false_reports_iff e a).mp
      ⟨ht, fun s hs => congrFun (uniq s hs) false⟩
    refine ⟨lt_of_le_of_ne clean.1 fun tie => ?_, clean.2⟩
    have pooling : Equilibrium e a (rates silence silence) := by
      simp [equilibrium_rates_iff, ← tie, sub_nonpos.mpr clean.2.le]
    exact report_ne_silence (congrFun (uniq _ pooling) true).symm
  · rintro ⟨hr, hf⟩
    refine ⟨(weak_truthful_iff e a).mpr ⟨hr.le, hf.le⟩, fun s hs => ?_⟩
    funext θ
    cases θ with
    | false =>
      apply ((bestResponse_iff _ _).mp (hs.1 false)).2
      simpa using sub_neg.mpr hf
    | true =>
      apply ((bestResponse_iff _ _).mp (hs.1 true)).1
      simpa using sub_pos.mpr hr

/-- Exact independent escrow characterization, including randomized deviations. -/
theorem truthful_whistleblowing_dsic_iff (B : ℝ) :
    UniqueTruthful e (independent B) ↔
      e.R < e.q * B ∧ (1 - e.q) * B < e.q * e.F :=
  unique_truthful_awards_iff e _

theorem escrow_interval (B : ℝ) (hq : e.q < 1) :
    UniqueTruthful e (independent B) ↔
      B ∈ Set.Ioo (e.R / e.q) (e.q * e.F / (1 - e.q)) := by
  rw [truthful_whistleblowing_dsic_iff, Set.mem_Ioo,
    div_lt_iff₀ (accuracy_pos e), lt_div_iff₀ (sub_pos.mpr hq)]
  simp [mul_comm]

theorem perfect_verification_iff (B : ℝ) (hq : e.q = 1) :
    UniqueTruthful e (independent B) ↔ e.R < B := by
  simp [truthful_whistleblowing_dsic_iff, hq, e.penalty_pos]

/-- The smaller loss from a full deviation by either type. A partial deviation
scales its type's loss by the probability of departing from truth. -/
def margin (B : ℝ) : ℝ :=
  min (e.q * B - e.R) (e.q * e.F - (1 - e.q) * B)

/-- Every deviation must lose at least `m` times its probability of giving the
wrong report. Both the truthful payoff and the deviating payoff use the verifier. -/
def GuaranteesMargin (B m : ℝ) : Prop :=
  ∀ (θ : Bool) (p : Chance),
    m * (if θ then 1 - p.val else p.val) ≤
      ((truthful θ).val - p.val) * reportGain e (independent B) θ

theorem randomized_margin_iff (B m : ℝ) :
    GuaranteesMargin e B m ↔ m ≤ margin e B := by
  constructor
  · intro h
    apply le_min
    · simpa [truthful, rates, silence, report, independent] using h true silence
    · simpa [truthful, rates, silence, report, independent] using h false report
  · intro h θ p
    obtain ⟨ha, hf⟩ := le_min_iff.mp h
    cases θ with
    | false =>
      change m * p.val ≤ (0 - p.val) * reportGain e (independent B) false
      rw [gain_mistaken]
      change m * p.val ≤ (0 - p.val) * ((1 - e.q) * B - e.q * e.F)
      linarith only [mul_le_mul_of_nonneg_right hf p.property.1]
    | true =>
      change m * (1 - p.val) ≤ (1 - p.val) * reportGain e (independent B) true
      rw [gain_genuine, mul_comm (1 - p.val)]
      exact mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr p.property.2)

def balancedAward : ℝ := e.R + e.q * e.F

def optimalMargin : ℝ := e.q ^ 2 * e.F - (1 - e.q) * e.R

theorem balancedAward_pos : 0 < balancedAward e :=
  add_pos e.retaliation_pos (mul_pos (accuracy_pos e) e.penalty_pos)

theorem truthful_iff_positive_margin (B : ℝ) :
    UniqueTruthful e (independent B) ↔ 0 < margin e B := by
  simp [truthful_whistleblowing_dsic_iff, margin, lt_min_iff, sub_pos]

/-- The two incentive losses cross at a single nominal award even at perfect
accuracy, where the false reporter's loss is constant. -/
theorem margin_formula (B : ℝ) :
    margin e B = if B ≤ balancedAward e then e.q * B - e.R
      else e.q * e.F - (1 - e.q) * B := by
  unfold margin balancedAward
  split
  · apply min_eq_left
    linarith
  · apply min_eq_right
    linarith

theorem balanced_attains : margin e (balancedAward e) = optimalMargin e := by
  rw [margin_formula, ite_eq_left le_rfl]
  unfold balancedAward optimalMargin
  ring

/-- The objective drops linearly on each side. The right slope vanishes only
for perfect verification. -/
theorem margin_regret (B : ℝ) :
    optimalMargin e - margin e B =
      if B ≤ balancedAward e then e.q * (balancedAward e - B)
      else (1 - e.q) * (B - balancedAward e) := by
  rw [margin_formula]
  split <;> unfold optimalMargin balancedAward <;> ring

theorem margin_le_optimal (B : ℝ) : margin e B ≤ optimalMargin e := by
  apply sub_nonneg.mp
  rw [margin_regret]
  split
  · next h => exact mul_nonneg (accuracy_pos e).le (sub_nonneg.mpr h)
  · next h => exact mul_nonneg (sub_nonneg.mpr e.atMostOne) (by linarith)

/-- Solving the design problem directly over nonnegative awards and all
randomized deviations gives an attained optimum, even at the feasibility boundary. -/
theorem implementable_margin_iff (m : ℝ) :
    (∃ B : ℝ, 0 ≤ B ∧ GuaranteesMargin e B m) ↔ m ≤ optimalMargin e := by
  constructor
  · rintro ⟨B, _, h⟩
    exact ((randomized_margin_iff e B m).mp h).trans (margin_le_optimal e B)
  · intro h
    refine ⟨balancedAward e, (balancedAward_pos e).le, (randomized_margin_iff e _ m).mpr ?_⟩
    rwa [balanced_attains]

theorem optimal_awards_iff (B : ℝ) :
    margin e B = optimalMargin e ↔
      B = balancedAward e ∨ (e.q = 1 ∧ balancedAward e ≤ B) := by
  have regret := margin_regret e B
  constructor
  · intro h
    rw [h, sub_self] at regret
    split at regret
    · have hz := (mul_eq_zero.mp regret.symm).resolve_left (accuracy_pos e).ne'
      exact Or.inl (sub_eq_zero.mp hz).symm
    · next above =>
        have larger : balancedAward e < B := lt_of_not_ge above
        have hz := (mul_eq_zero.mp regret.symm).resolve_right (sub_pos.mpr larger).ne'
        exact Or.inr ⟨(sub_eq_zero.mp hz).symm, (lt_of_not_ge above).le⟩
  · rintro (rfl | ⟨perfect, above⟩)
    · exact balanced_attains e
    · by_cases h : B ≤ balancedAward e
      · rw [le_antisymm h above, balanced_attains]
      · simp [h, perfect] at regret
        linarith

/-- The penalty frontier is strict even though its limiting value is finite.
The equalizing contract witnesses feasibility whenever any award can work. -/
theorem exists_escrow_iff :
    (∃ B : ℝ, 0 ≤ B ∧ UniqueTruthful e (independent B)) ↔
      (1 - e.q) * e.R < e.q ^ 2 * e.F := by
  constructor
  · rintro ⟨B, _, h⟩
    exact sub_pos.mp (((truthful_iff_positive_margin e B).mp h).trans_le
      (margin_le_optimal e B))
  · intro h
    refine ⟨balancedAward e, (balancedAward_pos e).le, ?_⟩
    rw [truthful_iff_positive_margin, balanced_attains]
    exact sub_pos.mpr h

/-- Reducing a feasible escrow preserves deterrence until the coverage floor. -/
theorem smaller_escrow_iff {B C : ℝ} (feasible : UniqueTruthful e (independent B))
    (cheaper : C ≤ B) :
    UniqueTruthful e (independent C) ↔ e.R / e.q < C := by
  have deterrence := ((truthful_whistleblowing_dsic_iff e B).mp feasible).2
  have safe := (mul_le_mul_of_nonneg_left cheaper (sub_nonneg.mpr e.atMostOne)).trans_lt
    deterrence
  rw [truthful_whistleblowing_dsic_iff, div_lt_iff₀ (accuracy_pos e), mul_comm C e.q]
  exact ⟨And.left, fun h => ⟨h, safe⟩⟩

theorem escrow_floor_lt {B : ℝ} (feasible : UniqueTruthful e (independent B)) :
    e.R / e.q < B :=
  (smaller_escrow_iff e feasible le_rfl).mp feasible

/-- The cost objective has an infimum. Every feasible design can be made cheaper
because the genuine type must strictly prefer filing. -/
theorem escrow_infimum (inhabited : ∃ B, UniqueTruthful e (independent B)) :
    IsGLB {B : ℝ | 0 ≤ B ∧ UniqueTruthful e (independent B)} (e.R / e.q) := by
  obtain ⟨B, feasible⟩ := inhabited
  refine ⟨fun C hc => (escrow_floor_lt e hc.2).le, ?_⟩
  intro x hx
  by_contra! above
  obtain ⟨C, hC, hmin⟩ := exists_between (lt_min above (escrow_floor_lt e feasible))
  have cheaper := hmin.trans_le (min_le_right x B)
  have hfeas := (smaller_escrow_iff e feasible cheaper.le).mpr hC
  have hp := (div_pos e.retaliation_pos (accuracy_pos e)).trans hC
  have hxC : x ≤ C := hx (show C ∈ {b : ℝ | 0 ≤ b ∧ UniqueTruthful e (independent b)}
    from ⟨hp.le, hfeas⟩)
  exact hxC.not_gt (hmin.trans_le (min_le_left x B))

/-! ## Capture and commitment -/

/-- An implicated leader can cancel the fraction `v` of the internal promise
`I`. The escrow `E` survives. On a false confirmation there is no implicated
abuser exercising this veto, so both funding sources pay in full. -/
def withVeto (E I v : ℝ) : Awards := ⟨E + (1 - v) * I, E + I⟩

def fullVeto : Chance := ⟨1, zero_le_one, le_rfl⟩

/-- The same contract must implement truth for every permitted veto intensity. -/
def Robust (E I : ℝ) (cap : Chance) : Prop :=
  ∀ v : Chance, v.val ≤ cap.val → UniqueTruthful e (withVeto E I v.val)

/-- The most severe permitted veto binds on the genuine type. The clean type's
constraint always sees the entire nominal award. -/
theorem robust_escrow_iff (E I : ℝ) (cap : Chance) (hI : 0 ≤ I) :
    Robust e E I cap ↔
      e.R < e.q * (E + (1 - cap.val) * I) ∧ (1 - e.q) * (E + I) < e.q * e.F := by
  constructor
  · intro h
    exact (unique_truthful_awards_iff e _).mp (h cap le_rfl)
  · rintro ⟨coverage, deterrence⟩ v hv
    apply (unique_truthful_awards_iff e _).mpr
    refine ⟨coverage.trans_le ?_, deterrence⟩
    apply mul_le_mul_of_nonneg_left _ (accuracy_pos e).le
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (show 1 - cap.val ≤ 1 - v.val by linarith) hI)

/-- At a full veto even weak truthfulness fails for every internal promise. -/
theorem internal_budget_impossibility (I : ℝ) :
    ¬ Equilibrium e (withVeto 0 I 1) truthful := by
  intro h
  have coverage := ((weak_truthful_iff e _).mp h).1
  simp [withVeto] at coverage
  exact e.retaliation_pos.not_ge coverage

theorem robust_full_veto_iff (E I : ℝ) (hI : 0 ≤ I) :
    Robust e E I fullVeto ↔
      e.R < e.q * E ∧ (1 - e.q) * (E + I) < e.q * e.F := by
  simpa [fullVeto] using robust_escrow_iff e E I fullVeto hI

/-- Under an unrestricted veto, supplementing an independent escrow internally
can never turn an infeasible external amount into a feasible contract. -/
theorem exists_robust_supplement_iff (E : ℝ) :
    (∃ I : ℝ, 0 ≤ I ∧ Robust e E I fullVeto) ↔ UniqueTruthful e (independent E) := by
  rw [truthful_whistleblowing_dsic_iff]
  constructor
  · rintro ⟨I, hI, h⟩
    obtain ⟨hr, hf⟩ := (robust_full_veto_iff e E I hI).mp h
    refine ⟨hr, lt_of_le_of_lt ?_ hf⟩
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hI) (sub_nonneg.mpr e.atMostOne)
  · rintro ⟨hr, hf⟩
    refine ⟨0, le_rfl, (robust_full_veto_iff e E 0 le_rfl).mpr ?_⟩
    simpa using And.intro hr hf

/-- Conditional on a genuine report, a budget-retaining leader values the
expected internal funds withheld. Constants independent of the veto drop out. -/
def retained (I : ℝ) (v : Chance) : ℝ := (e.q * I) * v.val

theorem leadership_best_response_iff (I : ℝ) (hI : 0 < I) (cap v : Chance)
    (permitted : v.val ≤ cap.val) :
    (∀ w : Chance, w.val ≤ cap.val → retained e I w ≤ retained e I v) ↔ v = cap := by
  have slope := mul_pos (accuracy_pos e) hI
  constructor
  · intro best
    apply Subtype.ext
    exact le_antisymm permitted ((mul_le_mul_iff_right₀ slope).mp (best cap le_rfl))
  · rintro rfl w hw
    exact mul_le_mul_of_nonneg_left hw slope.le

/-- For a bounded veto, write α for the surviving genuine payout slope, β for
the mistaken payout slope, and K for the expected fine. The two worst-case
deviation losses are αI - R and K - βI. Equalizing them gives a finite witness
whenever the strict frontier holds, including when verification is perfect. -/
theorem internal_feasibility_frontier (cap : Chance) :
    (∃ I : ℝ, 0 ≤ I ∧ Robust e 0 I cap) ↔
      (1 - e.q) * e.R < (e.q * (1 - cap.val)) * (e.q * e.F) := by
  let α := e.q * (1 - cap.val)
  let β := 1 - e.q
  let K := e.q * e.F
  change _ ↔ β * e.R < α * K
  have ha : 0 ≤ α := mul_nonneg (accuracy_pos e).le (sub_nonneg.mpr cap.property.2)
  have hb : 0 ≤ β := sub_nonneg.mpr e.atMostOne
  have hk : 0 < K := mul_pos (accuracy_pos e) e.penalty_pos
  have constraints (I : ℝ) (hI : 0 ≤ I) :
      Robust e 0 I cap ↔ e.R < α * I ∧ β * I < K := by
    simpa [α, β, K, mul_assoc] using robust_escrow_iff e 0 I cap hI
  constructor
  · rintro ⟨I, hI, h⟩
    obtain ⟨hr, hf⟩ := (constraints I hI).mp h
    have ha' : 0 < α := by
      rcases ha.eq_or_lt with hz | hp
      · rw [← hz, zero_mul] at hr
        exact (e.retaliation_pos.asymm hr).elim
      · exact hp
    calc
      β * e.R ≤ β * (α * I) := mul_le_mul_of_nonneg_left hr.le hb
      _ = α * (β * I) := by ring
      _ < α * K := mul_lt_mul_of_pos_left hf ha'
  · intro frontier
    have positiveProduct := (mul_nonneg hb e.retaliation_pos.le).trans_lt frontier
    have ha' : 0 < α := (mul_pos_iff_of_pos_right hk).mp positiveProduct
    have denom : 0 < α + β := add_pos_of_pos_of_nonneg ha' hb
    let I := (e.R + K) / (α + β)
    have hI : 0 ≤ I := (div_pos (add_pos e.retaliation_pos hk) denom).le
    refine ⟨I, hI, (constraints I hI).mpr ⟨?_, ?_⟩⟩
    · change e.R < α * ((e.R + K) / (α + β))
      rw [← mul_div_assoc, lt_div_iff₀ denom]
      linarith only [frontier]
    · change β * ((e.R + K) / (α + β)) < K
      rw [← mul_div_assoc, div_lt_iff₀ denom]
      linarith only [frontier]

/-! ## Exact boundary examples -/

def exampleEnvironment : Environment where
  q := 3 / 4
  R := 3
  F := 2
  informative := by norm_num
  atMostOne := by norm_num
  retaliation_pos := by norm_num
  penalty_pos := by norm_num

/-- At the lower endpoint every reporting probability of the genuine type
works. At the upper endpoint the clean type can randomize arbitrarily. -/
theorem boundary_equilibria (s : Strategy) :
    (Equilibrium exampleEnvironment (independent 4) s ↔ s false = silence) ∧
    (Equilibrium exampleEnvironment (independent 6) s ↔ s true = report) := by
  have unfoldAt (B : ℝ) :
      Equilibrium exampleEnvironment (independent B) s ↔
        BestResponse ((1 - 3 / 4) * B - 3 / 4 * 2) (s false) ∧
        BestResponse (3 / 4 * B - 3) (s true) := by
    rw [equilibrium_iff_dsic]
    simp only [DSIC, Bool.forall_bool, gain_mistaken, gain_genuine, independent,
      exampleEnvironment]
  rw [unfoldAt, unfoldAt]
  norm_num [bestResponse_iff]

/-- In the same environment, the exact maximum supportable internal veto is an
open bound. At the critical veto, a promise of six makes every strategy optimal. -/
theorem critical_veto_countermodel (cap : Chance) (s : Strategy) :
    ((∃ I : ℝ, 0 ≤ I ∧ Robust exampleEnvironment 0 I cap) ↔ cap.val < 1 / 3) ∧
    Equilibrium exampleEnvironment (withVeto 0 6 (1 / 3)) s := by
  constructor
  · rw [internal_feasibility_frontier]
    change (1 - (3 / 4 : ℝ)) * 3 < (3 / 4 * (1 - cap.val)) * (3 / 4 * 2) ↔ _
    constructor <;> intro h <;> linarith
  · rw [equilibrium_iff_dsic]
    intro θ
    cases θ <;> norm_num [gain_mistaken, gain_genuine, exampleEnvironment, withVeto,
      bestResponse_iff]

end

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := false
  for (name, info) in (← getEnv).constants.map₂ do
    if info.isTheorem then
      if name == ``truthful_whistleblowing_dsic_iff then checked := true
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on unexpected foundation {dep}"
  unless checked do throwError "Missing main theorem in foundation check"

end DDF.FrontierDiscovery.OptimalMechanismDesignForTruthfulWhistleblowing
