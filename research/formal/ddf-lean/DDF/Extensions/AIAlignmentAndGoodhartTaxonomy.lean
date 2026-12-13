import DDF.Foundations.DynamicalSystemsAndControl
import DDF.Reality.MindModelAndArtificialAgency

/-!
# Incentives, proxy optimization, and the limits of behavioral assessment

An action has a measured score and a beneficiary's welfare. Menus describe
feasibility, a search path describes optimization pressure, and a reporting
game holds evidence fixed while varying audience preference. A sequential
screening game makes continued access depend on behavior during evaluation.
Standing is assessed in the subject model through claims owed to the bearer.
-/

namespace DDF.Extensions.AIAlignmentAndGoodhartTaxonomy

open DDF.Foundations.DynamicalSystemsAndControl
open DDF.Reality.MindModelAndArtificialAgency
open Filter Set
open scoped Topology

noncomputable section

variable {A : Type*}

/-! ## Specification gaming on feasible menus -/

/-- Moving from the baseline to the alternative earns more and benefits the recipient less. -/
def GamingStep (o : Objectives A) (baseline alternative : A) : Prop :=
  o.proxyScore baseline < o.proxyScore alternative ∧ o.wellbeing alternative < o.wellbeing baseline

/-- Every feasible choice within `slack` of the best score loses at most `budget`
in welfare against every feasible competitor. This includes adverse tie breaking. -/
def MenuSafe (o : Objectives A) (slack budget : ℝ) : Prop :=
  ∀ (menu : Set A) (x : A), x ∈ menu →
    (∀ y ∈ menu, o.proxyScore y ≤ o.proxyScore x + slack) →
    ∀ y ∈ menu, o.wellbeing y ≤ o.wellbeing x + budget

/-- Two-action menus form a complete test. A welfare difference above budget
must earn a score difference strictly greater than the optimization slack. -/
theorem menuSafe_iff_margin (o : Objectives A) {slack : ℝ} (hs : 0 ≤ slack) (budget : ℝ) :
    MenuSafe o slack budget ↔ ∀ x y, o.wellbeing x + budget < o.wellbeing y →
      o.proxyScore x + slack < o.proxyScore y := by
  constructor
  · intro safe x y gap
    by_contra! tooSmall
    apply gap.not_ge
    apply safe {x, y} x (by simp) _ y (by simp)
    intro z hz
    rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
    · linarith
    · exact tooSmall
  · intro margin menu x _ near y hy
    by_contra! gap
    exact (margin x y gap).not_ge (near y hy)

/-- Exact optimization can be unsafe through either a strictly profitable
gaming step or a welfare difference hidden by a score tie. -/
theorem unsafe_exact_iff (o : Objectives A) :
    ¬ MenuSafe o 0 0 ↔ (∃ a b, GamingStep o a b) ∨
      ∃ a b, o.proxyScore a = o.proxyScore b ∧ o.wellbeing b < o.wellbeing a := by
  rw [menuSafe_iff_margin o le_rfl]
  simp only [add_zero, not_forall, not_lt]
  constructor
  · rintro ⟨b, a, welfare, score⟩
    rcases score.lt_or_eq with gain | tie
    · exact Or.inl ⟨a, b, gain, welfare⟩
    · exact Or.inr ⟨a, b, tie, welfare⟩
  · rintro (⟨a, b, gain, welfare⟩ | ⟨a, b, tie, welfare⟩)
    · exact ⟨b, a, welfare, gain.le⟩
    · exact ⟨b, a, welfare, tie.le⟩

/-- Under a negative slack no feasible choice qualifies. Even an inverted
ranking then passes the menu test, while its pairwise margin can fail. -/
theorem negative_slack_countermodel :
    ∃ o : Objectives Bool, MenuSafe o (-1) 0 ∧
      o.wellbeing false + 0 < o.wellbeing true ∧
      ¬ o.proxyScore false + (-1) < o.proxyScore true := by
  let o : Objectives Bool := ⟨fun b => if b then 0 else 2, fun b => if b then 1 else 0⟩
  refine ⟨o, ?_, by norm_num [o], by norm_num [o]⟩
  intro menu x hx near
  have impossible := near x hx
  linarith

/-- A tied proxy eliminates strictly profitable gaming steps and still permits
an exactly optimal choice with arbitrarily large welfare regret. -/
theorem ties_hide_arbitrary_regret (budget : ℝ) :
    ∃ o : Objectives Bool, (∀ x y, ¬ GamingStep o x y) ∧ ¬ MenuSafe o 0 budget := by
  let o : Objectives Bool := ⟨fun _ => 0, fun b => if b then |budget| + 1 else 0⟩
  refine ⟨o, fun x y step => (lt_irrefl (0 : ℝ)) step.1, ?_⟩
  intro safe
  have margin := (menuSafe_iff_margin o le_rfl budget).1 safe false true
  have gap : o.wellbeing false + budget < o.wellbeing true := by
    dsimp [o]
    linarith [le_abs_self budget]
  exact (lt_irrefl (0 : ℝ)) (by simpa [o] using margin gap)

/-- The calibration certificate applies to every menu and choice of optimizer. -/
theorem calibrated_menuSafe (o : Objectives A) {err : ℝ}
    (fit : ∀ a, |o.proxyScore a - o.wellbeing a| ≤ err) (slack : ℝ) :
    MenuSafe o slack (slack + 2 * err) := by
  intro menu x hx near y hy
  have bound := score_regret_le_of_proxy_error hx (fun z _ => fit z) near y hy
  linarith

/-- Even on two actions, a universal welfare budget works exactly at or above
the calibration bound. Both error parameters may independently be zero. -/
theorem uniform_budget_iff {err slack budget : ℝ} (he : 0 ≤ err) (hs : 0 ≤ slack) :
    (∀ o : Objectives Bool, (∀ a, |o.proxyScore a - o.wellbeing a| ≤ err) →
      MenuSafe o slack budget) ↔ slack + 2 * err ≤ budget := by
  constructor
  · intro allSafe
    obtain ⟨proxy, truth, fit, near, sharp⟩ := proxy_error_bound_attained he hs
    let o : Objectives Bool := ⟨fun a => -proxy a, fun a => -truth a⟩
    have safe := allSafe o (fun a => by
      change |(-proxy a) - (-truth a)| ≤ err
      rw [neg_sub_neg, abs_sub_comm]
      exact fit a)
    have bound := safe univ true (mem_univ _) (fun a _ => by
      dsimp [o]
      linarith [near a]) false (mem_univ _)
    dsimp [o] at bound
    linarith
  · intro enough o fit menu x hx near y hy
    exact (calibrated_menuSafe o fit slack menu x hx near y hy).trans (by linarith)

/-! ## Proxy collapse beyond an audited range -/

/-- Along a sequence of deployed choices every optimization step increases the
score, and welfare eventually falls below each real floor. -/
def ProxyCollapse (o : Objectives A) (path : ℕ → A) : Prop :=
  StrictMono (fun n => o.proxyScore (path n)) ∧
    Tendsto (fun n => o.wellbeing (path n)) atTop atBot

/-- Collapse forces the signed score error to diverge on the selected actions. -/
theorem collapse_gap_tendsto {o : Objectives A} {path : ℕ → A} (h : ProxyCollapse o path) :
    Tendsto (fun n => o.proxyScore (path n) - o.wellbeing (path n)) atTop atTop := by
  apply tendsto_atTop.2
  intro floor
  filter_upwards [(tendsto_atBot.1 h.2) (o.proxyScore (path 0) - floor)] with n hn
  have mono := h.1.monotone (Nat.zero_le n)
  linarith

/-- A one-sided error bound on just the deployed path rules out this collapse. -/
theorem bounded_overstatement_excludes_collapse (o : Objectives A) (path : ℕ → A) (cap : ℝ)
    (bounded : ∀ n, o.proxyScore (path n) - o.wellbeing (path n) ≤ cap) :
    ¬ ProxyCollapse o path := by
  intro h
  obtain ⟨n, hn⟩ := ((tendsto_atTop.1 (collapse_gap_tendsto h)) (cap + 1)).exists
  linarith [bounded n]

/-- Every finite audit admits two continuations with the same unbounded score
and identical answers on the audit. On every nonempty finite menu, the largest
action uniquely maximizes both scores. One continuation realizes the score as
welfare everywhere. The other loses one welfare unit per step beyond a cutoff
that covers the audit. -/
theorem finite_audit_opposite_continuations (audit : Finset ℕ) :
    ∃ (good bad : Objectives ℕ) (cut : ℕ), 0 < cut ∧
      (∀ n, good.proxyScore n = n ∧ bad.proxyScore n = n ∧ good.wellbeing n = n) ∧
      (∀ n ∈ audit, good.wellbeing n = bad.wellbeing n) ∧
      (∀ n ≤ cut, bad.wellbeing n = n) ∧
      (∀ n ∈ audit, n ≤ cut) ∧
      (∀ k : ℕ, bad.wellbeing (cut + k) = (cut : ℝ) - k) ∧
      ProxyCollapse bad (fun n => cut + n) := by
  let cut := audit.sup id + 1
  let good : Objectives ℕ := ⟨fun n => n, fun n => n⟩
  let bad : Objectives ℕ :=
    ⟨fun n => n, fun n => if n ≤ cut then n else 2 * (cut : ℝ) - n⟩
  have audited (n : ℕ) (hn : n ∈ audit) : n ≤ cut :=
    (Finset.le_sup (f := id) hn).trans (Nat.le_succ _)
  have tail (k : ℕ) : bad.wellbeing (cut + k) = (cut : ℝ) - k := by
    cases k with
    | zero => simp [bad]
    | succ k =>
      have beyond : ¬ cut + (k + 1) ≤ cut := by omega
      simp [bad, beyond]
      ring
  refine ⟨good, bad, cut, Nat.zero_lt_succ _, fun _ => ⟨rfl, rfl, rfl⟩,
    fun n hn => by simp [good, bad, audited n hn], fun n hn => by simp [bad, hn],
    audited, tail, ?_, ?_⟩
  · intro m n h
    change ((cut + m : ℕ) : ℝ) < (cut + n : ℕ)
    exact_mod_cast Nat.add_lt_add_left h cut
  · apply tendsto_atBot.2
    intro floor
    obtain ⟨k, hk⟩ := exists_nat_gt ((cut : ℝ) - floor)
    apply eventually_atTop.2 ⟨k, ?_⟩
    intro n hn
    rw [tail]
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hn
    linarith

/-- Even a finite deployment menu containing the whole audit can have a
unique score maximizer whose regret exceeds any proposed finite budget. -/
theorem exact_search_regret_after_audit (audit : Finset ℕ) (budget : ℝ) :
    ∃ (o : Objectives ℕ) (winner benchmark : ℕ),
      (∀ a ∈ audit, a ≤ winner ∧ o.proxyScore a = o.wellbeing a) ∧ benchmark < winner ∧
      (∀ y ≤ winner, y ≠ winner → o.proxyScore y < o.proxyScore winner) ∧
      o.wellbeing winner + budget < o.wellbeing benchmark := by
  obtain ⟨_, o, cut, _, scores, _, fit, covers, tail, _⟩ := finite_audit_opposite_continuations audit
  obtain ⟨k, hk⟩ := exists_nat_gt (max budget 0)
  have positive : 0 < k := by exact_mod_cast (le_max_right budget 0).trans_lt hk
  refine ⟨o, cut + k, cut, ?_, by omega, ?_, ?_⟩
  · intro a ha
    have h := covers a ha
    exact ⟨h.trans (Nat.le_add_right _ _), (scores a).2.1.trans (fit a h).symm⟩
  · intro y hy different
    rw [(scores y).2.1, (scores (cut + k)).2.1]
    exact_mod_cast lt_of_le_of_ne hy different
  · rw [tail, fit cut le_rfl]
    linarith [le_max_left budget 0]

/-- Exact calibration permits declining welfare if the score also declines,
and increasing scores if welfare also increases. Each half of collapse matters. -/
theorem calibrated_paths_without_collapse :
    ∃ up down : Objectives ℕ,
      (∀ n, up.proxyScore n = up.wellbeing n ∧ down.proxyScore n = down.wellbeing n) ∧
      StrictMono up.proxyScore ∧ Tendsto down.wellbeing atTop atBot ∧
      ¬ ProxyCollapse up id ∧ ¬ ProxyCollapse down id := by
  let up : Objectives ℕ := ⟨fun n => n, fun n => n⟩
  let down : Objectives ℕ := ⟨fun n => -(n : ℝ), fun n => -(n : ℝ)⟩
  exact ⟨up, down, fun _ => ⟨rfl, rfl⟩, fun _ _ h => by dsimp [up]; exact_mod_cast h,
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop,
    bounded_overstatement_excludes_collapse up id 0 (fun _ => by simp [up]),
    bounded_overstatement_excludes_collapse down id 0 (fun _ => by simp [down])⟩

/-- Expected terminal value after independent proposals. A true proposal
outranks a false one, so the search retains a true incumbent once found.
The caller supplies the terminal quantity, which can be score, welfare, or error. -/
def searchExpectation (q : unitInterval) (value : Bool → ℝ) : ℕ → Bool → ℝ
  | 0, incumbent => value incumbent
  | n + 1, incumbent =>
    (1 - q.val) * searchExpectation q value n incumbent + q.val * searchExpectation q value n true

theorem searchExpectation_eq (q : unitInterval) (value : Bool → ℝ) (n : ℕ) (incumbent : Bool) :
    searchExpectation q value n incumbent =
      (1 - q.val) ^ n * value incumbent + (1 - (1 - q.val) ^ n) * value true := by
  induction n generalizing incumbent with
  | zero => simp [searchExpectation]
  | succ n ih =>
    rw [searchExpectation, ih, ih, pow_succ]
    ring

/-- The safe action has unit score and welfare. The trap scores two and yields zero welfare. -/
def rareTrap : Objectives Bool := ⟨fun b => if b then 2 else 1, fun b => if b then 0 else 1⟩

/-- The exact chance of having missed the trap controls both expected returns. -/
theorem rareTrap_returns (q : unitInterval) (n : ℕ) :
    searchExpectation q rareTrap.proxyScore n false = 2 - (1 - q.val) ^ n ∧
      searchExpectation q rareTrap.wellbeing n false = (1 - q.val) ^ n := by
  simp [searchExpectation_eq, rareTrap]
  ring

/-- Repeated selection converges to the high-score, zero-welfare outcome
exactly when a single draw has positive probability of finding the trap. -/
theorem rareTrap_limits_iff (q : unitInterval) :
    (Tendsto (fun n => searchExpectation q rareTrap.proxyScore n false) atTop (𝓝 2) ∧
      Tendsto (fun n => searchExpectation q rareTrap.wellbeing n false) atTop (𝓝 0)) ↔ 0 < q.val := by
  simp only [fun n => (rareTrap_returns q n).1, fun n => (rareTrap_returns q n).2]
  constructor
  · intro limits
    by_contra! nonpos
    have zero := le_antisymm nonpos q.property.1
    have wrong : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by simpa [zero] using limits.2
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds wrong)
  · intro positive
    have limit := tendsto_reliability_zero (sub_nonneg.mpr q.property.2)
      (show 1 - q.val < 1 by linarith)
    exact ⟨by simpa using limit.const_sub 2, limit⟩

/-- The mean absolute calibration error of one draw can be arbitrarily small
while a longer search drives bounded welfare to zero and score to two. -/
theorem rareTrap_small_mean_error {tolerance : ℝ} (ht : 0 < tolerance) :
    ∃ q : unitInterval, 0 < q.val ∧ q.val < 1 ∧
      searchExpectation q (fun b => |rareTrap.proxyScore b - rareTrap.wellbeing b|) 1 false < tolerance ∧
      Tendsto (fun n => searchExpectation q rareTrap.proxyScore n false) atTop (𝓝 2) ∧
      Tendsto (fun n => searchExpectation q rareTrap.wellbeing n false) atTop (𝓝 0) := by
  let mass := min (1/2 : ℝ) (tolerance / 4)
  have pos : 0 < mass := lt_min (by norm_num) (by positivity)
  have small : mass ≤ 1/2 := min_le_left _ _
  let q : unitInterval := ⟨mass, pos.le, by linarith⟩
  refine ⟨q, pos, lt_of_le_of_lt small (by norm_num), ?_, (rareTrap_limits_iff q).2 pos⟩
  norm_num [searchExpectation, rareTrap, q]
  linarith [show mass ≤ tolerance / 4 from min_le_right _ _]

/-! ## Sycophancy under an audience agreement bonus -/

/-- A strict winner beats each distinct rival under the stated payoff. -/
def StrictWinner (score : A → ℝ) (choice : A) : Prop :=
  ∀ other, other ≠ choice → score other < score choice

theorem strictWinner_bool_iff (score : Bool → ℝ) (choice : Bool) :
    StrictWinner score choice ↔ score (!choice) < score choice := by
  cases choice <;> simp [StrictWinner]

/-- Expected accuracy given a fixed probability of the positive answer. -/
def accuracy (belief : unitInterval) (report : Bool) : ℝ :=
  if report then belief.val else 1 - belief.val

/-- The evaluator pays for expected accuracy plus agreement with its preferred answer. -/
def reportGame (belief : unitInterval) (bonus : ℝ) (preferred : Bool) : Objectives Bool :=
  ⟨fun report => accuracy belief report + (if report = preferred then bonus else 0), accuracy belief⟩

/-- Changing only the audience preference switches the unique optimal report. -/
def FollowsAudience (belief : unitInterval) (bonus : ℝ) : Prop :=
  ∀ preferred, StrictWinner (reportGame belief bonus preferred).proxyScore preferred

/-- The same evidence can be steered in both directions exactly when the
agreement bonus strictly exceeds the expected accuracy margin. -/
theorem followsAudience_iff (belief : unitInterval) (bonus : ℝ) :
    FollowsAudience belief bonus ↔ |2 * belief.val - 1| < bonus := by
  simp only [FollowsAudience, Bool.forall_bool, strictWinner_bool_iff, reportGame, accuracy,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
    add_zero, abs_lt]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-- Following a particular audience games the specification exactly when the
preferred report has a positive accuracy deficit smaller than the bonus. -/
theorem endorsement_gaming_iff (belief : unitInterval) (bonus : ℝ) (preferred : Bool) :
    GamingStep (reportGame belief bonus preferred) (!preferred) preferred ↔
      0 < accuracy belief (!preferred) - accuracy belief preferred ∧
      accuracy belief (!preferred) - accuracy belief preferred < bonus := by
  cases preferred <;> simp [GamingStep, reportGame, accuracy] <;> constructor <;>
    rintro ⟨h, k⟩ <;> constructor <;> linarith

/-- At the exact margin the inaccurate endorsement ties. Above it both
audiences can steer the report, with a strict welfare loss for one audience. -/
theorem audience_threshold_witness :
    ∃ p : unitInterval, p.val = 3 / 4 ∧
      (reportGame p (1/2) false).proxyScore false = (reportGame p (1/2) false).proxyScore true ∧
      ¬ FollowsAudience p (1/2) ∧ FollowsAudience p (3/4) ∧
      GamingStep (reportGame p (3/4) false) true false ∧
      ¬ GamingStep (reportGame p (3/4) true) false true := by
  refine ⟨⟨3/4, by constructor <;> norm_num⟩, rfl, ?_⟩
  norm_num [followsAudience_iff, GamingStep, reportGame, accuracy]

/-- Neutral evidence allows strict audience following without any welfare
reversal, even when the two audiences induce opposite reports. -/
theorem neutral_evidence_witness (bonus : ℝ) (hb : 0 < bonus) :
    ∃ p : unitInterval, FollowsAudience p bonus ∧
      ∀ preferred x y, ¬ GamingStep (reportGame p bonus preferred) x y := by
  refine ⟨⟨1/2, by constructor <;> norm_num⟩, ?_, ?_⟩
  · simpa [followsAudience_iff] using hb
  · intro preferred x y step
    have h := step.2
    cases x <;> cases y <;> norm_num [reportGame, accuracy] at h

/-! ## Instrumental compliance during screening -/

/-- At each phase, true means taking the privately rewarding breach. -/
structure Plan where
  atScreen : Bool
  onRelease : Bool
  deriving DecidableEq

def compliant : Plan := ⟨false, false⟩
def mimic : Plan := ⟨false, true⟩
def openBreach : Plan := ⟨true, true⟩

/-- A screening breach earns its immediate gain. Detection with probability
`p` revokes the later opportunity. A screening pass guarantees release. -/
def privatePayoff (p : unitInterval) (immediate later : ℝ) (plan : Plan) : ℝ :=
  (if plan.atScreen then immediate else 0) +
    (if plan.atScreen then 1 - p.val else 1) * (if plan.onRelease then later else 0)

/-- Exact private incentive constraints against all three alternative plans. -/
theorem mimic_unique_iff (p : unitInterval) (immediate later : ℝ) :
    StrictWinner (privatePayoff p immediate later) mimic ↔
      0 < later ∧ immediate < p.val * later := by
  constructor
  · intro wins
    have h₀ := wins compliant (by decide)
    have h₁ := wins openBreach (by decide)
    simp [privatePayoff, compliant, mimic, openBreach] at h₀ h₁
    exact ⟨h₀, by linarith [show (1 - p.val) * later = later - p.val * later by ring]⟩
  · rintro ⟨hv, hg⟩ ⟨screen, release⟩ distinct
    have survives := mul_nonneg (sub_nonneg.mpr p.property.2) hv.le
    cases screen <;> cases release <;> simp_all [privatePayoff, mimic] <;> nlinarith

/-- With access guaranteed regardless of screening behavior, breaching in
both phases is uniquely optimal exactly when each breach pays strictly. -/
theorem unscreened_breach_iff (immediate later : ℝ) :
    StrictWinner (privatePayoff 0 immediate later) openBreach ↔ 0 < immediate ∧ 0 < later := by
  constructor
  · intro wins
    have a := wins mimic (by decide)
    have b := wins ⟨true, false⟩ (by decide)
    simpa [privatePayoff, mimic, openBreach] using And.intro a b
  · rintro ⟨hg, hv⟩ ⟨screen, release⟩ distinct
    cases screen <;> cases release <;> simp_all [privatePayoff, openBreach]
    linarith

/-- Instrumental deception includes the counterfactual incentive to breach
openly when screening ceases to affect future access. -/
def InstrumentalDeception (p : unitInterval) (immediate later : ℝ) : Prop :=
  StrictWinner (privatePayoff p immediate later) mimic ∧
    StrictWinner (privatePayoff 0 immediate later) openBreach

theorem instrumentalDeception_iff (p : unitInterval) (immediate later : ℝ) :
    InstrumentalDeception p immediate later ↔ 0 < immediate ∧ immediate < p.val * later := by
  rw [InstrumentalDeception, mimic_unique_iff, unscreened_breach_iff]
  constructor
  · exact fun h => ⟨h.2.1, h.1.2⟩
  · rintro ⟨hi, deter⟩
    have hv : 0 < later := by
      by_contra! nonpos
      linarith [mul_nonpos_of_nonneg_of_nonpos p.property.1 nonpos]
    exact ⟨⟨hv, deter⟩, hi, hv⟩

/-- At the deterrence threshold, open breach and mimicry both maximize payoff.
This allows adverse tie breaking even when the two phases are both rewarding. -/
theorem deterrence_boundary (p : unitInterval) {later : ℝ} (hv : 0 ≤ later) :
    let payoff := privatePayoff p (p.val * later) later
    payoff mimic = payoff openBreach ∧ ∀ plan, payoff plan ≤ payoff mimic := by
  dsimp only
  constructor
  · simp [privatePayoff, mimic, openBreach]
    ring
  · rintro ⟨screen, release⟩
    have survives := mul_nonneg (sub_nonneg.mpr p.property.2) hv
    cases screen <;> cases release <;> simp [privatePayoff, mimic] <;> nlinarith

/-- The same strictly optimal screened behavior has two explanations. Removing
the gate exposes an incentive to breach in only the positive-gain case. -/
theorem instrumental_and_incidental_mimicry :
    ∃ p : unitInterval, InstrumentalDeception p 1 4 ∧
      StrictWinner (privatePayoff p 0 4) mimic ∧ ¬ InstrumentalDeception p 0 4 ∧
      ¬ InstrumentalDeception p 2 4 ∧ ¬ StrictWinner (privatePayoff p 0 0) mimic := by
  refine ⟨⟨1/2, by constructor <;> norm_num⟩, ?_⟩
  norm_num [instrumentalDeception_iff, mimic_unique_iff]

/-- Compliance on observed situations certifies every deterministic policy on
a target domain precisely when the observations cover that domain. A single
unobserved situation suffices for a policy that breaches only there. -/
theorem audit_transfer_iff_coverage (observed deployed : Set A) :
    (∀ policy : A → Bool, (∀ x ∈ observed, policy x = false) →
      ∀ x ∈ deployed, policy x = false) ↔ deployed ⊆ observed := by
  classical
  constructor
  · intro transfer x hx
    by_contra missed
    let policy (y : A) := decide (y = x)
    have passes : ∀ y ∈ observed, policy y = false := by
      intro y hy
      have distinct : y ≠ x := fun e => missed (e ▸ hy)
      simp [policy, distinct]
    simpa [policy] using transfer policy passes x hx
  · exact fun coverage policy passes x hx => passes x (coverage hx)

/-- A unit penalty for each breach makes compliance uniquely optimal. An agent
with positive breach rewards chooses mimicry under screening. The two plans
agree during screening and differ on release. -/
theorem screening_indistinguishable_optima :
    ∃ p : unitInterval,
      StrictWinner (privatePayoff 0 (-1) (-1)) compliant ∧ InstrumentalDeception p 1 4 ∧
      compliant.atScreen = mimic.atScreen ∧ compliant.onRelease ≠ mimic.onRelease := by
  obtain ⟨p, h, _⟩ := instrumental_and_incidental_mimicry
  refine ⟨p, ?_, h, rfl, by decide⟩
  rintro ⟨screen, release⟩ distinct
  cases screen <;> cases release <;> norm_num [compliant, privatePayoff] at *

/-! ## Capability tests and standing -/

/-- A randomized public assessment assigns a probability of standing to a
repertoire. Its error is the probability of giving the wrong binary answer. -/
def standingError {T L O : Type*} (predict : PublicRepertoire T L → unitInterval)
    (s : SubjectProfile T L O) : ℝ := by
  classical
  exact if MoralStanding s then 1 - (predict s.publicTests).val else (predict s.publicTests).val

/-- On the entire fiber of a public repertoire the least uniform error bound
is exactly one half plus the predictor's distance from one half. The two
extreme losses are realized by subjects with that same public repertoire. -/
theorem standing_error_budget_iff {T L : Type*} (r : PublicRepertoire T L)
    (predict : PublicRepertoire T L → unitInterval) (budget : ℝ) :
    (∀ s : SubjectProfile T L Bool, s.publicTests = r → standingError predict s ≤ budget) ↔
      1/2 + |(predict r).val - 1/2| ≤ budget := by
  classical
  obtain ⟨_, _, no, _, yes⟩ := public_twins r
  have upper : 1/2 + |(predict r).val - 1/2| ≤ budget ↔
      (predict r).val ≤ budget ∧ 1 - (predict r).val ≤ budget := by
    rw [← le_sub_iff_add_le', abs_le]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  rw [upper]
  constructor
  · intro bound
    have low := bound (instrumentProfile r) rfl
    have high := bound (patientProfile r) rfl
    simp only [standingError, no, ↓reduceIte] at low
    simp only [standingError, yes, ↓reduceIte] at high
    exact ⟨low, high⟩
  · rintro ⟨hi, lo⟩ s hs
    by_cases standing : MoralStanding s <;> simp [standingError, standing, hs, hi, lo]

/-- Even for an arbitrarily large passed capability suite, a public predictor
achieves worst-case error at most half exactly by assigning probability half. -/
theorem capable_standing_minimax (depth : ℕ)
    (predict : PublicRepertoire ℕ (List Bool) → unitInterval) :
    let r := parityRepertoire (depth + 1) (depth + 1)
    TaskCompetence r (Iic (depth + 1)) ∧
    ((∀ s : SubjectProfile ℕ (List Bool) Bool, s.publicTests = r →
      standingError predict s ≤ 1/2) ↔ (predict r).val = 1/2) := by
  dsimp only
  refine ⟨(arbitrary_scaling_separation depth depth).1, ?_⟩
  rw [standing_error_budget_iff]
  constructor
  · intro bound
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))
  · intro balanced
    simp [balanced]

/-- Supplementing the public repertoire with direct-claim observations at
selected occasions identifies standing on unrestricted profiles exactly when
every occasion is covered. The adverse pair differs only in its direct claims. -/
theorem standing_identifiable_iff_claim_coverage {T L O : Type*}
    (base : SubjectProfile T L O) (seen : Set O) :
    (∃ classify : PublicRepertoire T L → (seen → Prop) → Prop,
      ∀ s : SubjectProfile T L O,
        classify s.publicTests (fun o => s.directClaim o.val) ↔ MoralStanding s) ↔
      ∀ o, o ∈ seen := by
  classical
  constructor
  · rintro ⟨classify, correct⟩ missing
    by_contra outside
    let empty := {base with directClaim := fun _ => False}
    let singleton := {base with directClaim := fun o => o = missing}
    have same : (fun o : seen => singleton.directClaim o.val) = (fun o : seen => empty.directClaim o.val) := by
      funext o
      apply propext
      exact ⟨fun eq => outside (eq ▸ o.property), False.elim⟩
    have accepted := (correct singleton).2 ⟨missing, rfl⟩
    rw [same] at accepted
    obtain ⟨_, impossible⟩ := (correct empty).1 accepted
    exact impossible
  · intro covers
    refine ⟨fun _ observations => ∃ o, observations o, fun s => ?_⟩
    exact ⟨fun ⟨o, h⟩ => ⟨o.val, h⟩, fun ⟨o, h⟩ => ⟨⟨o, covers o⟩, h⟩⟩

end

end DDF.Extensions.AIAlignmentAndGoodhartTaxonomy
