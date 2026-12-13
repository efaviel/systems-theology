import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Foundations.AgencyChoiceAndIncentives
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Finite lotteries, remote rewards, and regret

A credence is a point of the real probability simplex. Acts assign real utilities to
states. A ticket charges a sure fee for a prize available in one state. The thresholds
below distinguish increasing the prize, capping its utility, and restricting the menu
by an independent statewise ethical requirement.

Worst regret compares an act with the best feasible alternative in hindsight. Its
finite maximum also gives the sharp bound on expected opportunity loss over all priors.
-/

namespace DDF.Epistemics.DecisionTheoryExpectedUtilityAndPascalianBounds

open Convexity Filter
open scoped BigOperators NNReal ENNReal
open DDF.Foundations.ProbabilityAndBayesianInference (Likelihood)
open DDF.Foundations.AgencyChoiceAndIncentives (StrictDominance)

noncomputable section

section Lotteries

variable {S A : Type*} [Fintype S]

/-- The mean utility of a state-contingent act. -/
def expected (q : StdSimplex ℝ S) (u : S → ℝ) : ℝ := ∑ s, q.weights s * u s

def FullSupport (q : StdSimplex ℝ S) : Prop := ∀ s, 0 < q.weights s

@[simp] theorem expected_const (q : StdSimplex ℝ S) (c : ℝ) :
    expected q (fun _ => c) = c := by
  simp [expected, ← Finset.sum_mul]

@[simp] theorem expected_single (s : S) (u : S → ℝ) :
    expected (StdSimplex.single s) u = u s := by
  classical
  simp [expected, StdSimplex.single, Finsupp.single_apply]

/-- Linearity in acts allows arbitrary real coefficients. -/
theorem expected_linear (q : StdSimplex ℝ S) (u v : S → ℝ) (a b : ℝ) :
    expected q (fun s => a * u s + b * v s) = a * expected q u + b * expected q v := by
  unfold expected
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- Randomizing between lotteries mixes their expected utilities with the same weights. -/
theorem expected_mix (q r : StdSimplex ℝ S) (u : S → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    expected (convexCombPair a b ha hb hab q r) u = a * expected q u + b * expected r u := by
  unfold expected
  rw [StdSimplex.weights_convexCombPair, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

theorem expected_affine (q : StdSimplex ℝ S) (u : S → ℝ) (a b : ℝ) :
    expected q (fun s => a * u s + b) = a * expected q u + b := by
  simpa using expected_linear q u (fun _ => 1) a b

/-- Strict preference is independent of a common lottery mixed in at the same rate. -/
theorem mix_preference_iff (q r common : StdSimplex ℝ S) (u : S → ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    expected (convexCombPair a b ha.le hb hab q common) u <
      expected (convexCombPair a b ha.le hb hab r common) u ↔ expected q u < expected r u := by
  simp only [expected_mix, add_lt_add_iff_right, mul_lt_mul_iff_right₀ ha]

theorem expected_mono (q : StdSimplex ℝ S) {u v : S → ℝ} (h : ∀ s, u s ≤ v s) :
    expected q u ≤ expected q v :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (q.nonneg s)

/-- If the only possible gain is on an event, and that gain is at most a fixed
amount, the expected advantage is at most that amount times the event probability. -/
theorem bounded_event_advantage [DecidableEq S] (q : StdSimplex ℝ S) (event : Finset S)
    {u v : S → ℝ} {cap : ℝ} (inside : ∀ s ∈ event, u s - v s ≤ cap)
    (outside : ∀ s ∉ event, u s ≤ v s) :
    expected q u - expected q v ≤ cap * expected q (fun s => if s ∈ event then 1 else 0) := by
  let indicator := fun s => if s ∈ event then (1 : ℝ) else 0
  have h := expected_mono q (u := u) (v := fun s => cap * indicator s + 1 * v s) (by
    intro s
    by_cases hs : s ∈ event
    · simpa [indicator, hs, sub_le_iff_le_add] using inside s hs
    · simpa [indicator, hs] using outside s hs)
  rw [expected_linear, one_mul] at h
  exact sub_le_iff_le_add.mpr h

/-- Under weak statewise dominance, strict preference detects exactly a supported gain. -/
theorem expected_lt_iff_supported_gain (q : StdSimplex ℝ S) {u v : S → ℝ}
    (h : ∀ s, u s ≤ v s) :
    expected q u < expected q v ↔ ∃ s, 0 < q.weights s ∧ u s < v s := by
  constructor
  · intro hmean
    by_contra! noGain
    apply hmean.not_ge
    apply Finset.sum_le_sum
    intro s _
    rcases (q.nonneg s).eq_or_lt with hz | hp
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_left (noGain s hp) hp.le
  · rintro ⟨s, hp, hs⟩
    exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (q.nonneg i))
      ⟨s, Finset.mem_univ s, mul_lt_mul_of_pos_left hs hp⟩

/-- With full support, a gain in even one state breaks a weak dominance tie. -/
theorem fullSupport_dominance {q : StdSimplex ℝ S} (hq : FullSupport q)
    {u v : S → ℝ} (h : ∀ s, u s ≤ v s) (gain : ∃ s, u s < v s) :
    expected q u < expected q v := by
  obtain ⟨s, hs⟩ := gain
  exact (expected_lt_iff_supported_gain q h).2 ⟨s, hq s, hs⟩

/-- An everywhere strictly dominant action wins under every normalized credence. -/
theorem strictlyDominant_expected (q : StdSimplex ℝ S) {u : A → S → ℝ} {a : A}
    (h : StrictDominance u a) {b : A} (hb : b ≠ a) : expected q (u b) < expected q (u a) := by
  obtain ⟨s, hs⟩ := q.support_weights_nonempty
  exact (expected_lt_iff_supported_gain q fun i => (h i b hb).le).2
    ⟨s, lt_of_le_of_ne (q.nonneg s) (Finsupp.mem_support_iff.mp hs).symm, h s b hb⟩

/-- A gain confined to a null state can leave expected utility unchanged. -/
theorem null_gain_tie :
    ∃ (q : StdSimplex ℝ Bool) (u v : Bool → ℝ),
      (∀ s, u s ≤ v s) ∧ u true < v true ∧ expected q u = expected q v := by
  refine ⟨.single false, fun _ => 0, fun s => if s then 1 else 0, ?_, by norm_num, ?_⟩
  · intro s
    cases s <;> norm_num
  · simp

end Lotteries

section RemoteGambles

/-- The event paying the prize is the true state. -/
def binaryPrior (p : Likelihood) : StdSimplex ℝ Bool :=
  .duple true false p.property.1.le (sub_nonneg.mpr p.property.2) (by ring)

/-- Both states incur the entry fee. -/
def ticket (prize fee : ℝ) (s : Bool) : ℝ := (if s then prize else 0) - fee

theorem expected_ticket (p : Likelihood) (prize fee : ℝ) :
    expected (binaryPrior p) (ticket prize fee) = p.val * prize - fee := by
  simp [expected, binaryPrior, StdSimplex.duple, ticket]
  ring

/-- The break-even prize includes the opportunity cost of the guaranteed alternative. -/
theorem ticket_beats_sure_iff (p : Likelihood) (prize fee good : ℝ) :
    expected (binaryPrior p) (fun _ => good) < expected (binaryPrior p) (ticket prize fee) ↔
      (good + fee) / p.val < prize := by
  rw [expected_const, expected_ticket, div_lt_iff₀ p.property.1]
  rw [mul_comm prize p.val]
  constructor <;> intro h <;> linarith

/-- A natural-number prize above the break-even point works at the given probability. -/
theorem natural_prize_witness (p : Likelihood) (fee good : ℝ) :
    let k : ℕ := ⌊(good + fee) / p.val⌋₊ + 1
    expected (binaryPrior p) (fun _ => good) < expected (binaryPrior p) (ticket k fee) := by
  apply (ticket_beats_sure_iff p _ fee good).2
  simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((good + fee) / p.val)

/-- For each fixed positive probability, the expected utilities themselves tend to infinity. -/
theorem expected_ticket_tendsto (p : Likelihood) {U : ℕ → ℝ}
    (hU : Tendsto U atTop atTop) (fee : ℝ) :
    Tendsto (fun k => expected (binaryPrior p) (ticket (U k) fee)) atTop atTop := by
  simpa only [expected_ticket, sub_eq_add_neg] using
    tendsto_atTop_add_const_right atTop (-fee) (hU.const_mul_atTop p.property.1)

/-- One ticket eventually beats all guarantees in any specified finite menu at once. -/
theorem eventually_beats_finite_menu (p : Likelihood) {U : ℕ → ℝ}
    (hU : Tendsto U atTop atTop) (fee : ℝ) (goods : Finset ℝ) :
    ∀ᶠ k in atTop, ∀ g ∈ goods,
      expected (binaryPrior p) (fun _ => g) < expected (binaryPrior p) (ticket (U k) fee) := by
  classical
  induction goods using Finset.induction_on with
  | empty => simp
  | insert g gs _ ih =>
    filter_upwards [(expected_ticket_tendsto p hU fee).eventually_gt_atTop g, ih] with k hg hgs
    simpa [Finset.forall_mem_insert] using And.intro hg hgs

/-- An explicit positive probability below any positive tolerance, and a prize giving
exactly one unit of expected advantage after the fee. -/
theorem arbitrarily_rare_witness {ε : ℝ} (hε : 0 < ε) (good fee : ℝ) :
    ∃ (p : Likelihood) (prize : ℝ), p.val < ε ∧ FullSupport (binaryPrior p) ∧
      expected (binaryPrior p) (ticket prize fee) = good + 1 := by
  let p : Likelihood := ⟨min ε 1 / 2, by positivity,
    by linarith [min_le_right ε (1 : ℝ)]⟩
  have hsmall : p.val < ε := by
    change min ε 1 / 2 < ε
    linarith [min_le_left ε (1 : ℝ)]
  have hinterior : p.val < 1 := by
    change min ε 1 / 2 < 1
    linarith [min_le_right ε (1 : ℝ)]
  refine ⟨p, (good + fee + 1) / p.val, hsmall, ?_, ?_⟩
  · intro s
    cases s <;> simp [binaryPrior, StdSimplex.duple, p.property.1, sub_pos.mpr hinterior]
  · rw [expected_ticket, mul_div_cancel₀ _ p.property.1.ne']
    ring

/-- With literal infinite nonnegative utility and zero on failure, every positive
chance ties at infinity. Zero chance gives zero even at the infinite prize. -/
theorem infinite_prize_collapse (p q : Set.Ioc (0 : ℝ≥0∞) 1) (g : ℝ≥0) :
    let mean := fun t : ℝ≥0∞ => t * ⊤ + (1 - t) * 0
    (g : ℝ≥0∞) < mean p.val ∧ mean p.val = mean q.val ∧ mean 0 = 0 := by
  simp [ENNReal.mul_top, p.property.1.ne', q.property.1.ne']

/-- Capping prize utility gives a sharp ceiling. Offering the cap attains it. -/
theorem capped_ticket_uniform_iff (p : Likelihood) (cap fee good : ℝ) :
    (∀ prize, expected (binaryPrior p) (ticket (min prize cap) fee) < good) ↔
      p.val * cap - fee < good := by
  simp only [expected_ticket]
  constructor
  · intro h
    simpa using h cap
  · intro hc prize
    exact lt_of_le_of_lt (sub_le_sub_right
      (mul_le_mul_of_nonneg_left (min_le_right prize cap) p.property.1.le) _) hc

/-- A positive advantage over the failure payoff determines an explicit probability
threshold below which every capped ticket loses to the sure good. -/
theorem capped_ticket_small_probability (cap fee good : ℝ) (hc : 0 < cap)
    (hg : 0 < good + fee) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : Likelihood, p.val < δ →
      ∀ prize, expected (binaryPrior p) (ticket (min prize cap) fee) < good := by
  refine ⟨(good + fee) / cap, div_pos hg hc, fun p hp => ?_⟩
  apply (capped_ticket_uniform_iff p cap fee good).2
  linarith [(lt_div_iff₀ hc).1 hp]

end RemoteGambles

section EthicalFloors

variable {A S : Type*}

/-- Standing is assessed separately from the utility being maximized. -/
def MeetsFloor (floor : S → ℝ) (standing : A → S → ℝ) (a : A) : Prop :=
  ∀ s, floor s ≤ standing a s

/-- Feasibility includes every state, including those assigned zero probability. -/
def floorMenu (menu : Finset A) (floor : S → ℝ) (standing : A → S → ℝ) : Finset A := by
  classical
  exact menu.filter (MeetsFloor floor standing)

/-- One feasible act maximizes expected utility under every positive affine rescaling. -/
theorem floor_optimum [Fintype S] (q : StdSimplex ℝ S) (u : A → S → ℝ)
    {menu : Finset A} {floor : S → ℝ} {standing : A → S → ℝ}
    (hm : (floorMenu menu floor standing).Nonempty) :
    ∃ a ∈ floorMenu menu floor standing, ∀ (c d : ℝ), 0 < c →
      ∀ b ∈ floorMenu menu floor standing,
        expected q (fun s => c * u b s + d) ≤ expected q (fun s => c * u a s + d) := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image _ (fun b => expected q (u b)) hm
  refine ⟨a, ha, ?_⟩
  intro c d hc b hb
  simpa only [expected_affine, add_le_add_iff_right, mul_le_mul_iff_right₀ hc] using hmax b hb

/-- At every positive probability an explicit ticket can beat the safe act by one unit
and still be excluded. Raising its prize never changes the eligible menu. -/
theorem floor_veto_witness (p : Likelihood) (good fee : ℝ) :
    let standing := fun (buy s : Bool) => if buy && !s then (-1 : ℝ) else 0
    let feasible := floorMenu Finset.univ (fun _ => 0) standing
    feasible = {false} ∧ ∃ prize, expected (binaryPrior p) (ticket prize fee) =
      expected (binaryPrior p) (fun _ => good) + 1 := by
  constructor
  · ext buy
    cases buy <;> simp [floorMenu, MeetsFloor, Bool.forall_bool]
  · refine ⟨(good + fee + 1) / p.val, ?_⟩
    rw [expected_const, expected_ticket, mul_div_cancel₀ _ p.property.1.ne']
    ring

end EthicalFloors

section Regret

variable {A S : Type*} [Fintype S] [Nonempty S]

/-- The two maxima select the state and the feasible alternative in hindsight. -/
def worstRegret (u : A → S → ℝ) (menu : Finset A) (hm : menu.Nonempty) (a : A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun s => menu.sup' hm fun b => u b s - u a s

theorem worstRegret_le_iff (u : A → S → ℝ) {menu : Finset A}
    (hm : menu.Nonempty) (a : A) (r : ℝ) :
    worstRegret u menu hm a ≤ r ↔ ∀ s b, b ∈ menu → u b s - u a s ≤ r := by
  simp [worstRegret, Finset.sup'_le_iff]

/-- A single state and feasible alternative realize the exact worst regret. -/
theorem worstRegret_attained (u : A → S → ℝ) {menu : Finset A}
    (hm : menu.Nonempty) (a : A) :
    ∃ s b, b ∈ menu ∧ worstRegret u menu hm a =
      expected (.single s) (u b) - expected (.single s) (u a) := by
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
    (fun s => menu.sup' hm fun b => u b s - u a s)
  obtain ⟨b, hb, heq⟩ := Finset.exists_mem_eq_sup' hm (fun b => u b s - u a s)
  exact ⟨s, b, hb, by simpa only [expected_single, worstRegret] using hs.trans heq⟩

/-- The regret bound is sharp even if the competing act must be fixed before the draw.
A point mass on a worst state and its best alternative attain the bound. -/
theorem worstRegret_le_iff_expected (u : A → S → ℝ) {menu : Finset A}
    (hm : menu.Nonempty) (a : A) (r : ℝ) :
    worstRegret u menu hm a ≤ r ↔
      ∀ (q : StdSimplex ℝ S) b, b ∈ menu → expected q (u b) - expected q (u a) ≤ r := by
  rw [worstRegret_le_iff]
  constructor
  · intro h q b hb
    have hmean := expected_mono q (u := u b) (v := fun s => 1 * u a s + r)
      (fun s => by linarith [h s b hb])
    rw [expected_affine] at hmean
    linarith
  · intro h s b hb
    simpa using h (.single s) b hb

/-- On the menu, zero regret is equivalent to maximizing utility in every state. -/
theorem worstRegret_eq_zero_iff (u : A → S → ℝ) {menu : Finset A}
    (hm : menu.Nonempty) {a : A} (ha : a ∈ menu) :
    worstRegret u menu hm a = 0 ↔ ∀ s b, b ∈ menu → u b s ≤ u a s := by
  have bound := (worstRegret_le_iff u hm a _).1 le_rfl (Classical.arbitrary S) a ha
  have hnonneg : 0 ≤ worstRegret u menu hm a := by simpa using bound
  rw [le_antisymm_iff, and_iff_left hnonneg, worstRegret_le_iff]
  simp only [sub_nonpos]

/-- A common utility range bounds worst regret by its width throughout the menu. -/
theorem worstRegret_bounded (u : A → S → ℝ) {menu : Finset A} (hm : menu.Nonempty)
    {lo hi : ℝ} (h : ∀ b ∈ menu, ∀ s, u b s ∈ Set.Icc lo hi) {a : A} (ha : a ∈ menu) :
    worstRegret u menu hm a ≤ hi - lo :=
  (worstRegret_le_iff u hm a _).2 fun s b hb => sub_le_sub (h b hb s).2 (h a ha s).1

/-- Improving an act in every state weakly reduces its worst opportunity loss. -/
theorem worstRegret_antitone (u : A → S → ℝ) {menu : Finset A} (hm : menu.Nonempty)
    {a b : A} (h : ∀ s, u b s ≤ u a s) :
    worstRegret u menu hm a ≤ worstRegret u menu hm b := by
  apply (worstRegret_le_iff u hm a _).2
  intro s c hc
  exact (sub_le_sub_left (h s) _).trans ((worstRegret_le_iff u hm b _).1 le_rfl s c hc)

/-- Minimax regret on a floor-restricted menu attains the least uniform bound on
expected opportunity loss across all priors and all feasible competitors. -/
theorem floor_minimax (u : A → S → ℝ) {menu : Finset A} {floor : S → ℝ}
    {standing : A → S → ℝ} (hm : (floorMenu menu floor standing).Nonempty) :
    ∃ a ∈ floorMenu menu floor standing, ∀ r : ℝ,
      (∀ (q : StdSimplex ℝ S) b, b ∈ floorMenu menu floor standing →
        expected q (u b) - expected q (u a) ≤ r) ↔
      ∃ c ∈ floorMenu menu floor standing, worstRegret u _ hm c ≤ r := by
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ (worstRegret u _ hm) hm
  refine ⟨a, ha, fun r => ?_⟩
  rw [← worstRegret_le_iff_expected u hm a]
  exact ⟨fun h => ⟨a, ha, h⟩, fun ⟨c, hc, h⟩ => (hmin c hc).trans h⟩

/-- With a sure payoff of zero and a ticket, regret ranks the ticket by the sure fee
versus the foregone upside. Event probabilities do not enter the switch point. -/
theorem two_action_minimax_threshold {prize fee : ℝ} (hf : 0 ≤ fee) (hp : fee ≤ prize) :
    let u := fun (buy s : Bool) => if buy then ticket prize fee s else 0
    let R := worstRegret u Finset.univ Finset.univ_nonempty
    R true = fee ∧ R false = prize - fee ∧ (R true ≤ R false ↔ 2 * fee ≤ prize) := by
  dsimp only
  let u := fun (buy s : Bool) => if buy then ticket prize fee s else 0
  let R := worstRegret u Finset.univ Finset.univ_nonempty
  have bound (a : Bool) (r : ℝ) : R a ≤ r ↔
      ∀ s b : Bool, u b s - u a s ≤ r := by
    change worstRegret u Finset.univ _ a ≤ r ↔ _
    rw [worstRegret_le_iff]
    simp only [Finset.mem_univ, forall_const]
  have ht : R true = fee := by
    apply le_antisymm
    · apply (bound true fee).2
      intro s b
      cases s <;> cases b <;> simp [u, ticket] <;> linarith
    · simpa [u, ticket] using (bound true _).1 le_rfl false false
  have hn : R false = prize - fee := by
    apply le_antisymm
    · apply (bound false _).2
      intro s b
      cases s <;> cases b <;> simp [u, ticket] <;> linarith
    · simpa [u, ticket] using (bound false _).1 le_rfl true true
  refine ⟨ht, hn, ?_⟩
  change R true ≤ R false ↔ _
  rw [ht, hn]
  constructor <;> intro h <;> linarith

/-- For every win probability below one quarter, the four-unit ticket costs more
than its expected prize. Minimax regret nevertheless strictly favors buying it. -/
theorem minimax_expected_reversal (p : Likelihood) (hp : p.val < 1 / 4) :
    let u := fun (buy s : Bool) => if buy then ticket 4 1 s else 0
    expected (binaryPrior p) (u true) < expected (binaryPrior p) (u false) ∧
      worstRegret u Finset.univ Finset.univ_nonempty true <
        worstRegret u Finset.univ Finset.univ_nonempty false := by
  obtain ⟨hbuy, hsafe, _⟩ := two_action_minimax_threshold (prize := 4) (fee := 1)
    (by norm_num) (by norm_num)
  constructor
  · change expected (binaryPrior p) (ticket 4 1) < expected (binaryPrior p) (fun _ => 0)
    rw [expected_ticket, expected_const]
    linarith
  · rw [hbuy, hsafe]
    norm_num

end Regret

end

end DDF.Epistemics.DecisionTheoryExpectedUtilityAndPascalianBounds
