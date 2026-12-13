import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.CorruptionAndFormation.PrivationAndCorruptionMechanics
import Mathlib

/-!
# Symbiosis, mutualism and parasitism

The sign of an interaction compares each species with its own solitary baseline.
Replacement compares a population with its own previous generation. These
comparisons answer different questions, even for the same host.

Population densities are real numbers in discrete time. Parasite recruitment
requires both populations to be present, while a fraction of existing parasites
may survive to the next census. In the cooperation game each species can
withhold benefits from a cheating partner. Frequencies change by pairwise
payoff comparison.
-/

namespace DDF.Biology.SymbiosisMutualismAndParasitism

open Filter
open scoped Topology

noncomputable section

/-- Changes in reproductive fitness relative to solitary reproduction. -/
structure Payoff where
  host : ℝ
  symbiont : ℝ

inductive Interaction
  | mutualism | commensalism | competition | parasitism
  deriving DecidableEq

/-- The symbiont is the beneficiary in the oriented commensal and parasitic cases. -/
def Interaction.Describes : Interaction → Payoff → Prop
  | .mutualism, w => 0 < w.host ∧ 0 < w.symbiont
  | .commensalism, w => w.host = 0 ∧ 0 < w.symbiont
  | .competition, w => w.host < 0 ∧ w.symbiont < 0
  | .parasitism, w => w.host < 0 ∧ 0 < w.symbiont

theorem interaction_unique {a b : Interaction} {w : Payoff}
    (ha : a.Describes w) (hb : b.Describes w) : a = b := by
  cases a <;> cases b <;> first
    | rfl
    | obtain ⟨_, _⟩ := ha
      obtain ⟨_, _⟩ := hb
      exfalso
      linarith

/-- Every listed interaction can occur with strictly positive absolute fitness
for both species before and after association. -/
theorem interaction_realizable (k : Interaction) :
    ∃ h s : ℝ, 0 < h ∧ 0 < s ∧ k.Describes ⟨h - 2, s - 2⟩ := by
  cases k with
  | mutualism => exact ⟨3, 3, by norm_num [Interaction.Describes]⟩
  | commensalism => exact ⟨2, 3, by norm_num [Interaction.Describes]⟩
  | competition => exact ⟨1, 1, by norm_num [Interaction.Describes]⟩
  | parasitism => exact ⟨1, 3, by norm_num [Interaction.Describes]⟩

section Extraction

open DDF.CorruptionAndFormation.PrivationAndCorruptionMechanics

/-- The host pays the draw and the symbiont converts it into fitness at a
positive rate. A parasitic payoff requires positive gain and live services. -/
theorem parasitic_draw_iff {ι : Type*} (d : Diversion ι) (s : System ι)
    {efficiency : ℝ} (he : 0 < efficiency) :
    Interaction.parasitism.Describes
        ⟨-(d.draw s : ℝ), efficiency * (d.draw s : ℝ)⟩ ↔
      0 < s.service d.target ∧ 0 < d.gain ∧ ∀ j ∈ d.support, 0 < s.service j := by
  rw [← draw_pos_iff]
  change (-((d.draw s : ℝ)) < 0 ∧ 0 < efficiency * (d.draw s : ℝ)) ↔ _
  constructor
  · intro h
    exact_mod_cast (neg_neg_iff_pos.mp h.1)
  · intro h
    have hp : 0 < (d.draw s : ℝ) := by exact_mod_cast h
    exact ⟨neg_neg_of_pos hp, mul_pos he hp⟩

end Extraction

/-! ## Host replacement and obligate recruitment -/

/-- In a closed population, survivors are bounded by a fraction of the current
parasite census. Recruits are bounded by host density when parasites are present. -/
structure ObligateDynamics (host parasite : ℕ → ℝ) (hostRate carryover yield : ℝ) : Prop where
  host_nonneg : ∀ n, 0 ≤ host n
  parasite_nonneg : ∀ n, 0 ≤ parasite n
  rate_nonneg : 0 ≤ hostRate
  carryover_nonneg : 0 ≤ carryover
  yield_nonneg : 0 ≤ yield
  host_step : ∀ n, host (n + 1) ≤ hostRate * host n
  carryover_le_one : carryover ≤ 1
  closed_parasite_step : ∀ n, parasite (n + 1) ≤ carryover * parasite n +
    (if 0 < parasite n then yield * host n else 0)

namespace ObligateDynamics

variable {H P : ℕ → ℝ} {R s k : ℝ}

/-- The closed recruitment law implies the comparison bound at every census. -/
theorem parasite_step (d : ObligateDynamics H P R s k) (n : ℕ) :
    P (n + 1) ≤ s * P n + k * H n := by
  apply (d.closed_parasite_step n).trans
  apply add_le_add le_rfl
  split_ifs
  · exact le_rfl
  · exact mul_nonneg d.yield_nonneg (d.host_nonneg n)

/-- Once parasites are absent, every later parasite census is zero. -/
theorem parasite_free (d : ObligateDynamics H P R s k) {n : ℕ} (hp : P n = 0) (m : ℕ) :
    P (n + m) = 0 := by
  induction m with
  | zero => exact hp
  | succ m ih =>
    rw [Nat.add_succ]
    apply le_antisymm _ (d.parasite_nonneg _)
    simpa [ih] using d.closed_parasite_step (n + m)

/-- Without hosts, the next parasite census can contain at most the current population. -/
theorem host_free_nonincrease (d : ObligateDynamics H P R s k) {n : ℕ} (hh : H n = 0) :
    P (n + 1) ≤ P n := by
  calc
    P (n + 1) ≤ s * P n := by simpa [hh] using d.parasite_step n
    _ ≤ P n := mul_le_of_le_one_left (d.parasite_nonneg n) d.carryover_le_one

end ObligateDynamics

/-- Persistence at arbitrarily late censuses above some fixed positive density. -/
def Persists (p : ℕ → ℝ) : Prop := ∃ ε > 0, ∃ᶠ n in atTop, ε ≤ p n

private theorem geometric_bound {u : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (step : ∀ n, u (n + 1) ≤ q * u n) (n : ℕ) : u n ≤ q ^ n * u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      u (n + 1) ≤ q * u n := step n
      _ ≤ q * (q ^ n * u 0) := mul_le_mul_of_nonneg_left ih hq
      _ = q ^ (n + 1) * u 0 := by rw [pow_succ']; ring

private theorem geometric_decay {u : ℕ → ℝ} {q C : ℝ} (hq : q ∈ Set.Ico 0 1)
    (hu : ∀ n, 0 ≤ u n) (bound : ∀ n, u n ≤ q ^ n * C) : Tendsto u atTop (𝓝 0) := by
  apply squeeze_zero hu bound
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2).mul_const C

variable {H P : ℕ → ℝ} {R s k : ℝ}

/-- A weighted census absorbs the host contribution into one geometric envelope.
Any comparison rate above host replacement and at least adult carryover works. -/
theorem parasitic_self_destruction_bound (d : ObligateDynamics H P R s k)
    {q : ℝ} (hR : R < q) (hs : s ≤ q) (n : ℕ) :
    P n ≤ q ^ n * (P 0 + k / (q - R) * H 0) := by
  let c := k / (q - R)
  have hc : 0 ≤ c := div_nonneg d.yield_nonneg (sub_pos.mpr hR).le
  have balance : c * (q - R) = k := div_mul_cancel₀ _ (sub_ne_zero.mpr hR.ne')
  let u := fun i => P i + c * H i
  have step (i : ℕ) : u (i + 1) ≤ q * u i := by
    have h₁ := mul_le_mul_of_nonneg_left (d.host_step i) hc
    have h₂ := mul_le_mul_of_nonneg_right hs (d.parasite_nonneg i)
    calc
      u (i + 1) ≤ (s * P i + k * H i) + c * (R * H i) := add_le_add (d.parasite_step i) h₁
      _ ≤ (q * P i + k * H i) + c * (R * H i) := by linarith
      _ = q * u i := by dsimp [u]; linear_combination -H i * balance
  exact (le_add_of_nonneg_right (mul_nonneg hc (d.host_nonneg n))).trans
    (geometric_bound (d.rate_nonneg.trans hR.le) step n)

/-- If virulence puts net host replacement below one and adult carryover is
subunit, both densities vanish. Even intermittent positive-density persistence fails. -/
theorem obligate_extinction {solitary virulence : ℝ}
    (d : ObligateDynamics H P (solitary - virulence) s k)
    (hR : solitary - virulence < 1) (hs : s < 1) :
    Tendsto H atTop (𝓝 0) ∧ Tendsto P atTop (𝓝 0) ∧ ¬ Persists P := by
  let m := max (solitary - virulence) s
  let q := (m + 1) / 2
  have hm : m < 1 := max_lt hR hs
  have hmq : m < q := by dsimp [q]; linarith
  have hRq := (le_max_left (solitary - virulence) s).trans_lt hmq
  have hsq := (le_max_right (solitary - virulence) s).trans_lt hmq
  have hq : q ∈ Set.Ico 0 1 := ⟨d.rate_nonneg.trans hRq.le, by dsimp [q]; linarith⟩
  have hH := geometric_decay ⟨d.rate_nonneg, hR⟩ d.host_nonneg
    (geometric_bound d.rate_nonneg d.host_step)
  have hP := geometric_decay hq d.parasite_nonneg
    (parasitic_self_destruction_bound d hRq hsq.le)
  refine ⟨hH, hP, ?_⟩
  rintro ⟨ε, hε, recur⟩
  exact (not_frequently.mpr ((hP.eventually_lt_const hε).mono fun _ h => not_le.mpr h)) recur

/-- A strictly positive population at every finite census can still go extinct
in the limiting sense. Both demographic inequalities here hold with equality. -/
theorem declining_census_witness :
    ∃ h p : ℕ → ℝ, ObligateDynamics h p (1 - 1 / 2) (1 / 4) (1 / 2) ∧
      (∀ n, 0 < h n ∧ 0 < p n) ∧ ¬ Persists p := by
  let h := fun n : ℕ => (1 / 2 : ℝ) ^ n
  let p := fun n => 2 * h n
  have d : ObligateDynamics h p (1 - 1 / 2) (1 / 4) (1 / 2) := by
    have hp (n : ℕ) : 0 < p n := by dsimp [p, h]; positivity
    refine ⟨fun n => by dsimp [h]; positivity, fun n => (hp n).le,
      by norm_num, by norm_num, by norm_num, ?_, by norm_num, ?_⟩
    · intro n
      dsimp [h]
      rw [pow_succ]
      linarith
    · intro n
      simp only [hp n, ite_true]
      dsimp [p, h]
      rw [pow_succ]
      linarith
  exact ⟨h, p, d, fun n => by dsimp [p, h]; constructor <;> positivity,
    (obligate_extinction d (by norm_num) (by norm_num)).2.2⟩

/-- A harmful association can leave the host exactly at replacement. The
parasite then persists even with complete turnover between generations. -/
theorem replacement_boundary :
    ∃ (w : Payoff) (h p : ℕ → ℝ), Interaction.parasitism.Describes w ∧
      2 + w.host = 1 ∧ ObligateDynamics h p (2 + w.host) 0 1 ∧ Persists p := by
  refine ⟨⟨-1, 1⟩, fun _ => 1, fun _ => 1, by norm_num [Interaction.Describes],
    by norm_num, ?_, 1, by norm_num, ?_⟩
  · constructor <;> norm_num
  · exact (Eventually.of_forall fun _ => le_rfl).frequently

/-! ## Reciprocal partner choice -/

inductive Action
  | cooperate | cheat
  deriving DecidableEq

/-- Terms faced by one species. A cooperating partner supplies the benefit
and withholds the indicated fraction from a cheater. Investment costs are
paid up front. Payoff units bound a single comparison step by one. -/
structure Terms where
  benefit : ℝ
  cost : ℝ
  withheld : ℝ
  benefit_range : benefit ∈ Set.Ioc 0 1
  cost_range : cost ∈ Set.Ioc 0 1
  withheld_range : withheld ∈ Set.Icc 0 1

namespace Terms

/-- Expected fitness increment when a fraction `y` of partners cooperate. -/
def fitness (t : Terms) (a : Action) (y : ℝ) : ℝ :=
  match a with
  | .cooperate => y * t.benefit - t.cost
  | .cheat => y * ((1 - t.withheld) * t.benefit)

def margin (t : Terms) (y : ℝ) : ℝ := y * (t.withheld * t.benefit) - t.cost

theorem fitness_gap (t : Terms) (y : ℝ) :
    t.fitness .cooperate y - t.fitness .cheat y = t.margin y := by
  dsimp [fitness, margin]
  ring

theorem margin_mono (t : Terms) : Monotone t.margin := fun _ _ h =>
  sub_le_sub_right (mul_le_mul_of_nonneg_right h
    (mul_nonneg t.withheld_range.1 t.benefit_range.1.le)) _

theorem margin_le_one (t : Terms) {y : ℝ} (hy : y ≤ 1) : t.margin y ≤ 1 := by
  have hb := mul_le_mul_of_nonneg_right t.withheld_range.2 t.benefit_range.1.le
  calc
    t.margin y ≤ t.margin 1 := t.margin_mono hy
    _ ≤ 1 := by dsimp [margin]; linarith [t.benefit_range.2, t.cost_range.1]

/-- An explicit interior frequency above the break-even point. -/
theorem favorable_neighborhood (t : Terms) (h : t.cost < t.withheld * t.benefit) :
    ∃ b ∈ Set.Ioo (0 : ℝ) 1, 0 < t.margin b := by
  let g := t.withheld * t.benefit
  have hg : 0 < g := t.cost_range.1.trans h
  have hratio : t.cost / g < 1 := (div_lt_one hg).2 h
  have hpos := div_pos t.cost_range.1 hg
  refine ⟨(t.cost / g + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  change 0 < (t.cost / g + 1) / 2 * g - t.cost
  have hcancel := div_mul_cancel₀ t.cost hg.ne'
  change t.cost < g at h
  nlinarith

/-- At a physical threshold, cooperation dominates on the whole interval exactly
when it beats cheating at the threshold itself. -/
theorem local_dominance_iff (t : Terms) {b : ℝ} (hfreq : b ∈ Set.Icc (0 : ℝ) 1) :
    DDF.Foundations.AgencyChoiceAndIncentives.StrictDominance
      (fun a (y : Set.Icc b 1) => t.fitness a y) .cooperate ↔ 0 < t.margin b := by
  constructor
  · intro dom
    have h := dom ⟨b, le_rfl, hfreq.2⟩ .cheat (by decide)
    rw [← t.fitness_gap b]
    exact sub_pos.mpr h
  · intro hb y a ha
    cases a with
    | cooperate => exact (ha rfl).elim
    | cheat => linarith [t.fitness_gap y, hb.trans_le (t.margin_mono y.property.1)]

/-- Cooperation beats every alternative from the physical threshold through frequency one. -/
theorem local_dominance (t : Terms) {b : ℝ} (hb : 0 < t.margin b)
    (hfreq : b ∈ Set.Icc (0 : ℝ) 1 := by grind) :
    DDF.Foundations.AgencyChoiceAndIncentives.StrictDominance
      (fun a (y : Set.Icc b 1) => t.fitness a y) .cooperate :=
  (t.local_dominance_iff hfreq).2 hb

end Terms

def cooperativePayoff (h s : Terms) : Payoff :=
  ⟨h.fitness .cooperate 1, s.fitness .cooperate 1⟩

/-- Each role strictly loses fitness by deviating alone from cooperation. -/
def StrictCooperativeEquilibrium (h s : Terms) : Prop :=
  ∀ a : Action, a ≠ .cooperate →
    h.fitness a 1 < h.fitness .cooperate 1 ∧ s.fitness a 1 < s.fitness .cooperate 1

/-- Against cooperative residents, the fitness forfeited through partner choice
must strictly exceed the cost saved by cheating, for each role separately. -/
theorem strict_equilibrium_iff (h s : Terms) :
    StrictCooperativeEquilibrium h s ↔
      h.cost < h.withheld * h.benefit ∧ s.cost < s.withheld * s.benefit := by
  have gap (t : Terms) : t.fitness .cheat 1 < t.fitness .cooperate 1 ↔
      t.cost < t.withheld * t.benefit := by
    have hg := t.fitness_gap 1
    simp only [Terms.margin, one_mul] at hg
    constructor <;> intro hlt <;> linarith
  constructor
  · intro eqm
    obtain ⟨hh, hs⟩ := eqm .cheat (by decide)
    exact ⟨(gap h).1 hh, (gap s).1 hs⟩
  · rintro ⟨hh, hs⟩ a ha
    cases a with
    | cooperate => exact (ha rfl).elim
    | cheat => exact ⟨(gap h).2 hh, (gap s).2 hs⟩

/-- Under pairwise comparison, unlike pairs occur with weight `x * (1 - x)`.
The signed payoff difference determines the net change in cooperator frequency. -/
def selectionStep (t : Terms) (x y : ℝ) : ℝ := x + x * (1 - x) * t.margin y

def selectionPath (h s : Terms) (initial : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => initial
  | n + 1 =>
    let z := selectionPath h s initial n
    (selectionStep h z.1 z.2, selectionStep s z.2 z.1)

/-- In a favorable rectangle the frequency cannot decrease. The lower bound on
cooperator frequency gives a uniform contraction factor for the cheat share. -/
private theorem comparison_step (t : Terms) {a b x y : ℝ} (ha : 0 < a)
    (hx : x ∈ Set.Icc a 1) (hy : y ∈ Set.Icc b 1) (hb : 0 < t.margin b) :
    x ≤ selectionStep t x y ∧ selectionStep t x y ≤ 1 ∧
      1 - selectionStep t x y ≤ (1 - a * t.margin b) * (1 - x) := by
  have hm := t.margin_mono hy.1
  have hx₀ := ha.le.trans hx.1
  have hm₀ := hb.le.trans hm
  have lo := mul_le_mul hx.1 hm hb.le hx₀
  have hi : x * t.margin y ≤ 1 := by
    simpa using mul_le_mul hx.2 (t.margin_le_one hy.2) hm₀ (by norm_num : (0 : ℝ) ≤ 1)
  have defect : 1 - selectionStep t x y = (1 - x * t.margin y) * (1 - x) := by
    dsimp [selectionStep]; ring
  have rem := sub_nonneg.mpr hx.2
  refine ⟨le_add_of_nonneg_right (mul_nonneg (mul_nonneg hx₀ rem) hm₀), ?_, ?_⟩
  · have := mul_nonneg (sub_nonneg.mpr hi) rem
    linarith
  · rw [defect]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left lo _) rem

/-- Every starting state in the specified rectangle stays there. Both cheating
frequencies go to zero, with a geometric comparison valid from the first census. -/
theorem selection_attracts (h s : Terms) {a b : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hb : b ∈ Set.Ioo 0 1) (hh : 0 < h.margin b) (hs : 0 < s.margin a)
    {initial : ℝ × ℝ} (hx : initial.1 ∈ Set.Icc a 1) (hy : initial.2 ∈ Set.Icc b 1) :
    let z := selectionPath h s initial
    (∀ n, (z n).1 ∈ Set.Icc initial.1 1 ∧ (z n).2 ∈ Set.Icc initial.2 1) ∧
      Tendsto (fun n => (z n).1) atTop (𝓝 1) ∧ Tendsto (fun n => (z n).2) atTop (𝓝 1) := by
  intro z
  have inside (n : ℕ) : (z n).1 ∈ Set.Icc initial.1 1 ∧ (z n).2 ∈ Set.Icc initial.2 1 := by
    induction n with
    | zero => exact ⟨⟨le_rfl, hx.2⟩, ⟨le_rfl, hy.2⟩⟩
    | succ n ih =>
      have hxn : (z n).1 ∈ Set.Icc a 1 := ⟨hx.1.trans ih.1.1, ih.1.2⟩
      have hyn : (z n).2 ∈ Set.Icc b 1 := ⟨hy.1.trans ih.2.1, ih.2.2⟩
      have u := comparison_step h ha.1 hxn hyn hh
      have v := comparison_step s hb.1 hyn hxn hs
      exact ⟨⟨ih.1.1.trans u.1, u.2.1⟩, ⟨ih.2.1.trans v.1, v.2.1⟩⟩
  have converge (t : Terms) {l r : ℝ} (hl : l ∈ Set.Ioo 0 1) (hr : r ≤ 1)
      (hm : 0 < t.margin r) (x y : ℕ → ℝ) (xi : ∀ n, x n ∈ Set.Icc l 1)
      (yi : ∀ n, y n ∈ Set.Icc r 1) (step : ∀ n, x (n + 1) = selectionStep t (x n) (y n)) :
      Tendsto x atTop (𝓝 1) := by
    let q := 1 - l * t.margin r
    have hi : l * t.margin r ≤ 1 := by
      simpa using mul_le_mul hl.2.le (t.margin_le_one hr) hm.le (by norm_num : (0 : ℝ) ≤ 1)
    have hq : q ∈ Set.Ico 0 1 := ⟨sub_nonneg.mpr hi, sub_lt_self _ (mul_pos hl.1 hm)⟩
    have dec (n : ℕ) : 1 - x (n + 1) ≤ q * (1 - x n) := by
      rw [step]; exact (comparison_step t hl.1 (xi n) (yi n) hm).2.2
    have lim := geometric_decay (u := fun n => 1 - x n) hq
      (fun n => sub_nonneg.mpr (xi n).2) (geometric_bound hq.1 dec)
    simpa using lim.const_sub 1
  have u (n : ℕ) : (z n).1 ∈ Set.Icc a 1 := ⟨hx.1.trans (inside n).1.1, (inside n).1.2⟩
  have v (n : ℕ) : (z n).2 ∈ Set.Icc b 1 := ⟨hy.1.trans (inside n).2.1, (inside n).2.2⟩
  exact ⟨inside, converge h ha hb.2.le hh _ _ u v (fun _ => rfl),
    converge s hb ha.2.le hs _ _ v u (fun _ => rfl)⟩

/-- Reciprocal sanctions above cost give a strict mutualistic equilibrium and
a full neighborhood of attraction for the simultaneous two-species dynamics. -/
theorem reciprocal_mutualism_stability (h s : Terms)
    (hh : h.cost < h.withheld * h.benefit) (hs : s.cost < s.withheld * s.benefit) :
    Interaction.mutualism.Describes (cooperativePayoff h s) ∧ StrictCooperativeEquilibrium h s ∧
      ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ b ∈ Set.Ioo (0 : ℝ) 1, ∀ z : ℝ × ℝ,
        z.1 ∈ Set.Icc a 1 → z.2 ∈ Set.Icc b 1 →
          Tendsto (fun n => (selectionPath h s z n).1) atTop (𝓝 1) ∧
          Tendsto (fun n => (selectionPath h s z n).2) atTop (𝓝 1) := by
  have gain (t : Terms) (ht : t.cost < t.withheld * t.benefit) : 0 < t.fitness .cooperate 1 := by
    have hw := mul_le_mul_of_nonneg_right t.withheld_range.2 t.benefit_range.1.le
    dsimp [Terms.fitness]; linarith
  obtain ⟨a, ha, hsa⟩ := s.favorable_neighborhood hs
  obtain ⟨b, hb, hhb⟩ := h.favorable_neighborhood hh
  exact ⟨⟨gain h hh, gain s hs⟩, (strict_equilibrium_iff h s).2 ⟨hh, hs⟩,
    a, ha, b, hb, fun _ hx hy => (selection_attracts h s ha hb hhb hsa hx hy).2⟩

/-- Two otherwise identical games share the same cooperative surplus. Partial
withholding stabilizes the first, while unilateral cheating invades the second. -/
theorem sanction_counterfactual :
    ∃ guarded openAccess : Terms,
      cooperativePayoff guarded guarded = cooperativePayoff openAccess openAccess ∧
      Interaction.mutualism.Describes (cooperativePayoff openAccess openAccess) ∧
      StrictCooperativeEquilibrium guarded guarded ∧
      openAccess.fitness .cooperate 1 < openAccess.fitness .cheat 1 ∧
      ¬ StrictCooperativeEquilibrium openAccess openAccess := by
  let t : Terms := ⟨1, 1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num⟩
  let u : Terms := { t with withheld := 0, withheld_range := by norm_num }
  refine ⟨t, u, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [t, u, cooperativePayoff, Interaction.Describes, Terms.fitness, strict_equilibrium_iff]

end

end DDF.Biology.SymbiosisMutualismAndParasitism
