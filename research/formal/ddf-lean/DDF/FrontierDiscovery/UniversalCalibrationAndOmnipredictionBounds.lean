import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Interop.StochasticMartingaleEpistemics
import Mathlib

/-!
# Finite multicalibration and decision risk

A binary experiment supplies the marginal feature masses and the true conditional
event probabilities. A forecast is audited on the intersection of a group and an
exact score level. All risks and residuals on subsets use the original probability
mass. In particular, empty cells require no convention for conditional division.

The comparison policy can choose an action from both the subgroup and the score.
The Bayes rule sees only the score. Their risk difference splits into a signed
calibration residual times a difference of loss slopes, less the Bayes advantage
at the reported score. This gives a finite decision version of the multicalibration
principle of Gopalan, Kalai, Reingold, Sharan and Wieder.
-/

namespace DDF.FrontierDiscovery.UniversalCalibrationAndOmnipredictionBounds

open DDF.Interop.StochasticMartingaleEpistemics (Experiment)
open scoped BigOperators

noncomputable section

abbrev Score := Set.Icc (0 : ℝ) 1

variable {X A I : Type*} [Fintype X]

/-- The DDF conditional event probability, including its convention on null features. -/
def truth (P : Experiment X) (x : X) : Score :=
  ⟨P.posterior x, P.posterior_mem_unit x⟩

/-- Build the binary joint law from any feature distribution and any conditional mean. -/
def experimentOfTruth (mass : X → ℝ) (hm : ∀ x, 0 ≤ mass x) (hs : ∑ x, mass x = 1)
    (p : X → Score) : Experiment X where
  mass := mass
  hit x := mass x * (p x : ℝ)
  hit_nonneg x := mul_nonneg (hm x) (p x).property.1
  hit_le_mass x := mul_le_of_le_one_right (hm x) (p x).property.2
  mass_sum := hs

theorem experimentOfTruth_recovers (mass : X → ℝ) (hm : ∀ x, 0 ≤ mass x)
    (hs : ∑ x, mass x = 1) (p : X → Score) {x : X} (hx : mass x ≠ 0) :
    truth (experimentOfTruth mass hm hs p) x = p x := by
  apply Subtype.ext
  change mass x * (p x : ℝ) / mass x = (p x : ℝ)
  exact (div_eq_iff hx).2 (mul_comm ..)

/-- Finite features carry the discrete measurable structure, so every subset is a group. -/
def fiber {J : Type*} (g : Finset X) (k : X → J) (j : J) : Finset X := by
  classical exact g.filter fun x => k x = j

omit [Fintype X] in
theorem mem_fiber {J : Type*} {g : Finset X} {k : X → J} {j : J} {x : X} :
    x ∈ fiber g k j ↔ x ∈ g ∧ k x = j := by
  classical exact Finset.mem_filter

/-- Only attained levels enter the counting bound. -/
def levels (g : Finset X) (f : X → Score) : Finset Score := by
  classical exact g.image f

/-- The signed, unnormalized moment on one audited cell. -/
def residual (P : Experiment X) (f : X → Score) (g : Finset X) (v : Score) : ℝ :=
  ∑ x ∈ fiber g f v, P.mass x * (P.posterior x - v)

def Multicalibrated (P : Experiment X) (f : X → Score) (C : Set (Finset X)) (α : ℝ) : Prop :=
  ∀ g ∈ C, ∀ v, |residual P f g v| ≤ α

/-- An outcome loss is specified by its two endpoint values at each action. -/
structure Loss (A : Type*) where
  onFalse : A → ℝ
  onTrue : A → ℝ

def Loss.slope (L : Loss A) (a : A) : ℝ := L.onTrue a - L.onFalse a

def Loss.atProb (L : Loss A) (p : ℝ) (a : A) : ℝ := L.onFalse a + p * L.slope a

theorem Loss.atProb_eq (L : Loss A) (p : ℝ) (a : A) :
    L.atProb p a = (1 - p) * L.onFalse a + p * L.onTrue a := by
  unfold Loss.atProb Loss.slope
  ring

def IsBayes (L : Loss A) (act : Score → A) : Prop :=
  ∀ (v : Score) a, L.atProb v (act v) ≤ L.atProb v a

/-- A score-only choice within ε of every competing action at the reported probability. -/
def NearBayes (L : Loss A) (act : Score → A) (ε : ℝ) : Prop :=
  ∀ (v : Score) a, L.atProb v (act v) ≤ L.atProb v a + ε

theorem nearBayes_zero_iff (L : Loss A) (act : Score → A) :
    NearBayes L act 0 ↔ IsBayes L act := by simp [NearBayes, IsBayes]

theorem finite_bayes_exists [Fintype A] [Nonempty A] (L : Loss A) :
    ∃ act, IsBayes L act := by
  classical
  have h (v : Score) : ∃ a : A, ∀ b, L.atProb v a ≤ L.atProb v b := by
    obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ (L.atProb v) Finset.univ_nonempty
    exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩
  exact ⟨fun v => (h v).choose, fun v => (h v).choose_spec⟩

/-- No compactness of the action space is needed for a positive optimization slack. -/
theorem near_bayes_exists [Nonempty A] (L : Loss A) {lo ε : ℝ} (hε : 0 < ε)
    (h₀ : ∀ a, lo ≤ L.onFalse a) (h₁ : ∀ a, lo ≤ L.onTrue a) :
    ∃ act, NearBayes L act ε := by
  classical
  have h (v : Score) : ∃ a : A, ∀ b, L.atProb v a ≤ L.atProb v b + ε := by
    let s := Set.range (L.atProb v)
    have hlow : BddBelow s := by
      refine ⟨lo, ?_⟩
      rintro _ ⟨a, rfl⟩
      rw [L.atProb_eq]
      nlinarith [mul_nonneg (sub_nonneg.mpr v.property.2) (sub_nonneg.mpr (h₀ a)),
        mul_nonneg v.property.1 (sub_nonneg.mpr (h₁ a))]
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_lt_of_csInf_lt (s := s) (Set.range_nonempty _)
      (show sInf s < sInf s + ε by linarith)
    exact ⟨a, fun b => ha.le.trans (add_le_add (csInf_le hlow ⟨b, rfl⟩) le_rfl)⟩
  exact ⟨fun v => (h v).choose, fun v => (h v).choose_spec⟩

/-- Contribution of the group to the total population risk. -/
def riskOn (P : Experiment X) (L : Loss A) (g : Finset X) (policy : X → A) : ℝ :=
  ∑ x ∈ g, P.mass x * L.atProb (P.posterior x) (policy x)

theorem riskOn_congr (P : Experiment X) (L : Loss A) (g : Finset X) {u w : X → A}
    (h : ∀ x ∈ g, u x = w x) : riskOn P L g u = riskOn P L g w :=
  Finset.sum_congr rfl fun x hx => by rw [h x hx]

omit [Fintype X] in
theorem sum_fibers (g : Finset X) (k : X → I) [DecidableEq I] (w : X → ℝ) :
    ∑ x ∈ g, w x = ∑ i ∈ g.image k, ∑ x ∈ fiber g k i, w x := by
  have hs (i : I) : fiber g k i = g.filter (fun x => k x = i) := by
    ext x
    rw [mem_fiber, Finset.mem_filter]
  simp only [hs]
  exact (Finset.sum_fiberwise_of_maps_to (s := g) (fun x hx => Finset.mem_image_of_mem k hx) w).symm

/-- Disintegration of risk over an arbitrary finite-valued observation. -/
theorem riskOn_partition (P : Experiment X) (L : Loss A) (g : Finset X)
    (k : X → I) (policy : X → A) [DecidableEq I] :
    riskOn P L g policy = ∑ i ∈ g.image k, riskOn P L (fiber g k i) policy :=
  sum_fibers g k (fun x => P.mass x * L.atProb (P.posterior x) (policy x))

/-- Exact transfer identity, including the signed advantage at the forecast. -/
theorem cell_regret_identity (P : Experiment X) (L : Loss A) (f : X → Score)
    (g : Finset X) (v : Score) (a b : A) :
    riskOn P L (fiber g f v) (fun _ => a) - riskOn P L (fiber g f v) (fun _ => b) =
      residual P f g v * (L.slope a - L.slope b) +
        (∑ x ∈ fiber g f v, P.mass x) * (L.atProb v a - L.atProb v b) := by
  unfold riskOn residual
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold Loss.atProb
  ring

theorem cell_regret_le_of_slack (P : Experiment X) (L : Loss A) (f : X → Score)
    (g : Finset X) (v : Score) {act : Score → A} {ε : ℝ} (hact : NearBayes L act ε) (b : A) :
    riskOn P L (fiber g f v) (fun _ => act v) - riskOn P L (fiber g f v) (fun _ => b) ≤
      |residual P f g v| * |L.slope (act v) - L.slope b| +
        (∑ x ∈ fiber g f v, P.mass x) * ε := by
  rw [cell_regret_identity, ← abs_mul]
  have hm : 0 ≤ ∑ x ∈ fiber g f v, P.mass x := Finset.sum_nonneg fun x _ => P.mass_nonneg x
  exact add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_left (by linarith [hact v b]) hm)

/-- A sharper group certificate retains the measured absolute residual at every score. -/
theorem group_regret_le_of_slack (P : Experiment X) (L : Loss A) (f : X → Score)
    (g : Finset X) {act : Score → A} {ε : ℝ} (hact : NearBayes L act ε) (b : Score → A) :
    riskOn P L g (act ∘ f) - riskOn P L g (b ∘ f) ≤
      (∑ v ∈ levels g f, |residual P f g v| * |L.slope (act v) - L.slope (b v)|) +
        (∑ x ∈ g, P.mass x) * ε := by
  classical
  rw [riskOn_partition P L g f (act ∘ f), riskOn_partition P L g f (b ∘ f),
    ← Finset.sum_sub_distrib, sum_fibers g f P.mass, Finset.sum_mul]
  change _ ≤ (∑ v ∈ levels g f, _) + ∑ v ∈ levels g f, _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  have hc (rule : Score → A) :
      riskOn P L (fiber g f v) (rule ∘ f) = riskOn P L (fiber g f v) (fun _ => rule v) :=
    riskOn_congr P L _ fun x hx => congrArg rule (mem_fiber.mp hx).2
  rw [hc act, hc b]
  exact cell_regret_le_of_slack P L f g v hact (b v)

/-- The slope differences are taken only between actions used on the same cell. -/
theorem multicalibrated_group_bound_of_slack {P : Experiment X} {f : X → Score}
    {C : Set (Finset X)} {α : ℝ} (hcal : Multicalibrated P f C α)
    {g : Finset X} (hg : g ∈ C) (L : Loss A) {act : Score → A}
    {ε : ℝ} (hact : NearBayes L act ε) (b : Score → A) :
    riskOn P L g (act ∘ f) - riskOn P L g (b ∘ f) ≤
      α * (∑ v ∈ levels g f, |L.slope (act v) - L.slope (b v)|) + (∑ x ∈ g, P.mass x) * ε := by
  rw [Finset.mul_sum]
  exact (group_regret_le_of_slack P L f g hact b).trans (add_le_add
    (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hcal g hg v) (abs_nonneg _)) le_rfl)

theorem multicalibrated_group_bound {P : Experiment X} {f : X → Score}
    {C : Set (Finset X)} {α : ℝ} (hcal : Multicalibrated P f C α)
    {g : Finset X} (hg : g ∈ C) (L : Loss A) {act : Score → A}
    (hact : IsBayes L act) (b : Score → A) :
    riskOn P L g (act ∘ f) - riskOn P L g (b ∘ f) ≤
      α * ∑ v ∈ levels g f, |L.slope (act v) - L.slope (b v)| := by
  simpa using multicalibrated_group_bound_of_slack hcal hg L ((nearBayes_zero_iff ..).2 hact) b

/-- Conditioning on a positive-mass subgroup divides its population-weighted bound by its mass. -/
theorem conditional_group_bound {P : Experiment X} {f : X → Score}
    {C : Set (Finset X)} {α : ℝ} (hcal : Multicalibrated P f C α)
    {g : Finset X} (hg : g ∈ C) (hm : 0 < ∑ x ∈ g, P.mass x)
    (L : Loss A) {act : Score → A} (hact : IsBayes L act) (b : Score → A) :
    let m := ∑ x ∈ g, P.mass x
    riskOn P L g (act ∘ f) / m - riskOn P L g (b ∘ f) / m ≤
      (α * ∑ v ∈ levels g f, |L.slope (act v) - L.slope (b v)|) / m := by
  dsimp only
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (multicalibrated_group_bound hcal hg L hact b) hm.le

/-- Inexact action optimization costs ε times the evaluation mass, independent of
the number of cells. On the whole population this extra cost is exactly ε in the bound. -/
theorem omniprediction_with_slack {P : Experiment X} {f : X → Score}
    {C : Set (Finset X)} {α : ℝ} (hcal : Multicalibrated P f C α)
    (g : Finset X) (k : X → I) [DecidableEq I]
    (audited : ∀ i ∈ g.image k, fiber g k i ∈ C)
    (L : Loss A) {act : Score → A} {ε : ℝ} (hact : NearBayes L act ε) (b : I → Score → A) :
    riskOn P L g (act ∘ f) - riskOn P L g (fun x => b (k x) (f x)) ≤
      α * (∑ i ∈ g.image k, ∑ v ∈ levels (fiber g k i) f,
        |L.slope (act v) - L.slope (b i v)|) + (∑ x ∈ g, P.mass x) * ε := by
  rw [riskOn_partition P L g k (act ∘ f),
    riskOn_partition P L g k (fun x => b (k x) (f x)), ← Finset.sum_sub_distrib,
    Finset.mul_sum, sum_fibers g k P.mass, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have heq : riskOn P L (fiber g k i) (fun x => b (k x) (f x)) =
      riskOn P L (fiber g k i) (b i ∘ f) :=
    riskOn_congr P L _ fun x hx => by simp only [Function.comp_apply, (mem_fiber.mp hx).2]
  rw [heq]
  exact multicalibrated_group_bound_of_slack hcal (audited i hi) L hact (b i)

/-- Universal omniprediction. The specialist observes the group index and the score.
The decision maker uses only the score. Each inhabited group fiber must be audited. -/
theorem multicalibrated_is_omnipredictor {P : Experiment X} {f : X → Score}
    {C : Set (Finset X)} {α : ℝ} (hcal : Multicalibrated P f C α)
    (g : Finset X) (k : X → I) [DecidableEq I]
    (audited : ∀ i ∈ g.image k, fiber g k i ∈ C)
    (L : Loss A) {act : Score → A} (hact : IsBayes L act) (b : I → Score → A) :
    riskOn P L g (act ∘ f) - riskOn P L g (fun x => b (k x) (f x)) ≤
      α * ∑ i ∈ g.image k, ∑ v ∈ levels (fiber g k i) f,
        |L.slope (act v) - L.slope (b i v)| := by
  simpa using omniprediction_with_slack hcal g k audited L ((nearBayes_zero_iff ..).2 hact) b

/-- At zero tolerance the single forecast competes with every audited specialist. -/
theorem exact_omniprediction {P : Experiment X} {f : X → Score} {C : Set (Finset X)}
    (hcal : Multicalibrated P f C 0) (g : Finset X) (k : X → I) [DecidableEq I]
    (audited : ∀ i ∈ g.image k, fiber g k i ∈ C)
    (L : Loss A) {act : Score → A} (hact : IsBayes L act) (b : I → Score → A) :
    riskOn P L g (act ∘ f) ≤ riskOn P L g (fun x => b (k x) (f x)) := by
  simpa only [zero_mul, sub_nonpos] using
    multicalibrated_is_omnipredictor hcal g k audited L hact b

/-- Endpoint losses in a common interval of width W have slope diameter at most 2W. -/
theorem slope_gap_le_of_bounded (L : Loss A) {lo hi : ℝ}
    (h₀ : ∀ a, L.onFalse a ∈ Set.Icc lo hi) (h₁ : ∀ a, L.onTrue a ∈ Set.Icc lo hi)
    (a b : A) : |L.slope a - L.slope b| ≤ 2 * (hi - lo) := by
  unfold Loss.slope
  rcases h₀ a with ⟨ha₀, ha₁⟩
  rcases h₀ b with ⟨hb₀, hb₁⟩
  rcases h₁ a with ⟨ha₂, ha₃⟩
  rcases h₁ b with ⟨hb₂, hb₃⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A comparator-independent finite constant, suitable for minimizing over specialists. -/
theorem bounded_omniprediction {P : Experiment X} {f : X → Score}
    {C : Set (Finset X)} {α : ℝ} (hα : 0 ≤ α) (hcal : Multicalibrated P f C α)
    (g : Finset X) (k : X → I) [DecidableEq I]
    (audited : ∀ i ∈ g.image k, fiber g k i ∈ C)
    (L : Loss A) {lo hi : ℝ} (h₀ : ∀ a, L.onFalse a ∈ Set.Icc lo hi)
    (h₁ : ∀ a, L.onTrue a ∈ Set.Icc lo hi)
    {act : Score → A} (hact : IsBayes L act) (b : I → Score → A) :
    riskOn P L g (act ∘ f) - riskOn P L g (fun x => b (k x) (f x)) ≤
      α * ((∑ i ∈ g.image k, ((levels (fiber g k i) f).card : ℝ)) * (2 * (hi - lo))) := by
  apply (multicalibrated_is_omnipredictor hcal g k audited L hact b).trans
  apply mul_le_mul_of_nonneg_left _ hα
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ∑ _v ∈ levels (fiber g k i) f, 2 * (hi - lo) :=
      Finset.sum_le_sum fun v _ => slope_gap_le_of_bounded L h₀ h₁ (act v) (b i v)
    _ = _ := by simp

/-- Propriety means a truthful report minimizes the binary expected score. -/
def Proper (L : Loss Score) : Prop := ∀ p q : Score, L.atProb p p ≤ L.atProb p q

theorem proper_score_group_bound {P : Experiment X} {f : X → Score}
    {C : Set (Finset X)} {α : ℝ} (hcal : Multicalibrated P f C α)
    {g : Finset X} (hg : g ∈ C) (L : Loss Score) (hL : Proper L) (b : Score → Score) :
    riskOn P L g f - riskOn P L g (b ∘ f) ≤
      α * ∑ v ∈ levels g f, |L.slope v - L.slope (b v)| :=
  multicalibrated_group_bound hcal hg L (act := id) hL b

/-- The honest conditional forecast passes every group audit. -/
theorem truth_multicalibrated (P : Experiment X) (C : Set (Finset X)) :
    Multicalibrated P (truth P) C 0 := by
  intro g _ v
  have hz : residual P (truth P) g v = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have h : P.posterior x = (v : ℝ) := congrArg Subtype.val (mem_fiber.mp hx).2
    simp [h]
  simp [hz]

/-- The DDF posterior competes even with a policy that observes the full feature. -/
theorem truth_bayes_optimal (P : Experiment X) (L : Loss A) {act : Score → A}
    (hact : IsBayes L act) (g : Finset X) (policy : X → A) :
    riskOn P L g (act ∘ truth P) ≤ riskOn P L g policy :=
  Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (hact (truth P x) (policy x)) (P.mass_nonneg x)

/-- A positive action incurs a false-positive cost on a negative outcome. A
negative action incurs a false-negative cost on a positive outcome. -/
def safeguarding (fp fnCost : ℝ) : Loss Bool where
  onFalse a := if a then fp else 0
  onTrue a := if a then 0 else fnCost

/-- At equality the rule takes the positive action. No division by total cost is needed. -/
def intervene (fp fnCost : ℝ) (v : Score) : Bool :=
  decide (fp ≤ (fp + fnCost) * (v : ℝ))

theorem safeguarding_bayes (fp fnCost : ℝ) :
    IsBayes (safeguarding fp fnCost) (intervene fp fnCost) := by
  intro v a
  by_cases h : fp ≤ (fp + fnCost) * (v : ℝ) <;> cases a <;>
    simp [intervene, h, safeguarding, Loss.atProb, Loss.slope] <;> linarith

theorem safeguarding_slope_gap {fp fnCost : ℝ} (hp : 0 ≤ fp) (hn : 0 ≤ fnCost)
    (a b : Bool) : |(safeguarding fp fnCost).slope a - (safeguarding fp fnCost).slope b| =
      if a = b then 0 else fp + fnCost := by
  cases a <;> cases b <;> simp [safeguarding, Loss.slope, abs_eq_max_neg] <;> grind

/-- A single calibration certificate serves all nonnegative cost pairs, including
zero costs. Only scores at which the two policies disagree incur a penalty. -/
theorem safeguarding_group_bound {P : Experiment X} {f : X → Score}
    {C : Set (Finset X)} {α : ℝ} (hcal : Multicalibrated P f C α)
    {g : Finset X} (hg : g ∈ C) {fp fnCost : ℝ} (hp : 0 ≤ fp) (hn : 0 ≤ fnCost)
    (b : Score → Bool) :
    riskOn P (safeguarding fp fnCost) g (intervene fp fnCost ∘ f) -
        riskOn P (safeguarding fp fnCost) g (b ∘ f) ≤
      α * (∑ v ∈ levels g f, if intervene fp fnCost v = b v then 0 else fp + fnCost) := by
  simpa only [safeguarding_slope_gap hp hn] using
    multicalibrated_group_bound hcal hg _ (safeguarding_bayes fp fnCost) b

/-- At the cost ratio with threshold v, the two actions tie at v. Under the
true distribution their signed risk difference on that cell recovers its residual. -/
theorem threshold_cell_gap (P : Experiment X) (f : X → Score) (g : Finset X) (v : Score) :
    let L := safeguarding (v : ℝ) (1 - v)
    riskOn P L (fiber g f v) (fun _ => false) -
      riskOn P L (fiber g f v) (fun _ => true) = residual P f g v := by
  dsimp only
  rw [cell_regret_identity]
  simp only [Loss.atProb, Loss.slope, safeguarding, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Decision-theoretic converse. In each cell, testing both tie actions for a
single normalized cost pair recovers exactly the multicalibration tolerance. -/
theorem multicalibrated_iff_threshold_audits (P : Experiment X) (f : X → Score)
    (C : Set (Finset X)) (α : ℝ) :
    Multicalibrated P f C α ↔ ∀ g ∈ C, ∀ (v : Score) (a b : Bool),
      let L := safeguarding (v : ℝ) (1 - v)
      riskOn P L (fiber g f v) (fun _ => a) -
        riskOn P L (fiber g f v) (fun _ => b) ≤ α := by
  constructor
  · intro h g hg v a b
    have hr := threshold_cell_gap P f g v
    have hb := abs_le.mp (h g hg v)
    dsimp only at hr ⊢
    cases a <;> cases b <;> linarith [hb.1, hb.2]
  · intro h g hg v
    have hr := threshold_cell_gap P f g v
    have hft := h g hg v false true
    have htf := h g hg v true false
    dsimp only at hr hft htf
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The actual conditional probability is universally Bayes optimal across cost ratios. -/
theorem truth_safeguarding_optimal (P : Experiment X) (g : Finset X) (policy : X → Bool)
    (fp fnCost : ℝ) :
    riskOn P (safeguarding fp fnCost) g (intervene fp fnCost ∘ truth P) ≤
      riskOn P (safeguarding fp fnCost) g policy :=
  truth_bayes_optimal P _ (safeguarding_bayes fp fnCost) g policy

section Witnesses

/-- Even exact calibration on the whole population can hide a perfectly predictive
subgroup label. The forecast pays one half and the feature specialist pays zero. -/
theorem pooled_calibration_gap :
    ∃ (P : Experiment Bool) (f : Bool → Score),
      Multicalibrated P f {Finset.univ} 0 ∧
      riskOn P (safeguarding 1 1) Finset.univ (intervene 1 1 ∘ f) -
        riskOn P (safeguarding 1 1) Finset.univ id = 1 / 2 := by
  classical
  let P : Experiment Bool :=
    { mass := fun _ => 1 / 2, hit := fun x => if x then 1 / 2 else 0,
      hit_nonneg := fun x => by cases x <;> norm_num,
      hit_le_mass := fun x => by cases x <;> norm_num,
      mass_sum := by norm_num [Fintype.sum_bool] }
  let v : Score := ⟨1 / 2, by constructor <;> norm_num⟩
  let f : Bool → Score := fun _ => v
  refine ⟨P, f, ?_, ?_⟩
  · rintro g (rfl : g = Finset.univ) w
    by_cases hw : w = v
    · subst w
      norm_num [residual, fiber, f, v, P, Experiment.posterior, Fintype.sum_bool]
    · have he : fiber Finset.univ f w = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hw (mem_fiber.mp hx).2.symm
      rw [residual, he, Finset.sum_empty, abs_zero]
  · norm_num [riskOn, f, v, P, Function.comp_def, intervene, safeguarding, Loss.atProb,
      Loss.slope, Experiment.posterior, Fintype.sum_bool]

/-- Uniform features and a certain event, with exactly n + 1 atoms. -/
def certainExperiment (n : ℕ) : Experiment (Fin (n + 1)) where
  mass _ := 1 / ((n : ℝ) + 1)
  hit _ := 1 / ((n : ℝ) + 1)
  hit_nonneg _ := by positivity
  hit_le_mass _ := le_rfl
  mass_sum := by simp [ne_of_gt (show 0 < (n : ℝ) + 1 by positivity)]

theorem certain_posterior (n : ℕ) (x : Fin (n + 1)) :
    (certainExperiment n).posterior x = 1 := by
  have h : 0 < 1 / ((n : ℝ) + 1) := by positivity
  exact div_self h.ne'

/-- For every tolerance up to one half, unit misclassification loss at a single
tie attains the factor two against the constant negative action. -/
theorem sharp_normalized_coefficient {α : ℝ} (hα : 0 ≤ α) (hsmall : α ≤ 1 / 2) :
    ∃ (P : Experiment (Fin 1)) (f : Fin 1 → Score),
      Multicalibrated P f Set.univ α ∧
      riskOn P (safeguarding 1 1) Finset.univ (intervene 1 1 ∘ f) -
        riskOn P (safeguarding 1 1) Finset.univ (fun _ => false) = 2 * α := by
  classical
  let P : Experiment (Fin 1) :=
    { mass := fun _ => 1, hit := fun _ => 1 / 2 - α, hit_nonneg := fun _ => sub_nonneg.mpr hsmall,
      hit_le_mass := fun _ => by linarith, mass_sum := by simp }
  let v : Score := ⟨1 / 2, by constructor <;> norm_num⟩
  let f : Fin 1 → Score := fun _ => v
  refine ⟨P, f, ?_, ?_⟩
  · intro g _ w
    by_cases hw : w = v
    · subst w
      have hg : g = ∅ ∨ g = {0} := by
        by_cases hm : (0 : Fin 1) ∈ g
        · right
          ext x
          fin_cases x
          simp [hm]
        · left
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x
          fin_cases x
          exact hm
      rcases hg with rfl | rfl
      · simpa [residual, fiber] using hα
      · simp [residual, fiber, f, P, Experiment.posterior, v, sub_sub_cancel_left, abs_of_nonneg hα]
    · have he : fiber g f w = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hw (mem_fiber.mp hx).2.symm
      simpa [residual, he] using hα
  · norm_num [riskOn, P, f, v, Function.comp_def, intervene, safeguarding, Loss.atProb,
      Loss.slope, Experiment.posterior, Fin.sum_univ_succ]
    ring

/-- Distinct reports all lie strictly below the equal-cost threshold. -/
def lowGrid {n : ℕ} (i : Fin (n + 1)) : Score :=
  ⟨(i.val : ℝ) / (4 * ((n : ℝ) + 1)), by
    have hi : (i.val : ℝ) < (n : ℝ) + 1 := by exact_mod_cast i.isLt
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity)).2
      linarith [Nat.cast_nonneg (α := ℝ) n]⟩

theorem lowGrid_injective (n : ℕ) : Function.Injective (@lowGrid n) := by
  intro i j hij
  have he := congrArg Subtype.val hij
  change (i.val : ℝ) / (4 * ((n : ℝ) + 1)) = (j.val : ℝ) / (4 * ((n : ℝ) + 1)) at he
  apply Fin.ext
  exact_mod_cast (div_left_inj₀ (by positivity : 4 * ((n : ℝ) + 1) ≠ 0)).mp he

theorem lowGrid_action {n : ℕ} (i : Fin (n + 1)) : intervene 1 1 (lowGrid i) = false := by
  have hi : (i.val : ℝ) < (n : ℝ) + 1 := by exact_mod_cast i.isLt
  have h : (lowGrid i : ℝ) < 1 / 2 := by
    apply (div_lt_iff₀ (by positivity : 0 < 4 * ((n : ℝ) + 1))).2
    linarith [Nat.cast_nonneg (α := ℝ) n]
  simp [intervene, show ¬ (1 : ℝ) ≤ (1 + 1) * (lowGrid i : ℝ) by linarith]

/-- Every subset passes the audit: an injective forecast puts at most one
atom in each cell, and a single atom has mass 1 / (n + 1). -/
theorem lowGrid_multicalibrated (n : ℕ) :
    Multicalibrated (certainExperiment n) lowGrid Set.univ (1 / ((n : ℝ) + 1)) := by
  classical
  intro g _ v
  by_cases h : (fiber g lowGrid v).Nonempty
  · obtain ⟨i, hi⟩ := h
    have he : fiber g lowGrid v = {i} := by
      ext j
      rw [Finset.mem_singleton]
      exact ⟨fun hj => lowGrid_injective n ((mem_fiber.mp hj).2.trans (mem_fiber.mp hi).2.symm),
        fun e => e ▸ hi⟩
    rw [residual, he, Finset.sum_singleton, certain_posterior]
    change |1 / ((n : ℝ) + 1) * (1 - (v : ℝ))| ≤ _
    rw [abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr v.property.2))]
    exact mul_le_of_le_one_right (by positivity) (by linarith [v.property.1])
  · rw [residual, Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty, abs_zero]
    positivity

/-- Despite passing every group audit, the score rule incurs the largest possible
normalized regret against the constant positive action. -/
theorem lowGrid_regret (n : ℕ) :
    riskOn (certainExperiment n) (safeguarding 1 1) Finset.univ (intervene 1 1 ∘ lowGrid) -
      riskOn (certainExperiment n) (safeguarding 1 1) Finset.univ (fun _ => true) = 1 := by
  simpa [riskOn, Function.comp_def, lowGrid_action, certain_posterior, safeguarding,
    Loss.atProb, Loss.slope] using (certainExperiment n).mass_sum

/-- No constant independent of the number of scores can multiply the per-cell
tolerance, even for one fixed loss, a constant comparator, and all groups audited. -/
theorem no_level_independent_constant (K : ℝ) :
    ∃ n : ℕ, Multicalibrated (certainExperiment n) lowGrid Set.univ (1 / ((n : ℝ) + 1)) ∧
      K * (1 / ((n : ℝ) + 1)) <
        riskOn (certainExperiment n) (safeguarding 1 1) Finset.univ (intervene 1 1 ∘ lowGrid) -
          riskOn (certainExperiment n) (safeguarding 1 1) Finset.univ (fun _ => true) := by
  obtain ⟨n, hn⟩ := exists_nat_gt K
  refine ⟨n, lowGrid_multicalibrated n, ?_⟩
  rw [lowGrid_regret, mul_one_div, div_lt_one (by positivity)]
  linarith

end Witnesses

/- Check the transitive foundational dependencies of every theorem in this namespace. -/
run_cmd
  let ns ← Lean.getCurrNamespace
  let mut checked := 0
  for (name, info) in (← Lean.getEnv).constants.map₂.toList do
    if ns.isPrefixOf name && info matches .thmInfo _ then
      checked := checked + 1
      for dep in ← Lean.collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
          throwError "{name} depends on {dep}"
  if checked == 0 then throwError "No local theorems found"
  Lean.logInfo m!"Foundational dependencies checked for {checked} theorems."

end

end DDF.FrontierDiscovery.UniversalCalibrationAndOmnipredictionBounds
