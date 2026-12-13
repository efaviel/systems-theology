import DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Binary tracking, interventions, constrained action and tails of settlement.
A disposition is a response function. The input distribution, attainable
actions and interpretation of a threshold are separate model choices. -/

namespace DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace
open Filter Set MeasureTheory Real
open scoped Topology
noncomputable section

/-- Conditional probability of choosing true at each of two equiprobable reasons. -/
structure Policy where
  yes : Bool → ℝ
  valid : ∀ r, yes r ∈ Icc (0 : ℝ) 1

def tracking (p : Policy) := (p.yes true + (1 - p.yes false)) / 2
def variance (p : Policy) :=
  (p.yes true * (1 - p.yes true) + p.yes false * (1 - p.yes false)) / 2

def follows : Policy := ⟨fun r => if r then 1 else 0, by intro r; cases r <;> simp⟩
def coin : Policy := ⟨fun _ => 1/2, by intro; constructor <;> norm_num⟩

/-- Exact frontiers over the whole binary channel, with attained maxima.
The variance is conditional on the reason, not the marginal variance. -/
theorem tracking_variance_frontier :
    tracking follows = 1 ∧ variance follows = 0 ∧
    tracking coin = 1/2 ∧ variance coin = 1/4 ∧
    ∀ p, variance p ≤ 1/4 ∧ tracking p ≤ 1 ∧
      (variance p = 1/4 → tracking p = 1/2) ∧
      (tracking p = 1 → variance p = 0) ∧
      (1/2 < tracking p → variance p < variance coin) := by
  refine ⟨by norm_num [tracking, follows], by norm_num [variance, follows],
          by norm_num [tracking, coin], by norm_num [variance, coin], ?_⟩
  intro p
  have h₁ := (p.valid true).2
  have h₂ := (p.valid false).1
  have bound : variance p + (tracking p - 1/2)^2 ≤ 1/4 := by
    unfold variance tracking
    nlinarith [sq_nonneg (p.yes true + p.yes false - 1)]
  refine ⟨by nlinarith [sq_nonneg (tracking p - 1/2)], by unfold tracking; linarith, ?_, ?_, ?_⟩
  · intro h
    nlinarith [sq_nonneg (tracking p - 1/2)]
  · intro h
    unfold tracking at h
    have t : p.yes true = 1 := by linarith
    have f : p.yes false = 0 := by linarith
    norm_num [variance, t, f]
  · intro h
    have hcoin : variance coin = 1/4 := by norm_num [variance, coin]
    nlinarith [sq_pos_of_pos (sub_pos.mpr h)]

inductive Mechanism | internal | clamp | proxy deriving DecidableEq

structure Menu where
  reason : Bool
  external : Bool
  proxy : Bool

def action (m : Mechanism) (s : Menu) : Bool :=
  match m with
  | .internal => s.reason
  | .clamp => s.external
  | .proxy => s.proxy

/-- Point mass on the chosen binary action. -/
def distribution (m : Mechanism) (s : Menu) (a : Bool) : ℝ :=
  if action m s = a then 1 else 0

def observe (m : Mechanism) (r : Bool) := distribution m ⟨r,r,r⟩
def authored (m : Mechanism) := ∀ e p : Bool,
  action m ⟨true,e,p⟩ ≠ action m ⟨false,e,p⟩

def probe (m : Mechanism) :=
  (action m ⟨true,false,false⟩, action m ⟨false,false,true⟩)

theorem intervention_separation :
    (∀ m, observe m = observe .internal) ∧
    (∀ m, authored m ↔ m = .internal) ∧ Function.Injective probe ∧
    ¬ ∃ recover : (Bool → Bool → ℝ) → Prop, ∀ m, recover (observe m) ↔ authored m := by
  have eqv : ∀ m, observe m = observe .internal := by intro m; cases m <;> rfl
  have iffA : ∀ m, authored m ↔ m = .internal := by
    intro m; cases m <;> simp [authored, action]
  refine ⟨eqv, iffA, ?_, ?_⟩
  · intro a b h
    cases a <;> cases b <;> simp_all [probe, action]
  · rintro ⟨f,hf⟩
    have h := (hf .internal).mpr ((iffA _).mpr rfl)
    rw [← eqv .clamp] at h
    exact absurd ((iffA _).mp ((hf _).mp h)) (by decide)

structure Agent where
  will : Bool → Bool
  ability : Bool → Bool
  assents : Bool
  forced : Bool

def Wills (a : Agent) (g : Bool) := a.will g = true
def HasCapacity (a : Agent) (g : Bool) := a.ability g = true
def Executes (a : Agent) (g : Bool) :=
  HasCapacity a g ∧ (a.forced = true ∨ (Wills a g ∧ a.assents = true))
def Impossible (a : Agent) (g : Bool) :=
  ∀ b : Bool, ¬ Executes {a with assents := b} g
def assist (a : Agent) (g : Bool) : Agent :=
  {a with ability := fun x => if x = g then true else a.ability x}

theorem willing_execution_separation :
    (∃ a g, Wills a g ∧ ¬ Executes a g ∧ ¬ Impossible a g ∧ ¬ ¬ Wills a g) ∧
    (∃ a g, Wills a g ∧ Impossible a g ∧ a.assents = true ∧ a.forced = false) ∧
    ∀ a g, Wills a g → ¬ HasCapacity a g → a.assents = true → a.forced = false →
      ¬ Executes a g ∧ Executes (assist a g) g ∧
      (assist a g).will = a.will ∧ (assist a g).forced = false ∧
      (∀ x, x ≠ g → (assist a g).ability x = a.ability x) ∧
      ¬ Executes {assist a g with assents := false} g := by
  refine ⟨⟨⟨id,id,false,false⟩, true, ?_⟩, ⟨⟨id,fun _ => false,true,false⟩, true, ?_⟩, ?_⟩
  · simp [Impossible, Executes, HasCapacity, Wills]
  · simp [Impossible, Executes, HasCapacity, Wills]
  · intro a g hw hc own free
    simp [Executes, assist, HasCapacity, Wills, own, free, show a.will g = true from hw] at hc ⊢
    aesop

/-- For threshold t the two attractors are t+1 and t-1. The same signal
changes the rate on both sides. At the threshold the state stays put. -/
def endpoint (t x : ℝ) := if x < t then t-1 else if t < x then t+1 else t
def persistence (u : ℝ) := 1 / (1+u)
def step (u t x : ℝ) := endpoint t x + persistence u * (x - endpoint t x)
def path (u t x : ℝ) (n : ℕ) :=
  endpoint t x + persistence u ^ n * (x - endpoint t x)

theorem bifurcation (u t a b : ℝ) (hu : 0 < u) (ha : a ∈ Ioo (t-1) t)
    (hb : b ∈ Ioo t (t+1)) :
    path u t a 0 = a ∧ path u t b 0 = b ∧ step u t t = t ∧
    (∀ n, path u t a (n+1) = step u t (path u t a n) ∧
           path u t b (n+1) = step u t (path u t b n)) ∧
    StrictAnti (path u t a) ∧ StrictMono (path u t b) ∧
    Tendsto (path u t a) atTop (𝓝 (t-1)) ∧ Tendsto (path u t b) atTop (𝓝 (t+1)) := by
  have h : 0 < persistence u := by unfold persistence; positivity
  have k : persistence u < 1 := by
    unfold persistence; exact (div_lt_one (by linarith : 0 < 1+u)).mpr (by linarith)
  have ea : endpoint t a = t-1 := by simp [endpoint, ha.2]
  have eb : endpoint t b = t+1 := by simp [endpoint, hb.1, not_lt.mpr hb.1.le]
  have left (n : ℕ) : path u t a n < t := by
    rw [path, ea]
    nlinarith [mul_le_mul_of_nonneg_right (show persistence u ^ n ≤ 1 from pow_le_one₀ h.le k.le) (sub_nonneg.mpr ha.1.le), ha.2]
  have right (n : ℕ) : t < path u t b n := by
    rw [path, eb]
    nlinarith [mul_le_mul_of_nonneg_right (show persistence u ^ n ≤ 1 from pow_le_one₀ h.le k.le) (sub_nonneg.mpr hb.2.le), hb.1]
  have lim (x : ℝ) : Tendsto (path u t x) atTop (𝓝 (endpoint t x)) := by
    unfold path
    simpa using (tendsto_const_nhds (x := endpoint t x)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one h.le k).mul_const (x - endpoint t x))
  refine ⟨by simp [path], by simp [path], by simp [step, endpoint], ?_, ?_, ?_,
    ea ▸ lim a, eb ▸ lim b⟩
  · intro n
    have l : endpoint t (path u t a n) = t-1 := by simp [endpoint, left n]
    have r : endpoint t (path u t b n) = t+1 := by simp [endpoint, right n, not_lt.mpr (right n).le]
    simp only [step, l, r]
    simp only [path, ea, eb, pow_succ]
    constructor <;> ring
  · apply strictAnti_nat_of_succ_lt
    intro n
    simp only [path, ea, pow_succ]
    exact add_lt_add_right (mul_lt_mul_of_pos_right
      (mul_lt_of_lt_one_right (pow_pos h n) k) (sub_pos.mpr ha.1)) _
  · apply strictMono_nat_of_lt_succ
    intro n
    simp only [path, eb, pow_succ]
    exact add_lt_add_right (mul_lt_mul_of_neg_right
      (mul_lt_of_lt_one_right (pow_pos h n) k) (sub_neg.mpr hb.2)) _

/-- A prehistory is a starting state and a signed formative increment.
A common start with unequal increments and unequal starts with a common
increment yield exactly the same two future trajectories. -/
theorem origin_underdetermination (u t a b : ℝ) (ha : a < t) (hb : t < b) :
    ∃ x y i j : ℝ, x ≠ y ∧ i ≠ j ∧
      path u t (x + 0) = path u t (t + i) ∧
      path u t (y + 0) = path u t (t + j) ∧
      path u t (x + 0) 0 ≠ path u t (y + 0) 0 := by
  refine ⟨a,b,a-t,b-t,by linarith,by linarith,?_,?_,?_⟩
  · rw [add_zero, add_sub_cancel]
  · rw [add_zero, add_sub_cancel]
  · simp [path, ne_of_lt (lt_trans ha hb)]

section Transfer
variable {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q]

/-- The equality on all measurable events is the density specification.
This prevents mass on a Q-null path from escaping the moment bound. -/
def Density (f : Ω → ℝ) := (∀ x, 0 ≤ f x) ∧
  ∀ S : Set Ω, MeasurableSet S → P.real S = ∫ x in S, f x ∂Q

def moment (f : Ω → ℝ) (α : ℝ) := ∫ x, f x ^ α ∂Q
def renyi (f : Ω → ℝ) (α : ℝ) := log (moment Q f α) / (α - 1)

omit [IsProbabilityMeasure P] in
theorem single_order_bound {α β K : ℝ} (h : α.HolderConjugate β)
    (f : Ω → ℝ) (df : Density P Q f) (hf : MemLp f (ENNReal.ofReal α) Q)
    (cap : renyi Q f α ≤ K) (S : Set Ω) (hs : MeasurableSet S) :
    P.real S ≤ (exp (K * (α - 1))) ^ (1 / α) * (Q.real S) ^ (1 / β) := by
  have ha : 1 < α := h.lt
  have hb : 0 < β := h.symm.pos
  have hm : moment Q f α ≤ exp (K * (α - 1)) := by
    rcases le_or_gt (moment Q f α) 0 with h₀|h₀
    · exact h₀.trans (exp_pos _).le
    rw [← Real.log_le_iff_le_exp h₀]
    exact (div_le_iff₀ (sub_pos.mpr ha)).mp cap
  let g := S.indicator (fun _ => (1 : ℝ))
  have hg : MemLp g (ENNReal.ofReal β) Q := (memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet
  have ng : 0 ≤ᵐ[Q] g := Filter.Eventually.of_forall fun x => by
    change 0 ≤ g x
    simp only [g, indicator]
    split <;> norm_num
  have nf : 0 ≤ᵐ[Q] f := Filter.Eventually.of_forall df.1
  have bound := integral_mul_le_Lp_mul_Lq_of_nonneg h nf ng hf hg
  have pr : (fun x => f x * g x) = S.indicator f := by
    funext x
    by_cases hx : x ∈ S <;> simp [g,hx]
  have pg : (fun x => g x ^ β) = S.indicator (1 : Ω → ℝ) := by
    funext x
    by_cases hx : x ∈ S <;> simp [g,hx,Real.zero_rpow hb.ne']
  rw [pr, pg, integral_indicator hs, integral_indicator_one hs] at bound
  rw [df.2 S hs]
  exact bound.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (df.1 x) _) hm
      (by have := h.pos; positivity)) (Real.rpow_nonneg measureReal_nonneg _))

theorem null_intersection (S : ℕ → Set Ω)
    (lim : Tendsto (fun n => P.real (S n)) atTop (𝓝 0)) : P (⋂ n, S n) = 0 := by
  apply (measureReal_eq_zero_iff).mp
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds lim
    fun n => measureReal_mono (iInter_subset S n)) measureReal_nonneg

/-- One fixed finite order suffices. The exponent 1/β is (α-1)/α.
The harmonic timing hypothesis is a bound on survival, not a crossing
of two likelihood ratios at a finite positive mass. -/
theorem single_order_transfer {α β K : ℝ} (h : α.HolderConjugate β)
    (f : Ω → ℝ) (df : Density P Q f) (hf : MemLp f (ENNReal.ofReal α) Q)
    (cap : renyi Q f α ≤ K) (S : ℕ → Set Ω) (hs : ∀ n, MeasurableSet (S n))
    (tail : ∀ n, Q.real (S n) ≤ 1 / ((n : ℝ) + 1)) :
    Tendsto (fun n => P.real (S n)) atTop (𝓝 0) ∧ P (⋂ n, S n) = 0 := by
  have lq := squeeze_zero (fun n => measureReal_nonneg (μ := Q) (s := S n)) tail
    tendsto_one_div_add_atTop_nhds_zero_nat
  have lim := (lq.rpow_const_nhds_zero (one_div_pos.mpr h.symm.pos)).const_mul
    (exp (K * (α - 1)) ^ (1 / α))
  rw [mul_zero] at lim
  have lp := squeeze_zero (fun n => measureReal_nonneg (μ := P) (s := S n))
    (fun n => single_order_bound P Q h f df hf cap _ (hs n)) lim
  exact ⟨lp, null_intersection P S lp⟩

/-- The essential bound on the density is the order-infinity cap. -/
theorem infinity_order_transfer {K : ℝ} (f : Ω → ℝ) (df : Density P Q f)
    (hf : Integrable f Q) (cap : ∀ᵐ x ∂Q, f x ≤ exp K)
    (S : ℕ → Set Ω) (hs : ∀ n, MeasurableSet (S n))
    (tail : Tendsto (fun n => Q.real (S n)) atTop (𝓝 0)) :
    (∀ n, P.real (S n) ≤ exp K * Q.real (S n)) ∧
    Tendsto (fun n => P.real (S n)) atTop (𝓝 0) ∧ P (⋂ n, S n) = 0 := by
  have bound (n : ℕ) : P.real (S n) ≤ exp K * Q.real (S n) := by
    rw [df.2 _ (hs n), mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact integral_mono_ae hf.integrableOn (integrable_const _) (ae_restrict_of_ae cap)
  have lim := tail.const_mul (exp K)
  rw [mul_zero] at lim
  have lp := squeeze_zero (fun n => measureReal_nonneg (μ := P) (s := S n)) bound lim
  exact ⟨bound, lp, null_intersection P S lp⟩

end Transfer

def intervalLaw : Measure ℝ := volume.restrict (Icc 0 1)
instance : IsProbabilityMeasure intervalLaw := by
  constructor
  simp [intervalLaw, Real.volume_Icc]

def shrinking (n : ℕ) := Icc (0 : ℝ) (1 / ((n : ℝ) + 1))
def deadline (S : ℕ → Set ℝ) := ∃ n, intervalLaw (S n) = 0

/-- The sample point zero is a possible path even though its mass is zero.
The second process has a probability deadline and the same possible path.
The empty process has no such path. -/
theorem settlement_countermodels :
    Antitone shrinking ∧
    (∀ n, intervalLaw.real (shrinking n) = 1 / ((n : ℝ) + 1)) ∧
    intervalLaw (⋂ n, shrinking n) = 0 ∧ ¬ deadline shrinking ∧
    (0 : ℝ) ∈ ⋂ n, shrinking n ∧
    deadline (fun _ => {0}) ∧ (0 : ℝ) ∈ ⋂ _ : ℕ, ({0} : Set ℝ) ∧
    deadline (fun _ => ∅) ∧ (⋂ _ : ℕ, (∅ : Set ℝ)) = ∅ := by
  have mass (n : ℕ) : intervalLaw.real (shrinking n) = 1 / ((n : ℝ) + 1) := by
    have le : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    have sub : shrinking n ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right le
    rw [intervalLaw, measureReal_def, Measure.restrict_apply (show MeasurableSet (shrinking n) from measurableSet_Icc),
        inter_eq_left.mpr sub, shrinking, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  have lim : Tendsto (fun n => intervalLaw.real (shrinking n)) atTop (𝓝 0) := by
    simp_rw [mass]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨?_,mass,null_intersection intervalLaw shrinking lim,?_,?_,
    ⟨0, by simp [intervalLaw]⟩,by simp,⟨0, by simp⟩,by ext x; simp⟩
  · intro i j hij
    exact Icc_subset_Icc_right (one_div_le_one_div_of_le (by positivity) (by gcongr))
  · rintro ⟨n,hn⟩
    have e := (measureReal_eq_zero_iff).mpr hn
    rw [mass] at e
    exact (by positivity : 0 < 1 / ((n : ℝ) + 1)).ne' e
  · exact mem_iInter.mpr fun n => ⟨le_rfl, by positivity⟩

/-- An attained harmonic tail meets the moment hypotheses at order two
with zero divergence and still lacks a finite deadline. -/
theorem order_two_without_deadline :
    Density intervalLaw intervalLaw (fun _ => 1) ∧
    renyi intervalLaw (fun _ => 1) 2 = 0 ∧
    Tendsto (fun n => intervalLaw.real (shrinking n)) atTop (𝓝 0) ∧
    ¬ deadline shrinking := by
  have df : Density intervalLaw intervalLaw (fun _ => 1) := by
    refine ⟨fun _ => zero_le_one, fun S _ => ?_⟩
    simp [setIntegral_const]
  have cap : renyi intervalLaw (fun _ => 1) 2 = 0 := by simp [renyi, moment]
  have tail := settlement_countermodels.2.1
  have lim := single_order_transfer intervalLaw intervalLaw Real.HolderConjugate.two_two
    (fun _ => 1) df (memLp_const _) cap.le shrinking (fun _ => measurableSet_Icc)
    (fun n => (tail n).le)
  exact ⟨df, cap, lim.1, settlement_countermodels.2.2.2.1⟩

/-- The same observed assent at every time has two different refusal tests. -/
theorem assent_countermodels :
    ∃ a b : Agent, a.forced = false ∧ b.forced = true ∧
      (∀ g, Executes a g ∧ Executes b g) ∧
      (∀ g, ¬ Executes {a with assents := false} g ∧ Executes {b with assents := false} g) ∧
      (∀ g, deadline (fun _ => {_x | ¬ Executes a g}) ∧ deadline (fun _ => {_x | ¬ Executes b g})) := by
  refine ⟨⟨fun _ => true,fun _ => true,true,false⟩,
    ⟨fun _ => false,fun _ => true,true,true⟩, ?_⟩
  simp [deadline, Executes, HasCapacity, Wills]

end
end DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace
