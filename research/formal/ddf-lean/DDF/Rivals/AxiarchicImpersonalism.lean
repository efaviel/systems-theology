import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Value-sensitive impersonalism

An impersonal principle of instantiation can use an objective ordering of possible
histories. The language of selection has places for feasibility, value and actuality.
Personal intention enters only in an extension. The results below distinguish the
content of this principle from particular hypotheses about welfare, prior weights,
bearer continuity and the provenance of interpersonal acts.
-/

namespace DDF.Rivals.AxiarchicImpersonalism

/-- Actuality realizes a greatest attainable value. A preorder permits ties and
incomparable alternatives. Existence of a greatest feasible element is substantive. -/
def AxiarchicPrinciple {W V : Type*} [Preorder V] (feasible : W → Prop)
    (value : W → V) (actual : W) : Prop :=
  feasible actual ∧ ∀ w, feasible w → value w ≤ value actual

theorem improvement_precludes_selection {W V : Type*} [Preorder V] {feasible : W → Prop}
    {value : W → V} (ascent : ∀ w, feasible w → ∃ v, feasible v ∧ value w < value v) :
    ¬ ∃ actual, AxiarchicPrinciple feasible value actual := by
  rintro ⟨actual, ha, best⟩
  obtain ⟨v, hv, improves⟩ := ascent actual ha
  exact (not_lt_of_ge (best v hv)) improves

theorem unbounded_ascent_precludes_instantiation :
    ¬ ∃ actual, AxiarchicPrinciple (fun _ : ℕ => True) id actual := by
  exact improvement_precludes_selection fun n _ => ⟨n + 1, trivial, Nat.lt_succ_self n⟩

section ScientificHistory

/-- The constant sets the first displacement. Later values of the trajectory are free. -/
structure Cosmos (n : ℕ) where
  setting : Fin (n + 2)
  trace : ℕ → ℕ

def Accessible {n : ℕ} (w : Cosmos n) : Prop :=
  w.trace 0 = 0 ∧ w.trace 1 = w.setting.val + 1

/-- The psychophysical bridge in this example assigns one unit of conscious flourishing
per epoch in which the substrate's displacement meets a physiological requirement. -/
def flourishing {n : ℕ} (w : Cosmos n) (t : ℕ) : ℕ :=
  if w.trace (t + 1) = w.trace t + 2 then 1 else 0

def thriving (n : ℕ) : Cosmos n := ⟨⟨1, by omega⟩, fun t => 2 * t⟩

theorem all_settings_accessible {n : ℕ} (k : Fin (n + 2)) :
    ∃ w : Cosmos n, Accessible w ∧ w.setting = k := by
  exact ⟨⟨k, fun t => t * (k.val + 1)⟩, by simp [Accessible], rfl⟩

theorem thriving_selected (n : ℕ) :
    AxiarchicPrinciple Accessible flourishing (thriving n) := by
  refine ⟨by simp [Accessible, thriving], fun w _ t => ?_⟩
  simp [flourishing, thriving, Nat.mul_add]
  split <;> simp

/-- Within an arbitrarily wide parameter range and with unrestricted future traces,
pointwise optimization recovers a unique tuning and an equation at every time. -/
theorem selection_iff_tuned_linear_history {n : ℕ} (w : Cosmos n) :
    AxiarchicPrinciple Accessible flourishing w ↔
      w.setting.val = 1 ∧ ∀ t, w.trace t = 2 * t := by
  constructor
  · rintro ⟨⟨initial, calibration⟩, best⟩
    have step (t : ℕ) : w.trace (t + 1) = w.trace t + 2 := by
      have h := best (thriving n) (thriving_selected n).1 t
      by_contra failure
      simp [flourishing, thriving, Nat.mul_add, failure] at h
    have law (t : ℕ) : w.trace t = 2 * t := by
      induction t with
      | zero => simpa using initial
      | succ t ih => rw [step, ih, Nat.mul_succ]
    exact ⟨by have h := law 1; omega, law⟩
  · rintro ⟨tuning, law⟩
    refine ⟨by simp [Accessible, tuning, law], fun v _ t => ?_⟩
    simp [flourishing, law, Nat.mul_add]
    split <;> simp

theorem selected_flourishes_at_every_epoch {n : ℕ} {w : Cosmos n}
    (h : AxiarchicPrinciple Accessible flourishing w) (t : ℕ) : flourishing w t = 1 := by
  have law := ((selection_iff_tuned_linear_history w).mp h).2
  simp [flourishing, law, Nat.mul_add]

/-- The profile realized by the reference history weakly dominates every contender.
Any aggregation strictly respecting Pareto improvements selects the same histories. -/
theorem strict_aggregation_preserves_selection {V : Type*} [Preorder V]
    (aggregate : (ℕ → ℕ) → V) (responsive : StrictMono aggregate) {n : ℕ} (w : Cosmos n) :
    AxiarchicPrinciple Accessible (aggregate ∘ flourishing) w ↔
      AxiarchicPrinciple Accessible flourishing w := by
  have ref := thriving_selected n
  constructor
  · rintro ⟨ha, best⟩
    have back : flourishing (thriving n) ≤ flourishing w := by
      by_contra h
      exact (not_lt_of_ge (best (thriving n) ref.1))
        (responsive (lt_of_le_not_ge (ref.2 w ha) h))
    exact ⟨ha, fun v hv => (ref.2 v hv).trans back⟩
  · rintro ⟨ha, best⟩
    exact ⟨ha, fun v hv => responsive.monotone (best v hv)⟩

/-- The same setting and any prescribed finite prefix can coexist with a later failure.
This separates the prediction about future history from calibration and past data. -/
theorem finite_record_allows_breakdown (n cutoff : ℕ) :
    ∃ w : Cosmos n, Accessible w ∧ w.setting = (thriving n).setting ∧
      (∀ t ≤ cutoff, w.trace t = (thriving n).trace t) ∧
      ¬ AxiarchicPrinciple Accessible flourishing w := by
  let w : Cosmos n := ⟨(thriving n).setting, fun t => if t ≤ cutoff + 1 then 2 * t else 0⟩
  refine ⟨w, by simp [Accessible, w, thriving], rfl, ?_, ?_⟩
  · intro t ht
    simp [w, thriving, show t ≤ cutoff + 1 by omega]
  · intro selected
    have h := ((selection_iff_tuned_linear_history w).mp selected).2 (cutoff + 2)
    simp [w] at h

end ScientificHistory

section PersonalComparison

variable {W V : Type*} [Preorder V]

/-- A perfectly value-aligned chooser intends a feasible best world and successfully
realizes that intention. Distinct motives may accompany the very same intention. -/
structure PersonalRealization (M : Type*) (feasible : W → Prop) (value : W → V) where
  motive : M
  intended : W
  actual : W
  wise : AxiarchicPrinciple feasible value intended
  effective : actual = intended

/-- Equality of the full ranges of observable predictions, for any observation map. -/
theorem same_scientific_predictions {M O : Type*} (m : M) (feasible : W → Prop)
    (value : W → V) (observe : W → O) (o : O) :
    (∃ p : PersonalRealization M feasible value, observe p.actual = o) ↔
      ∃ w, AxiarchicPrinciple feasible value w ∧ observe w = o := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.intended, p.wise, p.effective ▸ hp⟩
  · rintro ⟨w, hw, ho⟩
    exact ⟨⟨m, w, w, hw, rfl⟩, ho⟩

structure MotivePrior (M : Type*) [Fintype M] where
  mass : M → ℚ
  nonnegative : ∀ m, 0 ≤ mass m
  normalized : ∑ m, mass m = 1

/-- With common likelihood conditional on each motive, marginalization over all
motives restores the class likelihood. The class prior is charged only once. -/
theorem marginal_scientific_weight {M : Type*} [Fintype M] (μ : MotivePrior M)
    (prior likelihood : ℚ) :
    prior * (∑ m, μ.mass m * likelihood) = prior * likelihood := by
  rw [← Finset.sum_mul, μ.normalized, one_mul]

/-- In a stipulated binary description language each additional bit halves prior mass. -/
def codeWeight (bits : ℕ) : ℚ := (1 / 2 : ℚ) ^ bits

theorem prior_hinge_on_shared_science (impersonalBits personalBits : ℕ)
    {likelihood : ℚ} (positive : 0 < likelihood) :
    codeWeight personalBits * likelihood < codeWeight impersonalBits * likelihood ↔
      impersonalBits < personalBits := by
  rw [mul_lt_mul_iff_left₀ positive]
  exact (pow_right_strictAnti₀ (by norm_num : (0 : ℚ) < 1 / 2) (by norm_num)).lt_iff_gt

theorem extra_agency_bits_cost (shared extra : ℕ) {likelihood : ℚ} (h : 0 < likelihood) :
    codeWeight (shared + (extra + 1)) * likelihood < codeWeight shared * likelihood :=
  (prior_hinge_on_shared_science _ _ h).2 (by omega)

/-- A longer personal description can still win on discriminating evidence. -/
theorem evidence_needed_for_extra_bits (shared extra : ℕ) (impersonal personal : ℚ) :
    codeWeight shared * impersonal < codeWeight (shared + extra) * personal ↔
      (2 : ℚ) ^ extra * impersonal < personal := by
  unfold codeWeight
  rw [pow_add, mul_assoc, mul_lt_mul_iff_right₀ (pow_pos (by norm_num : (0 : ℚ) < 1 / 2) shared)]
  rw [div_pow, one_pow, one_div, inv_mul_eq_div, lt_div_iff₀ (pow_pos (by norm_num) extra),
    mul_comm impersonal]

/-- Connect the scientific model to the prior comparison. Any common measuring
instrument on the full trajectory supplies the same reading likelihood in each
personal realization. Only the total code lengths decide this comparison. -/
theorem shared_trace_prior_hinge {M : Type*} [Fintype M] (μ : MotivePrior M) {n : ℕ}
    (personal : M → PersonalRealization M (@Accessible n) flourishing)
    (instrument : (ℕ → ℕ) → ℚ) (positive : 0 < instrument (thriving n).trace)
    (impersonalBits personalBits : ℕ) :
    codeWeight personalBits *
        (∑ m, μ.mass m * instrument (personal m).actual.trace) <
      codeWeight impersonalBits * instrument (thriving n).trace ↔
      impersonalBits < personalBits := by
  have shared (m : M) : (personal m).actual.trace = (thriving n).trace := by
    rw [(personal m).effective]
    exact funext (((selection_iff_tuned_linear_history _).mp (personal m).wise).2)
  simp_rw [shared]
  rw [marginal_scientific_weight]
  exact prior_hinge_on_shared_science _ _ positive

/-- A concrete comparison uses two positively weighted motives, a noisy measurement
at time five, and model descriptions of one and two bits. The masses are unnormalized
posterior weights for the two whole accounts. -/
theorem two_motive_comparison (n : ℕ) :
    ∃ (μ : MotivePrior Bool) (p : Bool → PersonalRealization Bool (@Accessible n) flourishing),
      (∀ m, 0 < μ.mass m) ∧ (p false).motive ≠ (p true).motive ∧
      let sensor := fun x : ℕ → ℕ => if x 5 = 10 then (3 / 4 : ℚ) else 1 / 4
      codeWeight 1 * sensor (thriving n).trace = 3 / 8 ∧
      codeWeight 2 * (∑ m, μ.mass m * sensor (p m).actual.trace) = 3 / 16 := by
  let μ : MotivePrior Bool := {
    mass := fun m => if m then 1 / 4 else 3 / 4
    nonnegative := fun m => by cases m <;> norm_num
    normalized := by norm_num [Fintype.sum_bool] }
  let p (m : Bool) : PersonalRealization Bool (@Accessible n) flourishing :=
    ⟨m, thriving n, thriving n, thriving_selected n, rfl⟩
  refine ⟨μ, p, fun m => ?_, Bool.false_ne_true, ?_⟩
  · cases m <;> norm_num [μ]
  · norm_num [codeWeight, thriving, Fintype.sum_bool, μ, p]

end PersonalComparison

section QualitativeDescriptions

variable {W B Q V : Type*}

/-- A qualitative description records attributes and relational structure on bearers.
An attribute may itself be a time-indexed life history. -/
structure Description (B Q : Type*) where
  quality : B → Q
  related : B → B → Prop

def QualIso (x y : Description B Q) : Prop :=
  ∃ e : B ≃ B, (∀ b, x.quality b = y.quality (e b)) ∧
    ∀ b c, x.related b c ↔ y.related (e b) (e c)

def viewSetoid (view : W → Description B Q) : Setoid W where
  r x y := QualIso (view x) (view y)
  iseqv := {
    refl := fun _ => ⟨Equiv.refl B, fun _ => rfl, fun _ _ => Iff.rfl⟩
    symm := by
      rintro x y ⟨e, hq, hr⟩
      refine ⟨e.symm, fun b => ?_, fun b c => ?_⟩
      · simpa using (hq (e.symm b)).symm
      · simpa using (hr (e.symm b) (e.symm c)).symm
    trans := by
      rintro x y z ⟨e, hq, hr⟩ ⟨f, kq, kr⟩
      exact ⟨e.trans f, fun b => (hq b).trans (kq (e b)),
        fun b c => (hr b c).trans (kr (e b) (e c))⟩ }

def appearance (view : W → Description B Q) (w : W) : Quotient (viewSetoid view) :=
  Quotient.mk (viewSetoid view) w

/-- Exact expressive boundary for an arbitrary score, with no additive or
utilitarian assumption. The reverse direction constructs the descended score. -/
theorem qualitative_factorization_iff (view : W → Description B Q) (score : W → V) :
    (∃ f : Quotient (viewSetoid view) → V, ∀ w, f (appearance view w) = score w) ↔
      ∀ x y, QualIso (view x) (view y) → score x = score y := by
  constructor
  · rintro ⟨f, hf⟩ x y h
    rw [← hf x, ← hf y]
    exact congrArg f (Quotient.sound h)
  · intro h
    exact ⟨Quotient.lift score (fun x y hxy => h x y hxy), fun _ => rfl⟩

/-- Feasibility may vary across worlds. Two available worlds with isomorphic
descriptions share optimal status whenever the score factors through the description. -/
theorem qualitative_selection_indifference [Preorder V] (view : W → Description B Q)
    (f : Quotient (viewSetoid view) → V) {feasible : W → Prop} {x y : W}
    (hx : feasible x) (hy : feasible y) (h : QualIso (view x) (view y)) :
    AxiarchicPrinciple feasible (f ∘ appearance view) x ↔
      AxiarchicPrinciple feasible (f ∘ appearance view) y := by
  have eqv : appearance view x = appearance view y := Quotient.sound h
  constructor
  · intro opt
    exact ⟨hy, fun z hz => (opt.2 z hz).trans (le_of_eq (congrArg f eqv))⟩
  · intro opt
    exact ⟨hx, fun z hz => (opt.2 z hz).trans (le_of_eq (congrArg f eqv.symm))⟩

end QualitativeDescriptions

namespace Repair

inductive Outcome where | heal | replace
  deriving DecidableEq

inductive Condition where | absent | injured | painless
  deriving DecidableEq

/-- Two possible bearers. Only the original exists at the time of injury. -/
def before (b : Bool) : Condition := if b then .absent else .injured

def after : Outcome → Bool → Condition
  | .heal, false | .replace, true => .painless
  | .heal, true | .replace, false => .absent

def endpoint (w : Outcome) : Description Bool Condition :=
  ⟨after w, fun _ _ => False⟩

def lives (w : Outcome) : Description Bool (Condition × Condition) :=
  ⟨fun b => (before b, after w b), fun _ _ => False⟩

theorem painless_duplicate_iso : QualIso (endpoint .heal) (endpoint .replace) := by
  let exchange : Bool ≃ Bool :=
    ⟨Bool.not, Bool.not, fun b => by cases b <;> rfl, fun b => by cases b <;> rfl⟩
  exact ⟨exchange, fun b => by cases b <;> rfl, fun _ _ => Iff.rfl⟩

/-- Both are genuine maxima on this two-intervention menu, for every endpoint score. -/
theorem both_interventions_optimal {V : Type*} [Preorder V]
    (f : Quotient (viewSetoid endpoint) → V) :
    ∀ w, AxiarchicPrinciple (fun _ => True) (f ∘ appearance endpoint) w := by
  have h : appearance endpoint .heal = appearance endpoint .replace :=
    Quotient.sound painless_duplicate_iso
  intro w
  refine ⟨trivial, fun v _ => ?_⟩
  cases v <;> cases w <;> simp [h]

/-- Someone who suffered is now painless. This uses only an existential over lives. -/
def Recovered (d : Description Bool (Condition × Condition)) : Prop :=
  ∃ b, d.quality b = (.injured, .painless)

theorem recovery_iso_invariant {x y : Description Bool (Condition × Condition)}
    (h : QualIso x y) : Recovered x ↔ Recovered y := by
  obtain ⟨e, hq, _⟩ := h
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨e b, (hq b).symm.trans hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨e.symm b, by simpa using (hq (e.symm b)).trans (by simpa using hb)⟩

theorem recovery_separates : Recovered (lives .heal) ∧ ¬ Recovered (lives .replace) := by
  refine ⟨⟨false, rfl⟩, ?_⟩
  rintro ⟨b, hb⟩
  cases b <;> contradiction

theorem histories_not_isomorphic : ¬ QualIso (lives .heal) (lives .replace) :=
  fun h => recovery_separates.2 ((recovery_iso_invariant h).mp recovery_separates.1)

/-- An impersonal ordering can reward this anonymous cross-time relation and
select healing uniquely. The endpoint projection discarded the needed information. -/
theorem recovery_selects_healing :
    ∃ score : Quotient (viewSetoid lives) → ℕ, ∀ w,
      AxiarchicPrinciple (fun _ => True) (score ∘ appearance lives) w ↔ w = .heal := by
  classical
  let reward (w : Outcome) := if Recovered (lives w) then 1 else 0
  obtain ⟨score, hs⟩ := (qualitative_factorization_iff lives reward).2 (by
    intro x y h
    simp only [reward, recovery_iso_invariant h])
  refine ⟨score, fun w => ?_⟩
  have hh : (score ∘ appearance lives) .heal = 1 := by
    simpa [Function.comp_def, reward, recovery_separates.1] using hs .heal
  have hr : (score ∘ appearance lives) .replace = 0 := by
    simpa [Function.comp_def, reward, recovery_separates.2] using hs .replace
  constructor
  · intro opt
    have h := opt.2 .heal trivial
    cases w <;> simp_all
  · rintro rfl
    refine ⟨trivial, fun v _ => ?_⟩
    cases v with
    | heal => exact le_rfl
    | replace => rw [hr, hh]; decide

end Repair

namespace Suffering

/-- Holding other goods fixed, any strictly harm-sensitive scale registers positive
harm below its zero-harm baseline. No cardinal measure of disvalue is needed here. -/
theorem positive_harm_lowers_value {V : Type*} [Preorder V] {scale : ℕ → V}
    (sensitive : StrictAnti scale) {harm : ℕ} (occurs : 0 < harm) :
    scale harm < scale 0 := sensitive occurs

structure Ledger where
  goods : ℤ
  horrors : ℕ

def net (rate : ℕ) (w : Ledger) : ℤ := w.goods - (rate : ℤ) * w.horrors

theorem exact_horror_debit (rate : ℕ) (w : Ledger) :
    w.goods - net rate w = (rate : ℤ) * w.horrors := by
  simp [net]

theorem debit_strictly_positive {rate : ℕ} (charged : 0 < rate) {w : Ledger}
    (occurs : 0 < w.horrors) : 0 < w.goods - net rate w := by
  rw [exact_horror_debit]
  exact mul_pos (Int.natCast_pos.mpr charged) (Int.natCast_pos.mpr occurs)

/-- Each feasible alternative imposes a lower bound on the offsetting goods in
a selected world. This is an iff even when the best attainable world contains horror. -/
theorem compensation_iff (rate : ℕ) (feasible : Ledger → Prop) (actual : Ledger) :
    AxiarchicPrinciple feasible (net rate) actual ↔
      feasible actual ∧ ∀ alt, feasible alt →
        (rate : ℤ) * ((actual.horrors : ℤ) - alt.horrors) ≤ actual.goods - alt.goods := by
  unfold AxiarchicPrinciple net
  simp only [mul_sub]
  constructor <;> rintro ⟨ha, h⟩ <;> refine ⟨ha, fun alt hf => ?_⟩ <;>
    have := h alt hf <;> omega

/-- Ten units of goods with one horror beat six with none at rate three, while
the winning world still bears a debit of three. Both alternatives are feasible. -/
theorem selected_with_real_cost :
    let afflicted : Ledger := ⟨10, 1⟩
    let safe : Ledger := ⟨6, 0⟩
    AxiarchicPrinciple (fun w => w = afflicted ∨ w = safe) (net 3) afflicted ∧
      net 3 safe < net 3 afflicted ∧ afflicted.goods - net 3 afflicted = 3 := by
  dsimp only
  refine ⟨⟨Or.inl rfl, ?_⟩, by decide, by decide⟩
  rintro alt (rfl | rfl) <;> decide

/-- An optional evidential bridge. Start with reference probability p of observing
horror. Multiply the weight of that event by d, leave its complement at weight one,
and renormalize. A genuine discount gives a strict likelihood penalty. -/
theorem horror_discount_lowers_likelihood {p d : ℚ} (possible : 0 < p)
    (avoidable : p < 1) (positive : 0 < d) (discount : d < 1) :
    p * d / ((1 - p) + p * d) < p := by
  have denom := add_pos (sub_pos.mpr avoidable) (mul_pos possible positive)
  rw [div_lt_iff₀ denom]
  have strict := mul_pos (sub_pos.mpr avoidable) (sub_pos.mpr discount)
  nlinarith [mul_pos possible strict]

end Suffering

namespace Agency

/-- An event identifies a directed act. Releases refer to a particular wrong.
Undertakings and performances refer to the terms of a particular undertaking. -/
inductive Act where
  | address
  | release (wrong : ℕ)
  | undertake (terms : ℕ)
  | fulfill (terms : ℕ)
  deriving DecidableEq

structure Archive (P : Type*) where
  event : P → P → ℕ → Act → Prop
  standing : P → P → ℕ → Prop

inductive Practice where | address | forgiveness | historicalCovenant

/-- Each practice requires an issuer and a distinct recipient. Forgiveness requires
standing to release the specified wrong. A kept covenant requires matching parties,
terms and a later fulfillment. -/
def Performed {P : Type*} (history : Archive P) (p : P) : Practice → Prop
  | .address => ∃ q t, p ≠ q ∧ history.event p q t .address
  | .forgiveness => ∃ q wrong t, p ≠ q ∧ history.standing p q wrong ∧
      history.event p q t (.release wrong)
  | .historicalCovenant => ∃ q terms t u, p ≠ q ∧ t < u ∧
      history.event p q t (.undertake terms) ∧ history.event p q u (.fulfill terms)

/-- An interpretation of the same world and historical records may locate agency
at different metaphysical levels. Ordinary persons can act in an impersonal cosmos. -/
structure Interpretation (W P : Type*) where
  world : W
  history : Archive P
  personAtSource : P → Prop

def FromSource {W P : Type*} (i : Interpretation W P) (k : Practice) : Prop :=
  ∃ p, i.personAtSource p ∧ Performed i.history p k

def ImpersonalAxiarchy {W P V : Type*} [Preorder V] (i : Interpretation W P)
    (feasible : W → Prop) (value : W → V) : Prop :=
  AxiarchicPrinciple feasible value i.world ∧ ¬ ∃ p, i.personAtSource p

/-- Attributing even one of the three acts to ultimate reality entails source-level
personal agency. The proof leaves the origin of creaturely agents unrestricted. -/
theorem source_agency_necessary {W P : Type*} {i : Interpretation W P} {k : Practice}
    (attribution : FromSource i k) : ∃ p, i.personAtSource p := by
  obtain ⟨p, located, _⟩ := attribution
  exact ⟨p, located⟩

theorem impersonal_source_boundary {W P V : Type*} [Preorder V] {i : Interpretation W P}
    {feasible : W → Prop} {value : W → V} (impersonal : ImpersonalAxiarchy i feasible value)
    (k : Practice) : ¬ FromSource i k :=
  fun attribution => impersonal.2 (source_agency_necessary attribution)

/-- The speaker holds the claim concerning wrong 7, releases it, undertakes terms 9,
and later fulfills them. The other person hears the address and receives the release. -/
def testimony : Archive Bool where
  standing p q wrong := p = false ∧ q = true ∧ wrong = 7
  event p q t act := p = false ∧ q = true ∧
    ((t = 0 ∧ act = .address) ∨ (t = 1 ∧ act = .release 7) ∨
     (t = 2 ∧ act = .undertake 9) ∨ (t = 3 ∧ act = .fulfill 9))

theorem speaker_performs (k : Practice) : Performed testimony false k := by
  cases k with
  | address => exact ⟨true, 0, by norm_num [testimony]⟩
  | forgiveness => exact ⟨true, 7, 1, by norm_num [testimony]⟩
  | historicalCovenant => exact ⟨true, 9, 2, 3, by norm_num [testimony]⟩

theorem recipient_does_not_issue (k : Practice) : ¬ Performed testimony true k := by
  cases k <;> simp [Performed, testimony]

def reading (n : ℕ) (source : Bool → Prop) : Interpretation (Cosmos n) Bool :=
  ⟨thriving n, testimony, source⟩

/-- Joint consistency of a tuned and flourishing axiarchic world with real local
address, forgiveness and covenant, and an impersonal ultimate source. -/
theorem local_practices_in_impersonal_cosmos (n : ℕ) :
    ∃ i : Interpretation (Cosmos n) Bool, ImpersonalAxiarchy i Accessible flourishing ∧
      ∀ k, (∃ p, Performed i.history p k) ∧ ¬ FromSource i k := by
  let i := reading n (fun _ => False)
  have imp : ImpersonalAxiarchy i Accessible flourishing :=
    ⟨thriving_selected n, by simp [i, reading]⟩
  exact ⟨i, imp, fun k => ⟨⟨false, speaker_performs k⟩, impersonal_source_boundary imp k⟩⟩

/-- For this archive there is exactly one possible issuer of each practice.
Source attribution is equivalent to locating that speaker at the source. -/
theorem attribution_iff_speaker_at_source (n : ℕ) (source : Bool → Prop) (k : Practice) :
    FromSource (reading n source) k ↔ source false := by
  constructor
  · rintro ⟨p, located, acts⟩
    cases p with
    | false => exact located
    | true => exact (recipient_does_not_issue k acts).elim
  · intro located
    exact ⟨false, located, speaker_performs k⟩

theorem personal_source_alone_insufficient (n : ℕ) :
    ∃ i : Interpretation (Cosmos n) Bool, AxiarchicPrinciple Accessible flourishing i.world ∧
      (∃ p, i.personAtSource p) ∧ ∀ k, ¬ FromSource i k := by
  refine ⟨reading n (fun p => p = true), thriving_selected n, ⟨true, rfl⟩, fun k h => ?_⟩
  have impossible := (attribution_iff_speaker_at_source n (fun p => p = true) k).mp h
  contradiction

/-- Even a complete physical trajectory and the entire interpersonal archive cannot
decide ultimate authorship across these interpretations. -/
theorem source_attribution_not_readable (n : ℕ) (k : Practice) :
    ¬ ∃ test : Cosmos n → Archive Bool → Prop, ∀ i : Interpretation (Cosmos n) Bool,
      AxiarchicPrinciple Accessible flourishing i.world →
      (test i.world i.history ↔ FromSource i k) := by
  rintro ⟨test, correct⟩
  have enacted := correct (reading n (fun p => p = false)) (thriving_selected n)
  have impersonal := correct (reading n (fun _ => False)) (thriving_selected n)
  have record := enacted.mpr ((attribution_iff_speaker_at_source ..).mpr rfl)
  exact (attribution_iff_speaker_at_source ..).mp (impersonal.mp record)

end Agency

end DDF.Rivals.AxiarchicImpersonalism
