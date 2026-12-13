import DDF.UnifiedReality.MetaphysicsAndTheology.GroundingUnityNecessityAndCausalAdequacy
import DDF.UnifiedReality.JusticeAndInstitutions.RootedDecisionAndIntrinsicGain
import Mathlib.Tactic.DeriveFintype

/-!
# How much can vary on the identical complete foundation?

Keep the full two-world order and both creatures. Their demands are one
and two on every quality axis. Use each formal level and causal capacity
as the realized stock and ceiling for the extraction test on that axis.
This identification of scales is an extra assumption of the experiment.
-/

namespace DDF.Research.AseityIndependence

open DDF.UnifiedReality.MetaphysicsAndTheology.GroundingUnityNecessityAndCausalAdequacy
open DDF.UnifiedReality.JusticeAndInstitutions.RootedDecisionAndIntrinsicGain
open DDF.Rivals.ClassicalThomisticSimplicity (Aseity)

set_option autoImplicit false

abbrev scope := twoWorldScope true

/-- The source, its worldwise reach, and actual simplicity and pure act
come from the earlier countermodel, before any valuation is chosen. -/
theorem common_foundation : CrossWorldFoundation scope 0 :=
  brute_impersonal_unique_necessary_foundation_countermodel.1

theorem universal_root (w : Bool) :
    (∀ x, Aseity (scope.order w) x ↔ x = 0) ∧
    (scope.order w).prior 0 (resident w) ∧
    (scope.order w).present (resident w) ∧
    ¬ (scope.order (!w)).present (resident w) := by
  have ne : resident w ≠ 0 := by cases w <;> decide
  refine ⟨?_, ⟨rfl, rfl, Or.inr rfl⟩, Or.inr rfl, ?_⟩
  · intro x
    constructor
    · rintro ⟨h | h, prior⟩
      · exact h
      · exact (prior 0 ⟨rfl, h, Or.inr rfl⟩).elim
    · rintro rfl
      exact ⟨Or.inl rfl, fun _ h => ne h.2.1.symm⟩
  · change ¬ (resident w = 0 ∨ resident w = resident (!w))
    cases w <;> decide

private theorem all_grounded (w : Bool) (x : Fin 3) (h : (scope.order w).present x) :
    Relation.ReflTransGen (scope.order w).prior 0 x := by
  rcases h with h | h
  · subst x
    exact .refl
  · exact .single ⟨rfl, h, Or.inr rfl⟩

/-- f is formal possession. The second vector provides a floor on capacity.
Taking the maximum spans every capacity vector that covers f. -/
def domain (f c : QualityProfile) : QualityDomain where
  formalProfile x i := if x = 0 then f i else x.val
  capacity x i := if x = 0 then max (f i) (c i) else x.val
  scale := (OrderIso.refl QualityProfile).toOrderEmbedding
  coversFormal := by
    intro x i
    by_cases e : x = 0 <;> simp [e]
  commonImprovement r s := ⟨r ⊔ s, le_sup_left, le_sup_right⟩

def Pays (f c : QualityProfile) (d : ℕ) : Prop :=
  ∀ i, d ≤ f i ∨ d < max (f i) (c i)

theorem actual_iff (f c : QualityProfile) :
    EminentAdequacy scope (domain f c) 0 ↔ Pays f c 1 := by
  constructor
  · intro h
    exact h 1 ⟨Or.inr rfl, by decide⟩
  · intro h x hx
    have eq : x = 1 := hx.1.resolve_left hx.2
    subst x
    exact h

theorem worldwide_iff (f c : QualityProfile) :
    AllWorldsEminentAdequacy scope (domain f c) 0 ↔ Pays f c 2 := by
  constructor
  · intro h
    exact h true 2 ⟨Or.inr rfl, by decide⟩
  · intro h w x hx
    have eq : x = resident w := hx.1.resolve_left hx.2
    subst x
    cases w
    · apply (actual_iff f c).mpr _ 1 hx
      intro i
      rcases h i with h | h
      · exact Or.inl (le_trans (by decide : 1 ≤ 2) h)
      · exact Or.inr (lt_trans (by decide : 1 < 2) h)
    · exact h

theorem transfer_iff (f c : QualityProfile) :
    (PurePerfectionTransfer scope (domain f c) 0 ↔ Pays f c 1) ∧
    (AllWorldsPurePerfectionTransfer scope (domain f c) 0 ↔ Pays f c 2) :=
  ⟨(purePerfection_transfer_iff_eminent_adequacy _ _ common_foundation.1.2.2.1).trans
      (actual_iff f c),
    (allWorlds_purePerfection_transfer_iff_eminent_adequacy _ _ all_grounded).trans
      (worldwide_iff f c)⟩

noncomputable def stock (f c : QualityProfile) (i : Fin 3) (x : Fin 3) : IntrinsicStock where
  e := (domain f c).formalProfile x i
  K := (domain f c).capacity x i
  nonneg := Nat.cast_nonneg _
  bounded := Nat.cast_le.mpr ((domain f c).coversFormal x i)

def unitTransfers (x y : Fin 3) : Set ℝ :=
  if x = 1 ∧ y = 0 then {1} else ∅

theorem available : FeasibleExtraction scope.actualOrder unitTransfers 0 1 1 :=
  ⟨.single (universal_root false).2.1, Or.inr rfl, by simp [unitTransfers], zero_le_one⟩

def Closed (f c : QualityProfile) : Prop :=
  ∀ i, ZeroPredatoryGain scope.actualOrder unitTransfers (stock f c i) 0

theorem closed_iff (f c : QualityProfile) : Closed f c ↔ ∀ i, c i ≤ f i := by
  unfold Closed
  apply forall_congr'
  intro i
  rw [zero_predatory_gain_iff_saturated _ _ _ _ ⟨1, 1, available, zero_lt_one⟩]
  change (f i : ℝ) = ↑(max (f i) (c i)) ↔ _
  rw [Nat.cast_inj, eq_comm, max_eq_left_iff]

/-- An observed gain of one unit is possible exactly on unsaturated axes. -/
theorem gain_one_iff (f c : QualityProfile) (i : Fin 3) :
    intrinsicGain (stock f c i 0).K (stock f c i 0).e 1 = 1 ↔ f i < c i := by
  rw [intrinsicGain_eq_min_gap, min_eq_right_iff]
  change (1 : ℝ) ≤ ↑(max (f i) (c i)) - (f i : ℝ) ↔ _
  rw [le_sub_iff_add_le, add_comm, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.cast_le]
  omega

/-- Six claims read off a valuation, with the same order throughout. -/
structure Pattern where
  intelligence : Bool
  intention : Bool
  goodness : Bool
  actual : Bool
  universal : Bool
  closed : Bool
  deriving DecidableEq, Fintype

def Pattern.axis (p : Pattern) (i : Fin 3) : Bool :=
  if i = 0 then p.intelligence else if i = 1 then p.intention else p.goodness

def Pattern.Legal (p : Pattern) : Prop :=
  (p.universal = true → p.actual = true) ∧
  ((∀ i, p.axis i = true) → p.actual = true) ∧
  (p.closed = true → p.actual = true → ∀ i, p.axis i = true)

instance (p : Pattern) : Decidable p.Legal := by
  unfold Pattern.Legal
  infer_instance

def Realizes (p : Pattern) (f c : QualityProfile) : Prop :=
  (Intelligent ((domain f c).formalProfile 0) ↔ p.intelligence = true) ∧
  (Intentional ((domain f c).formalProfile 0) ↔ p.intention = true) ∧
  (MorallyGood ((domain f c).formalProfile 0) ↔ p.goodness = true) ∧
  (EminentAdequacy scope (domain f c) 0 ↔ p.actual = true) ∧
  (AllWorldsEminentAdequacy scope (domain f c) 0 ↔ p.universal = true) ∧
  (Closed f c ↔ p.closed = true)

private theorem readings_iff (p : Pattern) (f c : QualityProfile) :
    Realizes p f c ↔
    (∀ i, 1 ≤ f i ↔ p.axis i = true) ∧
    (Pays f c 1 ↔ p.actual = true) ∧
    (Pays f c 2 ↔ p.universal = true) ∧
    ((∀ i, c i ≤ f i) ↔ p.closed = true) := by
  unfold Realizes
  rw [actual_iff, worldwide_iff, closed_iff]
  constructor
  · rintro ⟨x, y, z, rest⟩
    refine ⟨?_, rest⟩
    intro i
    fin_cases i
    · exact x
    · exact y
    · exact z
  · rintro ⟨axes, rest⟩
    exact ⟨axes 0, axes 1, axes 2, rest⟩

/-- Necessary constraints for arbitrary natural-valued stocks and capacities. -/
theorem necessary {p : Pattern} {f c : QualityProfile} (h : Realizes p f c) : p.Legal := by
  obtain ⟨axes, actual, universal, closed⟩ := (readings_iff p f c).mp h
  refine ⟨fun all => actual.mp ?_, fun all => actual.mp ?_, ?_⟩
  · intro i
    have hi := universal.mpr all i
    omega
  · exact fun i => Or.inl ((axes i).mpr (all i))
  · intro z a i
    have hc := closed.mpr z i
    have ha := actual.mpr a i
    apply (axes i).mp
    omega

def formal (p : Pattern) : QualityProfile :=
  fun i => if p.axis i then if p.universal then 2 else 1 else 0

def floorLevel (p : Pattern) : QualityProfile :=
  fun _ => if p.closed then 0 else if p.universal then 3 else if p.actual then 2 else 1

set_option maxHeartbeats 2000000 in
/-- A small representative for every admissible pattern. -/
theorem sufficient (p : Pattern) (h : p.Legal) : Realizes p (formal p) (floorLevel p) := by
  rw [readings_iff]
  revert h p
  unfold Pays
  decide +kernel

theorem classification (p : Pattern) : (∃ f c, Realizes p f c) ↔ p.Legal :=
  ⟨fun ⟨_, _, h⟩ => necessary h, fun h => ⟨_, _, sufficient p h⟩⟩

set_option maxHeartbeats 2000000 in
theorem exact_count :
    Fintype.card Pattern = 64 ∧ (Finset.univ.filter Pattern.Legal).card = 32 := by
  decide +kernel

/-- Keep capacity 3, each creature profile and the entire grounding scope
fixed. Only the three formal levels of the root vary between 0 and 1. -/
def levels (b : Fin 3 → Bool) : QualityProfile := fun i => if b i then 1 else 0
def ceiling : QualityProfile := fun _ => 3

noncomputable def response (b : Fin 3 → Bool) (i : Fin 3) (t : ℝ) : ℝ :=
  let v := stock (levels b) ceiling i 0
  intrinsicGain v.K v.e t

theorem response_eq (b : Fin 3 → Bool) (i : Fin 3) (t : ℝ) :
    response b i t = min (if b i then 2 else 3) t := by
  unfold response
  rw [intrinsicGain_eq_min_gap]
  cases e : b i <;> norm_num [stock, domain, ceiling, levels, e]

/-- The probe threshold is sharp. Above two is a counterfactual enlargement
of the menu, whereas the actual menu offers one unit. -/
theorem response_eq_iff (b c : Fin 3 → Bool) (i : Fin 3) (t : ℝ) :
    response b i t = response c i t ↔ b i = c i ∨ t ≤ 2 := by
  rw [response_eq, response_eq]
  cases b i <;> cases c i <;> simp <;>
    by_cases h : t ≤ 2
  all_goals
    first
    | simp [h, min_eq_right (show t ≤ 3 by linarith)]
    | simp [h, min_eq_left (le_of_not_ge h), ne_of_lt (lt_min (by norm_num : (2 : ℝ) < 3)
        (lt_of_not_ge h)), ne_of_gt (lt_min (by norm_num : (2 : ℝ) < 3) (lt_of_not_ge h))]

/-- Equality of the full vector of responses recovers all three formal
coordinates exactly when the tested amount crosses the common threshold. -/
theorem vector_test_iff (b c : Fin 3 → Bool) (t : ℝ) :
    (∀ i, response b i t = response c i t) ↔ b = c ∨ t ≤ 2 := by
  simp only [response_eq_iff]
  constructor
  · intro h
    by_cases e : t ≤ 2
    · exact Or.inr e
    · exact Or.inl (funext fun i => (h i).resolve_right e)
  · rintro (rfl | h)
    · exact fun _ => Or.inl rfl
    · exact fun _ => Or.inr h

theorem fixed_capacity_cube (b : Fin 3 → Bool) :
    let D := domain (levels b) ceiling
    CrossWorldFoundation scope 0 ∧
    (∀ i, D.capacity 0 i = 3) ∧
    (∀ w i, D.formalProfile (resident w) i = (resident w).val) ∧
    (Intelligent (D.formalProfile 0) ↔ b 0 = true) ∧
    (Intentional (D.formalProfile 0) ↔ b 1 = true) ∧
    (MorallyGood (D.formalProfile 0) ↔ b 2 = true) ∧
    AllWorldsEminentAdequacy scope D 0 ∧
    AllWorldsPurePerfectionTransfer scope D 0 ∧
    (∀ i, response b i 1 = 1) := by
  have pay : Pays (levels b) ceiling 2 := by
    intro i
    exact Or.inr (lt_of_lt_of_le (by decide : 2 < 3) (le_max_right _ _))
  refine ⟨common_foundation, ?_, ?_, ?_, ?_, ?_, (worldwide_iff _ _).mpr pay,
    (transfer_iff _ _).2.mpr pay, ?_⟩
  · intro i
    change max (levels b i) 3 = 3
    unfold levels
    split <;> decide
  · intro w i
    cases w <;> rfl
  · change 1 ≤ levels b 0 ↔ _
    cases e : b 0 <;> simp [levels, e]
  · change 1 ≤ levels b 1 ↔ _
    cases e : b 1 <;> simp [levels, e]
  · change 1 ≤ levels b 2 ↔ _
    cases e : b 2 <;> simp [levels, e]
  · intro i
    rw [response_eq]
    split <;> norm_num

/-!
## What if the two scales differ?

Only compare the two unused margins, with an arbitrary positive conversion
factor and a one-sided allowance. The levels in DDF are natural numbers.
Repeat the experiment on the nonnegative real line to isolate the role of
the grid. A tested amount is an available counterfactual, never a choice.
-/

namespace Calibration

def Compatible (f k d t b a tol : ℝ) (s : IntrinsicStock) : Prop :=
  0 ≤ f ∧ f ≤ k ∧ (d ≤ f ∨ d < k) ∧
  k - f ≤ a * (s.K - s.e) + tol ∧ intrinsicGain s.K s.e t ≤ b

/-- Eliminate the separate intrinsic scale before reasoning about formal levels. -/
theorem exists_stock {f k d t b a tol : ℝ} (hb : 0 ≤ b) (ha : 0 < a) (htol : 0 ≤ tol) :
    (∃ s, Compatible f k d t b a tol s) ↔
    0 ≤ f ∧ f ≤ k ∧ (d ≤ f ∨ d < k) ∧ (t ≤ b ∨ k - f ≤ a*b + tol) := by
  constructor
  · rintro ⟨s, hf, hk, pays, bound, gain⟩
    rw [intrinsicGain_eq_min_gap, min_le_iff] at gain
    refine ⟨hf, hk, pays, ?_⟩
    rcases gain with g | g
    · exact Or.inr (bound.trans (add_le_add_left (mul_le_mul_of_nonneg_left g ha.le) _))
    · exact Or.inl g
  · rintro ⟨hf, hk, pays, h | h⟩
    · let u := (k-f)/a
      have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hk) ha.le
      have he : a*u = k-f := mul_div_cancel₀ _ ha.ne'
      refine ⟨⟨0, u, le_rfl, hu⟩, hf, hk, pays, ?_, ?_⟩
      · change k-f ≤ a*(u-0)+tol
        rw [sub_zero, he]
        exact le_add_of_nonneg_right htol
      · rw [intrinsicGain_eq_min_gap]
        exact (min_le_right _ _).trans h
    · refine ⟨⟨0, b, le_rfl, hb⟩, hf, hk, pays, ?_, ?_⟩
      · simpa using h
      · rw [intrinsicGain_eq_min_gap]
        simp

/-- At equality the closest discrete rival already passes. -/
theorem grid_iff (q d : ℕ) (hq : 0 < q) (hd : q ≤ d)
    {t b a tol : ℝ} (hb : 0 ≤ b) (ha : 0 < a) (htol : 0 ≤ tol) :
    (∀ (f k : ℕ) (s : IntrinsicStock), Compatible f k d t b a tol s → q ≤ f) ↔
    b < t ∧ a*b + tol < (d:ℝ) + 2 - q := by
  constructor
  · intro h
    by_contra bad
    have q1 : ((↑(q-1) : ℝ)) = q - (1:ℝ) := Nat.cast_sub hq |>.trans (by simp)
    have qd : (q:ℝ) ≤ d := by exact_mod_cast hd
    have hr : ∃ s, Compatible (↑(q-1)) (↑(d+1)) d t b a tol s := by
      rw [exists_stock hb ha htol, q1, Nat.cast_add, Nat.cast_one]
      have : (1:ℝ) ≤ q := by exact_mod_cast hq
      refine ⟨by linarith, by linarith, Or.inr (by linarith), ?_⟩
      push Not at bad
      exact or_iff_not_imp_left.mpr fun ht => by linarith [bad (lt_of_not_ge ht)]
    obtain ⟨s, hs⟩ := hr
    have := h (q-1) (d+1) s hs
    omega
  · rintro ⟨test, small⟩ f k s hs
    obtain ⟨_, _, pays, alt⟩ := (exists_stock hb ha htol).mp ⟨s, hs⟩
    have margin := alt.resolve_left (not_le.mpr test)
    by_contra bad
    have fk : f + 1 ≤ q := by omega
    have fk' : (f:ℝ) + 1 ≤ q := by exact_mod_cast fk
    have qd : (q:ℝ) ≤ d := by exact_mod_cast hd
    have dk : d < k := by exact_mod_cast (pays.resolve_left (by linarith))
    have dk' : (d:ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt dk
    linarith

/-- In the continuous variant both strict inequalities matter. -/
theorem continuum_iff {q d t b a tol : ℝ} (hq : 0 < q) (hd : q ≤ d)
    (hb : 0 ≤ b) (ha : 0 < a) (htol : 0 ≤ tol) :
    (∀ (f k : ℝ) (s : IntrinsicStock), Compatible f k d t b a tol s → q ≤ f) ↔
    b < t ∧ a*b + tol ≤ d - q := by
  constructor
  · intro h
    have rule : ∀ ε : ℝ, 0 < ε → ε ≤ q → (t ≤ b ∨ d-q+2*ε ≤ a*b+tol) → False := by
      intro ε hp he heither
      have hr : ∃ s, Compatible (q-ε) (d+ε) d t b a tol s := by
        rw [exists_stock hb ha htol]
        refine ⟨by linarith, by linarith, Or.inr (by linarith), ?_⟩
        exact heither.imp_right fun hgap => by linarith
      obtain ⟨s, hs⟩ := hr
      linarith [h _ _ s hs]
    refine ⟨lt_of_not_ge fun ht => rule q hq le_rfl (Or.inl ht), ?_⟩
    by_contra! large
    let u := (a*b+tol-(d-q))/2
    exact rule (min q u) (lt_min hq (by unfold u; linarith)) (min_le_left _ _)
      (Or.inr (by have := min_le_right q u; unfold u at *; linarith))
  · rintro ⟨test, small⟩ f k s hs
    obtain ⟨_, _, pays, alt⟩ := (exists_stock hb ha htol).mp ⟨s, hs⟩
    have := alt.resolve_left (not_le.mpr test)
    rcases pays with h | h <;> linarith

/-- If the conversion is unknown and there is no additive error, only
an exact zero on a positive offer survives every finite positive rate. -/
theorem unknown_rate_iff {q d t b : ℝ} (hq : 0 < q) (hd : q ≤ d) (hb : 0 ≤ b) :
    (∀ a : ℝ, 0 < a → ∀ (f k : ℝ) (s : IntrinsicStock),
        Compatible f k d t b a 0 s → q ≤ f) ↔
    b = 0 ∧ 0 < t := by
  constructor
  · intro h
    have limit : ∀ a : ℝ, 0 < a → b < t ∧ a*b + 0 ≤ d-q :=
      fun a ha => (continuum_iff hq hd hb ha le_rfl).mp (h a ha)
    have test := (limit 1 one_pos).1
    refine ⟨?_, lt_of_le_of_lt hb test⟩
    by_contra hne
    have hp : 0 < b := lt_of_le_of_ne hb (Ne.symm hne)
    have pos : 0 < (d-q+1)/b := div_pos (by linarith) hp
    have small := (limit _ pos).2
    rw [div_mul_cancel₀ _ hp.ne'] at small
    linarith
  · rintro ⟨rfl, ht⟩ a ha
    exact (continuum_iff hq hd le_rfl ha le_rfl).mpr ⟨ht, by simpa using sub_nonneg.mpr hd⟩

end Calibration

/-!
## Separating active power from receptivity

Keep even the same formal levels for production and reception, but allow
two different ceilings. Only the active ceiling enters adequacy. Only the
receptive ceiling enters the gain test. No conversion is assumed.
-/

def SplitRealizes (p : Pattern) (f active receptive : QualityProfile) : Prop :=
  (Intelligent ((domain f active).formalProfile 0) ↔ p.intelligence = true) ∧
  (Intentional ((domain f active).formalProfile 0) ↔ p.intention = true) ∧
  (MorallyGood ((domain f active).formalProfile 0) ↔ p.goodness = true) ∧
  (EminentAdequacy scope (domain f active) 0 ↔ p.actual = true) ∧
  (AllWorldsEminentAdequacy scope (domain f active) 0 ↔ p.universal = true) ∧
  (Closed f receptive ↔ p.closed = true)

def Pattern.OpenLegal (p : Pattern) : Prop := ({ p with closed := false } : Pattern).Legal

instance (p : Pattern) : Decidable p.OpenLegal := by
  unfold Pattern.OpenLegal
  infer_instance

theorem split_classification (p : Pattern) :
    (∃ f active receptive, SplitRealizes p f active receptive) ↔ p.OpenLegal := by
  constructor
  · rintro ⟨f, a, r, intel, intent, good, act, both, _⟩
    let actual : Pattern := { p with closed := decide (∀ i, a i ≤ f i) }
    have h : Realizes actual f a :=
      ⟨intel, intent, good, act, both, (closed_iff f a).trans decide_eq_true_iff.symm⟩
    have legal := necessary h
    exact ⟨legal.1, legal.2.1, by simp⟩
  · intro h
    let openP := { p with closed := false }
    obtain ⟨f, a, intel, intent, good, act, both, _⟩ := (classification openP).mpr h
    refine ⟨f, a, fun i => if p.closed then f i else f i + 1, intel, intent, good, act, both, ?_⟩
    rw [closed_iff]
    cases hv : p.closed <;> simp

set_option maxHeartbeats 2000000 in
theorem split_count :
    (Finset.univ.filter Pattern.OpenLegal).card = 46 ∧
    (Finset.univ.filter fun p : Pattern => p.OpenLegal ∧ ¬p.Legal).card = 14 := by
  decide +kernel

/-- All three qualities may vary even with all-world transfer, identical
active ceilings and no intrinsic gain from any nonnegative offer. -/
theorem split_cube (b : Fin 3 → Bool) :
    AllWorldsPurePerfectionTransfer scope (domain (levels b) ceiling) 0 ∧
    Closed (levels b) (levels b) ∧
    ∀ (i : Fin 3) (t : ℝ), 0 ≤ t →
      intrinsicGain (stock (levels b) (levels b) i 0).K
        (stock (levels b) (levels b) i 0).e t = 0 := by
  refine ⟨(transfer_iff _ _).2.mpr (fun i => Or.inr ?_),
    (closed_iff _ _).mpr (fun _ => le_rfl), ?_⟩
  · exact lt_of_lt_of_le (by decide : 2 < 3) (le_max_right _ _)
  · intro i t ht
    rw [intrinsicGain_eq_min_gap]
    change min (↑(max (levels b i) (levels b i)) - (levels b i : ℝ)) t = 0
    rw [max_self, sub_self, min_eq_left ht]

end DDF.Research.AseityIndependence
