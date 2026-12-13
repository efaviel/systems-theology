import DDF.Foundations.ModalAndOntology
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total welfare, average welfare and the long future

Welfare is cardinal and interpersonally comparable. Equal changes enter the total with equal
weight, wherever and whenever they occur. Population comparisons use a common neutral zero.
State spaces and realized populations are finite, with no common upper bound on population
size. Choices use finite menus or a divisible resource. An identified bearer's entitlement
can be supplied independently of welfare.
-/

namespace DDF.Rivals.TotalUtilitarianismAndLongtermism

open scoped BigOperators

noncomputable section

variable {B A Ω : Type*}

/-- The feasible menu is part of the choice problem. Ties permit every maximizing act. -/
def Maximizes (score : A → ℝ) (menu : Finset A) (a : A) : Prop :=
  a ∈ menu ∧ ∀ b ∈ menu, score b ≤ score a

theorem maximizer_exists (score : A → ℝ) {menu : Finset A} (h : menu.Nonempty) :
    ∃ a, Maximizes score menu a :=
  menu.exists_max_image score h

/-- In the two-act menu, false keeps the reference outcome and true adopts the alternative. -/
def BinaryChoice (keep adopt : ℝ) (b : Bool) : Prop :=
  Maximizes (fun take => if take then adopt else keep) Finset.univ b

theorem binary_adopt_iff (keep adopt : ℝ) : BinaryChoice keep adopt true ↔ keep ≤ adopt := by
  simp [BinaryChoice, Maximizes, Bool.forall_bool]

theorem binary_keep_iff (keep adopt : ℝ) : BinaryChoice keep adopt false ↔ adopt ≤ keep := by
  simp [BinaryChoice, Maximizes, Bool.forall_bool]

theorem unique_adoption_iff (keep adopt : ℝ) :
    (∀ b, BinaryChoice keep adopt b ↔ b = true) ↔ keep < adopt := by
  simp [Bool.forall_bool, binary_keep_iff, binary_adopt_iff]
  exact le_of_lt

/-- On an arbitrary nonempty menu, violation is compulsory exactly when one violating
act strictly beats every compliant act. A tie at the optimum leaves compliance available. -/
theorem forced_violation_iff (score : A → ℝ) {menu : Finset A} (hm : menu.Nonempty)
    (complies : A → Prop) :
    (∀ a, Maximizes score menu a → ¬ complies a) ↔
      ∃ b ∈ menu, ¬ complies b ∧ ∀ a ∈ menu, complies a → score a < score b := by
  constructor
  · intro forced
    obtain ⟨b, hb⟩ := maximizer_exists score hm
    refine ⟨b, hb.1, forced b hb, fun a ha hc => ?_⟩
    apply lt_of_le_of_ne (hb.2 a ha)
    intro he
    exact forced a ⟨ha, fun x hx => (hb.2 x hx).trans he.ge⟩ hc
  · rintro ⟨b, hb, _, beats⟩ a ha hc
    exact (beats a ha.1 hc).not_ge (ha.2 b hb)

def total [Fintype B] (u : B → ℝ) : ℝ := ∑ i, u i

/-- Average welfare is a criterion on nonempty worlds. -/
def average [Fintype B] [Nonempty B] (u : B → ℝ) : ℝ := total u / Fintype.card B

theorem total_relabel {C : Type*} [Fintype B] [Fintype C] (e : B ≃ C) (u : C → ℝ) :
    total (fun i => u (e i)) = total u :=
  e.sum_comp u

theorem average_relabel {C : Type*} [Fintype B] [Fintype C] [Nonempty B] [Nonempty C]
    (e : B ≃ C) (u : C → ℝ) : average (fun i => u (e i)) = average u := by
  simp only [average, total_relabel e, Fintype.card_congr e]

theorem total_pareto [Fintype B] {u v : B → ℝ} (h : ∀ i, u i ≤ v i) :
    total u ≤ total v :=
  Finset.sum_le_sum fun i _ => h i

theorem total_strict_pareto [Fintype B] {u v : B → ℝ} (h : ∀ i, u i ≤ v i)
    (strict : ∃ i, u i < v i) : total u < total v := by
  obtain ⟨i, hi⟩ := strict
  exact Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ _, hi⟩

theorem average_lt_iff_total_lt [Fintype B] [Nonempty B] (u v : B → ℝ) :
    average u < average v ↔ total u < total v :=
  div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos)

theorem pareto_dominated_act_excluded [Fintype B] (outcome : A → B → ℝ) {menu : Finset A}
    {a b : A} (hb : b ∈ menu) (h : ∀ i, outcome a i ≤ outcome b i)
    (strict : ∃ i, outcome a i < outcome b i) :
    ¬ Maximizes (fun x => total (outcome x)) menu a :=
  fun ha => (total_strict_pareto h strict).not_ge (ha.2 b hb)

theorem total_uniform (n : ℕ) (level : ℝ) :
    total (fun _ : Fin n => level) = n * level := by
  simp [total, nsmul_eq_mul]

theorem average_uniform (n : ℕ) [NeZero n] (level : ℝ) :
    average (fun _ : Fin n => level) = level := by
  simp [average, total_uniform, NeZero.ne n]

/-- A common shift cancels on fixed populations. Between populations of different sizes
it changes the welfare gap by the shift times the difference in headcount. -/
theorem shift_population_gap {C : Type*} [Fintype B] [Fintype C] (u : B → ℝ) (v : C → ℝ)
    (c : ℝ) : total (fun j => v j + c) - total (fun i => u i + c) =
      total v - total u + ((Fintype.card C : ℝ) - Fintype.card B) * c := by
  simp only [total, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- A positive addition below the current mean reduces the average while raising the total.
The formula applies to an arbitrary heterogeneous incumbent population. -/
theorem positive_newcomer [Fintype B] [Nonempty B] (u : B → ℝ) {w : ℝ} (hw : 0 < w) :
    let enlarged := fun i : Option B => i.elim w u
    total u < total enlarged ∧ (average enlarged < average u ↔ w < average u) := by
  dsimp only
  have htotal : total (fun i : Option B => i.elim w u) = w + total u := by
    simp [total, Fintype.sum_option]
  have hc : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  have hmean : average u * (Fintype.card B : ℝ) = total u := by
    exact div_mul_cancel₀ _ hc.ne'
  refine ⟨by rw [htotal]; linarith, ?_⟩
  change (total _ / (Fintype.card (Option B) : ℝ) < average u) ↔ _
  rw [htotal, Fintype.card_option, Nat.cast_add, Nat.cast_one,
    div_lt_iff₀ (show (0 : ℝ) < Fintype.card B + 1 by linarith), mul_add, hmean, mul_one]
  constructor <;> intro h <;> linarith

/-- One severe case competes for the same resource as a cohort. Each untreated member of
the cohort suffers a loss of size d, and an untreated index case suffers a loss of size s. -/
theorem triage_threshold (n : ℕ) (s d : ℝ) :
    let focused := fun i : Option (Fin n) => i.elim 0 (fun _ => -d)
    let broad := fun i : Option (Fin n) => i.elim (-s) (fun _ => 0)
    (∀ b, BinaryChoice (total focused) (total broad) b ↔ b = true) ↔ s < n * d := by
  dsimp only
  rw [unique_adoption_iff]
  simp [total, Fintype.sum_option, nsmul_eq_mul]

theorem unbounded_population_gain (minimum : ℕ) (target : ℝ) {unitGain : ℝ}
    (h : 0 < unitGain) : ∃ n : ℕ, minimum < n ∧ target < n * unitGain := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (minimum : ℝ) (target / unitGain))
  exact ⟨n, Nat.cast_lt.mp ((le_max_left _ _).trans_lt hn),
    (div_lt_iff₀ h).mp ((le_max_right _ _).trans_lt hn)⟩

/-- Even when the severe case is individually worse, a sufficiently large cohort wins. -/
theorem neglected_suffering {s d : ℝ} (hd : 0 < d) (hs : d < s) :
    ∃ n : ℕ, 1 < n ∧
      ∀ b, BinaryChoice
        (total (fun i : Option (Fin n) => i.elim 0 (fun _ => -d)))
        (total (fun i : Option (Fin n) => i.elim (-s) (fun _ => 0))) b ↔ b = true := by
  obtain ⟨n, _, hgain⟩ := unbounded_population_gain 0 s hd
  have hmany : 1 < n := by
    by_contra! h
    have hle : (n : ℝ) ≤ 1 := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hle hd.le]
  exact ⟨n, hmany, (triage_threshold n s d).2 hgain⟩

/-- Arbitrarily large minimum size is allowed. Only the level in the larger world needs
to be positive for the total comparison. -/
theorem repugnant_conclusion (N : ℕ) (H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, N < M ∧ (N : ℝ) * H < M * ε ∧
      total (fun _ : Fin N => H) < total (fun _ : Fin M => ε) := by
  obtain ⟨M, hM, h⟩ := unbounded_population_gain N (N * H) hε
  exact ⟨M, hM, h, by simpa only [total_uniform] using h⟩

theorem total_average_population_reversal (N : ℕ) [NeZero N] {H ε : ℝ}
    (hε : 0 < ε) (hlower : ε < H) :
    ∃ m : ℕ, N < m + 1 ∧
      total (fun _ : Fin N => H) < total (fun _ : Fin (m + 1) => ε) ∧
      average (fun _ : Fin (m + 1) => ε) < average (fun _ : Fin N => H) := by
  obtain ⟨_ | m, hM, _, ht⟩ := repugnant_conclusion N H hε
  · exact (Nat.not_lt_zero N hM).elim
  · exact ⟨m, hM, ht, by simpa only [average_uniform] using hlower⟩

section Expectations

variable [Fintype Ω]

structure Lottery (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonnegative : ∀ s, 0 ≤ mass s
  normalized : ∑ s, mass s = 1

def expectation (P : Lottery Ω) (x : Ω → ℝ) : ℝ := ∑ s, P.mass s * x s

theorem expectation_const (P : Lottery Ω) (c : ℝ) : expectation P (fun _ => c) = c := by
  rw [expectation, ← Finset.sum_mul, P.normalized, one_mul]

theorem expectation_add (P : Lottery Ω) (x y : Ω → ℝ) :
    expectation P (fun s => x s + y s) = expectation P x + expectation P y := by
  simp [expectation, mul_add, Finset.sum_add_distrib]

theorem expectation_strict_pareto (P : Lottery Ω) {x y : Ω → ℝ} (h : ∀ s, x s ≤ y s)
    (strict : ∃ s, 0 < P.mass s ∧ x s < y s) : expectation P x < expectation P y := by
  obtain ⟨s, hp, hs⟩ := strict
  exact Finset.sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_left (h t) (P.nonnegative t))
    ⟨s, Finset.mem_univ _, mul_lt_mul_of_pos_left hs hp⟩

/-- A prospect specifies net present welfare and the entire future profile in each state.
Even the number of future bearers can depend on both the act and the state. -/
structure Prospect (Ω : Type*) where
  present : Ω → ℝ
  population : Ω → ℕ
  future : (s : Ω) → Fin (population s) → ℝ

def expectedWelfare (P : Lottery Ω) (x : Prospect Ω) : ℝ :=
  expectation P fun s => x.present s + total (x.future s)

def futureValue (P : Lottery Ω) (x : Prospect Ω) : ℝ :=
  expectation P fun s => total (x.future s)

theorem expectedWelfare_split (P : Lottery Ω) (x : Prospect Ω) :
    expectedWelfare P x = expectation P x.present + futureValue P x :=
  expectation_add _ _ _

/-- Both differences in the pairwise total-welfare comparison are signed. -/
theorem future_priority_iff (P : Lottery Ω) (x y : Prospect Ω) :
    expectedWelfare P x < expectedWelfare P y ↔
      expectation P x.present - expectation P y.present < futureValue P y - futureValue P x := by
  rw [expectedWelfare_split, expectedWelfare_split]
  constructor <;> intro h <;> linarith

/-- A signed bound separating the two differences certifies a unique total-welfare optimum. -/
theorem expected_welfare_optimum_of_signed_bound (P : Lottery Ω) (x : A → Prospect Ω)
    {menu : Finset A}
    {a : A} (ha : a ∈ menu) (bound : ℝ)
    (near : ∀ b ∈ menu, b ≠ a → expectation P (x b).present - expectation P (x a).present ≤ bound)
    (far : ∀ b ∈ menu, b ≠ a → bound < futureValue P (x a) - futureValue P (x b)) :
    ∀ c, Maximizes (fun b => expectedWelfare P (x b)) menu c ↔ c = a := by
  have beats b (hb : b ∈ menu) (hne : b ≠ a) : expectedWelfare P (x b) < expectedWelfare P (x a) :=
    (future_priority_iff ..).2 ((near b hb hne).trans_lt (far b hb hne))
  intro c
  constructor
  · intro hc
    by_contra hne
    exact (beats c hc.1 hne).not_ge (hc.2 a ha)
  · rintro rfl
    refine ⟨ha, fun b hb => ?_⟩
    by_cases h : b = c
    · exact h ▸ le_rfl
    · exact (beats b hb h).le

/-- A future lead exceeding a nonnegative bound on every present advantage gives the
selected act both a strict future lead over each rival and unique total optimality. -/
theorem longtermist_optimum (P : Lottery Ω) (x : A → Prospect Ω) {menu : Finset A}
    {a : A} (ha : a ∈ menu) (bound : ℝ) (hbound : 0 ≤ bound)
    (near : ∀ b ∈ menu, b ≠ a → expectation P (x b).present - expectation P (x a).present ≤ bound)
    (far : ∀ b ∈ menu, b ≠ a → bound < futureValue P (x a) - futureValue P (x b)) :
    (∀ c, Maximizes (fun b => expectedWelfare P (x b)) menu c ↔ c = a) ∧
      ∀ b ∈ menu, b ≠ a → futureValue P (x b) < futureValue P (x a) := by
  refine ⟨expected_welfare_optimum_of_signed_bound P x ha bound near far, ?_⟩
  exact fun b hb hne => sub_pos.mp (hbound.trans_lt (far b hb hne))

/-- In a certain state, gaining three now at a cost of one later wins on total welfare.
The signed bound certifies that choice even though its rival has higher future welfare. -/
example :
    let P : Lottery Unit := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
    let x : Bool → Prospect Unit := fun b =>
      { present := fun _ => if b then 3 else 0
        population := fun _ => 1
        future := fun _ _ => if b then -1 else 0 }
    (∀ c, Maximizes (fun b => expectedWelfare P (x b)) Finset.univ c ↔ c = true) ∧
      futureValue P (x true) < futureValue P (x false) := by
  intro P x
  have present (b : Bool) : expectation P (x b).present = (if b then 3 else 0) :=
    expectation_const P _
  have future (b : Bool) : futureValue P (x b) = (if b then -1 else 0) := by
    change expectation P (fun _ => total (fun _ : Fin 1 => if b then -1 else 0)) = _
    simp only [total_uniform, Nat.cast_one, one_mul, expectation_const]
  refine ⟨expected_welfare_optimum_of_signed_bound P x (Finset.mem_univ true) (-2) ?_ ?_, ?_⟩
  · rintro (_ | _) _ h <;> norm_num [present] at *
  · rintro (_ | _) _ h <;> norm_num [future] at *
  · norm_num [future]

/-- A feasible candidate trails each feasible rival by at most ε. -/
def NearBest (score : A → ℝ) (menu : Finset A) (ε : ℝ) (a : A) : Prop :=
  a ∈ menu ∧ ∀ b ∈ menu, score b - score a ≤ ε

/-- Expected gains are measured from the same reference act in both periods. -/
def presentGain (P : Lottery Ω) (reference candidate : Prospect Ω) : ℝ :=
  expectation P candidate.present - expectation P reference.present

def futureGain (P : Lottery Ω) (reference candidate : Prospect Ω) : ℝ :=
  futureValue P candidate - futureValue P reference

def PresentSpreadAtMost (P : Lottery Ω) (x : A → Prospect Ω) (menu : Finset A) (D : ℝ) : Prop :=
  ∀ a ∈ menu, ∀ b ∈ menu, |presentGain P (x a) (x b)| ≤ D

/-- If present welfare varies by at most D, every act within ε of the best total
comes within D + ε of the best future value on the same menu. -/
theorem near_best_total_is_near_best_future (P : Lottery Ω) (x : A → Prospect Ω)
    {menu : Finset A} {D ε : ℝ} {a : A} (spread : PresentSpreadAtMost P x menu D)
    (near : NearBest (fun b => expectedWelfare P (x b)) menu ε a) :
    NearBest (fun b => futureValue P (x b)) menu (D + ε) a := by
  obtain ⟨ha, best⟩ := near
  refine ⟨ha, fun b hb => ?_⟩
  have hp := (le_abs_self _).trans (spread b hb a ha)
  unfold presentGain at hp
  have ht := best b hb
  simp only [expectedWelfare_split] at ht
  linarith

/-- A feasible opportunity supplies evidence about the scale of future benefits.
If its future gain over the reference exceeds D + ε plus k times the present spread,
every near-best act gains more in the future than k times the magnitude of its present
change. The multiplication form also covers a zero present change or a present cost. -/
theorem future_gain_multiple_of_near_best (P : Lottery Ω) (x : A → Prospect Ω)
    {menu : Finset A} {D ε k : ℝ} {reference opportunity a : A}
    (href : reference ∈ menu) (hopp : opportunity ∈ menu) (hk : 1 ≤ k)
    (spread : PresentSpreadAtMost P x menu D)
    (scale : D + ε + k * D < futureGain P (x reference) (x opportunity))
    (near : NearBest (fun b => expectedWelfare P (x b)) menu ε a) :
    k * |presentGain P (x reference) (x a)| < futureGain P (x reference) (x a) := by
  have gap := (near_best_total_is_near_best_future P x spread near).2 opportunity hopp
  have present := mul_le_mul_of_nonneg_left (spread reference href a near.1) (zero_le_one.trans hk)
  unfold futureGain at scale ⊢
  linarith

def eventLottery (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : Lottery Bool where
  mass s := if s then p else 1 - p
  nonnegative s := by cases s <;> simp [h₀, sub_nonneg.mpr h₁]
  normalized := by simp

/-- Without prevention each of M bearers suffers d in the adverse state only. -/
def exposedFuture (M : ℕ) (d : ℝ) : Prospect Bool where
  present _ := 0
  population _ := M
  future event _ := if event then -d else 0

/-- Prevention removes the exposure and charges the present cost in every state. -/
def preventedFuture (M : ℕ) (cost : ℝ) : Prospect Bool where
  present _ := -cost
  population _ := M
  future _ _ := 0

theorem prevention_margin (M : ℕ) (p d cost : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    let P := eventLottery p h₀ h₁
    expectedWelfare P (preventedFuture M cost) - expectedWelfare P (exposedFuture M d) =
      (M : ℝ) * (p * d) - cost := by
  change expectation (eventLottery p h₀ h₁) (fun _ => -cost + total (fun _ : Fin M => 0)) -
    expectation (eventLottery p h₀ h₁)
      (fun s => 0 + total (fun _ : Fin M => if s then -d else 0)) = _
  simp [expectation, total_uniform, eventLottery]
  ring

theorem prevention_mandated_iff (M : ℕ) (p d cost : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    let P := eventLottery p h₀ h₁
    (∀ b, BinaryChoice (expectedWelfare P (exposedFuture M d))
      (expectedWelfare P (preventedFuture M cost)) b ↔ b = true) ↔ cost < M * (p * d) := by
  dsimp only
  rw [unique_adoption_iff]
  have h := prevention_margin M p d cost h₀ h₁
  dsimp only at h
  constructor <;> intro hlt <;> linarith

/-- With one unit at stake per bearer, a one-percent risk and a unit prevention cost,
the two acts tie at one hundred bearers. Each neighboring population has a unique choice. -/
example :
    let P := eventLottery (1 / 100) (by norm_num) (by norm_num)
    let choice := fun M b => BinaryChoice (expectedWelfare P (exposedFuture M 1))
      (expectedWelfare P (preventedFuture M 1)) b
    (∀ b, choice 99 b ↔ b = false) ∧ (∀ b, choice 100 b) ∧
      (∀ b, choice 101 b ↔ b = true) := by
  intro P choice
  have margin (M : ℕ) : expectedWelfare P (preventedFuture M 1) -
      expectedWelfare P (exposedFuture M 1) = M * (1 / 100 : ℝ) - 1 := by
    simpa only [mul_one] using prevention_margin M (1 / 100) 1 1 (by norm_num) (by norm_num)
  have keep (M : ℕ) : choice M false ↔ (M : ℝ) * (1 / 100) - 1 ≤ 0 :=
    (binary_keep_iff ..).trans (by rw [← margin M, sub_nonpos])
  have adopt (M : ℕ) : choice M true ↔ 0 ≤ (M : ℝ) * (1 / 100) - 1 :=
    (binary_adopt_iff ..).trans (by rw [← margin M, sub_nonneg])
  norm_num [Bool.forall_bool, keep, adopt]

theorem rare_event_prevention_wins (minimum : ℕ) (cost : ℝ) {p d : ℝ}
    (hp : 0 < p) (h₁ : p ≤ 1) (hd : 0 < d) :
    ∃ M : ℕ, minimum < M ∧ ∀ b,
      BinaryChoice (expectedWelfare (eventLottery p hp.le h₁) (exposedFuture M d))
        (expectedWelfare (eventLottery p hp.le h₁) (preventedFuture M cost)) b ↔ b = true := by
  obtain ⟨M, hM, h⟩ := unbounded_population_gain minimum cost (mul_pos hp hd)
  exact ⟨M, hM, (prevention_mandated_iff ..).2 h⟩

/-- The quantifiers cannot be reversed. At each fixed finite scale there is a strictly
positive event probability for which paying a positive certain cost is strictly worse. -/
theorem fixed_population_can_favor_present (M : ℕ) {d cost : ℝ} (hd : 0 < d) (hc : 0 < cost) :
    ∃ (p : ℝ) (hp : 0 < p) (h₁ : p ≤ 1),
      expectedWelfare (eventLottery p hp.le h₁) (preventedFuture M cost) <
        expectedWelfare (eventLottery p hp.le h₁) (exposedFuture M d) := by
  have hden : 0 < (M : ℝ) * d + 1 := by
    linarith [mul_nonneg (Nat.cast_nonneg M) hd.le]
  let p := min 1 (cost / (M * d + 1))
  have hp : 0 < p := lt_min zero_lt_one (div_pos hc hden)
  have h₁ : p ≤ 1 := min_le_left ..
  have hbound : p * (M * d + 1) ≤ cost := (le_div_iff₀ hden).mp (min_le_right ..)
  refine ⟨p, hp, h₁, ?_⟩
  have h := prevention_margin M p d cost hp.le h₁
  dsimp only at h
  linarith [show (M : ℝ) * (p * d) + p = p * (M * d + 1) by ring]

end Expectations

section IndividualClaims

variable [Fintype B] [DecidableEq B]

def MeetsFloor (floor : ℝ) (u : B → ℝ) : Prop := ∀ j, floor ≤ u j

/-- Exact accounting for an arbitrary redistribution, including mixed changes elsewhere. -/
theorem sacrifice_threshold (victim : B) (before after : B → ℝ) :
    (∀ b, BinaryChoice (total before) (total after) b ↔ b = true) ↔
      before victim - after victim <
        ∑ j ∈ Finset.univ.erase victim, (after j - before j) := by
  rw [unique_adoption_iff, Finset.sum_sub_distrib]
  have split (u : B → ℝ) := Finset.sum_erase_add (s := Finset.univ) u (Finset.mem_univ victim)
  change (∑ j, before j) < (∑ j, after j) ↔ _
  rw [← split before, ← split after]
  constructor <;> intro h <;> linarith

def changeAt (u : B → ℝ) (recipient : B) (amount : ℝ) (i : B) : ℝ :=
  u i + if i = recipient then amount else 0

theorem total_changeAt (u : B → ℝ) (recipient : B) (amount : ℝ) :
    total (changeAt u recipient amount) = total u + amount := by
  simp [total, changeAt, Finset.sum_add_distrib]

/-- A single divisible resource starts with the victim. Transferring fraction x loses
x times the victim's marginal return and earns x times the recipient's return. Every
partial transfer is available. Strictly larger marginal returns force full transfer. -/
theorem resource_transfer_unique (victim recipient : B) (different : victim ≠ recipient)
    (floor : ℝ) {lossRate gainRate : ℝ} (hl : 0 < lossRate) (hg : lossRate < gainRate) :
    let u := fun x : ℝ =>
      changeAt (changeAt (fun _ => floor) victim (-(x * lossRate))) recipient (x * gainRate)
    (∀ x, (0 ≤ x ∧ x ≤ 1 ∧ ∀ y, 0 ≤ y → y ≤ 1 → total (u y) ≤ total (u x)) ↔ x = 1) ∧
      u 1 victim < floor := by
  intro u
  have score (x : ℝ) : total (u x) = total (fun _ : B => floor) + x * (gainRate - lossRate) := by
    dsimp only [u]
    rw [total_changeAt, total_changeAt]
    ring
  have incr : StrictMono (fun x => total (u x)) := by
    intro x y hxy
    simpa only [score, add_lt_add_iff_left] using mul_lt_mul_of_pos_right hxy (sub_pos.mpr hg)
  refine ⟨fun x => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨_, hx, best⟩
    exact hx.antisymm (incr.le_iff_le.mp (best 1 zero_le_one le_rfl))
  · rintro rfl
    exact ⟨zero_le_one, le_rfl, fun y _ hy => incr.monotone hy⟩
  · simp [u, changeAt, different, hl]

/-- A protected, nonliable bearer can be designated in advance. Start everyone at the
floor. Any gain above the stipulated loss forces the harmful act in this two-act menu. -/
theorem utility_monster {n : ℕ} (hn : 2 ≤ n) (victim : Fin n) (floor : ℝ) {loss gain : ℝ}
    (hl : 0 < loss) (hg : loss < gain) :
    ∃ (recipient : Fin n) (after : Fin n → ℝ), recipient ≠ victim ∧
      after victim = floor - loss ∧ after victim < floor ∧ after recipient = floor + gain ∧
      (∀ j, j ≠ victim → j ≠ recipient → after j = floor) ∧
      (∀ b, BinaryChoice (total (fun _ : Fin n => floor)) (total after) b ↔ b = true) := by
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]
    omega)
  obtain ⟨r, hr⟩ := exists_ne victim
  let safe := fun _ : Fin n => floor
  let after := changeAt (changeAt safe victim (-loss)) r gain
  have hv : after victim = floor - loss := by simp [after, safe, changeAt, hr.symm, sub_eq_add_neg]
  refine ⟨r, after, hr, hv, hv.trans_lt (sub_lt_self _ hl), ?_, ?_, ?_⟩
  · simp [after, safe, changeAt, hr]
  · intro j hjv hjr
    simp [after, safe, changeAt, hjv, hjr]
  · apply (unique_adoption_iff ..).2
    dsimp only [after]
    rw [total_changeAt, total_changeAt]
    change total safe < total safe + -loss + gain
    linarith

/-- Innocence is supplied independently of welfare. Even protecting a single designated
innocent bearer from a floor crossing conflicts with extending every strict total gain. -/
theorem no_unrestricted_total_with_floor {n : ℕ} (hn : 2 ≤ n) (floor : ℝ)
    (innocent : Fin n → Prop) (protectedBearer : ∃ i, innocent i) :
    ¬ ∃ better : (Fin n → ℝ) → (Fin n → ℝ) → Prop,
      (∀ u v, total u < total v → better v u) ∧
      (∀ u v, MeetsFloor floor u → (∃ i, innocent i ∧ v i < floor) → ¬ better v u) := by
  obtain ⟨victim, hvictim⟩ := protectedBearer
  obtain ⟨_, after, _, _, hv, _, _, choice⟩ :=
    utility_monster hn victim floor (loss := 1) (gain := 2) (by norm_num) (by norm_num)
  rintro ⟨_, gains, veto⟩
  exact veto _ after (fun _ => le_rfl) ⟨victim, hvictim, hv⟩
    (gains _ _ ((unique_adoption_iff ..).mp choice))

omit [DecidableEq B] in
/-- Restricting admissibility restores the floor. An admissible optimum is also Pareto
undominated on the original menu, since any Pareto improvement preserves the floor. -/
theorem floor_constrained_optimum (floor : ℝ) (outcome : A → B → ℝ) (menu : Finset A)
    (feasible : ∃ a ∈ menu, MeetsFloor floor (outcome a)) :
    ∃ a ∈ menu, MeetsFloor floor (outcome a) ∧
      (∀ b ∈ menu, MeetsFloor floor (outcome b) → total (outcome b) ≤ total (outcome a)) ∧
      ¬ ∃ b ∈ menu, (∀ i, outcome a i ≤ outcome b i) ∧ ∃ i, outcome a i < outcome b i := by
  classical
  let permitted := menu.filter (fun a => MeetsFloor floor (outcome a))
  obtain ⟨b, hb, hf⟩ := feasible
  obtain ⟨a, ha, hmax⟩ := maximizer_exists (fun x => total (outcome x))
    (menu := permitted) ⟨b, Finset.mem_filter.mpr ⟨hb, hf⟩⟩
  obtain ⟨ham, haf⟩ := Finset.mem_filter.mp ha
  have best x (hx : x ∈ menu) (hfx : MeetsFloor floor (outcome x)) :=
    hmax x (Finset.mem_filter.mpr ⟨hx, hfx⟩)
  refine ⟨a, ham, haf, best, ?_⟩
  rintro ⟨x, hx, improves, strict⟩
  exact (total_strict_pareto improves strict).not_ge
    (best x hx (fun i => (haf i).trans (improves i)))

/-- Restoration of the injured bearer's own pre-injury level. -/
def Redressed (victim : B) (baseline injury review : B → ℝ) : Prop :=
  injury victim < baseline victim ∧ baseline victim ≤ review victim

/-- Starting from the same injury, direct repair and an equal transfer elsewhere have
identical totals. This holds for any background distribution and any actual claimant. -/
theorem redress_countermodel (victim other : B) (different : victim ≠ other)
    (baseline injury : B → ℝ) (h : injury victim < baseline victim) :
    let due := baseline victim - injury victim
    let direct := changeAt injury victim due
    let displaced := changeAt injury other due
    total direct = total displaced ∧ Redressed victim baseline injury direct ∧
      ¬ Redressed victim baseline injury displaced := by
  dsimp only
  rw [total_changeAt, total_changeAt]
  simp [Redressed, changeAt, different, h, h.not_ge]

theorem redress_does_not_factor_through_total (victim other : B) (different : victim ≠ other)
    (baseline injury : B → ℝ) (h : injury victim < baseline victim) :
    ¬ ∃ test : ℝ → Prop, ∀ review, test (total review) ↔ Redressed victim baseline injury review :=
  let ⟨ht, hd, hn⟩ := redress_countermodel victim other different baseline injury h
  DDF.Foundations.ModalAndOntology.no_readout_of_fiber_split ht hd hn

end IndividualClaims

end

end DDF.Rivals.TotalUtilitarianismAndLongtermism
