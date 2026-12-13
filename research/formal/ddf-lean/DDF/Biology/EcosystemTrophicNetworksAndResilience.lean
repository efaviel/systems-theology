import DDF.Foundations.CausalGraphsAndProvenance
import DDF.Foundations.DynamicalSystemsAndControl
import Mathlib.Tactic.FieldSimp

/-!
# Trophic networks, carrying capacity, and extinction

Populations are censused at integer times. Logistic growth regulates a population
at capacity. A strong Allee effect introduces a second, unstable equilibrium.
The cubic gives a proposed biomass update. Biomass takes its nonnegative part
before the whole-individual census rounds down.

In the food web, edges point from food to consumer. Each modeled food source can
sustain its recipient on its own. The web specifies which guilds produce energy.
Removing a guild deletes its incident edges and preserves the identities of producers.
-/

namespace DDF.Biology.EcosystemTrophicNetworksAndResilience

open DDF.Foundations.CausalGraphsAndProvenance (RankedDAG)
open DDF.Foundations.DynamicalSystemsAndControl (tendsto_reliability_zero)
open Function Filter Set
open scoped NNReal Topology

noncomputable section

/-! ## Logistic regulation -/

/-- One generation of discrete logistic growth with intrinsic rate `r` and capacity `K`. -/
def logistic (r K x : ℝ) : ℝ := x + r * x * (1 - x / K)

/-- With positive rate and capacity, the two equilibria exhaust the real fixed points. -/
theorem logistic_fixed_iff {r K : ℝ} (hr : 0 < r) (hK : 0 < K) (x : ℝ) :
    logistic r K x = x ↔ x = 0 ∨ x = K := by
  constructor
  · intro h
    unfold logistic at h
    have prod : r * x * (1 - x / K) = 0 := by linarith only [h]
    rcases mul_eq_zero.mp prod with left | right
    · exact Or.inl ((mul_eq_zero.mp left).resolve_left hr.ne')
    · exact Or.inr ((div_eq_one_iff_eq hK.ne').mp (by linarith))
  · rintro (rfl | rfl) <;> simp [logistic, hK.ne']

/-- Growth uses the fraction `r * (x / K)` of the remaining capacity. -/
theorem logistic_step_bounds {r K x : ℝ} (hr : r ∈ Icc 0 1) (hK : 0 < K)
    (hx : x ∈ Icc 0 K) : x ≤ logistic r K x ∧ logistic r K x ≤ K := by
  have frac : x / K ∈ Icc 0 1 := ⟨div_nonneg hx.1 hK.le, (div_le_one₀ hK).2 hx.2⟩
  have weight : r * (x / K) ∈ Icc 0 1 :=
    ⟨mul_nonneg hr.1 frac.1, (mul_le_of_le_one_left frac.1 hr.2).trans frac.2⟩
  have form : logistic r K x = x + (r * (x / K)) * (K - x) := by
    unfold logistic
    field_simp [hK.ne']
  rw [form]
  have space := sub_nonneg.mpr hx.2
  exact ⟨le_add_of_nonneg_right (mul_nonneg weight.1 space),
    by linarith only [mul_le_mul_of_nonneg_right weight.2 space]⟩

/-- Every census stays in the carrying interval and the census sequence is nondecreasing. -/
theorem logistic_orbit {r K x : ℝ} (hr : r ∈ Icc 0 1) (hK : 0 < K) (hx : x ∈ Icc 0 K) :
    (∀ n : ℕ, (logistic r K)^[n] x ∈ Icc 0 K) ∧
      Monotone (fun n : ℕ => (logistic r K)^[n] x) := by
  have stable : MapsTo (logistic r K) (Icc 0 K) (Icc 0 K) := by
    intro y hy
    obtain ⟨grow, bound⟩ := logistic_step_bounds hr hK hy
    exact ⟨hy.1.trans grow, bound⟩
  have bounded (n : ℕ) := stable.iterate n hx
  refine ⟨bounded, monotone_nat_of_le_succ fun n => ?_⟩
  rw [iterate_succ_apply']
  exact (logistic_step_bounds hr hK (bounded n)).1

/-- At twice the unit rate a population below capacity can overshoot it in one step. -/
theorem logistic_overshoot : (3 / 4 : ℝ) ∈ Ioo 0 1 ∧ logistic 2 1 (3 / 4) = 9 / 8 ∧
    (1 : ℝ) < 9 / 8 := by norm_num [logistic, mem_Ioo]

/-! ## Energy supply in a ranked food web -/

variable {V : Type*}

/-- A food web records which guilds can supply energy by primary production. -/
structure FoodWeb (V : Type*) extends RankedDAG V where
  producer : V → Prop

instance : Coe (FoodWeb V) (RankedDAG V) := ⟨FoodWeb.toRankedDAG⟩

/-- Primary production is a property of the guild specified by the web. -/
abbrev Primary (G : FoodWeb V) (v : V) : Prop := G.producer v

/-- A basal vertex has no incoming food edge. -/
def Basal (G : FoodWeb V) (v : V) : Prop := ∀ p, ¬ G.edges p v

/-- A guild can draw on its own primary production or on one viable food source. -/
inductive Viable (G : RankedDAG V) (source : V → Prop) : V → Prop
  | basal {v} : source v → Viable G source v
  | feed {p v} : Viable G source p → G.edges p v → Viable G source v

/-- Viability certificates are exactly food paths that start at an available producer. -/
theorem viable_iff_source_path (G : RankedDAG V) (source : V → Prop) (v : V) :
    Viable G source v ↔ ∃ p, source p ∧ G.Reach p v := by
  constructor
  · intro live
    induction live with
    | basal hp => exact ⟨_, hp, .refl⟩
    | feed _ edge ih =>
      obtain ⟨p, hp, path⟩ := ih
      exact ⟨p, hp, path.tail edge⟩
  · rintro ⟨p, hp, path⟩
    induction path with
    | refl => exact .basal hp
    | tail _ edge ih => exact .feed ih edge

/-- If every basal guild produces energy, rank descent supplies each guild of the intact web. -/
theorem intact_viability (G : FoodWeb V) (supply : ∀ v, Basal G v → Primary G v)
    (v : V) : Viable G (Primary G) v := by
  induction v using G.wellFounded.induction with
  | h v ih =>
    by_cases basal : Basal G v
    · exact .basal (supply v basal)
    · obtain ⟨p, edge⟩ : ∃ p, G.edges p v := by simpa [Basal] using basal
      exact .feed (ih p edge) edge

/-- A surviving guild needs a path in the induced graph from an original producer. -/
def AfterLoss (G : FoodWeb V) (lost : V) (v : {w : V // w ≠ lost}) : Prop :=
  Viable (G.deleteVertex lost) (fun p => Primary G p.val) v

private theorem path_avoids_basal (G : FoodWeb V) {lost p v : V} (basal : Basal G lost)
    (hp : p ≠ lost) (path : G.Reach p v) :
    ∃ hv : v ≠ lost, (G.deleteVertex lost).Reach ⟨p, hp⟩ ⟨v, hv⟩ := by
  induction path with
  | refl => exact ⟨hp, .refl⟩
  | @tail a b _ edge ih =>
    obtain ⟨ha, prefixPath⟩ := ih
    have hb : b ≠ lost := fun eq => basal a (eq ▸ edge)
    exact ⟨hb, prefixPath.tail (show (G.deleteVertex lost).edges ⟨a, ha⟩ ⟨b, hb⟩ from edge)⟩

/-- Deleting a basal guild preserves exactly the targets reachable from some other producer. -/
theorem afterLoss_iff (G : FoodWeb V) {lost : V} (basal : Basal G lost)
    (v : {w : V // w ≠ lost}) :
    AfterLoss G lost v ↔ ∃ p, Primary G p ∧ p ≠ lost ∧ G.Reach p v.val := by
  unfold AfterLoss
  rw [viable_iff_source_path]
  constructor
  · rintro ⟨p, hp, path⟩
    exact ⟨p.val, hp, p.property, Relation.ReflTransGen.lift Subtype.val
      (fun _ _ edge => edge) p v path⟩
  · rintro ⟨p, hp, other, path⟩
    obtain ⟨_, lifted⟩ := path_avoids_basal G basal other path
    exact ⟨⟨p, other⟩, hp, lifted⟩

/-- Across an entire dependent guild, loss of its sole primary supply extinguishes viability. -/
theorem keystone_cascade (G : FoodWeb V) (supply : ∀ v, Basal G v → Primary G v)
    {key : V} (basal : Basal G key) (guild : Set V)
    (sole : ∀ v ∈ guild, ∀ p, Primary G p → G.Reach p v → p = key) :
    ∀ (v : {w : V // w ≠ key}), v.val ∈ guild →
      Viable G (Primary G) v.val ∧ ¬ AfterLoss G key v := by
  intro v hv
  refine ⟨intact_viability G supply v.val, ?_⟩
  intro live
  obtain ⟨p, hp, other, path⟩ := (afterLoss_iff G basal v).1 live
  exact other (sole v.val hv p hp path)

/-- Two distinct primary supply paths to a target suffice to tolerate any one producer loss. -/
theorem functional_redundancy (G : FoodWeb V) {p q lost : V} (hp : Primary G p)
    (hq : Primary G q) (distinct : p ≠ q) (basal : Basal G lost)
    (v : {w : V // w ≠ lost}) (fromP : G.Reach p v.val) (fromQ : G.Reach q v.val) :
    AfterLoss G lost v := by
  apply (afterLoss_iff G basal v).2
  by_cases removed : p = lost
  · exact ⟨q, hq, removed ▸ distinct.symm, fromQ⟩
  · exact ⟨p, hp, removed, fromP⟩

/-! ## Food webs with one or several basal species -/

/-- Each basal species can feed the grazer. Only the grazer feeds the predator. -/
inductive Guild (P : Type*) where
  | producer (species : P)
  | grazer
  | predator

namespace Guild

variable {P : Type*}

inductive Feeds : Guild P → Guild P → Prop
  | forage (p : P) : Feeds (.producer p) .grazer
  | hunt : Feeds .grazer .predator

def web (P : Type*) : FoodWeb (Guild P) where
  edges := Feeds
  rank
    | .producer _ => 0
    | .grazer => 1
    | .predator => 2
  rank_lt _ _ edge := by cases edge <;> exact Nat.lt_succ_self _
  producer
    | .producer _ => True
    | .grazer | .predator => False

private theorem primary_producer (p : P) : Primary (web P) (.producer p) := True.intro

private theorem basal_producer (p : P) : Basal (web P) (.producer p) := by
  intro _ edge
  cases edge

/-- With no producer species, the grazer is basal and neither consumer can obtain energy. -/
theorem empty_producer_guild :
    Basal (web Empty) .grazer ∧ ¬ Primary (web Empty) .grazer ∧
      ∀ v : Guild Empty, ¬ Viable (web Empty) (Primary (web Empty)) v := by
  refine ⟨?_, id, ?_⟩
  · intro p edge
    cases edge with
    | forage species => exact nomatch species
  · intro v live
    obtain ⟨p, hp, _⟩ := (viable_iff_source_path _ _ v).1 live
    cases p with
    | producer species => exact nomatch species
    | grazer | predator => exact hp

/-- The same single loss extinguishes both consumer levels in a three-level chain. -/
theorem single_producer_chain :
    ∀ v : {w : Guild Unit // w ≠ .producer ()},
      Viable (web Unit) (Primary (web Unit)) v.val ∧ ¬ AfterLoss (web Unit) (.producer ()) v := by
  apply fun v => keystone_cascade (web Unit) ?_ (basal_producer ()) univ ?_ v (mem_univ _)
  · intro v basal
    cases v with
    | producer s => exact primary_producer s
    | grazer => exact basal _ (.forage ())
    | predator => exact basal _ .hunt
  · intro _ _ p hp _
    cases p with
    | producer s => cases s; rfl
    | grazer | predator => exact False.elim hp

/-- With two basal species either loss leaves viable consumers at both trophic levels. -/
theorem parallel_producers (lost : Bool) :
    AfterLoss (web Bool) (.producer lost) ⟨.grazer, by simp⟩ ∧
      AfterLoss (web Bool) (.producer lost) ⟨.predator, by simp⟩ := by
  have path (p : Bool) : (web Bool).Reach (.producer p) .grazer := .single (.forage p)
  have other : (producer false : Guild Bool) ≠ producer true := by simp
  constructor
  · exact functional_redundancy _ (primary_producer false) (primary_producer true) other
      (basal_producer lost) _ (path false) (path true)
  · exact functional_redundancy _ (primary_producer false) (primary_producer true) other
      (basal_producer lost) _ ((path false).tail .hunt) ((path true).tail .hunt)

private theorem prey_of_predator {p : Guild P} (edge : Feeds p .predator) : p = .grazer := by
  cases edge
  rfl

/-- Both parallel supply paths share the grazer. Losing it extinguishes the predator. -/
theorem shared_grazer_loss :
    ¬ AfterLoss (web Bool) .grazer ⟨.predator, by simp⟩ := by
  intro live
  cases live with
  | basal primary => exact primary
  | @feed p _ _ edge => exact p.property (prey_of_predator edge)

end Guild

/-! ## A strong Allee effect -/

/-- The minimum viable biomass lies strictly between zero and carrying capacity. -/
structure AlleeModel where
  rate : ℝ
  capacity : ℝ
  threshold : ℝ
  rate_pos : 0 < rate
  rate_le_one : rate ≤ 1
  threshold_pos : 0 < threshold
  threshold_lt : threshold < capacity

namespace AlleeModel

variable (M : AlleeModel)

/-- The two density deficits determine per-capita growth in the cubic Allee map. -/
def multiplier (x : ℝ) : ℝ :=
  1 - M.rate * (1 - x / M.capacity) * (1 - x / M.threshold)

/-- The raw cubic can take negative values after an overshoot. -/
def step (x : ℝ) : ℝ := x * M.multiplier x

/-- Biomass is zero when the cubic predicts a loss at least as large as the population. -/
def biomassStep (x : ℝ≥0) : ℝ≥0 := (M.step x).toNNReal

theorem coe_biomassStep_of_nonneg (x : ℝ≥0) (h : 0 ≤ M.step x) :
    (M.biomassStep x : ℝ) = M.step x := Real.coe_toNNReal _ h

theorem biomassStep_eq_zero_iff (x : ℝ≥0) : M.biomassStep x = 0 ↔ M.step x ≤ 0 :=
  Real.toNNReal_eq_zero

@[simp] theorem biomassStep_zero : M.biomassStep 0 = 0 := by simp [biomassStep, step]

/-- Extinction, the Allee threshold, and carrying capacity are exactly the equilibria. -/
theorem fixed_iff (x : ℝ) :
    M.step x = x ↔ x = 0 ∨ x = M.threshold ∨ x = M.capacity := by
  have hK := (M.threshold_pos.trans M.threshold_lt).ne'
  constructor
  · intro fixed
    have product : x * (M.rate * (1 - x / M.capacity) * (1 - x / M.threshold)) = 0 := by
      unfold step multiplier at fixed
      linarith only [fixed]
    rcases mul_eq_zero.mp product with zero | loss
    · exact Or.inl zero
    rcases mul_eq_zero.mp loss with left | right
    · have cap := (mul_eq_zero.mp left).resolve_left M.rate_pos.ne'
      exact Or.inr (Or.inr ((div_eq_one_iff_eq hK).mp (by linarith)))
    · exact Or.inr (Or.inl ((div_eq_one_iff_eq M.threshold_pos.ne').mp (by linarith)))
  · rintro (rfl | rfl | rfl) <;> simp [step, multiplier, hK, M.threshold_pos.ne']

/-- Below capacity the threshold separates strict decline from strict growth. -/
theorem growth_iff {x : ℝ} (hx : 0 < x) (hK : x < M.capacity) :
    x < M.step x ↔ M.threshold < x := by
  have hcap := M.threshold_pos.trans M.threshold_lt
  have positive : 0 < M.rate * (1 - x / M.capacity) :=
    mul_pos M.rate_pos (sub_pos.mpr ((div_lt_one₀ hcap).2 hK))
  calc
    x < M.step x ↔ 1 < M.multiplier x := by
      simpa only [step, mul_one] using (mul_lt_mul_iff_right₀ hx (b := 1) (c := M.multiplier x))
    _ ↔ M.rate * (1 - x / M.capacity) * (1 - x / M.threshold) < 0 := by
      unfold multiplier
      constructor <;> intro h <;> linarith only [h]
    _ ↔ 1 - x / M.threshold < 0 := by
      simpa only [mul_zero] using
        (mul_lt_mul_iff_right₀ positive (b := 1 - x / M.threshold) (c := 0))
    _ ↔ M.threshold < x := sub_neg.trans (one_lt_div₀ M.threshold_pos)

private theorem multiplier_bounds {b x : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b) (hb : b < M.threshold) :
    0 ≤ M.multiplier x ∧ M.multiplier x ≤ M.multiplier b ∧ M.multiplier b < 1 := by
  have hK := M.threshold_pos.trans M.threshold_lt
  have deficit {z d : ℝ} (hz : 0 ≤ z) (hd : 0 < d) (hzd : z < d) :
      0 < 1 - z / d ∧ 1 - z / d ≤ 1 :=
    ⟨sub_pos.mpr ((div_lt_one₀ hd).2 hzd), sub_le_self _ (div_nonneg hz hd.le)⟩
  have xK := deficit hx hK (hxb.trans_lt (hb.trans M.threshold_lt))
  have xA := deficit hx M.threshold_pos (hxb.trans_lt hb)
  have bK := deficit (hx.trans hxb) hK (hb.trans M.threshold_lt)
  have bA := deficit (hx.trans hxb) M.threshold_pos hb
  have orderK := sub_le_sub_left (div_le_div_of_nonneg_right hxb hK.le) 1
  have orderA := sub_le_sub_left (div_le_div_of_nonneg_right hxb M.threshold_pos.le) 1
  unfold multiplier
  refine ⟨sub_nonneg.mpr ?_, sub_le_sub_left ?_ 1, sub_lt_self _ ?_⟩
  · have first := (mul_le_of_le_one_left xK.1.le M.rate_le_one).trans xK.2
    exact (mul_le_of_le_one_left xA.1.le first).trans xA.2
  · exact mul_le_mul (mul_le_mul_of_nonneg_left orderK M.rate_pos.le) orderA bA.1.le
      (mul_nonneg M.rate_pos.le xK.1.le)
  · exact mul_pos (mul_pos M.rate_pos bK.1) bA.1

/-- A positive subthreshold population declines strictly. Its next census stays nonnegative. -/
theorem subcritical_decline {x : ℝ} (hx : 0 < x) (hA : x < M.threshold) :
    0 ≤ M.step x ∧ M.step x < x := by
  obtain ⟨lower, _, upper⟩ := M.multiplier_bounds hx.le le_rfl hA
  exact ⟨mul_nonneg hx.le lower, mul_lt_of_lt_one_right hx upper⟩

/-- The initial biomass gives a uniform geometric envelope for every later census. -/
theorem subcritical_envelope {b : ℝ} (hb : 0 ≤ b) (hA : b < M.threshold) (n : ℕ) :
    M.step^[n] b ∈ Icc 0 (b * M.multiplier b ^ n) := by
  obtain ⟨hq, _, hq'⟩ := M.multiplier_bounds hb le_rfl hA
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    have bound : M.step^[n] b ≤ b :=
      ih.2.trans (mul_le_of_le_one_right hb (pow_le_one₀ hq hq'.le))
    obtain ⟨lower, upper, _⟩ := M.multiplier_bounds ih.1 bound hA
    rw [iterate_succ_apply', pow_succ, ← mul_assoc]
    exact ⟨mul_nonneg ih.1 lower, mul_le_mul ih.2 upper lower (by positivity)⟩

/-- Without external recruitment the whole subthreshold basin converges to zero. -/
theorem subcritical_extinction {b : ℝ} (hb : 0 ≤ b) (hA : b < M.threshold) :
    Tendsto (fun n : ℕ => M.step^[n] b) atTop (𝓝 0) := by
  obtain ⟨hq, _, hq'⟩ := M.multiplier_bounds hb le_rfl hA
  apply squeeze_zero (fun n => (M.subcritical_envelope hb hA n).1)
    (fun n => (M.subcritical_envelope hb hA n).2)
  simpa using (tendsto_reliability_zero hq hq').const_mul b

/-- On the subthreshold basin every biomass iterate agrees with the raw cubic iterate. -/
theorem coe_biomass_iterate_of_subcritical (b : ℝ≥0) (hA : (b : ℝ) < M.threshold) (n : ℕ) :
    (M.biomassStep^[n] b : ℝ) = M.step^[n] (b : ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have safe := (M.subcritical_envelope b.2 hA (n + 1)).1
    rw [iterate_succ_apply'] at safe
    simp only [iterate_succ_apply']
    rw [M.coe_biomassStep_of_nonneg _ (by rwa [ih]), ih]

/-- After a crossing at any time, a trajectory without further input stays below the
threshold and converges to zero, regardless of its earlier history. -/
theorem extinction_after_crossing (pop : ℕ → ℝ≥0) (t : ℕ)
    (cross : (pop t : ℝ) < M.threshold) (closed : ∀ s ≥ t, pop (s + 1) = M.biomassStep (pop s)) :
    (∀ n, (pop (t + n) : ℝ) < M.threshold) ∧ Tendsto (fun n => pop (t + n)) atTop (𝓝 0) := by
  have tail_eq (n : ℕ) : pop (t + n) = M.biomassStep^[n] (pop t) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.add_succ, closed _ (Nat.le_add_right _ _), ih, iterate_succ_apply']
  have h0 := (pop t).2
  rw [← NNReal.tendsto_coe]
  simp only [NNReal.coe_zero, tail_eq, M.coe_biomass_iterate_of_subcritical _ cross]
  obtain ⟨hq, _, hq'⟩ := M.multiplier_bounds h0 le_rfl cross
  refine ⟨fun n => ?_, M.subcritical_extinction h0 cross⟩
  exact ((M.subcritical_envelope h0 cross n).2.trans
    (mul_le_of_le_one_right h0 (pow_le_one₀ hq hq'.le))).trans_lt cross

/-- In a census with additive recruitment, recovery by a specified date requires a
strictly positive input between the crossing and that date. -/
theorem recovery_requires_input (pop input : ℕ → ℝ≥0)
    (update : ∀ s, pop (s + 1) = M.biomassStep (pop s) + input s) (t n : ℕ)
    (cross : (pop t : ℝ) < M.threshold) (recovered : M.threshold ≤ (pop (t + n) : ℝ)) :
    ∃ j < n, 0 < input (t + j) := by
  by_contra! noInput
  have trapped (j : ℕ) : j ≤ n → (pop (t + j) : ℝ) < M.threshold := by
    induction j with
    | zero => exact fun _ => cross
    | succ j ih =>
      intro hj
      have prior := ih (Nat.le_of_succ_le hj)
      have noRecruitment := le_antisymm (noInput j (by omega)) (bot_le : 0 ≤ input (t + j))
      rw [Nat.add_succ, update, noRecruitment, add_zero]
      have hx := (pop (t + j)).2
      obtain ⟨lower, _, upper⟩ := M.multiplier_bounds hx le_rfl prior
      rw [M.coe_biomassStep_of_nonneg _ (mul_nonneg hx lower)]
      exact (mul_le_of_le_one_right hx upper.le).trans_lt prior
  exact (not_lt_of_ge recovered) (trapped n le_rfl)

/-- A single nonnegative addition can restore a subthreshold population to capacity.
Every subsequent census then stays at capacity without additional input. -/
theorem restoration_pulse {x : ℝ≥0} (hA : (x : ℝ) < M.threshold) :
    ∃ u : ℝ≥0, 0 < u ∧ ∀ n : ℕ, (M.biomassStep^[n] (M.biomassStep x + u) : ℝ) = M.capacity := by
  let K : ℝ≥0 := ⟨M.capacity, (M.threshold_pos.trans M.threshold_lt).le⟩
  have rawFixed : M.step K = K := (M.fixed_iff M.capacity).2 (Or.inr (Or.inr rfl))
  have fixed : M.biomassStep K = K := NNReal.eq <| by
    rw [M.coe_biomassStep_of_nonneg _ (by rw [rawFixed]; exact K.2), rawFixed]
  obtain ⟨lower, _, upper⟩ := M.multiplier_bounds x.2 le_rfl hA
  have shortfall : M.biomassStep x < K := by
    apply NNReal.coe_lt_coe.mp
    rw [M.coe_biomassStep_of_nonneg _ (mul_nonneg x.2 lower)]
    exact (mul_le_of_le_one_right x.2 upper.le).trans_lt (hA.trans M.threshold_lt)
  refine ⟨K - M.biomassStep x, tsub_pos_of_lt shortfall, ?_⟩
  intro n
  rw [add_tsub_cancel_of_le shortfall.le, iterate_fixed fixed n]
  rfl

/-- A whole-individual census retains only complete individuals after each growth step. -/
def census (k : ℕ) : ℕ := ⌊(M.biomassStep k : ℝ)⌋₊

/-- A subthreshold census of `k` individuals is extinct at every time `n ≥ k`. -/
theorem census_extinction (k n : ℕ) (hA : (k : ℝ) < M.threshold) (hn : k ≤ n) :
    M.census^[n] k = 0 := by
  induction n generalizing k with
  | zero => simpa using hn
  | succ n ih =>
    rw [iterate_succ_apply]
    cases k with
    | zero =>
      have fixed : M.census 0 = 0 := by simp [census]
      rw [fixed]
      exact iterate_fixed fixed n
    | succ k =>
      have drop := M.subcritical_decline (x := (k + 1 : ℕ)) (by positivity) hA
      have fewer : M.census (k + 1) < k + 1 := by
        simpa only [census, biomassStep, NNReal.coe_natCast, Real.coe_toNNReal _ drop.1] using
          (Nat.floor_lt drop.1).2 drop.2
      exact ih _ ((by exact_mod_cast fewer : (M.census (k + 1) : ℝ) < (k + 1 : ℕ)).trans hA)
        (by omega)

/-- From five units of biomass the raw updates are fifteen and negative ninety.
The biomass trajectory reaches zero on the second update and stays there. -/
theorem overshoot_to_extinction :
    let M : AlleeModel := ⟨1, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    M.step 5 = 15 ∧ M.step 15 = -90 ∧ M.biomassStep 5 = 15 ∧
      ∀ n : ℕ, M.biomassStep^[n + 2] 5 = 0 := by
  intro M
  have peak : M.step 5 = 15 := by norm_num [M, step, multiplier]
  have crash : M.step 15 = -90 := by norm_num [M, step, multiplier]
  have first : M.biomassStep 5 = 15 := by
    apply NNReal.eq
    norm_num [biomassStep, Real.coe_toNNReal', peak]
  have second : M.biomassStep 15 = 0 := (M.biomassStep_eq_zero_iff _).2 (by
    norm_num [crash])
  refine ⟨peak, crash, first, fun n => ?_⟩
  simpa only [iterate_succ_apply, first, second] using iterate_fixed M.biomassStep_zero n

/-- A concrete population with a minimum viable biomass of eight and capacity of 35. -/
def overshootModel : AlleeModel :=
  ⟨1, 35, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Starting inside the growth interval, two unassisted steps give an overshoot and a
positive subthreshold crash. The rest of the same trajectory converges to zero. -/
theorem overshoot_crash :
    (28 : ℝ) ∈ Ioo overshootModel.threshold overshootModel.capacity ∧
      overshootModel.step 28 = 42 ∧ overshootModel.capacity < 42 ∧
      overshootModel.step 42 = 63 / 10 ∧ (63 / 10 : ℝ) ∈ Ioo 0 overshootModel.threshold ∧
      Tendsto (fun n : ℕ => overshootModel.step^[n + 2] 28) atTop (𝓝 0) := by
  have peak : overshootModel.step 28 = 42 := by norm_num [overshootModel, step, multiplier]
  have crash : overshootModel.step 42 = 63 / 10 := by norm_num [overshootModel, step, multiplier]
  have below : (63 / 10 : ℝ) ∈ Ioo 0 overshootModel.threshold := by
    norm_num [overshootModel, mem_Ioo]
  refine ⟨by norm_num [overshootModel, mem_Ioo], peak, by norm_num [overshootModel],
    crash, below, ?_⟩
  simpa only [iterate_succ_apply, peak, crash] using
    (show Tendsto (fun n : ℕ => overshootModel.step^[n] (63 / 10)) atTop (𝓝 0) from
      overshootModel.subcritical_extinction below.1.le below.2)

end AlleeModel

end

end DDF.Biology.EcosystemTrophicNetworksAndResilience
