import DDF.Extensions.IntergenerationalObligationsAndEcology
import DDF.Foundations.ResourceAllocationAndFairness
import Mathlib

/-!
# Infinite-horizon welfare and undiscounted overtaking

Rational cuts in binary streams rule out a real-valued anonymous Paretian index.
On the unit cube with its uniform metric, continuity of a complete order would
produce just such an index by comparison with constant streams.

Finite prefix sums instead give explicit comparisons on the streams that meet
a floor at every date. The construction retains finite anonymity and leaves
some pairs incomparable. An infinite permutation marks the limit of anonymity.
-/

namespace DDF.FrontierDiscovery.InfiniteHorizonMoralAggregationAndRamseyParadoxes

open scoped BigOperators NNReal
open Finset

noncomputable section

abbrev Binary := ℕ → Fin 2
abbrev Utility := ↥(Set.Icc (0 : ℝ) 1)
abbrev Stream := BoundedContinuousFunction ℕ Utility

/-- The moved dates fit inside one finite prefix. -/
def FinitePermutation (σ : Equiv.Perm ℕ) : Prop := ∃ N, ∀ t ≥ N, σ t = t

theorem swap_finite (i j : ℕ) : FinitePermutation (Equiv.swap i j) := by
  refine ⟨max i j + 1, fun t ht => Equiv.swap_apply_of_ne_of_ne ?_ ?_⟩ <;> omega

/-- The better stream is weakly better everywhere and strictly better somewhere. -/
def Improves {α : Type*} [Preorder α] (x y : ℕ → α) : Prop :=
  (∀ t, y t ≤ x t) ∧ ∃ t, y t < x t

def Anonymous {α : Type*} (W : (ℕ → α) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm ℕ), FinitePermutation σ → ∀ x, W (x ∘ σ) = W x

def StrongPareto {α : Type*} [Preorder α] (W : (ℕ → α) → ℝ) : Prop :=
  ∀ x y, Improves x y → W y < W x

private theorem pareto_mono {α : Type*} [PartialOrder α] {W : (ℕ → α) → ℝ}
    (hp : StrongPareto W) {x y : ℕ → α} (h : ∀ t, x t ≤ y t) : W x ≤ W y := by
  by_cases he : x = y
  · simp [he]
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp he
    exact (hp y x ⟨h, t, lt_of_le_of_ne (h t) ht⟩).le

/-- Date zero is reserved for the extra unit. Later dates enumerate all rationals. -/
private def cut (r : ℕ ≃ ℚ) (a : ℝ) (bonus : Fin 2) : Binary
  | 0 => bonus
  | n + 1 => if (r n : ℝ) < a then 1 else 0

private theorem cut_gain (r : ℕ ≃ ℚ) (a : ℝ) :
    Improves (cut r a 1) (cut r a 0) := by
  refine ⟨fun t => ?_, 0, by exact (by decide : (0 : Fin 2) < 1)⟩
  cases t with
  | zero => exact Fin.zero_le _
  | succ n => exact le_rfl

/-- One transposition moves the bonus into the gap between two rational cuts. -/
private theorem cut_interleave (r : ℕ ≃ ℚ) {a b : ℝ} (hab : a < b)
    {W : Binary → ℝ} (ha : Anonymous W) (hp : StrongPareto W) :
    W (cut r a 1) ≤ W (cut r b 0) := by
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
  let k := r.symm q
  have hk : r k = q := r.apply_symm_apply q
  let σ := Equiv.swap 0 (k + 1)
  rw [← ha σ (swap_finite _ _) (cut r a 1)]
  apply pareto_mono hp
  intro t
  cases t with
  | zero => simp [Function.comp_apply, σ, cut, hk, not_lt.mpr haq.le]
  | succ n =>
    by_cases hn : n = k
    · subst n
      simp [Function.comp_apply, σ, cut, hk, hqb]
    · have hfix : σ (n + 1) = n + 1 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      simp only [Function.comp_apply, hfix, cut]
      split_ifs <;> first | exact le_rfl | decide | grind

/-- Basu and Mitra's rational separators would inject the reals into the rationals. -/
theorem no_anonymous_pareto_real_function :
    ¬ ∃ W : Binary → ℝ, Anonymous W ∧ StrongPareto W := by
  rintro ⟨W, ha, hp⟩
  let r := (Denumerable.eqv ℚ).symm
  have gap (a : ℝ) := hp _ _ (cut_gain r a)
  choose mark hleft hright using fun a => exists_rat_btwn (gap a)
  have ordered {a b : ℝ} (h : a < b) : (mark a : ℝ) < (mark b : ℝ) :=
    (hright a).trans ((cut_interleave r h ha hp).trans_lt (hleft b))
  apply not_injective_uncountable_countable mark
  intro a b he
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim ((ordered h).ne (congrArg Rat.cast he))
  · exact h
  · exact False.elim ((ordered h).ne (congrArg Rat.cast he.symm))

/-- Every interval-valued sequence is a stream since dates have the discrete topology. -/
def stream (u : ℕ → Utility) : Stream :=
  BoundedContinuousFunction.mkOfDiscrete u 1 fun i j => by
    change |(u i : ℝ) - (u j : ℝ)| ≤ 1
    exact abs_le.mpr ⟨by linarith [(u i).2.1, (u j).2.2], by linarith [(u i).2.2, (u j).2.1]⟩

theorem stream_dist (x y : Stream) :
    dist x y = ⨆ t : ℕ, |(x t : ℝ) - (y t : ℝ)| :=
  BoundedContinuousFunction.dist_eq_iSup

def reindex (x : Stream) (σ : Equiv.Perm ℕ) : Stream := stream (x ∘ σ)

/-- Recoding the two outcomes works above any floor strictly below the ceiling. -/
def twoLevels (f : Utility) (b : Binary) : Stream :=
  stream fun t => if b t = 0 then f else 1

private theorem twoLevels_improves {f : Utility} (hf : f < 1) {x y : Binary}
    (h : Improves x y) : Improves (twoLevels f x) (twoLevels f y) := by
  have lift_le (i j : Fin 2) (hij : i ≤ j) :
      (if i = 0 then f else 1) ≤ (if j = 0 then f else 1) := by
    fin_cases i <;> fin_cases j <;> simp_all [hf.le]
  have lift_lt (i j : Fin 2) (hij : i < j) :
      (if i = 0 then f else 1) < (if j = 0 then f else 1) := by
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨hall, k, hk⟩ := h
  exact ⟨fun t => lift_le _ _ (hall t), k, lift_lt _ _ hk⟩

def StreamAnonymous (W : Stream → ℝ) : Prop :=
  ∀ σ, FinitePermutation σ → ∀ x, W (reindex x σ) = W x

def StreamPareto (W : Stream → ℝ) : Prop :=
  ∀ x y : Stream, Improves x y → W y < W x

theorem no_anonymous_pareto_welfare : ¬ ∃ W : Stream → ℝ, StreamAnonymous W ∧ StreamPareto W := by
  rintro ⟨W, ha, hp⟩
  apply no_anonymous_pareto_real_function
  refine ⟨W ∘ twoLevels 0, fun σ hσ x => ha σ hσ (twoLevels 0 x), fun x y h => hp _ _ ?_⟩
  exact twoLevels_improves (by norm_num : (0 : Utility) < 1) h

/-- Diamond's scalar impossibility for the actual sup metric on the unit cube. -/
theorem no_anonymous_pareto_continuous_welfare :
    ¬ ∃ W : Stream → ℝ, StreamAnonymous W ∧ StreamPareto W ∧ Continuous W :=
  fun ⟨W, ha, hp, _⟩ => no_anonymous_pareto_welfare ⟨W, ha, hp⟩

/-- A weak social order oriented from worse to better, with closed contour sets
in the uniform topology. An anonymous stream is indifferent to its reindexing. -/
structure ContinuousSocialOrder where
  weak : Stream → Stream → Prop
  total : ∀ x y, weak x y ∨ weak y x
  trans : ∀ {x y z}, weak x y → weak y z → weak x z
  lowerClosed : ∀ y, IsClosed {x | weak x y}
  upperClosed : ∀ x, IsClosed {y | weak x y}
  anonymous : ∀ σ, FinitePermutation σ → ∀ x, weak x (reindex x σ) ∧ weak (reindex x σ) x
  pareto : ∀ x y : Stream, Improves y x → weak x y ∧ ¬ weak y x

abbrev constant (a : Utility) : Stream := BoundedContinuousFunction.const ℕ a

private theorem constant_continuous : Continuous constant := by
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro a b
  rw [BoundedContinuousFunction.dist_eq_iSup]
  simp [constant, BoundedContinuousFunction.const_apply']

private theorem ContinuousSocialOrder.monotone (S : ContinuousSocialOrder) {x y : Stream}
    (h : ∀ t, x t ≤ y t) : S.weak x y := by
  by_cases he : ∃ t, x t < y t
  · exact (S.pareto x y ⟨h, he⟩).1
  · have eq : x = y := BoundedContinuousFunction.ext fun t =>
      (h t).antisymm (le_of_not_gt fun ht => he ⟨t, ht⟩)
    subst y
    exact (S.total x x).elim id id

/-- Connectedness of the constant path gives a certainty equivalent even though
the entire space of streams is nonseparable in the uniform metric. -/
private theorem ContinuousSocialOrder.certainty (S : ContinuousSocialOrder) (x : Stream) :
    ∃ a : Utility, S.weak (constant a) x ∧ S.weak x (constant a) := by
  let L := {a : Utility | S.weak (constant a) x}
  let U := {a : Utility | S.weak x (constant a)}
  have hl : IsClosed L := (S.lowerClosed x).preimage constant_continuous
  have hu : IsClosed U := (S.upperClosed x).preimage constant_continuous
  have hz : (0 : Utility) ∈ L := S.monotone fun t => (x t).2.1
  have ho : (1 : Utility) ∈ U := S.monotone fun t => (x t).2.2
  obtain ⟨a, _, hal, hau⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_univ (α := Utility)) L U hl hu (fun a _ => S.total (constant a) x)
    ⟨0, Set.mem_univ _, hz⟩ ⟨1, Set.mem_univ _, ho⟩
  exact ⟨a, hal, hau⟩

/-- Diamond's ordinal result. Completeness and closed contours on the unit cube
would turn certainty equivalents into a forbidden anonymous real index. -/
theorem no_anonymous_pareto_continuous_order : ¬ Nonempty ContinuousSocialOrder := by
  rintro ⟨S⟩
  choose c hcx hxc using S.certainty
  have mono {x y} (h : S.weak x y) : c x ≤ c y := by
    by_contra! hlt
    have strict := S.pareto (constant (c y)) (constant (c x))
      ⟨fun _ => hlt.le, 0, hlt⟩
    exact strict.2 (S.trans (hcx x) (S.trans h (hxc y)))
  apply no_anonymous_pareto_welfare
  refine ⟨fun x => (c x : ℝ), ?_, ?_⟩
  · intro σ hs x
    obtain ⟨h, h'⟩ := S.anonymous σ hs x
    exact congrArg Subtype.val ((mono h').antisymm (mono h))
  · intro x y h
    obtain ⟨hyx, hxy⟩ := S.pareto y x h
    apply (show c y ≤ c x from mono hyx).lt_of_ne
    intro he
    apply hxy
    exact S.trans (hxc x) (he ▸ hcx y)

/-- The floor is tested separately at every date. -/
def MeetsFloor (f : Utility) (x : Stream) : Prop := ∀ t, f ≤ x t

theorem meetsFloor_iff_prefixes (f : Utility) (x : Stream) :
    MeetsFloor f x ↔ ∀ N, DDF.Foundations.ResourceAllocationAndFairness.FloorOn
      (range N) f (fun t => x t) := by
  constructor
  · exact fun h _ t _ => h t
  · intro h t
    exact h (t + 1) t (mem_range.mpr (by omega))

theorem meetsFloor_reindex (f : Utility) (x : Stream) (σ : Equiv.Perm ℕ) :
    MeetsFloor f (reindex x σ) ↔ MeetsFloor f x := by
  constructor
  · intro h t
    simpa [reindex, stream] using h (σ.symm t)
  · exact fun h t => h (σ t)

/-- A binding floor restores a real index exactly when it collapses the domain. -/
theorem floor_real_index_iff (f : Utility) :
    (∃ W : Stream → ℝ,
      (∀ σ, FinitePermutation σ → ∀ x, MeetsFloor f x → W (reindex x σ) = W x) ∧
      (∀ x y, MeetsFloor f x → MeetsFloor f y → Improves x y → W y < W x)) ↔ f = 1 := by
  have safe (x : Binary) : MeetsFloor f (twoLevels f x) := by
    intro t
    change f ≤ if x t = 0 then f else 1
    split
    · exact le_rfl
    · exact f.2.2
  constructor
  · rintro ⟨W, ha, hp⟩
    by_contra h
    have hlt : f < 1 := lt_of_le_of_ne (show f ≤ 1 from f.2.2) h
    apply no_anonymous_pareto_real_function
    exact ⟨W ∘ twoLevels f, fun σ hσ x => ha σ hσ _ (safe x),
      fun x y hxy => hp _ _ (safe x) (safe y) (twoLevels_improves hlt hxy)⟩
  · rintro rfl
    refine ⟨fun _ => 0, by simp, ?_⟩
    rintro x y _ hy ⟨_, t, ht⟩
    exact False.elim ((hy t).not_gt (ht.trans_le (show x t ≤ 1 from (x t).2.2)))

/-- The total through the first n dates counts each cohort once. -/
def prefixSum (x : Stream) (n : ℕ) : ℝ := ∑ t ∈ range n, (x t : ℝ)

/-- Weak overtaking compares every sufficiently long finite horizon. -/
def WeakOV (x y : Stream) : Prop := ∃ N, ∀ n ≥ N, prefixSum y n ≤ prefixSum x n

/-- Strict overtaking requires strict advantage at every sufficiently long horizon. -/
def Overtakes (x y : Stream) : Prop := ∃ N, ∀ n ≥ N, prefixSum y n < prefixSum x n

theorem weakOV_refl (x : Stream) : WeakOV x x := ⟨0, fun _ _ => le_rfl⟩

theorem weakOV_trans {x y z : Stream} (h : WeakOV x y) (k : WeakOV y z) : WeakOV x z := by
  obtain ⟨M, h⟩ := h
  obtain ⟨N, k⟩ := k
  exact ⟨max M N, fun n hn => (k n ((le_max_right M N).trans hn)).trans
    (h n ((le_max_left M N).trans hn))⟩

/-- Weak overtaking is a preorder on feasible streams, with the worse stream on the left of ≤. -/
@[instance_reducible] def floorPreorder (f : Utility) : Preorder {x : Stream // MeetsFloor f x} where
  le x y := WeakOV y.val x.val
  le_refl x := weakOV_refl x.val
  le_trans _ _ _ h k := weakOV_trans k h

theorem overtakes_irrefl (x : Stream) : ¬ Overtakes x x :=
  fun ⟨N, h⟩ => (lt_irrefl _) (h N le_rfl)

theorem overtakes_trans {x y z : Stream} (h : Overtakes x y) (k : Overtakes y z) :
    Overtakes x z := by
  obtain ⟨M, h⟩ := h
  obtain ⟨N, k⟩ := k
  exact ⟨max M N, fun n hn => (k n ((le_max_right M N).trans hn)).trans
    (h n ((le_max_left M N).trans hn))⟩

theorem overtakes_strictPart {x y : Stream} (h : Overtakes x y) : WeakOV x y ∧ ¬ WeakOV y x := by
  obtain ⟨M, h⟩ := h
  refine ⟨⟨M, fun n hn => (h n hn).le⟩, ?_⟩
  rintro ⟨N, k⟩
  exact (h _ (le_max_left M N)).not_ge (k _ (le_max_right M N))

/-- Two streams tie in the weak preorder exactly when their totals eventually agree. -/
theorem weakOV_indifference_iff (x y : Stream) :
    WeakOV x y ∧ WeakOV y x ↔ ∃ N, ∀ n ≥ N, prefixSum x n = prefixSum y n := by
  constructor
  · rintro ⟨⟨M, h⟩, ⟨N, k⟩⟩
    exact ⟨max M N, fun n hn => (k n ((le_max_right M N).trans hn)).antisymm
      (h n ((le_max_left M N).trans hn))⟩
  · rintro ⟨N, h⟩
    exact ⟨⟨N, fun n hn => (h n hn).ge⟩, ⟨N, fun n hn => (h n hn).le⟩⟩

/-- Once the prefix contains every moved date, the entire finite total is preserved. -/
theorem prefix_reindex (x : Stream) (σ : Equiv.Perm ℕ) {n : ℕ}
    (fixed : ∀ t ≥ n, σ t = t) : prefixSum (reindex x σ) n = prefixSum x n := by
  change (∑ i ∈ range n, (x (σ i) : ℝ)) = ∑ i ∈ range n, (x i : ℝ)
  refine sum_equiv σ ?_ (fun _ _ => rfl)
  intro t
  simp only [mem_range]
  constructor
  · intro ht
    by_contra! hout
    have eq := σ.injective (fixed (σ t) hout)
    omega
  · intro ht
    by_contra! hout
    rw [fixed t hout] at ht
    omega

private theorem reindexed_tail_iff {P : ℝ → ℝ → Prop} (x y : Stream)
    {σ τ : Equiv.Perm ℕ} (hs : FinitePermutation σ) (ht : FinitePermutation τ) :
    (∃ N, ∀ n ≥ N, P (prefixSum (reindex x σ) n) (prefixSum (reindex y τ) n)) ↔
      ∃ N, ∀ n ≥ N, P (prefixSum x n) (prefixSum y n) := by
  obtain ⟨S, hs⟩ := hs
  obtain ⟨T, ht⟩ := ht
  constructor <;> rintro ⟨N, h⟩ <;> refine ⟨max N (max S T), fun n hn => ?_⟩ <;>
    have ex := prefix_reindex x σ (n := n) (fun t htn => hs t (by omega)) <;>
    have ey := prefix_reindex y τ (n := n) (fun t htn => ht t (by omega)) <;>
    simpa only [ex, ey] using h n (by omega)

theorem weakOV_reindex (x y : Stream) {σ τ : Equiv.Perm ℕ}
    (hs : FinitePermutation σ) (ht : FinitePermutation τ) :
    WeakOV (reindex x σ) (reindex y τ) ↔ WeakOV x y :=
  reindexed_tail_iff (P := fun a b => b ≤ a) x y hs ht

theorem overtakes_reindex (x y : Stream) {σ τ : Equiv.Perm ℕ}
    (hs : FinitePermutation σ) (ht : FinitePermutation τ) :
    Overtakes (reindex x σ) (reindex y τ) ↔ Overtakes x y :=
  reindexed_tail_iff (P := fun a b => b < a) x y hs ht

/-- A gain at date k is a permanent lower bound on the prefix advantage after k. -/
theorem pareto_margin {x y : Stream} (h : ∀ t, y t ≤ x t) {k n : ℕ} (hk : k < n) :
    (x k : ℝ) - y k ≤ prefixSum x n - prefixSum y n := by
  rw [prefixSum, prefixSum, ← sum_sub_distrib]
  exact single_le_sum (f := fun t => (x t : ℝ) - y t) (fun i _ => sub_nonneg.mpr (h i))
    (mem_range.mpr hk)

theorem pareto_overtakes {x y : Stream} (h : Improves x y) : Overtakes x y := by
  obtain ⟨hall, k, hk⟩ := h
  refine ⟨k + 1, fun n hn => ?_⟩
  have hm := pareto_margin hall (show k < n by omega)
  have hpos : (y k : ℝ) < x k := hk
  linarith

/-- A single dated replacement has coefficient one at every horizon containing it. -/
def replaceAt (x : Stream) (k : ℕ) (a : Utility) : Stream :=
  stream (Function.update (fun t => x t) k a)

theorem replaceAt_prefix (x : Stream) (k n : ℕ) (a : Utility) :
    prefixSum (replaceAt x k a) n - prefixSum x n = if k < n then (a : ℝ) - x k else 0 := by
  rw [prefixSum, prefixSum, ← sum_sub_distrib]
  have diff (t : ℕ) : ((replaceAt x k a) t : ℝ) - x t = if t = k then (a : ℝ) - x k else 0 := by
    by_cases he : t = k <;> simp [replaceAt, stream, Function.update, he]
  simp [diff]

/-- With a common background, finite postponement changes no eventual return.
The exact comparison depends only on the two increments, including when they tie. -/
theorem dated_replacements_iff (x : Stream) (i j : ℕ) (a b : Utility) :
    Overtakes (replaceAt x i a) (replaceAt x j b) ↔ (b : ℝ) - x j < (a : ℝ) - x i := by
  have tail (n : ℕ) (hi : i < n) (hj : j < n) :
      (prefixSum (replaceAt x j b) n < prefixSum (replaceAt x i a) n) ↔
        (b : ℝ) - x j < (a : ℝ) - x i := by
    have h := replaceAt_prefix x i n a
    have k := replaceAt_prefix x j n b
    rw [ite_eq_left hi] at h
    rw [ite_eq_left hj] at k
    constructor <;> intro _ <;> linarith
  constructor
  · rintro ⟨N, h⟩
    exact (tail (max N (max i j) + 1) (by omega) (by omega)).mp (h _ (by omega))
  · exact fun h => ⟨max i j + 1, fun n hn => (tail n (by omega) (by omega)).mpr h⟩

open DDF.Extensions.IntergenerationalObligationsAndEcology (datedValue accumulation)

/-- On dated unit-interval payments, geometric present value agrees with every
overtaking comparison exactly at zero delay or zero discount rate. Equal unit
payments witness the disagreement at every positive delay and positive rate. -/
theorem geometric_agreement_iff (rate : ℝ≥0) (delay : ℕ) :
    (∀ a b : Utility, Overtakes (replaceAt (constant 0) 0 a) (replaceAt (constant 0) delay b) ↔
      datedValue rate delay 0 b < datedValue rate delay a 0) ↔ delay = 0 ∨ rate = 0 := by
  constructor
  · intro h
    by_contra! hn
    have base : (1 : ℝ) < 1 + rate := by
      have pos : (0 : ℝ) < rate := by exact_mod_cast (pos_iff_ne_zero.mpr hn.2)
      linarith
    have growth : 1 < accumulation rate delay := one_lt_pow₀ base hn.1
    have pref : datedValue rate delay 0 1 < datedValue rate delay 1 0 := by
      simpa [datedValue, one_div] using inv_lt_one_of_one_lt₀ growth
    have ov := (h 1 1).mpr pref
    simp [dated_replacements_iff, constant, BoundedContinuousFunction.const_apply'] at ov
  · rintro (rfl | rfl) a b <;>
      simp [dated_replacements_iff, datedValue, accumulation, constant,
        BoundedContinuousFunction.const_apply']

/-- Both alternatives of a feasible comparison meet the floor at every date. -/
def FloorOvertakes (f : Utility) (x y : Stream) : Prop :=
  MeetsFloor f x ∧ MeetsFloor f y ∧ Overtakes x y

/-- An explicit strict preference on the feasible domain. The two alternatives
may be permuted independently, and a Pareto improvement preserves feasibility. -/
theorem overtaking_floor_possibility (f : Utility) :
    (∀ x, ¬ FloorOvertakes f x x) ∧
    (∀ x y z, FloorOvertakes f x y → FloorOvertakes f y z → FloorOvertakes f x z) ∧
    (∀ x y (σ τ : Equiv.Perm ℕ), FinitePermutation σ → FinitePermutation τ →
      (FloorOvertakes f (reindex x σ) (reindex y τ) ↔ FloorOvertakes f x y)) ∧
    (∀ x y : Stream, MeetsFloor f y → Improves x y → FloorOvertakes f x y) := by
  refine ⟨fun x h => overtakes_irrefl x h.2.2,
    fun _ _ _ h k => ⟨h.1, k.2.1, overtakes_trans h.2.2 k.2.2⟩, ?_, ?_⟩
  · intro x y σ τ hs ht
    simp only [FloorOvertakes, meetsFloor_reindex, overtakes_reindex x y hs ht]
  · intro x y hy h
    exact ⟨fun t => (hy t).trans (h.1 t), hy, pareto_overtakes h⟩

/-- At an interior floor, a single breach can coexist with an arbitrarily large
persistent surplus over a constant feasible stream. The floor still vetoes it. -/
theorem floor_veto_unbounded_surplus {f : Utility} (hf : 0 < f) (hf' : f < 1) :
    ∃ x y : Stream, MeetsFloor f y ∧ ¬ MeetsFloor f x ∧ ¬ FloorOvertakes f x y ∧
      ∀ B : ℝ, ∃ N : ℕ, ∀ n ≥ N, B < prefixSum x n - prefixSum y n := by
  let x := replaceAt (constant 1) 0 0
  have bad : ¬ MeetsFloor f x := fun h => hf.not_ge (by simpa [x, replaceAt, stream] using h 0)
  refine ⟨x, constant f, fun _ => le_rfl, bad, fun h => bad h.1, fun B => ?_⟩
  have pos : 0 < 1 - (f : ℝ) := sub_pos.mpr hf'
  obtain ⟨N, hN⟩ := exists_nat_gt ((B + 1) / (1 - (f : ℝ)))
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hb := (div_lt_iff₀ pos).mp (hN.trans_le hn')
  have loss := replaceAt_prefix (constant 1) 0 n 0
  rw [ite_eq_left (show 0 < n by omega)] at loss
  have totals (a : Utility) : prefixSum (constant a) n = (n : ℝ) * a := by
    simp [prefixSum, constant, BoundedContinuousFunction.const_apply']
  rw [totals] at loss
  change B < prefixSum (replaceAt (constant 1) 0 0) n - prefixSum (constant f) n
  rw [totals]
  change prefixSum (replaceAt (constant 1) 0 0) n - n * (1 : ℝ) = 0 - 1 at loss
  linarith

/-- Raise each generation to the floor whenever its utility falls short. -/
def floorRepair (f : Utility) (x : Stream) : Stream := stream fun t => max f (x t)

theorem floorRepair_le_iff (f : Utility) (x y : Stream) :
    (∀ t, floorRepair f x t ≤ y t) ↔ MeetsFloor f y ∧ ∀ t, x t ≤ y t := by
  constructor
  · intro h
    exact ⟨fun t => (le_max_left f (x t)).trans (h t),
      fun t => (le_max_right f (x t)).trans (h t)⟩
  · exact fun ⟨hf, hx⟩ t => max_le (hf t) (hx t)

/-- The supremum of the individual shortfalls gives the exact cost, including
when no generation attains the supremum. -/
theorem floorRepair_dist (f : Utility) (x : Stream) :
    dist (floorRepair f x) x = ⨆ t : ℕ, max ((f : ℝ) - x t) 0 := by
  rw [stream_dist]
  congr 1
  funext t
  change |max (f : ℝ) (x t) - x t| = max ((f : ℝ) - x t) 0
  rcases le_total (f : ℝ) (x t) with h | h
  · simp [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]
  · simp [max_eq_left h, max_eq_left (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]

/-- The same repair attains the minimum uniform cost over all feasible streams. -/
theorem floorRepair_nearest (f : Utility) (x : Stream) :
    IsLeast {r : ℝ | ∃ y, MeetsFloor f y ∧ dist y x = r} (dist (floorRepair f x) x) := by
  refine ⟨⟨floorRepair f x, fun t => le_max_left f (x t), rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  apply BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr
  intro t
  have point := BoundedContinuousFunction.dist_coe_le_dist (f := y) (g := x) t
  change |(y t : ℝ) - x t| ≤ dist y x at point
  change |max (f : ℝ) (x t) - x t| ≤ dist y x
  rcases le_total (f : ℝ) (x t) with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    exact (sub_le_sub_right (show (f : ℝ) ≤ y t from hy t) _).trans
      ((le_abs_self _).trans point)

/-- Translation on integer-labelled dates makes a step stream gain at a single
date. Arbitrary permutation indifference is thus incompatible even with this gain. -/
theorem infinite_permutation_gain {f : Utility} (hf : f < 1) :
    ∃ (σ : Equiv.Perm ℕ) (x : Stream) (k : ℕ), ¬ FinitePermutation σ ∧
      MeetsFloor f x ∧ (∀ t, t ≠ k → reindex x σ t = x t) ∧
      x k < reindex x σ k ∧ FloorOvertakes f (reindex x σ) x := by
  let e := Denumerable.eqv ℤ
  let shift : Equiv.Perm ℤ :=
    ⟨fun z => z + 1, fun z => z - 1, fun z => by dsimp; omega, fun z => by dsimp; omega⟩
  let σ := (e.symm.trans shift).trans e
  let x := stream fun t => if 0 ≤ e.symm t then (1 : Utility) else f
  let k := e (-1)
  have step (t : ℕ) : e.symm (σ t) = e.symm t + 1 := e.symm_apply_apply _
  have safe : MeetsFloor f x := by
    intro t
    change f ≤ if 0 ≤ e.symm t then 1 else f
    split
    · exact f.2.2
    · exact le_rfl
  have eq (t : ℕ) (ht : t ≠ k) : reindex x σ t = x t := by
    have hz : e.symm t ≠ -1 := by
      intro h
      exact ht (by simpa [k] using congrArg e h)
    change (if 0 ≤ e.symm (σ t) then (1 : Utility) else f) = if 0 ≤ e.symm t then 1 else f
    rw [step]
    split_ifs <;> first | rfl | omega
  have gain : x k < reindex x σ k := by
    change (if 0 ≤ e.symm k then (1 : Utility) else f) <
      (if 0 ≤ e.symm (σ k) then 1 else f)
    simpa [step, k] using hf
  have imp : Improves (reindex x σ) x := by
    refine ⟨fun t => ?_, k, gain⟩
    by_cases ht : t = k
    · exact ht ▸ gain.le
    · exact (eq t ht).ge
  refine ⟨σ, x, k, ?_, safe, eq, gain, (overtaking_floor_possibility f).2.2.2 _ _ safe imp⟩
  rintro ⟨N, hN⟩
  have h := step N
  rw [hN N le_rfl] at h
  omega

/-- An oscillating feasible stream has prefix advantage of opposite signs at
alternating horizons against a constant stream. Even weak overtaking is incomplete. -/
theorem weakOV_incomparable : ∃ x y : Stream,
    MeetsFloor 0 x ∧ MeetsFloor 0 y ∧ ¬ WeakOV x y ∧ ¬ WeakOV y x := by
  let half : Utility := ⟨1 / 2, by constructor <;> norm_num⟩
  let quarter : Utility := ⟨1 / 4, by constructor <;> norm_num⟩
  let x := stream fun t => if t = 0 then quarter else if t % 2 = 1 then 1 else 0
  let y := constant half
  let d (n : ℕ) := prefixSum x n - prefixSum y n
  have succ (n : ℕ) : d (n + 1) = d n + ((x n : ℝ) - y n) := by
    simp only [d, prefixSum, sum_range_succ]
    ring
  have odd (m : ℕ) : d (2 * m + 1) = -(1 / 4 : ℝ) := by
    induction m with
    | zero => norm_num [d, prefixSum, x, y, stream, constant, half, quarter,
        BoundedContinuousFunction.const_apply']
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 by omega, succ, succ, ih]
      norm_num [x, y, stream, constant, half, BoundedContinuousFunction.const_apply',
        show 2 * m + 1 ≠ 0 by omega, show 2 * m + 1 + 1 ≠ 0 by omega,
        show (2 * m + 1 + 1) % 2 = 0 by omega]
  have even (m : ℕ) : d (2 * m + 1 + 1) = 1 / 4 := by
    rw [succ, odd]
    norm_num [x, y, stream, constant, half, BoundedContinuousFunction.const_apply',
      show 2 * m + 1 ≠ 0 by omega]
  refine ⟨x, y, fun t => (x t).2.1, fun t => (y t).2.1, ?_, ?_⟩
  · rintro ⟨N, h⟩
    have h' := h (2 * N + 1) (by omega)
    have hd := odd N
    dsimp only [d] at hd
    linarith
  · rintro ⟨N, h⟩
    have h' := h (2 * N + 1 + 1) (by omega)
    have hd := even N
    dsimp only [d] at hd
    linarith

/-- Equality after a finite horizon partitions streams into tail classes. -/
private def sameTail : Setoid Stream where
  r x y := ∃ N : ℕ, ∀ t ≥ N, x t = y t
  iseqv := ⟨fun _ => ⟨0, fun _ _ => rfl⟩, fun ⟨N, h⟩ => ⟨N, fun t ht => (h t ht).symm⟩,
    fun ⟨M, h⟩ ⟨N, k⟩ => ⟨max M N, fun t ht => (h t (by omega)).trans (k t (by omega))⟩⟩

private def baseline (x : Stream) : Stream := (Quotient.mk sameTail x).out

/-- Two streams with the same tail have a constant eventual prefix difference. -/
private theorem tail_difference {x y : Stream} {N : ℕ} (h : ∀ t ≥ N, x t = y t)
    {n : ℕ} (hn : N ≤ n) : prefixSum x n - prefixSum y n = prefixSum x N - prefixSum y N := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    simp only [prefixSum, sum_range_succ, h n hn] at *
    linarith

private theorem stabilized_baseline (x : Stream) :
    ∃ v : ℝ, ∃ N : ℕ, ∀ n ≥ N, prefixSum x n - prefixSum (baseline x) n = v := by
  obtain ⟨N, h⟩ := Quotient.mk_out (s := sameTail) x
  exact ⟨_, N, fun _ hn => tail_difference (fun t ht => (h t ht).symm) hn⟩

/-- Single-coordinate sensitivity alone permits an anonymous binary index.
Choice sets an origin in each tail class. A unit upgrade then adds exactly one.
This distinguishes that weaker requirement from the strong Pareto condition. -/
theorem single_generation_index_exists :
    ∃ W : Binary → ℝ, Anonymous W ∧
      ∀ (b : Binary) (k : ℕ), b k = 0 → W (Function.update b k 1) = W b + 1 := by
  choose V N h using stabilized_baseline
  have compare {x y : Stream} (ht : sameTail.r x y) (n : ℕ) (hx : N x ≤ n) (hy : N y ≤ n) :
      V x - V y = prefixSum x n - prefixSum y n := by
    have eq : baseline x = baseline y := congrArg Quotient.out (Quotient.sound ht)
    have h₁ := h x n hx
    have h₂ := h y n hy
    rw [eq] at h₁
    linarith
  refine ⟨V ∘ twoLevels 0, ?_, ?_⟩
  · intro σ hs b
    obtain ⟨M, hm⟩ := hs
    let y := twoLevels 0 b
    let x := reindex y σ
    have ht : sameTail.r x y := ⟨M, fun t hmt => congrArg y (hm t hmt)⟩
    let n := max M (max (N x) (N y))
    have hc := compare ht n (by dsimp [n]; omega) (by dsimp [n]; omega)
    have eq : prefixSum x n = prefixSum y n :=
      prefix_reindex y σ (fun t hnt => hm t (by dsimp [n] at hnt; omega))
    change V x = V y
    linarith
  · intro b k hk
    let y := twoLevels 0 b
    let x := replaceAt y k 1
    have edit : twoLevels 0 (Function.update b k 1) = x := by
      apply BoundedContinuousFunction.ext
      intro t
      by_cases he : t = k <;> simp [x, y, twoLevels, replaceAt, stream, Function.update, he]
    have ht : sameTail.r x y := by
      refine ⟨k + 1, fun t hkt => ?_⟩
      change Function.update (fun i => y i) k 1 t = y t
      exact Function.update_of_ne (by omega) _ _
    let n := max (k + 1) (max (N x) (N y))
    have hc := compare ht n (by dsimp [n]; omega) (by dsimp [n]; omega)
    have hi := replaceAt_prefix y k n 1
    rw [ite_eq_left (show k < n by dsimp [n]; omega)] at hi
    have hz : (y k : ℝ) = 0 := by simp [y, twoLevels, stream, hk]
    rw [hz] at hi
    change V (twoLevels 0 (Function.update b k 1)) = V y + 1
    rw [edit]
    change prefixSum x n - prefixSum y n = 1 - 0 at hi
    linarith

end
end DDF.FrontierDiscovery.InfiniteHorizonMoralAggregationAndRamseyParadoxes
