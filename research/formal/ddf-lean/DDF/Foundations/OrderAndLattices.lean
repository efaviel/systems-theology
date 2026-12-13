import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Order structures, non-offsetting floors, contract vacuums, and interior operators

This foundational hub provides four reusable order-theoretic building blocks:

1. **Finite ranked orders and lexicographic tie-breaking (`FinRanked`, `byRank`,
   `byRankWellOrder`):** A single bijection `α ≃ Fin n` derives a canonical `LinearOrder`,
   `Fintype`, cardinality equation, order isomorphism `α ≃o Fin n`, and (when `0 < n`) a
   `BoundedOrder`. Priority-ranked linear orders lift a score map `r : A → R` into a strict
   lexicographic order breaking ties by a baseline linear order or canonical well-ordering.
2. **Non-offsetting box floors, Pareto dominance, and linear non-embeddability (`FloorOn`,
   `weighted_linear_composite_violates_box_floor`, `exists_constrained_maximizer_iff`,
   `Incomparable`, `not_orderEmbedding_linearOrder_of_incomparable`, `ParetoLe`, `ParetoLt`,
   `IsParetoMaximal`, `pareto_incomparable_no_linear_embedding`):** Positive weighted linear
   composites over two or more coordinates can achieve any target aggregate while pushing a
   designated coordinate arbitrarily far below a standing floor. Any partial order or Pareto
   preorder with an incomparable pair admits no order embedding into a linear order.
3. **Bounded-order two-sided contract vacuums and interval completeness
   (`antitone_iff_downwardClosed`, `monotone_iff_upwardClosed`, `antitone_family_admits_bot`,
   `monotone_family_admits_top`, `excluding_both_extremes_requires_two_sided_contracts`,
   `two_sided_threshold_eq_Icc`):** Every satisfiable family of antitone contracts on an
   `OrderBot` admits `⊥`, and dually every satisfiable family of monotone contracts on an
   `OrderTop` admits `⊤`. Ruling out both extremes on a `BoundedOrder` requires at least one
   non-antitone contract and at least one non-monotone contract.
4. **Deflationary interior operators, anti-promotion, and hypergraph hitting-set duality
   (`InteriorOp`, `InteriorOp.anti_promotion`, `InteriorOp.ofGalois`, `IsHittingSet`,
   `isHittingSet_iff_no_surviving_support`, `AndOrHypergraph`, `Derivable`,
   `retract_hitting_set_invalidates_root`, `not_derivable_diff_iff_isHittingSet`):**
   Monotone evaluations composed after an interior operator cannot exceed their value on the
   uncoarsened input, and retraction of premise sets in AND-OR dependency hypergraphs is
   governed by exact hitting-set duality.
-/

namespace DDF.Foundations.OrderAndLattices

open scoped BigOperators

universe u

/-! ## Section 1: `FinRanked` canonical enum order, `Fintype` builder, and `byRank` -/

section FinRankedAndByRank

/-- Canonical finite-rank witness equipping a type `α` with a bijection to `Fin n`.
From this single witness one derives a canonical `LinearOrder`, `Fintype`, cardinality
identity, order isomorphism `α ≃o Fin n`, and (when `0 < n`) a `BoundedOrder`. -/
structure FinRanked (α : Type*) (n : ℕ) where
  toFin : α ≃ Fin n

namespace FinRanked

/-- Construct a `FinRanked α n` witness directly from a rank function `rank : α → ℕ`
bounded by `n` and its inverse `ofFin : Fin n → α`. -/
def ofRank {α : Type*} {n : ℕ}
    (rank : α → ℕ) (rank_lt : ∀ a, rank a < n) (ofFin : Fin n → α)
    (left_inv : ∀ a, ofFin ⟨rank a, rank_lt a⟩ = a)
    (right_inv : ∀ i : Fin n, rank (ofFin i) = i.val) : FinRanked α n where
  toFin :=
    { toFun := fun a => ⟨rank a, rank_lt a⟩
      invFun := ofFin
      left_inv := left_inv
      right_inv := fun i => Fin.ext (right_inv i) }

variable {α : Type*} {n : ℕ} (F : FinRanked α n)

/-- Canonical numerical rank of an element in `0, ..., n - 1`. -/
def rank (a : α) : ℕ :=
  (F.toFin a).val

theorem rank_lt (a : α) : F.rank a < n :=
  (F.toFin a).isLt

theorem rank_injective : Function.Injective F.rank := by
  intro a b h
  exact F.toFin.injective (Fin.ext h)

/-- Inverse lookup from `Fin n` back to `α`. -/
def ofFin : Fin n → α :=
  F.toFin.symm

@[simp] theorem ofFin_toFin (a : α) : F.ofFin (F.toFin a) = a :=
  F.toFin.symm_apply_apply a

@[simp] theorem toFin_ofFin (i : Fin n) : F.toFin (F.ofFin i) = i :=
  F.toFin.apply_symm_apply i

/-- Canonical `LinearOrder` induced by transferring the linear order on `Fin n` along
`F.toFin`. -/
abbrev toLinearOrder : LinearOrder α :=
  LinearOrder.lift' F.toFin F.toFin.injective

/-- Characterization of `≤` under `F.toLinearOrder` by numerical rank. -/
theorem le_iff (a b : α) :
    @LE.le α F.toLinearOrder.toLE a b ↔ (F.toFin a).val ≤ (F.toFin b).val :=
  Iff.rfl

/-- Characterization of `<` under `F.toLinearOrder` by numerical rank. -/
theorem lt_iff (a b : α) :
    @LT.lt α F.toLinearOrder.toLT a b ↔ (F.toFin a).val < (F.toFin b).val :=
  Iff.rfl

/-- Canonical order isomorphism `α ≃o Fin n` relative to `F.toLinearOrder`. -/
def toOrderIso : @OrderIso α (Fin n) F.toLinearOrder.toLE _ where
  toEquiv := F.toFin
  map_rel_iff' := Iff.rfl

/-- Canonical `Fintype` induced from `Fin n` along `F.toFin.symm`. -/
abbrev toFintype : Fintype α :=
  Fintype.ofEquiv (Fin n) F.toFin.symm

/-- Cardinality of `α` under `F.toFintype` equals `n`. -/
theorem card_eq : @Fintype.card α F.toFintype = n :=
  (@Fintype.card_congr α (Fin n) F.toFintype _ F.toFin).trans (Fintype.card_fin n)

include F in
/-- Cardinality of `α` under any `[Fintype α]` instance equals `n`. -/
theorem card_eq_of_fintype [Fintype α] : Fintype.card α = n :=
  (Fintype.card_congr F.toFin).trans (Fintype.card_fin n)

/-- Canonical `BoundedOrder` on `α` (relative to `F.toLinearOrder`) whenever `0 < n`,
with `⊥ = F.toFin.symm ⟨0, hn⟩` and `⊤ = F.toFin.symm ⟨n - 1, ...⟩`. -/
abbrev toBoundedOrder (hn : 0 < n) : @BoundedOrder α F.toLinearOrder.toLE :=
  letI : LE α := F.toLinearOrder.toLE
  { bot := F.toFin.symm ⟨0, hn⟩
    top := F.toFin.symm ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
    bot_le := fun a => by
      change (F.toFin (F.toFin.symm ⟨0, hn⟩)).val ≤ (F.toFin a).val
      rw [F.toFin.apply_symm_apply]
      exact Nat.zero_le _
    le_top := fun a => by
      change (F.toFin a).val ≤
        (F.toFin (F.toFin.symm ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)).val
      rw [F.toFin.apply_symm_apply]
      dsimp only
      have hlt : (F.toFin a).val < n := (F.toFin a).isLt
      omega }

theorem bot_eq (hn : 0 < n) :
    @Bot.bot α (F.toBoundedOrder hn).toOrderBot.toBot = F.toFin.symm ⟨0, hn⟩ :=
  rfl

theorem top_eq (hn : 0 < n) :
    @Top.top α (F.toBoundedOrder hn).toOrderTop.toTop =
      F.toFin.symm ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ :=
  rfl

end FinRanked

/-- Lexicographic priority order on `A`: orders elements first by rank `r : A → R`
and breaks ties strictly using a baseline linear order on `A`. -/
abbrev byRank {A R : Type*} [LinearOrder R] [LinearOrder A] (r : A → R) : LinearOrder A :=
  LinearOrder.lift' (fun x => toLex (r x, x))
    (fun _ _ h => congrArg (fun z => (ofLex z).2) h)

theorem byRank_le_iff {A R : Type*} [LinearOrder R] [LinearOrder A] (r : A → R) (x y : A) :
    (byRank r).le x y ↔ r x < r y ∨ (r x = r y ∧ x ≤ y) :=
  Prod.Lex.toLex_le_toLex

theorem byRank_lt_iff {A R : Type*} [LinearOrder R] [LinearOrder A] (r : A → R) (x y : A) :
    (byRank r).lt x y ↔ r x < r y ∨ (r x = r y ∧ x < y) :=
  Prod.Lex.toLex_lt_toLex

theorem byRank_lt_of_lt {A R : Type*} [LinearOrder R] [LinearOrder A]
    {r : A → R} {x y : A} (h : r x < r y) : (byRank r).lt x y :=
  (byRank_lt_iff r x y).mpr (Or.inl h)

theorem byRank_lt_iff_of_ne {A R : Type*} [LinearOrder R] [LinearOrder A]
    {r : A → R} {x y : A} (hne : r x ≠ r y) : (byRank r).lt x y ↔ r x < r y := by
  rw [byRank_lt_iff]
  constructor
  · rintro (h | ⟨heq, _⟩)
    · exact h
    · exact False.elim (hne heq)
  · exact Or.inl

/-- Lexicographic priority order on an arbitrary type `A` without a preassigned linear order,
breaking ties using the canonical well-ordering `WellOrderingRel` on `A`. -/
noncomputable abbrev byRankWellOrder {A R : Type*} [LinearOrder R] (r : A → R) :
    LinearOrder A :=
  letI := IsWellOrder.linearOrder (WellOrderingRel : A → A → Prop)
  byRank r

theorem byRankWellOrder_lt_of_lt {A R : Type*} [LinearOrder R]
    {r : A → R} {x y : A} (h : r x < r y) : (byRankWellOrder r).lt x y := by
  let _ := IsWellOrder.linearOrder (WellOrderingRel : A → A → Prop)
  exact byRank_lt_of_lt h

theorem byRankWellOrder_lt_iff_of_ne {A R : Type*} [LinearOrder R]
    {r : A → R} {x y : A} (hne : r x ≠ r y) : (byRankWellOrder r).lt x y ↔ r x < r y := by
  let _ := IsWellOrder.linearOrder (WellOrderingRel : A → A → Prop)
  exact byRank_lt_iff_of_ne hne

end FinRankedAndByRank

/-! ## Section 2: Non-offsetting box floors, Pareto dominance, and linear non-embeddability -/

section BoxFloorsAndPareto

/-- Every member of the finite cohort `s` meets the standing floor `floor`. -/
def FloorOn {ι K : Type*} [LE K] (s : Finset ι) (floor : K) (u : ι → K) : Prop :=
  ∀ i ∈ s, floor ≤ u i

@[simp] theorem floorOn_univ {ι K : Type*} [LE K] [Fintype ι] {floor : K} {u : ι → K} :
    FloorOn Finset.univ floor u ↔ ∀ i, floor ≤ u i := by
  simp [FloorOn]

theorem FloorOn.of_subset {ι K : Type*} [LE K] {s t : Finset ι} {floor : K} {u : ι → K}
    (hst : s ⊆ t) (hu : FloorOn t floor u) : FloorOn s floor u :=
  fun i hi => hu i (hst hi)

/-- **Non-Offsetting Composite Violation Theorem.**
Over any linearly ordered field `K` and finite index set `ι` with at least two coordinates,
given strictly positive weights `w`, a designated coordinate `j`, floor `δ`, breach depth
`d > 0`, and arbitrary composite target `M`, there exists a profile `u : ι → K` whose
weighted sum equals `M` (hence meets `M ≤ ∑ i, w i * u i`) while `u j = δ - d < δ`,
violating `FloorOn Finset.univ δ u`. -/
theorem weighted_linear_composite_violates_box_floor
    {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι)
    (w : ι → K) (hw : ∀ i, 0 < w i)
    (j : ι) (δ d M : K) (hd : 0 < d) :
    ∃ u : ι → K,
      (∑ i : ι, w i * u i) = M ∧
      M ≤ (∑ i : ι, w i * u i) ∧
      u j = δ - d ∧
      u j < δ ∧
      ¬ FloorOn Finset.univ δ u := by
  obtain ⟨l, hlj⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card ι) j
  let u : ι → K := fun i =>
    if i = j then δ - d
    else if i = l then (M - w j * (δ - d)) / w l
    else 0
  have hterm : ∀ i : ι,
      w i * u i = (if i = j then w j * (δ - d) else 0) +
        (if i = l then M - w j * (δ - d) else 0) := by
    intro i
    by_cases hij : i = j
    · have hil : i ≠ l := fun h => hlj (h.symm.trans hij)
      rw [ite_eq_left hij, ite_eq_right hil]
      dsimp only [u]
      rw [ite_eq_left hij, hij, add_zero]
    · by_cases hil : i = l
      · rw [ite_eq_right hij, ite_eq_left hil]
        dsimp only [u]
        rw [ite_eq_right hij, ite_eq_left hil, hil, zero_add]
        exact mul_div_cancel₀ _ (ne_of_gt (hw l))
      · rw [ite_eq_right hij, ite_eq_right hil]
        dsimp only [u]
        rw [ite_eq_right hij, ite_eq_right hil, mul_zero, add_zero]
  have hsum : (∑ i : ι, w i * u i) = M := by
    calc
      (∑ i : ι, w i * u i)
          = ∑ i : ι, ((if i = j then w j * (δ - d) else 0) +
              (if i = l then M - w j * (δ - d) else 0)) :=
            Finset.sum_congr rfl fun i _ => hterm i
      _ = (∑ i : ι, if i = j then w j * (δ - d) else 0) +
            (∑ i : ι, if i = l then M - w j * (δ - d) else 0) :=
            Finset.sum_add_distrib
      _ = w j * (δ - d) + (M - w j * (δ - d)) := by
            rw [Finset.sum_ite_eq_of_mem' Finset.univ j (fun _ => w j * (δ - d)) (Finset.mem_univ j),
                Finset.sum_ite_eq_of_mem' Finset.univ l (fun _ => M - w j * (δ - d)) (Finset.mem_univ l)]
      _ = M := add_sub_cancel _ _
  have huj : u j = δ - d := by
    dsimp only [u]
    exact ite_eq_left rfl
  have huj_lt : u j < δ := by
    rw [huj]
    exact sub_lt_self δ hd
  have hnot_floor : ¬ FloorOn Finset.univ δ u := by
    intro hfloor
    exact huj_lt.not_ge (hfloor j (Finset.mem_univ j))
  exact ⟨u, hsum, le_of_eq hsum.symm, huj, huj_lt, hnot_floor⟩

/-- Normalized weighted-average corollary of `weighted_linear_composite_violates_box_floor`:
the weighted mean can hit any target `M` while breaching `δ` by depth `d > 0` at `j`. -/
theorem weighted_average_violates_box_floor
    {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι)
    (w : ι → K) (hw : ∀ i, 0 < w i)
    (j : ι) (δ d M : K) (hd : 0 < d) :
    ∃ u : ι → K,
      ((∑ i : ι, w i * u i) / ∑ i : ι, w i) = M ∧
      u j = δ - d ∧
      u j < δ ∧
      ¬ FloorOn Finset.univ δ u := by
  have hWpos : 0 < ∑ i : ι, w i :=
    Finset.sum_pos (fun i _ => hw i) ⟨j, Finset.mem_univ j⟩
  obtain ⟨u, hsum, _, huj, huj_lt, hnot_floor⟩ :=
    weighted_linear_composite_violates_box_floor hcard w hw j δ d (M * ∑ i : ι, w i) hd
  refine ⟨u, ?_, huj, huj_lt, hnot_floor⟩
  rw [hsum]
  exact mul_div_cancel_right₀ M (ne_of_gt hWpos)

/-- Baseline-preserving sacrifice with strict weighted aggregate gain: starting from any
floor-feasible baseline `u₀`, pushing coordinate `j` to `δ - d` and transferring surplus to
one other coordinate increases the weighted sum by any prescribed `gain > 0` while leaving
every non-designated coordinate weakly improved. -/
theorem weighted_linear_sacrifice_with_gain
    {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι)
    (w : ι → K) (hw : ∀ i, 0 < w i)
    {u₀ : ι → K} (j : ι) {δ d gain : K}
    (hu₀ : FloorOn Finset.univ δ u₀) (hd : 0 < d) (hg : 0 < gain) :
    ∃ u : ι → K,
      u j = δ - d ∧
      (∀ i, i ≠ j → u₀ i ≤ u i) ∧
      (∑ i : ι, w i * u i) = (∑ i : ι, w i * u₀ i) + gain := by
  obtain ⟨l, hlj⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card ι) j
  let Δ : K := w j * (u₀ j - (δ - d)) + gain
  let u : ι → K := fun i =>
    u₀ i + (if i = j then (δ - d) - u₀ j else 0) + (if i = l then Δ / w l else 0)
  have hΔ : 0 < Δ := by
    have hlt : δ - d < u₀ j := lt_of_lt_of_le (sub_lt_self δ hd) (hu₀ j (Finset.mem_univ j))
    exact add_pos (mul_pos (hw j) (sub_pos_of_lt hlt)) hg
  have hterm : ∀ i : ι,
      w i * u i = w i * u₀ i +
        (if i = j then w j * ((δ - d) - u₀ j) else 0) +
        (if i = l then Δ else 0) := by
    intro i
    by_cases hij : i = j
    · have hil : i ≠ l := fun h => hlj (h.symm.trans hij)
      rw [ite_eq_left hij, ite_eq_right hil]
      dsimp only [u]
      rw [mul_add, mul_add, ite_eq_left hij, ite_eq_right hil, mul_zero, hij]
    · by_cases hil : i = l
      · rw [ite_eq_right hij, ite_eq_left hil]
        dsimp only [u]
        rw [mul_add, mul_add, ite_eq_right hij, ite_eq_left hil, mul_zero, hil,
            mul_div_cancel₀ _ (ne_of_gt (hw l))]
      · rw [ite_eq_right hij, ite_eq_right hil]
        dsimp only [u]
        rw [mul_add, mul_add, ite_eq_right hij, ite_eq_right hil]
        simp only [mul_zero]
  refine ⟨u, ?_, ?_, ?_⟩
  · dsimp only [u]
    rw [ite_eq_left rfl, ite_eq_right hlj.symm, add_zero, add_sub_cancel]
  · intro i hij
    dsimp only [u]
    rw [ite_eq_right hij, add_zero]
    by_cases hil : i = l
    · rw [ite_eq_left hil]
      exact le_add_of_nonneg_right (le_of_lt (div_pos hΔ (hw l)))
    · rw [ite_eq_right hil]
      exact le_of_eq (add_zero (u₀ i)).symm
  · calc
      (∑ i : ι, w i * u i)
          = ∑ i : ι, (w i * u₀ i +
              (if i = j then w j * ((δ - d) - u₀ j) else 0) +
              (if i = l then Δ else 0)) :=
            Finset.sum_congr rfl fun i _ => hterm i
      _ = (∑ i : ι, w i * u₀ i) +
            (∑ i : ι, if i = j then w j * ((δ - d) - u₀ j) else 0) +
            (∑ i : ι, if i = l then Δ else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (∑ i : ι, w i * u₀ i) + w j * ((δ - d) - u₀ j) + Δ := by
            rw [Finset.sum_ite_eq_of_mem' Finset.univ j
                  (fun _ => w j * ((δ - d) - u₀ j)) (Finset.mem_univ j),
                Finset.sum_ite_eq_of_mem' Finset.univ l (fun _ => Δ) (Finset.mem_univ l)]
      _ = (∑ i : ι, w i * u₀ i) + gain := by
            dsimp only [Δ]
            rw [add_assoc (∑ i : ι, w i * u₀ i),
                ← add_assoc (w j * ((δ - d) - u₀ j)),
                ← mul_add, sub_add_sub_cancel, sub_self, mul_zero, zero_add]

/-- A finite menu admits a score-maximizing feasible choice if and only if at least one
menu element satisfies the feasibility constraint `P`. -/
theorem exists_constrained_maximizer_iff
    {A S : Type*} [LinearOrder S] (menu : Finset A) (score : A → S) (P : A → Prop) :
    (∃ a ∈ menu, P a ∧ ∀ b ∈ menu, P b → score b ≤ score a) ↔ (∃ a ∈ menu, P a) := by
  classical
  constructor
  · rintro ⟨a, ha, hPa, _⟩
    exact ⟨a, ha, hPa⟩
  · rintro ⟨a₀, ha₀, hPa₀⟩
    have hne : (menu.filter P).Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, hPa₀⟩⟩
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (menu.filter P) score hne
    rcases Finset.mem_filter.mp ha with ⟨ham, hPa⟩
    exact ⟨a, ham, hPa, fun b hb hPb => hmax b (Finset.mem_filter.mpr ⟨hb, hPb⟩)⟩

/-- Dual minimization criterion on a finite constrained menu. -/
theorem exists_constrained_minimizer_iff
    {A S : Type*} [LinearOrder S] (menu : Finset A) (score : A → S) (P : A → Prop) :
    (∃ a ∈ menu, P a ∧ ∀ b ∈ menu, P b → score a ≤ score b) ↔ (∃ a ∈ menu, P a) := by
  classical
  constructor
  · rintro ⟨a, ha, hPa, _⟩
    exact ⟨a, ha, hPa⟩
  · rintro ⟨a₀, ha₀, hPa₀⟩
    have hne : (menu.filter P).Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, hPa₀⟩⟩
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (menu.filter P) score hne
    rcases Finset.mem_filter.mp ha with ⟨ham, hPa⟩
    exact ⟨a, ham, hPa, fun b hb hPb => hmin b (Finset.mem_filter.mpr ⟨hb, hPb⟩)⟩

/-- Two elements of an ordered type are mutually incomparable when neither lies below
the other. -/
def Incomparable {α : Type*} [LE α] (x y : α) : Prop :=
  ¬ x ≤ y ∧ ¬ y ≤ x

theorem Incomparable.symm {α : Type*} [LE α] {x y : α} (h : Incomparable x y) :
    Incomparable y x :=
  ⟨h.2, h.1⟩

theorem Incomparable.ne {α : Type*} [Preorder α] {x y : α} (h : Incomparable x y) :
    x ≠ y :=
  fun heq => h.1 (heq ▸ le_rfl)

theorem not_incomparable_of_linearOrder {L : Type*} [LinearOrder L] (x y : L) :
    ¬ Incomparable x y :=
  fun h => (le_total x y).elim h.1 h.2

/-- No order-preserving and order-reflecting map into a `LinearOrder` can exist when the
domain contains an incomparable pair. -/
theorem not_exists_order_representation_linearOrder_of_incomparable
    {α L : Type*} [LE α] [LinearOrder L]
    {x y : α} (hinc : Incomparable x y) :
    ¬ ∃ f : α → L, ∀ a b : α, a ≤ b ↔ f a ≤ f b := by
  rintro ⟨f, hf⟩
  rcases le_total (f x) (f y) with hle | hle
  · exact hinc.1 ((hf x y).mpr hle)
  · exact hinc.2 ((hf y x).mpr hle)

/-- A partial order (or any ordered type) containing an incomparable pair admits no
`OrderEmbedding` into any `LinearOrder`. -/
theorem not_orderEmbedding_linearOrder_of_incomparable
    {α L : Type*} [LE α] [LinearOrder L]
    {x y : α} (hinc : Incomparable x y) :
    ¬ Nonempty (α ↪o L) := by
  rintro ⟨e⟩
  exact not_exists_order_representation_linearOrder_of_incomparable hinc
    ⟨e, fun _ _ => e.map_rel_iff.symm⟩

/-- Componentwise weak Pareto dominance on profile vectors `ι → K`. -/
def ParetoLe {ι K : Type*} [Preorder K] (x y : ι → K) : Prop :=
  ∀ i : ι, x i ≤ y i

/-- Componentwise strict Pareto dominance: weakly better on every coordinate and strictly
better on at least one coordinate. -/
def ParetoLt {ι K : Type*} [Preorder K] (x y : ι → K) : Prop :=
  ParetoLe x y ∧ ∃ i : ι, x i < y i

/-- A profile `x` is Pareto-maximal in a feasible set `S` when `x ∈ S` and no feasible
profile strictly Pareto-dominates it. -/
def IsParetoMaximal {ι K : Type*} [Preorder K] (S : Set (ι → K)) (x : ι → K) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, ¬ ParetoLt x y

theorem paretoLe_refl {ι K : Type*} [Preorder K] (x : ι → K) : ParetoLe x x :=
  fun _ => le_rfl

theorem paretoLe_trans {ι K : Type*} [Preorder K] {x y z : ι → K}
    (hxy : ParetoLe x y) (hyz : ParetoLe y z) : ParetoLe x z :=
  fun i => le_trans (hxy i) (hyz i)

theorem paretoLt_iff_le_not_le {ι K : Type*} [Preorder K] (x y : ι → K) :
    ParetoLt x y ↔ ParetoLe x y ∧ ¬ ParetoLe y x := by
  constructor
  · rintro ⟨hle, i, hlt⟩
    exact ⟨hle, fun hrev => hlt.not_ge (hrev i)⟩
  · rintro ⟨hle, hnotrev⟩
    refine ⟨hle, ?_⟩
    by_contra hno
    apply hnotrev
    intro i
    by_contra hnotle
    exact hno ⟨i, lt_of_le_not_ge (hle i) hnotle⟩

theorem paretoLe_iff_le {ι K : Type*} [Preorder K] (x y : ι → K) :
    ParetoLe x y ↔ x ≤ y :=
  Iff.rfl

theorem paretoLt_iff_lt {ι K : Type*} [Preorder K] (x y : ι → K) :
    ParetoLt x y ↔ x < y := by
  rw [paretoLt_iff_le_not_le, paretoLe_iff_le, paretoLe_iff_le, ← lt_iff_le_not_ge]

/-- Whenever two profiles `x, y : ι → K` disagree in opposite strict directions across two
coordinates `i, j`, they are Pareto-incomparable and no `LinearOrder L` admits an
order-faithful representation or `OrderEmbedding` of `(ι → K)` under `ParetoLe`. -/
theorem pareto_incomparable_no_linear_embedding
    {ι K L : Type*} [Preorder K] [LinearOrder L]
    {x y : ι → K} {i j : ι}
    (hi : y i < x i) (hj : x j < y j) :
    Incomparable x y ∧
    (¬ ∃ f : (ι → K) → L, ∀ a b : ι → K, ParetoLe a b ↔ f a ≤ f b) ∧
    ¬ Nonempty ((ι → K) ↪o L) := by
  have hxy : ¬ ParetoLe x y := fun h => hi.not_ge (h i)
  have hyx : ¬ ParetoLe y x := fun h => hj.not_ge (h j)
  have hinc : Incomparable x y := ⟨hxy, hyx⟩
  exact ⟨hinc,
    not_exists_order_representation_linearOrder_of_incomparable hinc,
    not_orderEmbedding_linearOrder_of_incomparable hinc⟩

/-- Pulled-back Pareto non-representability for an evaluation family `eval : α → ι → K`:
if two objects `a, b : α` reverse strict ranking across two coordinates `i, j`, then no
map `f : α → L` into a `LinearOrder L` faithfully represents `ParetoLe` along `eval`. -/
theorem pareto_pullback_no_linear_representation
    {α ι K L : Type*} [Preorder K] [LinearOrder L]
    (eval : α → ι → K) {a b : α} {i j : ι}
    (hi : eval b i < eval a i) (hj : eval a j < eval b j) :
    (¬ ParetoLe (eval a) (eval b) ∧ ¬ ParetoLe (eval b) (eval a)) ∧
    ¬ ∃ f : α → L, ∀ u v : α, ParetoLe (eval u) (eval v) ↔ f u ≤ f v := by
  have hab : ¬ ParetoLe (eval a) (eval b) := fun h => hi.not_ge (h i)
  have hba : ¬ ParetoLe (eval b) (eval a) := fun h => hj.not_ge (h j)
  refine ⟨⟨hab, hba⟩, ?_⟩
  rintro ⟨f, hf⟩
  rcases le_total (f a) (f b) with hle | hle
  · exact hab ((hf a b).mpr hle)
  · exact hba ((hf b a).mpr hle)

end BoxFloorsAndPareto

/-! ## Section 3: Bounded-order two-sided contract vacuums and interval completeness -/

section BoundedOrderContractVacuums

/-- On any partial order `P`, a contract predicate `C : P → Prop` is `Antitone` if and
only if it is downward-closed (`Prop` carries `≤` as implication). -/
theorem antitone_iff_downwardClosed {P : Type*} [PartialOrder P] (C : P → Prop) :
    Antitone C ↔ ∀ x y : P, x ≤ y → C y → C x :=
  ⟨fun h _ _ hxy hy => h hxy hy, fun h x y hxy hy => h x y hxy hy⟩

/-- On any partial order `P`, a contract predicate `C : P → Prop` is `Monotone` if and
only if it is upward-closed. -/
theorem monotone_iff_upwardClosed {P : Type*} [PartialOrder P] (C : P → Prop) :
    Monotone C ↔ ∀ x y : P, x ≤ y → C x → C y :=
  ⟨fun h _ _ hxy hx => h hxy hx, fun h x y hxy hx => h x y hxy hx⟩

/-- Any satisfiable antitone contract on an `OrderBot` is satisfied at `⊥`. -/
theorem antitone_contract_admits_bot {P : Type*} [PartialOrder P] [OrderBot P]
    {C : P → Prop} (hanti : Antitone C) (hwit : ∃ x : P, C x) : C ⊥ := by
  obtain ⟨x, hx⟩ := hwit
  exact hanti bot_le hx

/-- Any individually satisfiable family of antitone contracts on an `OrderBot` is
jointly satisfied at `⊥`. -/
theorem antitone_family_admits_bot {ι P : Type*} [PartialOrder P] [OrderBot P]
    {C : ι → P → Prop} (hanti : ∀ i, Antitone (C i)) (hwit : ∀ i, ∃ x : P, C i x) :
    ∀ i, C i ⊥ :=
  fun i => antitone_contract_admits_bot (hanti i) (hwit i)

/-- Excluding `⊥` from an individually satisfiable contract family on an `OrderBot`
mathematically requires at least one non-antitone contract. -/
theorem excluding_bot_requires_non_antitone {ι P : Type*} [PartialOrder P] [OrderBot P]
    {C : ι → P → Prop} (hwit : ∀ i, ∃ x : P, C i x) (hexcl : ¬ ∀ i, C i ⊥) :
    ∃ i, ¬ Antitone (C i) := by
  by_contra hno
  exact hexcl (antitone_family_admits_bot (fun i => by
    by_contra hi
    exact hno ⟨i, hi⟩) hwit)

/-- Witness refinement: any individually satisfiable family excluding `⊥` contains a
specific contract `C i` and passing element `x` above `⊥` on which `C i ⊥` fails. -/
theorem excluding_bot_witnesses_floor {ι P : Type*} [PartialOrder P] [OrderBot P]
    {C : ι → P → Prop} (hwit : ∀ i, ∃ x : P, C i x) (hexcl : ¬ ∀ i, C i ⊥) :
    ∃ i, ∃ x : P, ⊥ ≤ x ∧ C i x ∧ ¬ C i ⊥ := by
  by_contra hno
  apply hexcl
  intro i
  by_contra hbot
  obtain ⟨x, hx⟩ := hwit i
  exact hno ⟨i, x, bot_le, hx, hbot⟩

/-- Any satisfiable monotone contract on an `OrderTop` is satisfied at `⊤`. -/
theorem monotone_contract_admits_top {P : Type*} [PartialOrder P] [OrderTop P]
    {C : P → Prop} (hmono : Monotone C) (hwit : ∃ x : P, C x) : C ⊤ := by
  obtain ⟨x, hx⟩ := hwit
  exact hmono le_top hx

/-- Any individually satisfiable family of monotone contracts on an `OrderTop` is
jointly satisfied at `⊤`. -/
theorem monotone_family_admits_top {ι P : Type*} [PartialOrder P] [OrderTop P]
    {C : ι → P → Prop} (hmono : ∀ i, Monotone (C i)) (hwit : ∀ i, ∃ x : P, C i x) :
    ∀ i, C i ⊤ :=
  fun i => monotone_contract_admits_top (hmono i) (hwit i)

/-- Excluding `⊤` from an individually satisfiable contract family on an `OrderTop`
mathematically requires at least one non-monotone contract. -/
theorem excluding_top_requires_non_monotone {ι P : Type*} [PartialOrder P] [OrderTop P]
    {C : ι → P → Prop} (hwit : ∀ i, ∃ x : P, C i x) (hexcl : ¬ ∀ i, C i ⊤) :
    ∃ i, ¬ Monotone (C i) := by
  by_contra hno
  exact hexcl (monotone_family_admits_top (fun i => by
    by_contra hi
    exact hno ⟨i, hi⟩) hwit)

/-- Witness refinement: any individually satisfiable family excluding `⊤` contains a
specific contract `C i` and passing element `x` below `⊤` on which `C i ⊤` fails. -/
theorem excluding_top_witnesses_ceiling {ι P : Type*} [PartialOrder P] [OrderTop P]
    {C : ι → P → Prop} (hwit : ∀ i, ∃ x : P, C i x) (hexcl : ¬ ∀ i, C i ⊤) :
    ∃ i, ∃ x : P, x ≤ ⊤ ∧ C i x ∧ ¬ C i ⊤ := by
  exact excluding_bot_witnesses_floor (P := Pᵒᵈ) (C := C) hwit hexcl

/-- **Two-Sided Contract Necessity Theorem.**
Any individually satisfiable contract family on a `BoundedOrder` that excludes both
extremes `⊥` and `⊤` must contain at least one non-antitone contract (floor/liveness)
and at least one non-monotone contract (ceiling/expiration). -/
theorem excluding_both_extremes_requires_two_sided_contracts
    {ι P : Type*} [PartialOrder P] [BoundedOrder P]
    {C : ι → P → Prop}
    (hwit : ∀ i, ∃ x : P, C i x)
    (hbot : ¬ ∀ i, C i ⊥)
    (htop : ¬ ∀ i, C i ⊤) :
    (∃ i, ¬ Antitone (C i)) ∧ (∃ j, ¬ Monotone (C j)) :=
  ⟨excluding_bot_requires_non_antitone hwit hbot,
   excluding_top_requires_non_monotone hwit htop⟩

/-- Jointly-satisfiable form of `excluding_both_extremes_requires_two_sided_contracts`. -/
theorem excluding_both_extremes_requires_two_sided_contracts_of_joint
    {ι P : Type*} [PartialOrder P] [BoundedOrder P]
    {C : ι → P → Prop}
    (hwit : ∃ x : P, ∀ i, C i x)
    (hbot : ¬ ∀ i, C i ⊥)
    (htop : ¬ ∀ i, C i ⊤) :
    (∃ i, ¬ Antitone (C i)) ∧ (∃ j, ¬ Monotone (C j)) :=
  excluding_both_extremes_requires_two_sided_contracts
    (fun i => let ⟨x, hx⟩ := hwit; ⟨x, hx i⟩) hbot htop

/-- A two-sided threshold band `{x | L ≤ x ∧ x ≤ U}` is definitionally the closed
order interval `Set.Icc L U`. -/
theorem two_sided_threshold_eq_Icc {P : Type*} [PartialOrder P] (L U : P) :
    {x : P | L ≤ x ∧ x ≤ U} = Set.Icc L U :=
  rfl

/-- Any proper interior closed interval `Set.Icc L U` (`⊥ < L ≤ U < ⊤`) is nonempty,
excludes both `⊥` and `⊤`, and decomposes into a monotone floor contract `L ≤ ·`
paired with an antitone ceiling contract `· ≤ U`. -/
theorem two_sided_threshold_excludes_extremes
    {P : Type*} [PartialOrder P] [BoundedOrder P]
    {L U : P} (hL : ⊥ < L) (hLU : L ≤ U) (hU : U < ⊤) :
    (Set.Icc L U).Nonempty ∧
    (⊥ : P) ∉ Set.Icc L U ∧
    (⊤ : P) ∉ Set.Icc L U ∧
    Monotone (fun x : P => L ≤ x) ∧
    Antitone (fun x : P => x ≤ U) := by
  refine ⟨⟨L, le_rfl, hLU⟩, ?_, ?_,
    fun _ _ hxy hx => hx.trans hxy,
    fun _ _ hxy hy => hxy.trans hy⟩
  · intro h
    exact hL.not_ge (Set.mem_Icc.mp h).1
  · intro h
    exact hU.not_ge (Set.mem_Icc.mp h).2

end BoundedOrderContractVacuums

/-! ## Section 4: Deflationary interior operators, anti-promotion, and hitting-set duality -/

section InteriorOperatorsAndHypergraphs

/-- A monotone, deflationary, idempotent interior (kernel) operator on a partial order. -/
structure InteriorOp (α : Type*) [PartialOrder α] where
  toFun : α → α
  mono : Monotone toFun
  deflationary : ∀ x, toFun x ≤ x
  idem : ∀ x, toFun (toFun x) = toFun x

namespace InteriorOp

instance {α : Type*} [PartialOrder α] : CoeFun (InteriorOp α) (fun _ => α → α) :=
  ⟨InteriorOp.toFun⟩

/-- **Anti-Promotion Theorem.** Any monotone evaluation `eval : α → β` composed after an
interior operator can never exceed its value on the uncoarsened input. -/
theorem anti_promotion {α β : Type*} [PartialOrder α] [Preorder β]
    (op : InteriorOp α) (eval : α → β) (heval : Monotone eval) (x : α) :
    eval (op.toFun x) ≤ eval x :=
  heval (op.deflationary x)

/-- Any summary map `compress : β → β` factoring soundly below `eval ∘ op.toFun`
satisfies anti-promotion `compress (eval x) ≤ eval x`. -/
theorem anti_promotion_of_sound_factor {α β : Type*} [PartialOrder α] [Preorder β]
    (op : InteriorOp α) (eval : α → β) (heval : Monotone eval)
    (compress : β → β) (hsound : ∀ x, compress (eval x) ≤ eval (op.toFun x)) (x : α) :
    compress (eval x) ≤ eval x :=
  (hsound x).trans (op.anti_promotion eval heval x)

/-- If two interior operators commute pointwise, their composition is again an interior
operator. -/
def comp_of_comm {α : Type*} [PartialOrder α] (op₁ op₂ : InteriorOp α)
    (hcomm : ∀ x, op₁.toFun (op₂.toFun x) = op₂.toFun (op₁.toFun x)) :
    InteriorOp α where
  toFun := op₁.toFun ∘ op₂.toFun
  mono := op₁.mono.comp op₂.mono
  deflationary x := (op₁.deflationary (op₂.toFun x)).trans (op₂.deflationary x)
  idem x := by
    change op₁.toFun (op₂.toFun (op₁.toFun (op₂.toFun x))) = op₁.toFun (op₂.toFun x)
    rw [← hcomm (op₂.toFun x), op₁.idem, op₂.idem]

/-- Any Galois connection `l ⊣ u` between `[Preorder α]` and `[PartialOrder β]` induces
the deflationary interior operator `l ∘ u` on `β`. -/
def ofGalois {α β : Type*} [Preorder α] [PartialOrder β]
    {l : α → β} {u : β → α} (gc : GaloisConnection l u) : InteriorOp β where
  toFun := l ∘ u
  mono := gc.monotone_l_comp_u
  deflationary := gc.l_u_le
  idem x := le_antisymm (gc.l_u_le (l (u x))) (gc.monotone_l (gc.le_u_l (u x)))

/-- Filtering a set `S : Set X` by a fixed predicate `P` forms an interior operator on
`Set X`. -/
def restrict {X : Type*} (P : X → Prop) : InteriorOp (Set X) where
  toFun S := {x ∈ S | P x}
  mono _ _ hST _ hx := ⟨hST hx.1, hx.2⟩
  deflationary _ _ hx := hx.1
  idem _ := Set.Subset.antisymm (fun _ hx => hx.1) (fun _ hx => ⟨hx, hx.2⟩)

/-- Fixed points of an interior operator are precisely the elements bounded by their own
interior. -/
theorem fixed_iff {α : Type*} [PartialOrder α] (op : InteriorOp α) (x : α) :
    op.toFun x = x ↔ x ≤ op.toFun x :=
  ⟨fun h => by rw [h], fun h => le_antisymm (op.deflationary x) h⟩

end InteriorOp

/-- A set `D` is a hitting set (transversal) of a family `ℱ` of sets when it intersects
every member of `ℱ`. -/
def IsHittingSet {V : Type*} (ℱ : Set (Set V)) (D : Set V) : Prop :=
  ∀ S ∈ ℱ, (S ∩ D).Nonempty

theorem IsHittingSet.mono {V : Type*} {ℱ : Set (Set V)} {D₁ D₂ : Set V}
    (hsub : D₁ ⊆ D₂) (hhit : IsHittingSet ℱ D₁) : IsHittingSet ℱ D₂ := by
  intro S hSF
  obtain ⟨v, hv⟩ := hhit S hSF
  exact ⟨v, hv.1, hsub hv.2⟩

/-- **Hitting-Set Duality.** A set `D` hits every support set in `ℱ` if and only if no
support set in `ℱ` survives intact inside the complement `Dᶜ`. -/
theorem isHittingSet_iff_no_surviving_support {V : Type*} (ℱ : Set (Set V)) (D : Set V) :
    IsHittingSet ℱ D ↔ ¬ ∃ S ∈ ℱ, S ⊆ Dᶜ := by
  constructor
  · rintro hhit ⟨S, hSF, hsub⟩
    obtain ⟨v, hv⟩ := hhit S hSF
    exact hsub hv.1 hv.2
  · intro hno S hSF
    by_contra hempty
    apply hno
    exact ⟨S, hSF, fun v hvS hvD => hempty ⟨v, hvS, hvD⟩⟩

/-- Hitting-set duality restricted to support sets contained within an active universe `A`. -/
theorem isHittingSet_iff_no_surviving_support_in {V : Type*}
    (ℱ : Set (Set V)) (A D : Set V) (hℱ : ∀ S ∈ ℱ, S ⊆ A) :
    IsHittingSet ℱ D ↔ ¬ ∃ S ∈ ℱ, S ⊆ A \ D := by
  constructor
  · rintro hhit ⟨S, hSF, hsub⟩
    obtain ⟨v, hv⟩ := hhit S hSF
    exact (hsub hv.1).2 hv.2
  · intro hno S hSF
    by_contra hempty
    apply hno
    exact ⟨S, hSF, fun v hvS => ⟨hℱ S hSF hvS, fun hvD => hempty ⟨v, hvS, hvD⟩⟩⟩

/-- An AND-OR dependency hypergraph over vertex type `V`: each vertex `v` is equipped with
a family `supports v` of conjunctive premise sets `S : Set V`. -/
structure AndOrHypergraph (V : Type u) : Type u where
  supports : V → Set (Set V)

/-- Inductive derivability of vertex `v` from active base set `active` in AND-OR
hypergraph `H`. -/
inductive Derivable {V : Type u} (H : AndOrHypergraph V) (active : Set V) : V → Prop where
  | base {v : V} (hv : v ∈ active) : Derivable H active v
  | step {v : V} {S : Set V} (hS : S ∈ H.supports v)
      (hprem : ∀ u ∈ S, Derivable H active u) : Derivable H active v

/-- Derivability is monotone in the active base set. -/
theorem derivable_mono {V : Type u} (H : AndOrHypergraph V) {A B : Set V}
    (hAB : A ⊆ B) {v : V} (hv : Derivable H A v) : Derivable H B v := by
  induction hv with
  | base h => exact Derivable.base (hAB h)
  | step hS _ ih => exact Derivable.step hS ih

/-- The inductive derivable closure `{v | Derivable H active v}` of `active` in `H`. -/
def derivableClosure {V : Type u} (H : AndOrHypergraph V) (active : Set V) : Set V :=
  {v | Derivable H active v}

theorem subset_derivableClosure {V : Type u} (H : AndOrHypergraph V) (active : Set V) :
    active ⊆ derivableClosure H active :=
  fun _ hv => Derivable.base hv

theorem derivableClosure_mono {V : Type u} (H : AndOrHypergraph V) :
    Monotone (derivableClosure H) :=
  fun _ _ hAB _ hv => derivable_mono H hAB hv

theorem derivableClosure_idem {V : Type u} (H : AndOrHypergraph V) (active : Set V) :
    derivableClosure H (derivableClosure H active) = derivableClosure H active := by
  apply Set.Subset.antisymm
  · intro v hv
    induction hv with
    | base h => exact h
    | step hS _ ih => exact Derivable.step hS ih
  · exact subset_derivableClosure H (derivableClosure H active)

/-- **One-Step Frontier Hitting-Set Retraction Theorem.**
If root `r` is not active after removing `D`, every retracted vertex in `D` is a pure
source (`H.supports u = ∅`), and `D` is a hitting set of the direct support family
`H.supports r`, then `r` is no longer derivable from `active \ D`. -/
theorem retract_hitting_set_invalidates_root {V : Type u}
    (H : AndOrHypergraph V) (active D : Set V) (r : V)
    (hroot : r ∉ active \ D)
    (hsource : ∀ u ∈ D, H.supports u = ∅)
    (hhit : IsHittingSet (H.supports r) D) :
    ¬ Derivable H (active \ D) r := by
  intro hder
  cases hder with
  | base hr => exact hroot hr
  | step hS hprem =>
    obtain ⟨u, hu⟩ := hhit _ hS
    cases hprem u hu.1 with
    | base hact => exact hact.2 hu.2
    | step huS' _ =>
      rw [hsource u hu.2] at huS'
      exact Set.notMem_empty _ huS'

/-- Explicit finite AND-OR derivation tree concluding vertex `v` in hypergraph `H`. -/
inductive DerivTree {V : Type u} (H : AndOrHypergraph V) : V → Type u where
  | leaf (v : V) : DerivTree H v
  | node {v : V} (S : Set V) (hS : S ∈ H.supports v)
      (children : ∀ u : V, u ∈ S → DerivTree H u) : DerivTree H v

/-- `t.Uses u` holds iff vertex `u` appears as a base leaf in derivation tree `t`. -/
def DerivTree.Uses {V : Type u} {H : AndOrHypergraph V} :
    ∀ {v : V}, DerivTree H v → V → Prop
  | _, .leaf v, u => v = u
  | _, .node _ _ children, u => ∃ w, ∃ hw, (children w hw).Uses u

/-- The set of base vertices appearing as leaves of derivation tree `t`. -/
def DerivTree.leafSet {V : Type u} {H : AndOrHypergraph V} {v : V}
    (t : DerivTree H v) : Set V :=
  {u | t.Uses u}

/-- A derivation tree `t` is valid from `active` iff all its base leaves lie in `active`. -/
def DerivTree.ValidFrom {V : Type u} {H : AndOrHypergraph V} (active : Set V)
    {v : V} (t : DerivTree H v) : Prop :=
  t.leafSet ⊆ active

theorem DerivTree.derivable_of_validFrom {V : Type u} {H : AndOrHypergraph V}
    {active : Set V} {v : V} (t : DerivTree H v) (ht : t.ValidFrom active) :
    Derivable H active v := by
  induction t with
  | leaf x =>
    exact Derivable.base (ht rfl)
  | node S hS _ ih =>
    exact Derivable.step hS fun u hu => ih u hu fun x hx => ht ⟨u, hu, hx⟩

theorem exists_derivTree_of_derivable {V : Type u} {H : AndOrHypergraph V}
    {active : Set V} {v : V} (h : Derivable H active v) :
    ∃ t : DerivTree H v, t.ValidFrom active := by
  induction h with
  | @base x hx =>
    refine ⟨DerivTree.leaf x, fun u hu => ?_⟩
    change x = u at hu
    exact hu ▸ hx
  | @step x S hS _ ih =>
    refine ⟨DerivTree.node S hS (fun u hu => Classical.choose (ih u hu)), ?_⟩
    intro u hu
    change ∃ w, ∃ hw, (Classical.choose (ih w hw)).Uses u at hu
    rcases hu with ⟨w, hw, hwu⟩
    exact Classical.choose_spec (ih w hw) hwu

theorem derivable_iff_exists_derivTree {V : Type u}
    (H : AndOrHypergraph V) (active : Set V) (v : V) :
    Derivable H active v ↔ ∃ t : DerivTree H v, t.ValidFrom active :=
  ⟨exists_derivTree_of_derivable, fun ⟨t, ht⟩ => t.derivable_of_validFrom ht⟩

theorem DerivTree.validFrom_diff_iff {V : Type u} {H : AndOrHypergraph V}
    {active D : Set V} {v : V} (t : DerivTree H v) :
    t.ValidFrom (active \ D) ↔ t.ValidFrom active ∧ t.leafSet ⊆ Dᶜ := by
  constructor
  · intro h
    exact ⟨fun u hu => (h hu).1, fun u hu => (h hu).2⟩
  · rintro ⟨hA, hD⟩ u hu
    exact ⟨hA hu, hD hu⟩

/-- The family of base leaf-support sets of all valid derivation trees for `r` from `active`. -/
def derivLeafSupports {V : Type u} (H : AndOrHypergraph V) (active : Set V) (r : V) :
    Set (Set V) :=
  {L : Set V | ∃ t : DerivTree H r, t.ValidFrom active ∧ t.leafSet = L}

/-- **Exact Multi-Step Hitting-Set Retraction Duality.**
Retracting a set `D` of premises invalidates derivability of root `r` from `active`
if and only if `D` is a hitting set of `derivLeafSupports H active r`. -/
theorem not_derivable_diff_iff_isHittingSet {V : Type u}
    (H : AndOrHypergraph V) (active D : Set V) (r : V) :
    ¬ Derivable H (active \ D) r ↔ IsHittingSet (derivLeafSupports H active r) D := by
  rw [isHittingSet_iff_no_surviving_support, derivable_iff_exists_derivTree]
  constructor
  · rintro hno ⟨L, hL, hsub⟩
    change ∃ t : DerivTree H r, t.ValidFrom active ∧ t.leafSet = L at hL
    rcases hL with ⟨t, htA, rfl⟩
    exact hno ⟨t, (t.validFrom_diff_iff).mpr ⟨htA, hsub⟩⟩
  · rintro hno ⟨t, htDiff⟩
    rcases (t.validFrom_diff_iff).mp htDiff with ⟨htA, hsub⟩
    exact hno ⟨t.leafSet, ⟨t, htA, rfl⟩, hsub⟩

end InteriorOperatorsAndHypergraphs

section GuardedProduct

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

def guardedMul (a c : K) : K := min (a * |c|) (|a| * c)

theorem guardedMul_laws (a c : K) :
    (a ≤ 0 ∧ c ≤ 0 → guardedMul a c = -(a * c)) ∧
    (0 < guardedMul a c ↔ 0 < a ∧ 0 < c) := by
  constructor
  · rintro ⟨ha, hc⟩
    simp [guardedMul, abs_of_nonpos ha, abs_of_nonpos hc]
  · rw [guardedMul, lt_min_iff]
    constructor
    · rintro ⟨hl, hr⟩
      exact ⟨pos_of_mul_pos_left hl (abs_nonneg c),
        pos_of_mul_pos_right hr (abs_nonneg a)⟩
    · rintro ⟨ha, hc⟩
      simp [abs_of_pos ha, abs_of_pos hc, mul_pos ha hc]

theorem guardedMul_crossDiff_neg_quadrant {a₁ a₂ c₁ c₂ : K}
    (ha₁ : a₁ ≤ 0) (ha₂ : a₂ ≤ 0) (hc₁ : c₁ ≤ 0) (hc₂ : c₂ ≤ 0) :
    guardedMul a₂ c₂ - guardedMul a₂ c₁ - guardedMul a₁ c₂ + guardedMul a₁ c₁ =
      -((a₂ - a₁) * (c₂ - c₁)) := by
  rw [(guardedMul_laws _ _).1 ⟨ha₂, hc₂⟩, (guardedMul_laws _ _).1 ⟨ha₂, hc₁⟩,
    (guardedMul_laws _ _).1 ⟨ha₁, hc₂⟩, (guardedMul_laws _ _).1 ⟨ha₁, hc₁⟩]
  ring

end GuardedProduct

/-- Each requirement admits an example failing precisely that requirement. -/
structure SingleFaultFamily {I S : Type*} (passes : I → S → Prop) where
  countermodel : I → S
  exact : ∀ i j, passes j (countermodel i) ↔ j ≠ i

namespace SingleFaultFamily

variable {I S : Type*} {passes : I → S → Prop} (F : SingleFaultFamily passes)
include F

theorem checklist_sufficient_iff_complete (checks : Set I) :
    (∀ s, (∀ i ∈ checks, passes i s) → ∀ i, passes i s) ↔ checks = Set.univ := by
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro i
    by_contra hi
    exact ((F.exact i i).mp (h _ (fun j hj => (F.exact i j).mpr
      (fun e => hi (e ▸ hj))) i)) rfl
  · rintro rfl s h i
    exact h i (Set.mem_univ _)

theorem strict_non_redundancy (i : I) :
    ∃ s, (∀ j, j ≠ i → passes j s) ∧ ¬ passes i s :=
  ⟨F.countermodel i, fun j => (F.exact i j).mpr, fun h => (F.exact i i).mp h rfl⟩

end SingleFaultFamily

/-- A section of a Boolean observation map whose representatives lie in a given core. -/
structure BooleanCubeSection {I S : Type*} (core : Set S) (read : S → I → Bool) where
  realize : (I → Bool) → S
  mem_core : ∀ bits, realize bits ∈ core
  readback : ∀ bits, read (realize bits) = bits

namespace BooleanCubeSection

variable {I S : Type*} {core : Set S} {read : S → I → Bool} (B : BooleanCubeSection core read)
include B

theorem realize_injective : Function.Injective B.realize :=
  Function.LeftInverse.injective B.readback

theorem single_defect (i : I) :
    ∃ s ∈ core, read s i = false ∧ ∀ j, j ≠ i → read s j = true := by
  classical
  let bits (j : I) := decide (j ≠ i)
  exact ⟨B.realize bits, B.mem_core _, by simp [B.readback, bits],
    fun j hj => by simp [B.readback, bits, hj]⟩

theorem no_classifier_after_deletion (i : I) :
    ¬ ∃ test : ({j : I // j ≠ i} → Bool) → Prop,
      ∀ s ∈ core, test (fun j => read s j.val) ↔ ∀ j, read s j = true := by
  rintro ⟨test, correct⟩
  obtain ⟨s, hs, bad, good⟩ := B.single_defect i
  let t := B.realize (fun _ => true)
  have ht : ∀ j, read t j = true := fun j => congrFun (B.readback _) j
  have same : (fun j : {j : I // j ≠ i} => read t j.val) =
      fun j => read s j.val := funext fun j => (ht _).trans (good _ j.property).symm
  have yes := (correct t (B.mem_core _)).mpr ht
  rw [same] at yes
  have impossible := (correct s hs).mp yes i
  simp [bad] at impossible

end BooleanCubeSection

/-- On the measured cells, the cellwise strict minimizer is the unique minimizer of total cost. -/
theorem unique_min_of_cellwise_strict {I A K : Type*} [AddCommMonoid K] [LinearOrder K]
    [IsOrderedCancelAddMonoid K] (cells : Finset I) (cost : I → A → K) (best other : I → A)
    (optimal : ∀ i ∈ cells, ∀ a, a ≠ best i → cost i (best i) < cost i a) :
    (∑ i ∈ cells, cost i (best i)) ≤ ∑ i ∈ cells, cost i (other i) ∧
    ((∑ i ∈ cells, cost i (best i)) < (∑ i ∈ cells, cost i (other i)) ↔
      ∃ i ∈ cells, other i ≠ best i) := by
  classical
  have weak (i) (hi : i ∈ cells) : cost i (best i) ≤ cost i (other i) := by
    by_cases h : other i = best i
    · rw [h]
    · exact (optimal i hi _ h).le
  refine ⟨Finset.sum_le_sum weak, ?_⟩
  constructor
  · intro lt
    by_contra! same
    exact lt.ne (Finset.sum_congr rfl fun i hi => congrArg (cost i) (same i hi).symm)
  · rintro ⟨i, hi, diff⟩
    exact Finset.sum_lt_sum weak ⟨i, hi, optimal i hi _ diff⟩

end DDF.Foundations.OrderAndLattices
