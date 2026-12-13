import DDF.Foundations.ResourceAllocationAndFairness
import DDF.Meta.WorldviewParetoFrontier
import Mathlib

/-!
# Lexicographic priority for safety and welfare

An outcome records an attained safeguarding level and aggregate welfare. Larger
values of either coordinate are preferable. Every strict increase in the first
coordinate takes precedence over every change in the second. At a fixed first
coordinate, welfare still distinguishes outcomes.

The obstruction to a real utility already appears with two welfare values per
level. Their proposed prices delimit an open interval. Selecting one rational
from each interval gives a strictly increasing map from the floor levels into
the rationals. The endpoints need no continuity or additivity assumptions.
-/

namespace DDF.DeepReality.MultiObjectiveParetoAndLexicographicEthics

open DDF.Foundations.ResourceAllocationAndFairness (weightedTotal)
open DDF.Meta.WorldviewParetoFrontier (WorldviewEval)

variable {S W : Type*}

/-- The real policy domain records attained safety first and aggregate welfare second. -/
abbrev Outcome := ℝ × ℝ

/-- Strict ethical preference, oriented from the worse outcome to the better one. -/
def EthicalLex [LT S] [LT W] (a b : S × W) : Prop := toLex a < toLex b

scoped infix:50 " <ₗₑₓ " => EthicalLex

theorem ethicalLex_iff [LT S] [LT W] (a b : S × W) :
    a <ₗₑₓ b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) :=
  Prod.Lex.toLex_lt_toLex

/-- A price represents the order when every strict comparison is exact. -/
def RepresentsLex [LT S] [LT W] (U : S × W → ℝ) : Prop :=
  ∀ a b, a <ₗₑₓ b ↔ U a < U b

/-- All welfare levels at the lower floor rank below all those at the higher floor. -/
def FloorPriority [LT S] (U : S × W → ℝ) : Prop :=
  ∀ ⦃s t : S⦄, s < t → ∀ x y : W, U (s, x) < U (t, y)

/-- Every improvement in welfare at a fixed floor raises the price. -/
def WelfareSensitivity [Preorder W] (U : S × W → ℝ) : Prop :=
  ∀ s : S, StrictMono (fun w : W ↦ U (s, w))

section Order

variable [LinearOrder S] [LinearOrder W]

theorem lex_of_floor_lt {s t : S} (h : s < t) (x y : W) :
    (s, x) <ₗₑₓ (t, y) :=
  (ethicalLex_iff _ _).2 (Or.inl h)

@[simp] theorem lex_at_same_floor (s : S) (x y : W) :
    (s, x) <ₗₑₓ (s, y) ↔ x < y := by
  simp [ethicalLex_iff]

/-- Strict preservation reflects the order as well, by trichotomy. -/
theorem representsLex_of_preserves {U : S × W → ℝ}
    (h : ∀ a b, a <ₗₑₓ b → U a < U b) : RepresentsLex U := by
  intro a b
  refine ⟨h a b, fun hab ↦ ?_⟩
  rcases lt_trichotomy (toLex a) (toLex b) with hlt | heq | hgt
  · exact hlt
  · exact (hab.ne (congrArg U (toLex.injective heq))).elim
  · exact (hab.asymm (h b a hgt)).elim

/-- The two policy requirements characterize a real representation. -/
theorem representsLex_iff_priority_and_sensitivity (U : S × W → ℝ) :
    RepresentsLex U ↔ FloorPriority U ∧ WelfareSensitivity U := by
  constructor
  · intro h
    exact ⟨fun _ _ hst x y ↦ (h _ _).1 (lex_of_floor_lt hst x y),
      fun s x y hxy ↦ (h _ _).1 ((lex_at_same_floor s x y).2 hxy)⟩
  · rintro ⟨hp, hw⟩
    apply representsLex_of_preserves
    rintro ⟨s, x⟩ ⟨t, y⟩ hab
    rcases (ethicalLex_iff _ _).1 hab with hst | ⟨hst, hxy⟩
    · exact hp hst x y
    · change s = t at hst
      subst t
      exact hw s hxy

end Order

section Pareto

/-- Weak gains on both real coordinates, with a strict gain on at least one. -/
def ParetoImproves (a b : Outcome) : Prop :=
  a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ (a.1 < b.1 ∨ a.2 < b.2)

theorem lex_of_paretoImproves {a b : Outcome} (h : ParetoImproves a b) :
    a <ₗₑₓ b := by
  obtain ⟨hs, _, hstrict⟩ := h
  apply (ethicalLex_iff _ _).2
  rcases hs.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, hstrict.resolve_left (not_lt_of_ge heq.ge)⟩

/-- Reading the first of two registered criteria as safety embeds a strict
Pareto improvement in the corresponding real ethical comparison. -/
theorem lex_of_registered_dominance {A : Type*} (E : WorldviewEval A (Fin 2))
    {a b : A} (h : E.StrictlyDominates b a) :
    ((E.score a 0 : ℝ), (E.score a 1 : ℝ)) <ₗₑₓ
      ((E.score b 0 : ℝ), (E.score b 1 : ℝ)) := by
  obtain ⟨hle, j, hj⟩ := h
  apply lex_of_paretoImproves
  simp only [ParetoImproves]
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast hle 0
  · exact_mod_cast hle 1
  · fin_cases j
    · left
      exact_mod_cast hj
    · right
      exact_mod_cast hj

/-- A safety gain can settle a choice left incomparable by strict Pareto dominance. -/
theorem crossing_outcomes (gain : ℝ) (hg : 0 < gain) :
    ((0, gain) : Outcome) <ₗₑₓ (1, 0) ∧
      ¬ ParetoImproves (0, gain) (1, 0) ∧ ¬ ParetoImproves (1, 0) (0, gain) :=
  ⟨lex_of_floor_lt zero_lt_one _ _, fun h ↦ hg.not_ge h.2.1,
    fun h ↦ (zero_lt_one : (0 : ℝ) < 1).not_ge h.1⟩

end Pareto

section Intervals

variable [LinearOrder S]

/-- Select one rational inside each open interval. The separation condition
allows consecutive intervals to share an endpoint. Every selected rational
belongs to its own interval and is strictly below every later selection. -/
theorem exists_strictMono_rational_in_intervals (lo hi : S → ℝ)
    (width : ∀ s, lo s < hi s)
    (separate : ∀ ⦃s t⦄, s < t → hi s ≤ lo t) :
    ∃ q : S → ℚ, (∀ s, (q s : ℝ) ∈ Set.Ioo (lo s) (hi s)) ∧ StrictMono q := by
  choose q hq using fun s ↦ exists_rat_btwn (width s)
  refine ⟨q, hq, ?_⟩
  intro s t hst
  have h : (q s : ℝ) < (q t : ℝ) :=
    ((hq s).2.trans_le (separate hst)).trans (hq t).1
  exact_mod_cast h

/-- An ordered family of nonempty intervals with disjoint interiors is countable. -/
theorem countable_of_ordered_intervals (lo hi : S → ℝ)
    (width : ∀ s, lo s < hi s)
    (separate : ∀ ⦃s t⦄, s < t → hi s ≤ lo t) : Countable S := by
  obtain ⟨_, _, hmono⟩ := exists_strictMono_rational_in_intervals lo hi width separate
  exact hmono.injective.countable

/-- Pricing just one strict welfare comparison per floor forces countably many floors. -/
theorem countable_floors_of_two_prices (U : S × W → ℝ) (x y : W)
    (width : ∀ s, U (s, x) < U (s, y))
    (separate : ∀ ⦃s t⦄, s < t → U (s, y) ≤ U (t, x)) : Countable S :=
  countable_of_ordered_intervals (fun s ↦ U (s, x)) (fun s ↦ U (s, y)) width separate

/-- The welfare-sensitive floors of a price are those on which it takes distinct values. -/
def varyingFloors (U : S × W → ℝ) : Set S :=
  {s | ∃ x y : W, U (s, x) < U (s, y)}

/-- Even weak separation between floors confines all within-floor variation to
a countable set. The two welfare witnesses may depend on the floor. -/
theorem countable_varyingFloors (U : S × W → ℝ)
    (separate : ∀ ⦃s t : S⦄, s < t → ∀ x y : W, U (s, x) ≤ U (t, y)) :
    (varyingFloors U).Countable := by
  let F := ↥(varyingFloors U)
  have varies (s : F) : ∃ x y : W, U (s.val, x) < U (s.val, y) := s.property
  choose x y hxy using varies
  exact countable_of_ordered_intervals (S := F)
    (fun s ↦ U (s.val, x s)) (fun s ↦ U (s.val, y s)) hxy
    (fun {s t} hst ↦ separate hst (y s) (x t))

end Intervals

/-- Outside the countable set of varying floors the price ignores welfare entirely. -/
theorem constant_on_floor_iff (U : S × W → ℝ) (s : S) :
    s ∉ varyingFloors U ↔ ∀ x y : W, U (s, x) = U (s, y) := by
  constructor
  · intro hout x y
    exact le_antisymm (le_of_not_gt fun h ↦ hout ⟨y, x, h⟩)
      (le_of_not_gt fun h ↦ hout ⟨x, y, h⟩)
  · rintro h ⟨x, y, hxy⟩
    exact hxy.ne (h x y)

section Impossibility

/-- A priority-respecting price on real floors must be constant across all
welfare values at some floor, even if its behavior elsewhere is arbitrary. -/
theorem exists_welfare_blind_floor (U : Outcome → ℝ) (hp : FloorPriority U) :
    ∃ s : ℝ, ∀ x y : ℝ, U (s, x) = U (s, y) := by
  have hc := countable_varyingFloors U (fun {_ _} h x y ↦ (hp h x y).le)
  have hout : ∃ s, s ∉ varyingFloors U := by
    by_contra! hall
    rw [Set.eq_univ_of_forall hall] at hc
    exact Set.not_countable_univ hc
  obtain ⟨s, hs⟩ := hout
  exact ⟨s, (constant_on_floor_iff U s).1 hs⟩

/-- Any uncountable linear order of floors and any two comparable welfare outcomes
suffice. Only the forward direction of a proposed representation is needed. -/
theorem no_strict_price_on_uncountably_many_floors [LinearOrder S] [Uncountable S]
    [LinearOrder W] {x y : W} (hxy : x < y) :
    ¬ ∃ U : S × W → ℝ, ∀ a b, a <ₗₑₓ b → U a < U b := by
  rintro ⟨U, h⟩
  exact not_countable (countable_floors_of_two_prices U x y
    (fun s ↦ h _ _ ((lex_at_same_floor s x y).2 hxy))
    (fun {_ _} hst ↦ (h _ _ (lex_of_floor_lt hst y x)).le))

/-- Debreu-style non-representability on the real safety and welfare plane. -/
theorem no_real_utility_represents_lexicographic :
    ¬ ∃ U : ℝ × ℝ → ℝ, ∀ a b, a <ₗₑₓ b ↔ U a < U b := by
  rintro ⟨U, h⟩
  exact no_strict_price_on_uncountably_many_floors (S := ℝ) (zero_lt_one : (0 : ℝ) < 1)
    ⟨U, fun a b hab ↦ (h a b).1 hab⟩

/-- A single real price cannot give every increase in attained dignity or safeguarding
absolute priority and also reward each welfare improvement at every attained level. -/
theorem no_real_price_for_non_derogable_floors :
    ¬ ∃ U : Outcome → ℝ, FloorPriority U ∧ WelfareSensitivity U := by
  rintro ⟨U, h⟩
  exact no_real_utility_represents_lexicographic
    ⟨U, (representsLex_iff_priority_and_sensitivity U).2 h⟩

/-- Every proposed price loses a strict comparison, by a tie or a reversal. -/
theorem exists_mispriced_comparison (U : Outcome → ℝ) :
    ∃ a b, a <ₗₑₓ b ∧ U b ≤ U a := by
  by_contra! h
  exact no_strict_price_on_uncountably_many_floors (S := ℝ) (zero_lt_one : (0 : ℝ) < 1)
    ⟨U, h⟩

/-- Arbitrary real transformations of both coordinates still give a single real price. -/
theorem no_additive_utility_represents_lexicographic (safety welfare : ℝ → ℝ) :
    ¬ RepresentsLex (fun a : Outcome ↦ safety a.1 + welfare a.2) :=
  fun h ↦ no_real_utility_represents_lexicographic ⟨_, h⟩

end Impossibility

section LinearPrices

/-- The compensatory price with safety weight p and welfare weight q. -/
noncomputable def linearPrice (p q : ℝ) (a : Outcome) : ℝ := p * a.1 + q * a.2

/-- The linear price is the finite additive ledger on the two coordinates. -/
theorem weightedTotal_pair (p q : ℝ) (a : Outcome) :
    weightedTotal Finset.univ (![p, q] : Fin 2 → ℝ) ![a.1, a.2] = linearPrice p q a := by
  simp [weightedTotal, Fin.sum_univ_two, linearPrice]

/-- Positive weights reward every strict Pareto improvement. -/
theorem linearPrice_lt_of_paretoImproves {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {a b : Outcome} (h : ParetoImproves a b) : linearPrice p q a < linearPrice p q b := by
  obtain ⟨hs, hw, hstrict⟩ := h
  rcases hstrict with hs' | hw'
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hs' hp)
      (mul_le_mul_of_nonneg_left hw hq.le)
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hs hp.le)
      (mul_lt_mul_of_pos_left hw' hq)

/-- With positive welfare weight, an explicit welfare offer reverses the strict
ethical ranking of floors zero and one. The price margin is exactly one unit. -/
theorem linearPrice_reversal (p q : ℝ) (hq : 0 < q) :
    ((0, (p + 1) / q) : Outcome) <ₗₑₓ (1, 0) ∧
      linearPrice p q (0, (p + 1) / q) = linearPrice p q (1, 0) + 1 := by
  refine ⟨lex_of_floor_lt zero_lt_one _ _, ?_⟩
  simp only [linearPrice, mul_zero, zero_add, mul_one, add_zero]
  field_simp

/-- With zero or negative welfare weight, one fixed floor witnesses the failure. -/
theorem linearPrice_welfare_failure (p q : ℝ) (hq : q ≤ 0) :
    ((0, 0) : Outcome) <ₗₑₓ (0, 1) ∧ linearPrice p q (0, 1) ≤ linearPrice p q (0, 0) := by
  exact ⟨(lex_at_same_floor _ _ _).2 zero_lt_one, by simpa [linearPrice] using hq⟩

/-- Discarding welfare entirely implements the priority clause in isolation. -/
theorem floor_projection : FloorPriority (Prod.fst : Outcome → ℝ) ∧
    ¬ WelfareSensitivity (Prod.fst : Outcome → ℝ) := by
  refine ⟨fun _ _ h _ _ ↦ h, fun h ↦ ?_⟩
  exact lt_irrefl (0 : ℝ) (h 0 (zero_lt_one : (0 : ℝ) < 1))

end LinearPrices

section IntegerFloors

/-- For integer floors, compress all welfare values at floor s into an open
interval of width π centered at sπ. The intervals at adjacent floors touch
only at their excluded endpoints. -/
noncomputable def integerFloorPrice (a : ℤ × ℝ) : ℝ :=
  (a.1 : ℝ) * Real.pi + Real.arctan a.2

theorem integerFloorPrice_priority : FloorPriority integerFloorPrice := by
  intro s t hst x y
  have hstep : (s : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hst
  have hgap := mul_le_mul_of_nonneg_right hstep Real.pi_pos.le
  change (s : ℝ) * Real.pi + Real.arctan x < (t : ℝ) * Real.pi + Real.arctan y
  linarith [Real.arctan_lt_pi_div_two x, Real.neg_pi_div_two_lt_arctan y]

/-- Discrete safeguarding levels allow an exact additive price with unrestricted
real welfare. Every floor gets room for the full strictly ordered welfare scale. -/
theorem integerFloorPrice_represents : RepresentsLex integerFloorPrice := by
  apply (representsLex_iff_priority_and_sensitivity _).2
  refine ⟨integerFloorPrice_priority, ?_⟩
  intro s x y h
  exact add_lt_add_of_le_of_lt (le_refl ((s : ℝ) * Real.pi)) (Real.arctan_strictMono h)

end IntegerFloors

end DDF.DeepReality.MultiObjectiveParetoAndLexicographicEthics
