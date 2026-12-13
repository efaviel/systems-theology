import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Core.SmallCodes
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.SmallRows
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.Assembly

/-!
# Strict single-bit ascent for connected threshold codes beginning in 01

At order at least four, every non-pineapple code in this class has an
improving neighbor of the same order with the same first two bits.
Every greatest-gain path that stops at a terminal code attains the
global Kemeny optimum over all connected threshold codes of that order.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

theorem checked_five_nine : FiveNine :=
  DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.SmallRanks.five_nine_from_cells DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.small_rows_positive

theorem checked_small : PreservingSmallCoverage :=
  small_from_five_nine checked_five_nine

theorem all_orders_strict_ascent (c : List Bool) (hn : 4 ≤ c.length)
    (hv : ValidThresholdCode c) (h01 : ∃ tail, c = false :: true :: tail)
    (hnp : ∀ r : ℕ, 2 ≤ r → r + 1 < c.length → c ≠ pineappleCode c.length r) :
    ∃ i : ℕ, 2 ≤ i ∧ i + 1 < c.length ∧ (flipBitAt c i).length = c.length ∧
      ValidThresholdCode (flipBitAt c i) ∧ (∃ tail, flipBitAt c i = false :: true :: tail) ∧
      graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c i)) :=
  ascent_from_five_nine checked_five_nine c hn hv h01 hnp

/-- Terminal codes in the prefix class attain the global graph optimum.
This includes every tie in the optimal Kemeny value. -/
theorem all_orders_terminal_iff_global (n : ℕ) (hn : 4 ≤ n) (c : List Bool) (hc : PrefixCode n c) :
    (¬ ∃ d, ImprovingFlip n c d) ↔ GlobalBest n c :=
  terminal_iff_global checked_small finite_median_verified checked_long_head n hn c hc

theorem greedy_wellFounded (n : ℕ) : WellFounded (fun d c => GreedyFlip n c d) :=
  Subrelation.wf (fun {_ _} h => h.1) (improving_wellFounded n)

theorem all_orders_greedy_path (n : ℕ) (hn : 4 ≤ n) (c : List Bool) (hc : PrefixCode n c) :
    ∃ d, Relation.ReflTransGen (GreedyFlip n) c d ∧ PrefixCode n d ∧ GlobalBest n d :=
  greedy_from_five_nine checked_five_nine n hn c hc

theorem greedy_terminal_iff_global (n : ℕ) (hn : 4 ≤ n) (c : List Bool) (hc : PrefixCode n c) :
    (¬ ∃ d, GreedyFlip n c d) ↔ GlobalBest n c := by
  constructor
  · intro ht
    obtain ⟨d,hpath,_,hb⟩ := all_orders_greedy_path n hn c hc
    rcases hpath.cases_head with he | ⟨u,hu,_⟩
    · rwa [he]
    · exact (ht ⟨u,hu⟩).elim
  · rintro hb ⟨d,hd⟩
    exact ((all_orders_terminal_iff_global n hn c hc).mpr hb) ⟨d,hd.1⟩

/-- Any sequence of greatest-gain choices, continued until it has no
available step, ends at a global optimum. -/
theorem every_maximal_greedy_path_is_global (n : ℕ) (hn : 4 ≤ n) (c d : List Bool)
    (hc : PrefixCode n c) (path : Relation.ReflTransGen (GreedyFlip n) c d)
    (terminal : ¬ ∃ e, GreedyFlip n d e) : GlobalBest n d := by
  have hd : PrefixCode n d := by
    induction path with
    | refl => exact hc
    | tail _ step _ => exact step.1.2.1
  exact (greedy_terminal_iff_global n hn d hd).mp terminal

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch
