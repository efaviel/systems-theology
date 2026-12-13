import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.PineappleStep
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.LargeOrder

/-!
# Greedy ascent within connected codes beginning with 01

Any strict step decreases the number of higher-valued binary words of
the same length. Thus arbitrary strict choices terminate. For orders
at least 16801 the classification of terminal codes is unconditional.
At smaller orders it uses three coverage hypotheses. Greedy steps choose a
highest-valued improving neighbor and allow all ties between neighbors.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

set_option maxHeartbeats 2500000

def PrefixCode (n : ℕ) (c : List Bool) : Prop :=
  c.length = n ∧ ValidThresholdCode c ∧ ∃ tail, c = false :: true :: tail

noncomputable def value (c : List Bool) : ℚ := graphK (thresholdGraph c)

/-- Comparison with the full class of connected threshold codes of this order. -/
def GlobalBest (n : ℕ) (c : List Bool) : Prop :=
  ∀ d : List Bool, d.length = n → ValidThresholdCode d → value d ≤ value c

def ImprovingFlip (n : ℕ) (c d : List Bool) : Prop :=
  PrefixCode n c ∧ PrefixCode n d ∧ value c < value d ∧
    ∃ i : ℕ, 2 ≤ i ∧ i+1 < n ∧ d = flipBitAt c i

def GreedyFlip (n : ℕ) (c d : List Bool) : Prop :=
  ImprovingFlip n c d ∧ ∀ z, ImprovingFlip n c z → value z ≤ value d

private def words (n : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin n → Bool)).image List.ofFn

private theorem mem_words (n : ℕ) (d : List Bool) (hl : d.length = n) : d ∈ words n := by
  subst n
  exact Finset.mem_image.mpr ⟨d.get, Finset.mem_univ _, List.ofFn_get d⟩

private noncomputable def higher (n : ℕ) (c : List Bool) : Finset (List Bool) :=
  (words n).filter fun d => value c < value d

private theorem higher_decreases {n : ℕ} {c d : List Bool} (h : ImprovingFlip n c d) :
    (higher n d).card < (higher n c).card := by
  have hlt := h.2.2.1
  have hs : higher n d ⊆ higher n c := by
    intro z hz
    obtain ⟨hw,hv⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hw,hlt.trans hv⟩
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset hs).mpr ⟨d, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨mem_words n d h.2.1.1,hlt⟩
  · intro hm
    exact lt_irrefl _ (Finset.mem_filter.mp hm).2

/-- Every sequence of improving flips terminates, independently of the
three external coverage calculations or the rule for choosing a step. -/
theorem improving_wellFounded (n : ℕ) :
    WellFounded (fun d c => ImprovingFlip n c d) :=
  Subrelation.wf (fun {_ _} h => higher_decreases h)
    (measure (fun c => (higher n c).card)).wf

private theorem greedy_exists {n : ℕ} {c : List Bool} (h : ∃ d, ImprovingFlip n c d) :
    ∃ d, GreedyFlip n c d := by
  classical
  obtain ⟨d,hd⟩ := h
  let options := (words n).filter (ImprovingFlip n c)
  have hm : ∀ t, ImprovingFlip n c t → t ∈ options :=
    fun t ht => Finset.mem_filter.mpr ⟨mem_words n t ht.2.1.1,ht⟩
  obtain ⟨t,ht,hbest⟩ := Finset.exists_max_image options value ⟨d,hm d hd⟩
  exact ⟨t,(Finset.mem_filter.mp ht).2,fun z hz => hbest z (hm z hz)⟩

private theorem keep_prefix {c : List Bool} (hc : ∃ tail, c = false :: true :: tail)
    {i : ℕ} (hi : 2 ≤ i) : ∃ tail, flipBitAt c i = false :: true :: tail := by
  obtain ⟨xs,rfl⟩ := hc
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
  rw [hj,Nat.add_comm 2 j]
  unfold flipBitAt
  simp only [List.take_succ_cons,List.cons_append]
  exact ⟨_,rfl⟩


private def OffPineapple (n : ℕ) : Prop :=
  ∀ c : List Bool, c.length = n → ValidThresholdCode c →
    (∃ tail, c = false :: true :: tail) →
    (∀ r : ℕ, 2 ≤ r → r + 1 < c.length → c ≠ pineappleCode c.length r) →
    ∃ i : ℕ, 2 ≤ i ∧ i + 1 < c.length ∧ (flipBitAt c i).length = c.length ∧
      ValidThresholdCode (flipBitAt c i) ∧ (∃ tail, flipBitAt c i = false :: true :: tail) ∧
      graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c i))

private theorem off_all (small : PreservingSmallCoverage) (med : FiniteMedianCoverage)
    (long : LongHeadCoverage) (n : ℕ) (hn : 4 ≤ n) : OffPineapple n :=
  fun c hl => all_orders_preserving_ascent small med long c (by omega)

private theorem off_large (n : ℕ) (hn : 16801 ≤ n) : OffPineapple n :=
  fun c hl => large_order_preserving_ascent c (by omega)

private theorem suboptimal_of_off (n : ℕ) (off : OffPineapple n)
    (c : List Bool) (hc : PrefixCode n c)
    (hsub : value c < value (pineappleCode n (optimalPineappleR n))) :
    ∃ d, ImprovingFlip n c d := by
  classical
  obtain ⟨hl,hv,hp⟩ := hc
  by_cases hpin : ∃ r : ℕ, 2 ≤ r ∧ r+1 < n ∧ c = pineappleCode n r
  · obtain ⟨r,hr,hlt,rfl⟩ := hpin
    obtain ⟨_,i,_,_,_,hi,hj,_,hg⟩ := pineapple_neighbor_ascent n r hr hlt hsub
    obtain ⟨hle,hva⟩ := legal _ hv i (by omega)
    exact ⟨_,⟨hl,hv,hp⟩,⟨hle.trans hl,hva,keep_prefix hp hi⟩,hg,i,hi,hj,rfl⟩
  · obtain ⟨i,hi,hj,hle,hva,hpre,hg⟩ :=
      off c hl hv hp (by
        rw [hl]
        exact fun r hr hlt he => hpin ⟨r,hr,hlt,he⟩)
    exact ⟨_,⟨hl,hv,hp⟩,⟨hle.trans hl,hva,hpre⟩,hg,i,hi,by omega,rfl⟩

/-- No terminal code in the prefix class can have a suboptimal value.
The forward implication includes optima tied with the the core combinatorics layer selector. -/
private theorem terminal_of_off (n : ℕ) (hn : 4 ≤ n) (off : OffPineapple n)
    (c : List Bool) (hc : PrefixCode n c) :
    (¬ ∃ d, ImprovingFlip n c d) ↔ GlobalBest n c := by
  constructor
  · intro h d hd hv
    have hm := (breen_conjecture_3_13_exact_optimal_pineapple_selector n hn).2.2.2.2.1 d hd hv
    exact le_trans hm (not_lt.mp fun hlt => h (suboptimal_of_off n off c hc hlt))
  · rintro h ⟨d,hd⟩
    exact (not_lt_of_ge (h d hd.2.1.1 hd.2.1.2.1)) hd.2.2.1

/-- Every starting code has a path of greatest-gain single-bit flips to
a globally maximizing code. A starting optimum has a path of length zero. -/
private theorem path_of_off (n : ℕ) (hn : 4 ≤ n) (off : OffPineapple n)
    (c : List Bool) (hc : PrefixCode n c) :
    ∃ d, Relation.ReflTransGen (GreedyFlip n) c d ∧ PrefixCode n d ∧ GlobalBest n d := by
  classical
  induction c using (improving_wellFounded n).induction with
  | h c ih =>
    by_cases hstep : ∃ d, ImprovingFlip n c d
    · obtain ⟨d,hd⟩ := greedy_exists hstep
      obtain ⟨t,ht,hp,hg⟩ := ih d hd.1 hd.1.2.1
      exact ⟨t,Relation.ReflTransGen.head hd ht,hp,hg⟩
    · exact ⟨c,.refl,hc,(terminal_of_off n hn off c hc).mp hstep⟩

/-- Every suboptimal code has a legal ascent under the three coverage hypotheses. -/
theorem suboptimal_flip (small : PreservingSmallCoverage) (med : FiniteMedianCoverage)
    (long : LongHeadCoverage) (n : ℕ) (hn : 4 ≤ n) (c : List Bool) (hc : PrefixCode n c)
    (hsub : value c < value (pineappleCode n (optimalPineappleR n))) :
    ∃ d, ImprovingFlip n c d :=
  suboptimal_of_off n (off_all small med long n hn) c hc hsub

theorem terminal_iff_global (small : PreservingSmallCoverage) (med : FiniteMedianCoverage)
    (long : LongHeadCoverage) (n : ℕ) (hn : 4 ≤ n) (c : List Bool) (hc : PrefixCode n c) :
    (¬ ∃ d, ImprovingFlip n c d) ↔ GlobalBest n c :=
  terminal_of_off n hn (off_all small med long n hn) c hc

theorem greedy_path_to_global (small : PreservingSmallCoverage) (med : FiniteMedianCoverage)
    (long : LongHeadCoverage) (n : ℕ) (hn : 4 ≤ n) (c : List Bool) (hc : PrefixCode n c) :
    ∃ d, Relation.ReflTransGen (GreedyFlip n) c d ∧ PrefixCode n d ∧ GlobalBest n d :=
  path_of_off n hn (off_all small med long n hn) c hc

theorem large_terminal_iff_global (n : ℕ) (hn : 16801 ≤ n)
    (c : List Bool) (hc : PrefixCode n c) :
    (¬ ∃ d, ImprovingFlip n c d) ↔ GlobalBest n c :=
  terminal_of_off n (by omega) (off_large n hn) c hc

/-- A greatest-gain path to a global maximizer at every order at least 16801.
The result uses no finite coverage hypotheses and permits tied choices. -/
theorem large_greedy_path_to_global (n : ℕ) (hn : 16801 ≤ n)
    (c : List Bool) (hc : PrefixCode n c) :
    ∃ d, Relation.ReflTransGen (GreedyFlip n) c d ∧ PrefixCode n d ∧ GlobalBest n d :=
  path_of_off n (by omega) (off_large n hn) c hc

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
