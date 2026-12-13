import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Pair
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Geometry

/-!
# Instantiating the median inequalities from the two candidate positions
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

structure Earlier (R q K j : ℚ) (gs : List Gap) (n : ℕ) (g : Gap) : Prop where
  height : g.h = R+1+n
  prev : missing g = ((gs.take n).map gapPos).sum
  low : K ≤ g.r
  high : g.r ≤ q
  before : g.h+1 ≤ j+K
  massLow : tri (R+1-g.r-1) ≤ g.p
  massHigh : g.p ≤ tri (R+1-g.r-1)+(g.h-(R+1))*(q-g.r)
  excessLow : g.r*(g.h-(R+1)) ≤ excess (R+1) g.h (missing g)
  packedLow : g.p + g.r*gapPos g + tri g.r + K*(j+K-g.h-1) ≤
    tri (j+K-1)-(gs.map gapPos).sum

theorem trace_earlier (x q A : ℕ) (bs : List Bool) (hA : (A : ℚ) = tri ((x : ℚ)-1))
    (R K j : ℚ) (hR : R+1 = (x : ℚ)+q)
    (hK : K + bs.count true = (q : ℚ)) (hj : j = (x : ℚ) + bs.length)
    (hk : 0 ≤ K) (n : ℕ) (g : Gap) (hg : (traceGaps x q A bs)[n]? = some g) :
    Earlier R q K j (traceGaps x q A bs) n g := by
  have hq0 : bs.count true ≤ q := by
    exact_mod_cast (show (bs.count true : ℚ) ≤ q by linarith)
  obtain ⟨u,v,rfl,ht,hn,hp,hr,hz⟩ := trace_split x q A bs hq0 n g hg
  have hct : (u.count true : ℚ) + v.count true + K = q := by
    simp at hK
    linarith
  have hlen : j = x + (u.length : ℚ) + 1 + v.length := by
    simp at hj
    linarith
  have hnu : (n : ℚ) + u.count true = u.length := by exact_mod_cast hn
  have hy : g.h = R+1+n := by unfold gapPos at hz; linarith
  have hk' : K ≤ g.r := by linarith [Nat.cast_nonneg (α := ℚ) (v.count true)]
  have hq' : g.r ≤ q := by linarith [Nat.cast_nonneg (α := ℚ) (u.count true)]
  have hb : g.h+1 ≤ j+K := by
    have hle : (v.count true : ℚ) ≤ v.length := by exact_mod_cast List.count_le_length
    linarith
  have hu := trace_mass x q A u
  have hp' : missing g = (((traceGaps x q A (u ++ false :: v)).take n).map gapPos).sum := by
    unfold missing
    rw [ht, hz, hp]
    linarith only [hu, hA]
  obtain ⟨hl,hU⟩ := mass_bounds x u
  have hidx : R+1-g.r-1 = (x : ℚ)-1+u.count true := by linarith
  have hlo : tri (R+1-g.r-1) ≤ g.p := by
    rw [hidx, hp, hA]
    unfold tri
    linear_combination hl
  have hhi : g.p ≤ tri (R+1-g.r-1)+(g.h-(R+1))*((q : ℚ)-g.r) := by
    rw [hidx, hp, hA, hy, show (q : ℚ)-g.r = u.count true by linarith]
    unfold tri
    linear_combination hU - (u.count true : ℚ)*hnu
  have hex : g.r*(g.h-(R+1)) ≤ excess (R+1) g.h (missing g) := by
    unfold excess missing gapPos tri
    unfold tri at hlo
    linear_combination hlo
  refine ⟨hy,hp',hk',hq',hb,hlo,hhi,hex,?_⟩
  have htotal := trace_mass x q A (u ++ false :: v)
  rw [← hj, hA, sub_self, zero_add, prefix_append, prefixSumFrom, ite_eq_right (by decide), zero_add]
    at htotal
  have hv := (mass_bounds (x+u.length+1) v).1

  push_cast at hv htotal
  have ht : g.r = (v.count true : ℚ)+K := by linarith
  have hy' : g.h = (x : ℚ)+u.length+g.r := by unfold gapPos at hz; linarith
  rw [← htotal, hp, hA, hz, hy', ht, hlen]
  unfold tri
  linear_combination hv




/-- Sufficient elementary constraints, valid for the actual upper median. -/
structure Admissible (R q K j P S : ℚ) (gs : List Gap) : Prop where
  hK : 2 ≤ K
  hq : 2*K-q = 1 ∨ 2*K-q = 2
  hR : q+1 ≤ R
  hpos : 1 ≤ gs.length
  hj : j+K = R+1+gs.length
  hP : tri (R-K) ≤ P
  hpref : P = tri (j-1) - (gs.map gapPos).sum
  hvol : tri (j+K-1) - (gs.map gapPos).sum ≤ S
  earlier : ∀ (n : ℕ) (g : Gap), gs[n]? = some g → Earlier R q K j gs n g

def UniversalAt (R q S : ℚ) : Prop :=
  ∀ (K j P : ℚ) (gs : List Gap), Admissible R q K j P S gs → 0 < pairTest R q K j P S gs

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

