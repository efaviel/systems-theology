import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions.Direct
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.LongSlope
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.AllOrders

/-!
# Two-rank comparison for the twelve exceptional pairs

Select the first later one if the first gap contains two or more zeros.
For a gap of length one, select the second later one. In either case the
list of earlier gaps has one distinguished zero and one constant-rank
block. This proves a comparison on the actual code at its actual volume.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta (Exceptional)

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch
open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

private theorem raise_volume (R q K j P S T : ℚ) (gs : List Gap)
    (hs : GeneralShape R q K j P S gs) (hr : 3*q ≤ R) (hk : q ≤ 2*K-2)
    (ht : T ≤ S) (hp : 0 < pairTest R q K j P T gs) :
    0 < pairTest R q K j P S gs := by
  have hG : (1 : ℚ) ≤ gs.length := by exact_mod_cast hs.hpos
  have hq : 0 < q := by linarith [hs.hK, hs.hq]
  have hR : 0 < R := by linarith
  have hj : 0 < j := by linarith [hs.hj, hs.hq]
  have hn : 0 < q-K+gs.length+1/2 := by linarith [hs.hq]
  have hb := long_slope_estimate (R+1) q K gs.length hs.hK hs.hq hk (by linarith) hG
  have hc := long_slope_lower _ _ _ _ _ _ _ hs
  rw [hs.hj] at hc
  have hm : 0 ≤ pairSlope R q K j P gs :=
    nonneg_of_mul_nonneg_right ((le_trans (by positivity) hb).trans hc) hj
  have hv := pair_affine R q K j P T (S-T) gs
  rw [add_sub_cancel] at hv
  have hm' := mul_nonneg (sub_nonneg.mpr ht) hm
  rw [← hv] at hm'
  exact hp.trans_le (sub_nonneg.mp hm')

private theorem short_shape (R q h w i k p : ℕ) (j P K S A : ℚ) (gs : List Gap)
    (he : Exceptional R q) (hc : (h = 0 ∧ 1 ≤ w) ∨ h = 1)
    (hs : GeneralShape R q K j P S gs)
    (hk : K = (q : ℚ)-h) (ha : 2*A = ((R : ℚ)-q)*(R-q+1))
    (hp : 2*P = 2*A+2*h*((R : ℚ)-q+2))
    (hi : (i : ℚ)+k = (R : ℚ)+1+1) (hk' : (k : ℚ) = K) (hp' : (p : ℚ) = P)
    (hg : gs = ⟨A,q,(R : ℚ)+1⟩ :: traceGaps i k p (List.replicate w false))
    (hd0 : 0 ≤ S-tri R) (hd : (R : ℚ)^3 < 4*(S-tri R)^2)
    (hu : S-tri R < (q : ℚ)*R) :
    0 < pairTest R q K j P S gs := by
  have hq : 4 ≤ (q : ℚ) := by exact_mod_cast (show 4 ≤ q by unfold Exceptional at he; omega)
  have hR : 3 * (q : ℚ) ≤ R := by
    exact_mod_cast (show 3*q ≤ R by unfold Exceptional at he; omega)
  have hh : (h : ℚ) ≤ 1 := by exact_mod_cast (show h ≤ 1 by omega)
  have hK : (q : ℚ) ≤ 2*K-2 := by linarith only [hk,hq,hh]
  have hlen : gs.length = w+1 := by
    have ht := trace_len i k p (List.replicate w false)
    simp [List.count_replicate] at ht
    rw [hg, List.length_cons, ht]
  have hKG : K*((w : ℚ)+1) ≤ S-tri R := by
    have hmin := hs.packed_min
    rw [hlen, Nat.cast_add, Nat.cast_one] at hmin
    linarith only [hmin, hs.hvol]
  have hw : w < 2*R := by
    have hm := mul_le_mul_of_nonneg_right hK (show 0 ≤ (w : ℚ)+1 by positivity)
    have hw' : (w : ℚ) < 2*R := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ (q : ℚ) by positivity)
      linarith only [hm,hKG,hu,hq, Nat.cast_nonneg (α := ℚ) w]
    exact_mod_cast hw'
  obtain ⟨d,hle,hsc⟩ := short_score he hd hd0 hc hw (by rw [← hk]; exact hKG)
  have hj := hs.hj
  rw [hlen, Nat.cast_add, Nat.cast_one, ← add_assoc] at hj
  apply raise_volume _ _ _ _ _ _ (tri R + d) _ hs hR hK (by linarith only [hle])
  exact direct_positive R q h d j P K A w i k p gs (by linarith) (by linarith)
    (by linarith [hs.hK]) (by linarith [hs.hq, Nat.cast_nonneg (α := ℚ) w])
    hk ha hp hj hi hk' hp' hg hsc

private theorem first_one (xs : List Bool) (h : 0 < xs.count true) :
    ∃ (w : ℕ) (ys : List Bool), xs = List.replicate w false ++ true :: ys := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    cases b with
    | true => exact ⟨0,xs,rfl⟩
    | false =>
      obtain ⟨w,ys,he⟩ := ih (by simpa using h)
      exact ⟨w+1,ys,by rw [he, List.replicate_succ, List.cons_append]⟩

private theorem choose_prefix (tail : List Bool) (hq : 2 ≤ tail.count true) :
    ∃ (h w : ℕ) (ys : List Bool),
      tail = (List.replicate h true ++ List.replicate w false) ++ true :: ys ∧
      ((h = 0 ∧ 1 ≤ w) ∨ h = 1) := by
  cases tail with
  | nil => simp at hq
  | cons b tail =>
    have hp : 0 < tail.count true := by
      rw [List.count_cons] at hq
      split at hq <;> omega
    obtain ⟨w,ys,he⟩ := first_one tail hp
    cases b with
    | false =>
      exact ⟨0,w+1,ys,by simp [he,List.replicate_succ], Or.inl ⟨rfl,by omega⟩⟩
    | true => exact ⟨1,w,ys,by simp [he], Or.inr rfl⟩

private theorem zero_prefix (i w : ℕ) : prefixSumFrom i (List.replicate w false) = 0 := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ, prefixSumFrom, ih]

private theorem trace_prefix (a A h w r : ℕ) (hh : h = 0 ∨ h = 1) :
    let xs := List.replicate h true ++ List.replicate w false
    let q := xs.count true + r + 1
    let p := A + prefixSumFrom (a+1+1) xs
    p = A + h*(a+1+1) ∧
      before (a+1) A r xs =
        ⟨A,q,((a+q : ℕ) : ℚ)+1⟩ ::
          traceGaps (a+1+1+h) (r+1) p (List.replicate w false) := by
  rcases hh with rfl | rfl <;>
    simp [before, traceGaps, List.count_replicate, prefixSumFrom, zero_prefix] <;> ring_nf
  simp

/-- The finite exceptional part of the long-head comparison. No enumeration
of the suffix after the target is needed. -/
theorem exceptional_rank (a : ℕ) (tail : List Bool) (ha : 1 ≤ a)
    (hl : tail.getLast? = some true) :
    let q := tail.count true
    let R := a + q
    let D := ((onePositionsFrom 1 (gapCode a tail).tail).sum : ℚ) - tri R
    Exceptional R q → 0 ≤ D → (R : ℚ)^3 < 4*D^2 → D < (q : ℚ)*R →
      ∃ h : ℕ, 2*h ≤ q-2 ∧ PairAt a tail h := by
  intro q R D he hd0 hd hu
  have hq : 4 ≤ q := by unfold Exceptional at he; omega
  obtain ⟨h,w,ys,hxs,hc⟩ := choose_prefix tail (by change 2 ≤ q; omega)
  let xs := List.replicate h true ++ List.replicate w false
  change tail = xs ++ true :: ys at hxs
  have hcount : xs.count true = h := by simp [xs, List.count_replicate]
  have hq' : q = xs.count true + ys.count true + 1 := by
    dsimp only [q]
    rw [hxs]
    simp [add_assoc]
  have hy : 1 ≤ ys.count true := by omega
  have hyne : ys ≠ [] := by rintro rfl; simp at hy
  have hlast : ys.getLast? = some true := by
    rwa [hxs,List.getLast?_append_of_ne_nil _ (by simp),List.getLast?_cons_of_ne_nil hyne] at hl
  refine ⟨h,by omega,xs,ys,hxs,hcount,hlast,?_⟩
  let A := prefixSumFrom 1 (List.replicate a true)
  let p := A + prefixSumFrom (a+1+1) xs
  let j := a+1+1+xs.length
  let S : ℚ := (p : ℚ) + j + prefixSumFrom (j+1) ys
  let gs := before (a+1) A (ys.count true) xs
  have hvol : D = S - tri R := by
    dsimp only [D]
    rw [hxs]
    exact congrArg (fun t : ℚ => t - tri R) (segment_sum a xs ys)
  rw [hvol] at hd0 hd hu
  have hshape : GeneralShape R q ((ys.count true : ℚ)+1) j p S gs := by
    dsimp only [R]
    rw [Nat.cast_add,hq']
    exact segment_rank_shape a xs ys ha hy
  have htrace := trace_prefix a A h w (ys.count true) (by omega)
  have hp : p = A + h*(a+1+1) := htrace.1
  have hg : gs = ⟨A,q,(R : ℚ)+1⟩ ::
      traceGaps (a+1+1+h) (ys.count true+1) p (List.replicate w false) := by
    dsimp only [R]
    rw [hq']
    exact htrace.2
  dsimp only
  rw [← hq', ← Nat.cast_add]
  apply short_shape R q h w (a+1+1+h) (ys.count true+1) p j p
    ((ys.count true : ℚ)+1) S A gs he hc hshape _ _ _ _ _ rfl hg hd0 hd hu
  · rw [hq',hcount]
    push_cast
    ring
  · dsimp only [A,R]
    rw [prefix_replicate]
    push_cast
    ring
  · dsimp only [R]
    rw [hp]
    push_cast
    ring
  · dsimp only [R]
    rw [hq',hcount]
    push_cast
    ring
  · push_cast
    rfl

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions
