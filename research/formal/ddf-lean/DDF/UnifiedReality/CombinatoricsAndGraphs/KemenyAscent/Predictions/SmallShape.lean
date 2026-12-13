import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Ranks

/-!
# Prefix mass and excess at a selected later one

The first gap precedes every later one. It raises the minimum prefix
mass by the number of later ones that precede the target. All zeros
before the target raise the packed excess by at least the remaining
rank, and the first zero contributes the entire initial suffix rank.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination

set_option maxHeartbeats 2000000

structure SmallShape (R q K G : ℕ) (j P S : ℚ) (gs : List Gap) : Prop where
  hlen : G = gs.length
  hG : 1 ≤ G
  hj : j = (R : ℚ)+1+G-K
  hPlo : tri ((R : ℚ)-K) + ((q : ℚ)-K) ≤ P
  hPhi : P ≤ tri ((R : ℚ)-K) + (G : ℚ)*((q : ℚ)-K)
  earlier : ∀ (g : ℕ) (gap : Gap), gs[g]? = some gap →
    ∃ r : ℕ, (if g = 0 then q else K) ≤ r ∧ r ≤ q ∧
      gap.r = (r : ℚ) ∧ gap.h = (R : ℚ)+1+g ∧
      tri ((R : ℚ)-r) ≤ gap.p ∧ gap.p ≤ tri ((R : ℚ)-r) + (g : ℚ)*((q : ℚ)-r)
  hvol : (q : ℚ) + (K : ℚ)*((G : ℚ)-1) ≤ S - tri R

private theorem before_nat_rank (x A k : ℕ) (xs : List Bool) (n : ℕ) (g : Gap)
    (hg : (before x A k xs)[n]? = some g) : ∃ r : ℕ, g.r = (r : ℚ) := by
  obtain ⟨u,v,he,_,_,_,hr,_⟩ := trace_split x (xs.count true+k+1) A (false::xs)
    (by simp; omega) n g hg
  have hc := congrArg (fun s : List Bool => s.count true) he
  simp at hc
  have hu : u.count true ≤ xs.count true+k+1 := by omega
  exact ⟨xs.count true+k+1-u.count true,by rw [Nat.cast_sub hu]; linarith only [hr]⟩

theorem small_segment_shape (a : ℕ) (xs ys : List Bool) (ha : 1 ≤ a) (hy : 1 ≤ ys.count true) :
    let x := a+1
    let j := x+1+xs.length
    let A := prefixSumFrom 1 (List.replicate a true)
    let P := A + prefixSumFrom (x+1) xs
    let S : ℚ := (P : ℚ)+j+prefixSumFrom (j+1) ys
    let r := ys.count true
    let K := r+1
    let q := xs.count true+K
    let R := a+q
    let gs := before x A r xs
    let G := gs.length
    SmallShape R q K G j P S gs := by
  intro x j A P S r K q R gs G
  have heq : xs.count true+r+1 = q := by dsimp only [q,K]; omega
  have ag : GeneralShape R q K j P S gs := by
    simpa only [R,q,K,r,j,P,S,gs,x,A,Nat.cast_add,Nat.cast_one,add_assoc] using segment_rank_shape a xs ys ha hy
  have hj : (j : ℚ) = (R : ℚ)+1+G-K := by linarith only [ag.hj]
  have hlen : G + xs.count true = xs.length+1 := by
    simpa [G,gs,before] using trace_len x (xs.count true+r+1) A (false::xs)
  have hlen' : (G : ℚ) + xs.count true = xs.length+1 := by exact_mod_cast hlen
  have hkq : (q : ℚ)-K = xs.count true := by dsimp only [q]; push_cast; ring
  have hrk : (R : ℚ)-K = (a : ℚ)+xs.count true := by dsimp only [R]; push_cast; linarith only [hkq]
  have hA : (A : ℚ) = tri a := by dsimp only [A]; rw [prefix_replicate,tri]; push_cast; ring
  have hp : (P : ℚ) = tri a + prefixSumFrom (x+1) xs := by dsimp only [P]; rw [Nat.cast_add,hA]
  obtain ⟨hmlo,hmhi⟩ := mass_bounds (x+1) xs
  have hx : ((x+1 : ℕ) : ℚ) = (a : ℚ)+2 := by dsimp only [x]; push_cast; ring
  rw [hx] at hmlo hmhi
  have hlo : tri ((R : ℚ)-K)+((q : ℚ)-K) ≤ P := by
    rw [hrk,hkq,hp]
    unfold tri
    linear_combination hmlo
  have hhi : (P : ℚ) ≤ tri ((R : ℚ)-K)+(G : ℚ)*((q : ℚ)-K) := by
    rw [hrk,hkq,hp]
    unfold tri
    linear_combination hmhi - (xs.count true : ℚ)*hlen'
  refine ⟨rfl,ag.hpos,hj,hlo,hhi,?_,?_⟩
  · intro n g hg
    have he := ag.earlier n g hg
    obtain ⟨u,hu⟩ := before_nat_rank x A r xs n g hg
    have hlu : K ≤ u := by exact_mod_cast (hu ▸ he.low : (K : ℚ) ≤ u)
    have huu : u ≤ q := by exact_mod_cast (hu ▸ he.high : (u : ℚ) ≤ q)
    refine ⟨u,?_,huu,hu,he.height,?_,?_⟩
    · by_cases hz : n=0
      · subst n
        have first : gs[0]? = some ⟨A,q,(x : ℚ)+q⟩ := by
          change some (⟨A,(xs.count true+r+1 : ℕ),(x : ℚ)+(xs.count true+r+1 : ℕ)⟩ : Gap) = _
          rw [heq]
        have hf := congrArg Gap.r (Option.some.inj (hg.symm.trans first))
        change g.r = (q : ℚ) at hf
        exact_mod_cast (show (q : ℚ) ≤ u by rw [← hu,hf])
      · simpa [hz] using hlu
    · simpa only [hu,show (R : ℚ)+1-u-1 = (R : ℚ)-u by ring] using he.massLow
    · simpa only [hu,he.height,show (R : ℚ)+1-u-1 = (R : ℚ)-u by ring,
        show (R : ℚ)+1+n-(R+1) = n by ring] using he.massHigh
  · have hv : (P : ℚ)+(K : ℚ)*j+(K : ℚ)*((K : ℚ)-1)/2 ≤ S := by
      have hv := ag.hvol
      have hp := ag.hpref
      unfold tri at hv hp
      linear_combination hv + hp
    rw [hj] at hv
    unfold tri at hlo ⊢
    linear_combination hv + hlo

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions
