import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.ZeroPositions

/-!
# A potential for the gains of one deletion and one insertion

Write Q = R + 1, where R counts the ones after the leading zero. At a
chosen deletion position j with K ones left, put H = j + K. All the
preceding zero positions have coordinates y in the interval [Q,H).
The sum M of their positions and the sum D of the remaining one counts
at those zeros satisfy M + D = tri (y - 1) - tri (Q - 1).

The potential below distributes both the constant term and the rank
sum over the zeros. The change in its last term is bounded using the
fact that each earlier zero had at least as many ones remaining.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

set_option maxHeartbeats 3500000

def gapPos (g : Gap) : ℚ := g.h - g.r

def missing (g : Gap) : ℚ := tri (gapPos g - 1) - g.p

def excess (Q y M : ℚ) : ℚ := tri (y-1) - tri (Q-1) - M

def account (Q H K C y M : ℚ) : ℚ :=
  (y-Q)*H/(2*y) + (2*y+K)*M/(y*(y-1)) + C*H*excess Q y M/y

/-- The local inequality at a single earlier zero. -/
def charge (Q H K C : ℚ) (g : Gap) : ℚ :=
  Q*H/(2*g.h*(g.h+1)) + (2*g.h+2+K)*gapPos g/(g.h*(g.h+1)) -
    2*(g.h+K+1)*missing g/(g.h*(g.h-1)*(g.h+1)) +
    C*Q*H*g.r/(g.h*(g.h+1))

theorem account_difference (Q H K C : ℚ) (g : Gap)
    (hg : 1 < g.h) :
    charge Q H K C g -
      (account Q H K C (g.h+1) (missing g+gapPos g) -
       account Q H K C g.h (missing g)) =
      C*H*(excess Q g.h (missing g) - g.r*(g.h-Q))/(g.h*(g.h+1)) := by
  have hy : 0 < g.h := by linarith
  have h1 : 0 < g.h-1 := by linarith
  unfold charge account excess tri gapPos
  rw [add_sub_cancel_right]
  field_simp
  ring

theorem account_le (Q H K C : ℚ) (g : Gap) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hg : 1 < g.h) (heg : g.r*(g.h-Q) ≤ excess Q g.h (missing g)) :
    account Q H K C (g.h+1) (missing g+gapPos g) -
      account Q H K C g.h (missing g) ≤ charge Q H K C g := by
  apply sub_nonneg.mp
  rw [account_difference Q H K C g hg]
  have hd := sub_nonneg.mpr heg
  have hy : 0 < g.h := by linarith
  positivity

private theorem telescope_aux (Q H K C S : ℚ) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (gs : List Gap) (y M : ℚ)
    (hgs : ∀ (n : ℕ) (g : Gap), gs[n]? = some g →
      g.h = y+n ∧ missing g = M + ((gs.take n).map gapPos).sum ∧
      1 < g.h ∧ g.r*(g.h-Q) ≤ excess Q g.h (missing g) ∧
      charge Q H K C g ≤ gapCorrection S (H-K) g) :
    account Q H K C (y + gs.length) (M + (gs.map gapPos).sum) -
      account Q H K C y M ≤ (gs.map (gapCorrection S (H-K))).sum := by
  induction gs generalizing y M with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨h1,h2,h3,h4,h5⟩ := hgs 0 g (by simp)
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.cast_zero, add_zero] at h1 h2
    have hstep := (account_le Q H K C g hC hH h3 h4).trans h5
    rw [h1,h2] at hstep
    have ht := ih (y+1) (M+gapPos g) (by
      intro n t hn
      obtain ⟨ha,hb,hc⟩ := hgs (n+1) t (by simpa using hn)
      rw [Nat.cast_add, Nat.cast_one] at ha
      simp only [List.take_succ_cons,List.map_cons,List.sum_cons] at hb
      exact ⟨by rw [ha]; ring, by rw [hb]; ring, hc⟩)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [show y + ((gs.length : ℚ) + 1) = y + 1 + gs.length by ring,
        ← add_assoc M]
    exact (sub_le_iff_le_add.mpr (by linarith only [ht,hstep]))

/-- The packed suffix has ones at j, j+1, ..., H-1. Its deletion term
cancels the part of the potential involving the missing positions. -/
theorem packed_identity (Q H K C M : ℚ)
    (hH : 1 < H) (hK : 1 < K) :
    let j := H-K
    let P := tri (j-1)-M
    let S := tri (H-1)-M
    Q/2 + zeroTerm (S-j) P (K-1) (H-1) + account Q H K C H M =
      j*(3/2 - K/(H*(H-1))) + C*excess Q H M := by
  have hHp : 0 < H := by linarith
  have h1 : 0 < H-1 := by linarith
  have h2 : 0 < K-1 := by linarith
  dsimp only [zeroTerm,account,tri]
  rw [sub_add_cancel, sub_add_cancel]
  field_simp
  ring

/-- A list of checked local bounds gives the full paired-gain bound at
the minimum volume with the indicated prefix and the indicated rank. -/
theorem packed_bound (Q H K C : ℚ) (gs : List Gap)
    (hH : 1 < H) (hK : 1 < K) (hC : 0 ≤ C) (hlen : Q + gs.length = H)
    (hgs : ∀ (n : ℕ) (g : Gap), gs[n]? = some g →
      g.h = Q+n ∧ missing g = ((gs.take n).map gapPos).sum ∧
      1 < g.h ∧ g.r*(g.h-Q) ≤ excess Q g.h (missing g) ∧
      charge Q H K C g ≤ gapCorrection (tri (H-1)-(gs.map gapPos).sum) (H-K) g) :
    let M := (gs.map gapPos).sum
    let S := tri (H-1)-M
    let j := H-K
    j*(3/2 - K/(H*(H-1))) + C*excess Q H M ≤
      Q/2 + zeroTerm (S-j) (tri (j-1)-M) (K-1) (H-1) +
      (gs.map (gapCorrection S j)).sum := by
  dsimp only
  have ht := telescope_aux Q H K C (tri (H-1)-(gs.map gapPos).sum)
    hC (by linarith) gs Q 0 (by simpa only [zero_add] using hgs)
  have hz : account Q H K C Q 0 = 0 := by simp [account,excess]
  rw [hlen,zero_add,hz,sub_zero] at ht
  have hi := packed_identity Q H K C (gs.map gapPos).sum hH hK
  dsimp only at hi
  rw [← hi]
  exact add_le_add_right ht _

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
