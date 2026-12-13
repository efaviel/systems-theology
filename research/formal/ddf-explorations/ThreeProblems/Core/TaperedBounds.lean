import DeckLocal.ParityLowerDeck
import DeckPaths.FoldRate

/-! Explicit finite upper envelopes from the tapered family. The tail
length is chosen from the true card cutoff. -/

namespace ThreeProblems.Core.TaperedBounds

open DeckLocal.ParityLower DeckParity
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

def triangle (t : ℕ) := t*(t-1)/2
def lengthFor (t k : ℕ) := max 2 ((k-triangle t)/(t-1)+1)

theorem feasible (t k : ℕ) (ht : 4≤t) : k<cutoff t (lengthFor t k) := by
  let d := t-1
  let v := k-triangle t
  have pos : 0<d := by dsimp [d]; omega
  have lo : v/d+1≤lengthFor t k := Nat.le_max_right 2 _
  have E := Nat.div_add_mod v d
  have small := Nat.mod_lt v pos
  have grow := Nat.mul_le_mul_left d lo
  rw [Nat.mul_add,Nat.mul_one] at grow
  change k < d*lengthFor t k+triangle t
  have below : v < d*lengthFor t k := by omega
  dsimp [v] at below
  omega

/-- Each dimension t gives an unconditional integer upper bound on both minima. -/
theorem envelope (t k : ℕ) (ht : 4≤t) :
    sInf (CollisionSizes k) ≤ sInf (ConnectedCollisionSizes k) ∧
      sInf (ConnectedCollisionSizes k) ≤ orderSize t (lengthFor t k) :=
  ⟨(connected_five_invariant_causal_deck_linear_bounds.1 k).2.1,
    Nat.sInf_le (tapered_connected_collision ht (Nat.le_max_left _ _) (feasible t k ht))⟩

/-- At each family's last indistinguishable card size, the excess in its
explicit witness is exactly L plus the fixed core cost. -/
theorem last_card (t L : ℕ) (ht : 4≤t) (len : 2≤L) :
    let k := cutoff t L-1
    k + (t+2)*2^t + L ∈ ConnectedCollisionSizes k := by
  let k := cutoff t L-1
  have step : t*L=(t-1)*L+L := by
    calc
      t*L = ((t-1)+1)*L := by congr 1; omega
      _ = _ := by rw [Nat.add_mul,Nat.one_mul]
  have pos : 0<cutoff t L := by
    have z : 0<(t-1)*L := Nat.mul_pos (by omega) (by omega)
    unfold cutoff; omega
  have eqn : orderSize t L=k+(t+2)*2^t+L := by
    dsimp [orderSize,k,cutoff] at *
    omega
  change k+(t+2)*2^t+L ∈ _
  rw [← eqn]
  exact tapered_connected_collision ht len (by omega)

/-- For even dimension t=2u the tapered construction saves exactly tu
vertices over the previous fixed-dimension size at every sufficiently
large k. Writing k as an arbitrary offset plus the triangle makes the
range explicit. -/
theorem even_saving (u a : ℕ) (hu : 2≤u) (enough : 2*u-1≤a) :
    let t := 2*u
    let k := a+triangle t
    orderSize t (lengthFor t k)+t*u = orderSize t (k/(t-1)+1) := by
  let t := 2*u
  let d := t-1
  have hd : 0<d := by dsimp [d,t]; omega
  have tri : triangle t=d*u := by
    change (2*u*d)/2=d*u
    rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2),Nat.mul_comm]
  have L : 1≤a/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa [d,t] using enough)
  have length : lengthFor t (a+triangle t)=a/d+1 := by
    unfold lengthFor
    rw [Nat.add_sub_cancel]
    change max 2 (a/d+1)=a/d+1
    exact max_eq_right (by omega)
  have div : (a+triangle t)/d=a/d+u := by rw [tri,Nat.add_mul_div_left _ _ hd]
  have padding : 0<(t+2)*2^t := Nat.mul_pos (by omega) (pow_pos (by decide) _)
  change orderSize t (lengthFor t (a+triangle t))+t*u=orderSize t ((a+triangle t)/d+1)
  rw [length,div]
  have product : t*(a/d+u+1)=t*(a/d+1)+t*u := by ring
  dsimp only [orderSize]
  rw [product]
  omega

#print axioms envelope
#print axioms last_card
#print axioms even_saving

end ThreeProblems.Core.TaperedBounds
