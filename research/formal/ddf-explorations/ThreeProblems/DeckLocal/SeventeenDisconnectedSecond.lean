import DeckLocal.SeventeenDisconnectedMarked

/-! Degree distributions at a second point of a rooted pattern. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.Overlaps DeckLocal.CoreBound
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem marked_incoming {I : Type} [Fintype I] {n k : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (hd : SameDeck r s k) (fit : k≤n)
    (H : I → I → Bool) (i j : I) (o : Color) (L : List Line) (live : value L o≠0)
    (ar : ∀ a∈copies H r,color r (a i)≠o → value L (color r (a i))=0)
    (as' : ∀ a∈copies H s,color s (a i)≠o → value L (color s (a i))=0)
    (D : Finset ℕ)
    (hr : ∀ a∈marked H r i o,inDeg r (a j)∈D)
    (hs : ∀ a∈marked H s i o,inDeg s (a j)∈D)
    (budget : Fintype.card I+L.length+min (marked H r i o).card (D.card-1)≤k) :
    (marked H r i o).val.map (fun a => inDeg r (a j)) = (marked H s i o).val.map (fun a => inDeg s (a j)) := by
  classical
  let f : Line := ⟨0,0,1⟩
  have powers (v : ℕ) (bv : v ≤ min (marked H r i o).card (D.card-1)) :
      (∑ a∈marked H r i o,(inDeg r (a j):ℤ)^v) = ∑ b∈marked H s i o,(inDeg s (b j):ℤ)^v := by
    have obs := marked_factors hd fit H i o L live ar as' (List.replicate v (j,f)) (by simp; omega)
    simpa [factors,Line.eval,f,color] using obs
  have size := powers 0 (Nat.zero_le _)
  simp only [pow_zero,sum_const,nsmul_eq_mul,mul_one] at size
  exact different_functions_bounded _ _ _ _ D (by exact_mod_cast size) hr hs powers

#print axioms marked_incoming

end DeckLocal.Seventeen
