import DeckLocal.EightAtSeventeenCycleTable
import DeckLocal.EightAtSeventeenCases
import DeckLocal.EightAtSeventeenModel

namespace DeckLocal.EightAtSeventeen.Cycle

open Finset Evidence DeckLocal.RigidCore DeckLocal.EightAtSeventeen.Cubic

private def shape := FiveRows.get8 798

private theorem anchored_row : anchored shape 6 213131 group = true := Evidence.cycle_anchor

private theorem moves : ∀ i : V, moving group i = true := by decide +kernel
private theorem distinct_codes : separateCodes group = true := by decide +kernel

theorem reconstruct : Reconstructs 798 := by
  intro r s _ _ deck free cr onto pr
  apply model_criterion deck (by decide) free cr onto pr (by decide)
  intro cs ons ps
  let H := Rel shape
  have moment : HasMoments (fun (g : H ≃r H) i => g i) (fiberSize cr) (fiberSize cs) 3 :=
    short_trace_moments deck (by decide) (traced_of_certificate anchored_row) cr cs onto pr ps
      (fun i no => False.elim (no (moves i))) (by decide)
  obtain ⟨e,_⟩ := Bool.and_eq_true_iff.mp anchored_row
  obtain ⟨e,_⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨full,good⟩ := Bool.and_eq_true_iff.mp e
  have same := cubic_eq good full distinct_codes _ _ moment
  have positive (f : Fin 15 → V) (sur : Function.Surjective f) (i : V) : 0 < fiberSize f i := by
    obtain ⟨x,hx⟩ := sur i
    exact Nat.card_pos_iff.mpr ⟨⟨x,hx⟩,inferInstance⟩
  have total (f : Fin 15 → V) : (∑ i, fiberSize f i) = 15 := by
    simpa only [Nat.card_sigma,Nat.card_fin,fiberSize] using Nat.card_congr (Equiv.sigmaFiberEquiv f)
  exact aligns good decode decoder_checked _ _ (positive _ onto) (positive _ ons) (total _) (total _) same

#print axioms reconstruct

end DeckLocal.EightAtSeventeen.Cycle
