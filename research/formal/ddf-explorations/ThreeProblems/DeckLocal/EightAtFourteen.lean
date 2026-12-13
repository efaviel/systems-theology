import DeckLocal.EightAtFourteenAliases
import DeckLocal.EightAtFourteenScores
import DeckLocal.EightAtFourteenWeights
import DeckLocal.EightAtFourteenReduction

namespace DeckLocal.EightAtFourteen.Cycle14

open Finset DeckLocal.RigidCore DeckLocal.EightAtSeventeen DeckLocal.EightAtSeventeen.Cubic
open DeckLocal.EightAtSeventeen.Evidence
open DeckLocal.EightAtSeventeen.Cycle (group)

private theorem checked : (compositions 8 6).all (agrees group decode) = true :=
  decode_aliases word score all_words all_assigned

private def shape := FiveRows.get8 798

private theorem anchored_row : anchored shape 6 213131 group = true := Evidence.cycle_anchor

private theorem moves : ∀ i : V, moving group i = true := by decide +kernel
private theorem distinct_codes : separateCodes group = true := by decide +kernel

theorem reconstruct : ReconAt 14 798 := by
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
  have positive (f : Fin 14 → V) (sur : Function.Surjective f) (i : V) : 0 < fiberSize f i := by
    obtain ⟨x,hx⟩ := sur i
    exact Nat.card_pos_iff.mpr ⟨⟨x,hx⟩,inferInstance⟩
  have total (f : Fin 14 → V) : (∑ i, fiberSize f i) = 14 := by
    simpa only [Nat.card_sigma,Nat.card_fin,fiberSize] using Nat.card_congr (Equiv.sigmaFiberEquiv f)
  exact aligns14 good decode checked _ _ (positive _ onto) (positive _ ons) (total _) (total _) same

end DeckLocal.EightAtFourteen.Cycle14

namespace DeckLocal.EightAtFourteen

open DeckLocal.RigidCore
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem fourteen_eight {r s : Fin 14 → Fin 14 → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (irr : ∀ x, ¬r x x) (trans : ∀ {x y z}, r x y → r y z → r x z)
    (eight : Fintype.card (Classes r) = 8) : Nonempty (r ≃r s) :=
  reconstruct_except_cycle (by decide) @Cycle14.reconstruct deck irr (fun _ _ _ => trans) eight

theorem fourteen_at_most_eight {r s : Fin 14 → Fin 14 → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (irr : ∀ x, ¬r x x) (trans : ∀ {x y z}, r x y → r y z → r x z)
    (small : Fintype.card (Classes r) ≤ 8) : Nonempty (r ≃r s) := by
  by_cases eq : Fintype.card (Classes r) = 8
  · exact fourteen_eight deck irr trans eq
  · exact seven_class_nine deck (by decide) irr trans (by omega)

theorem self_dual_of_eight {r : Fin 14 → Fin 14 → Prop} [DecidableRel r]
    (deck : SameDeck r (flipRel r) 9) (irr : ∀ x, ¬r x x)
    (trans : ∀ {x y z}, r x y → r y z → r x z) (small : Fintype.card (Classes r) ≤ 8) :
    Nonempty (r ≃r (flipRel r)) :=
  fourteen_at_most_eight deck irr trans small

#print axioms fourteen_at_most_eight
#print axioms self_dual_of_eight

end DeckLocal.EightAtFourteen
