import DeckLocal.EightAtSeventeenEvidence
import DeckFour.FiveRows8

namespace DeckLocal.EightAtSeventeen.Packets

open Evidence DeckLocal.RigidCore
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

structure Packet where
  index : ℕ
  shape : ℕ
  base : ℕ
  vertices : ℕ
  group : List ℕ

def accepted (p : Packet) : Bool :=
  (p.shape == FiveRows.get8 p.index) && anchored p.shape p.base p.vertices p.group &&
    decide (p.base + p.group.length ≤ 9)

theorem reconstruct {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (hkn : 9 ≤ n) (p : Packet) (checked : accepted p = true)
    (free : TwinFree (Rel (FiveRows.get8 p.index))) (cr : Fin n → V) (onto : Function.Surjective cr)
    (pull : ∀ x y, r x y ↔ Rel (FiveRows.get8 p.index) (cr x) (cr y)) : Nonempty (r ≃r s) := by
  obtain ⟨h,room⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨row,anch⟩ := Bool.and_eq_true_iff.mp h
  rw [← beq_iff_eq.mp row] at free pull
  exact certificate_reconstruct deck hkn anch (of_decide_eq_true room) free cr onto pull

end DeckLocal.EightAtSeventeen.Packets
