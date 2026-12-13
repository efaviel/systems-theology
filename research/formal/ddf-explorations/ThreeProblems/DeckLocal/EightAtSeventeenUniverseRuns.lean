import DeckLocal.EightAtSeventeenUniverseData

namespace DeckLocal.EightAtSeventeen.Universe

def run (lo n : ℕ) : Bool := DeckFour.upto n fun j => rowOK (lo+j)

theorem from_run {lo n i : ℕ} (ok : run lo n = true) (lb : lo ≤ i) (ub : i < lo+n) :
    rowOK i = true := by
  have h := DeckFour.upto_sound ok (⟨i-lo,by omega⟩ : Fin n)
  simpa only [Nat.add_sub_of_le lb] using h

end DeckLocal.EightAtSeventeen.Universe
