import DeckLocal.EightAtSeventeenUniverse0
import DeckLocal.EightAtSeventeenUniverse1
import DeckLocal.EightAtSeventeenUniverse2
import DeckLocal.EightAtSeventeenUniverse3
import DeckLocal.EightAtSeventeenUniverse4

namespace DeckLocal.EightAtSeventeen.Universe

theorem all_rows (i : Fin 16999) : rowOK i.val = true := by
  have cap := i.isLt
  by_cases h2 : i.val < 8192
  · by_cases h4 : i.val < 4096
    · exact range0 i.val (by omega) (by omega)
    · exact range1 i.val (by omega) (by omega)
  · by_cases h4 : i.val < 12288
    · exact range2 i.val (by omega) (by omega)
    · by_cases h6 : i.val < 16384
      · exact range3 i.val (by omega) (by omega)
      · exact range4 i.val (by omega) (by omega)

theorem accounts_for (i : Fin 16999) (free : DeckLocal.RigidCore.TwinFree (Evidence.Rel (FiveRows.get8 i.val)))
    (conn : DeckLocal.Components.Connected (Evidence.Rel (FiveRows.get8 i.val))) :
    i.val ∈ names ∨ DeckLocal.RigidCore.Rigid (Evidence.Rel (FiveRows.get8 i.val)) :=
  classify_sound (all_rows i) free conn

#print axioms accounts_for

end DeckLocal.EightAtSeventeen.Universe
