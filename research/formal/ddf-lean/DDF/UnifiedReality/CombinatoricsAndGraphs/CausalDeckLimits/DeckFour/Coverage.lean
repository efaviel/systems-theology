import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckFour.Cover
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckFour.Tables

/-! # Kernel checks for all one-vertex extensions through order seven -/

namespace DeckFour

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem cover0 : Covers 0 table0 := by
  intro r _ _
  exact ⟨fallback table0, by decide +kernel, ⟨⟨Equiv.refl _, @fun i _ => Fin.elim0 i⟩⟩⟩

theorem cover1 : Covers 1 table1 :=
  extend_cover cover0 (by decide +kernel) (by decide +kernel)

theorem cover2 : Covers 2 table2 :=
  extend_cover cover1 (by decide +kernel) (by decide +kernel)

theorem cover3 : Covers 3 table3 :=
  extend_cover cover2 (by decide +kernel) (by decide +kernel)

theorem cover4 : Covers 4 table4 :=
  extend_cover cover3 (by decide +kernel) (by decide +kernel)

theorem cover5 : Covers 5 table5 :=
  extend_cover cover4 (by decide +kernel) (by decide +kernel)

theorem cover6 : Covers 6 table6 :=
  extend_cover cover5 (by decide +kernel) (by decide +kernel)

theorem cover7 : Covers 7 table7 :=
  extend_cover cover6 (by decide +kernel) (by decide +kernel)

end DeckFour
