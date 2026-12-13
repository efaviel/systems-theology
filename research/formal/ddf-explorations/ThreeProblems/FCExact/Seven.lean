import FCExact.SevenStep10
import FCExact.Lower
import FCExact.Consequences

/-! Sharp seven-point catalogue bound from the small positive table. -/

namespace ThreeProblems.FCExact.Seven

open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem upper (red : ∀ r ∈ positive, ¬HasDeficientExtension (unpack 7 r)) :
    fcFour 7 ≤ 10 := empty_covers_upper (covers10 red)

theorem exact_value (red : ∀ r ∈ positive, ¬HasDeficientExtension (unpack 7 r)) :
    fcFour 7 = 10 := Nat.le_antisymm (upper red) seven_lower

#print axioms exact_value

end ThreeProblems.FCExact.Seven
