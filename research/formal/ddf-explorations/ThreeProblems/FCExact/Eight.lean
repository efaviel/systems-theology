import FCExact.EightStep12
import FCExact.Lower

/-! Sharp eight-point catalogue bound from the seed and positive tables. -/

namespace ThreeProblems.FCExact.Eight

open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem upper (red7 : ∀ r ∈ Seven.positive, ¬HasDeficientExtension (unpack 7 r))
    (red8 : ∀ r ∈ positive, ¬HasDeficientExtension (unpack 8 r))
    (seed : Covers 8 9 keep9.toList) :
    fcFour 8 ≤ 12 := empty_covers_upper (covers12 red7 red8 seed)

theorem exact_value (red7 : ∀ r ∈ Seven.positive, ¬HasDeficientExtension (unpack 7 r))
    (red8 : ∀ r ∈ positive, ¬HasDeficientExtension (unpack 8 r))
    (seed : Covers 8 9 keep9.toList) :
    fcFour 8 = 12 := Nat.le_antisymm (upper red7 red8 seed) eight_lower

#print axioms exact_value

end ThreeProblems.FCExact.Eight
