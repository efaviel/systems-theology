import FCExact.EightStep11

import FCExact.EightPart12_00

namespace ThreeProblems.FCExact.Eight
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def layer12 : Segment 8 keep12 (patterns12.map selected) blocks :=
  segment12_00

private theorem parents12 : layer12.parents = keep11.toList := by decide +kernel

theorem covers12 (red7 : ∀ r ∈ Seven.positive, ¬HasDeficientExtension (unpack 7 r))
    (red8 : ∀ r ∈ positive, ¬HasDeficientExtension (unpack 8 r))
    (seed : Covers 8 9 keep9.toList) : Covers 8 12 keep12.toList :=
  (layer12).next parents12 (covers11 red7 red8 seed) all_four (selected_positive red7 red8 patterns12)

end ThreeProblems.FCExact.Eight
