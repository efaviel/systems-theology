import FCExact.EightStep10

import FCExact.EightPart11_00

import FCExact.EightPart11_01

import FCExact.EightPart11_02

namespace ThreeProblems.FCExact.Eight
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def layer11 : Segment 8 keep11 (patterns11.map selected) blocks :=
  segment11_00.join (segment11_01.join (segment11_02))

private theorem parents11 : layer11.parents = keep10.toList := by decide +kernel

theorem covers11 (red7 : ∀ r ∈ Seven.positive, ¬HasDeficientExtension (unpack 7 r))
    (red8 : ∀ r ∈ positive, ¬HasDeficientExtension (unpack 8 r))
    (seed : Covers 8 9 keep9.toList) : Covers 8 11 keep11.toList :=
  (layer11).next parents11 (covers10 red7 red8 seed) all_four (selected_positive red7 red8 patterns11)

end ThreeProblems.FCExact.Eight
