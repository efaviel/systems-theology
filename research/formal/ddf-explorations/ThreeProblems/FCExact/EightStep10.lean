import FCExact.EightPatterns

import FCExact.EightPart10_00

import FCExact.EightPart10_01

import FCExact.EightPart10_02

import FCExact.EightPart10_03

import FCExact.EightPart10_04

import FCExact.EightPart10_05

import FCExact.EightPart10_06

import FCExact.EightPart10_07

import FCExact.EightPart10_08

import FCExact.EightPart10_09

import FCExact.EightPart10_10

namespace ThreeProblems.FCExact.Eight
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def layer10 : Segment 8 keep10 (patterns10.map selected) blocks :=
  segment10_00.join (segment10_01.join (segment10_02.join (segment10_03.join (segment10_04.join (segment10_05.join (segment10_06.join (segment10_07.join (segment10_08.join (segment10_09.join (segment10_10))))))))))

private theorem parents10 : layer10.parents = keep9.toList := by decide +kernel

theorem covers10 (red7 : ∀ r ∈ Seven.positive, ¬HasDeficientExtension (unpack 7 r))
    (red8 : ∀ r ∈ positive, ¬HasDeficientExtension (unpack 8 r))
    (seed : Covers 8 9 keep9.toList) : Covers 8 10 keep10.toList :=
  (layer10).next parents10 seed all_four (selected_positive red7 red8 patterns10)

end ThreeProblems.FCExact.Eight
