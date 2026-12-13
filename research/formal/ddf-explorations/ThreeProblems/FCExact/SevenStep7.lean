import FCExact.SevenStep6

import FCExact.SevenPart7_00

import FCExact.SevenPart7_01

import FCExact.SevenPart7_02

import FCExact.SevenPart7_03

import FCExact.SevenPart7_04

import FCExact.SevenPart7_05

import FCExact.SevenPart7_06

import FCExact.SevenPart7_07

import FCExact.SevenPart7_08

import FCExact.SevenPart7_09

namespace ThreeProblems.FCExact.Seven
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def layer7 : Segment 7 keep7 positive blocks :=
  segment7_00.join (segment7_01.join (segment7_02.join (segment7_03.join (segment7_04.join (segment7_05.join (segment7_06.join (segment7_07.join (segment7_08.join (segment7_09)))))))))

private theorem parents7 : layer7.parents = keep6.toList := by decide +kernel

theorem covers7 (red : ∀ r ∈ positive, ¬HasDeficientExtension (unpack 7 r)) :
    Covers 7 7 keep7.toList :=
  (layer7).next parents7 (covers6 red) all_four red

end ThreeProblems.FCExact.Seven
