import FCExact.SevenStep5

import FCExact.SevenPart6_00

import FCExact.SevenPart6_01

import FCExact.SevenPart6_02

import FCExact.SevenPart6_03

import FCExact.SevenPart6_04

import FCExact.SevenPart6_05

import FCExact.SevenPart6_06

import FCExact.SevenPart6_07

import FCExact.SevenPart6_08

import FCExact.SevenPart6_09

import FCExact.SevenPart6_10

namespace ThreeProblems.FCExact.Seven
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def layer6 : Segment 7 keep6 positive blocks :=
  segment6_00.join (segment6_01.join (segment6_02.join (segment6_03.join (segment6_04.join (segment6_05.join (segment6_06.join (segment6_07.join (segment6_08.join (segment6_09.join (segment6_10))))))))))

private theorem parents6 : layer6.parents = keep5.toList := by decide +kernel

theorem covers6 (red : ∀ r ∈ positive, ¬HasDeficientExtension (unpack 7 r)) :
    Covers 7 6 keep6.toList :=
  (layer6).next parents6 (covers5 red) all_four red

end ThreeProblems.FCExact.Seven
