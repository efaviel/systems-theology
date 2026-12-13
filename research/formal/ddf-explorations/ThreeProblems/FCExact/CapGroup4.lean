import FCExact.CapPacket4_000

import FCExact.CapPacket4_001

import FCExact.CapPacket4_002

import FCExact.CapPacket4_003

import FCExact.CapPacket4_004

import FCExact.CapPacket4_005

import FCExact.CapPacket4_006

import FCExact.CapPacket4_007

import FCExact.CapPacket4_008

import FCExact.CapPacket4_009

import FCExact.CapPacket4_010

import FCExact.CapPacket4_011

import FCExact.Cap4Pack00




import FCExact.Cap4Pack01




import FCExact.Cap4Pack02


import FCExact.CapReduction

namespace ThreeProblems.FCExact.CapThree

set_option maxRecDepth 131072

set_option maxHeartbeats 0

private def results : List (Subject 3) := [⟨((Seven.keep4[0]?).getD []),row4_0⟩,
  ⟨((Seven.keep4[1]?).getD []),row4_1⟩,
  ⟨((Seven.keep4[2]?).getD []),row4_2⟩,
  ⟨((Seven.keep4[3]?).getD []),row4_3⟩,
  ⟨((Seven.keep4[4]?).getD []),row4_4⟩,
  ⟨((Seven.keep4[5]?).getD []),row4_5⟩,
  ⟨((Seven.keep4[6]?).getD []),row4_6⟩,
  ⟨((Seven.keep4[7]?).getD []),row4_7⟩,
  ⟨((Seven.keep4[8]?).getD []),row4_8⟩,
  ⟨((Seven.keep4[9]?).getD []),row4_9⟩,
  ⟨((Seven.keep4[10]?).getD []),row4_10⟩,
  ⟨((Seven.keep4[11]?).getD []),row4_11⟩,
  ⟨((Seven.keep4[12]?).getD []),row4_12⟩,
  ⟨((Seven.keep4[13]?).getD []),row4_13⟩,
  ⟨((Seven.keep4[14]?).getD []),row4_14⟩,
  ⟨((Seven.keep4[15]?).getD []),row4_15⟩,
  ⟨((Seven.keep4[16]?).getD []),row4_16⟩,
  ⟨((Seven.keep4[17]?).getD []),row4_17⟩,
  ⟨((Seven.keep4[18]?).getD []),row4_18⟩,
  ⟨((Seven.keep4[19]?).getD []),row4_19⟩,
  ⟨((Seven.keep4[20]?).getD []),row4_20⟩,
  ⟨((Seven.keep4[21]?).getD []),row4_21⟩,
  ⟨((Seven.keep4[22]?).getD []),row4_22⟩,
  ⟨((Seven.keep4[23]?).getD []),row4_23⟩,
  ⟨((Seven.keep4[24]?).getD []),row4_24⟩,
  ⟨((Seven.keep4[25]?).getD []),row4_25⟩,
  ⟨((Seven.keep4[26]?).getD []),row4_26⟩,
  ⟨((Seven.keep4[27]?).getD []),row4_27⟩,
  ⟨((Seven.keep4[28]?).getD []),row4_28⟩,
  ⟨((Seven.keep4[29]?).getD []),row4_29⟩,
  ⟨((Seven.keep4[30]?).getD []),row4_30⟩,
  ⟨((Seven.keep4[31]?).getD []),row4_31⟩,
  ⟨((Seven.keep4[32]?).getD []),row4_32⟩,
  ⟨((Seven.keep4[33]?).getD []),row4_33⟩,
  ⟨((Seven.keep4[34]?).getD []),row4_34⟩,
  ⟨((Seven.keep4[35]?).getD []),row4_35⟩,
  ⟨((Seven.keep4[36]?).getD []),row4_36⟩,
  ⟨((Seven.keep4[37]?).getD []),row4_37⟩]

theorem stage4 (good : EightPositive) : Good 4 Seven.keep4 :=
  group_checked Seven.keep4 results (by decide +kernel) (by decide +kernel) good

end ThreeProblems.FCExact.CapThree
