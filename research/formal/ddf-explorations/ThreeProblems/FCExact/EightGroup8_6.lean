import FCExact.EightPacket8_6_000

import FCExact.EightPacket8_6_001

import FCExact.EightPacket8_6_002

import FCExact.EightPacket8_6_003

import FCExact.EightPacket8_6_004

import FCExact.EightPacket8_6_005

import FCExact.EightPacket8_6_006

import FCExact.EightPacket8_6_007

import FCExact.EightPacket8_6_008

import FCExact.EightPacket8_6_009

import FCExact.EightPacket8_6_010

import FCExact.EightPacket8_6_011

import FCExact.EightPacket8_6_012

import FCExact.EightPacket8_6_013

import FCExact.EightPacket8_6_014

import FCExact.EightPacket8_6_015

import FCExact.EightPacket8_6_016

import FCExact.EightPacket8_6_017

import FCExact.EightPacket8_6_018

import FCExact.EightPacket8_6_019

import FCExact.EightPacket8_6_020

import FCExact.EightPacket8_6_021

import FCExact.EightPacket8_6_022

import FCExact.EightPacket8_6_023

import FCExact.EightPacket8_6_024

import FCExact.EightPacket8_6_025

import FCExact.EightPacket8_6_026

import FCExact.EightPacket8_6_027

import FCExact.EightPacket8_6_028

import FCExact.EightPacket8_6_029

import FCExact.EightPacket8_6_030

import FCExact.EightPacket8_6_031

import FCExact.EightPacket8_6_032

import FCExact.EightPacket8_6_033

import FCExact.EightPacket8_6_034

import FCExact.EightPacket8_6_035

import FCExact.EightPacket8_6_036

import FCExact.EightPacket8_6_037

import FCExact.EightPacket8_6_038

import FCExact.EightPacket8_6_039

import FCExact.EightPacket8_6_040

import FCExact.EightPacket8_6_041

import FCExact.EightPacket8_6_042

import FCExact.EightPacket8_6_043

import FCExact.EightPacket8_6_044

import FCExact.EightPacket8_6_045

import FCExact.EightPacket8_6_046

import FCExact.EightPacket8_6_047

import FCExact.EightPacket8_6_048

import FCExact.EightPacket8_6_049

namespace ThreeProblems.FCExact.Eight.S8
open ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage ThreeProblems.FCSeedEight
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private def subjects : List (BaseResult 8 2 Eight.codes8) := [⟨((Seven.keep6[0]?).getD []),row6_0⟩,
  ⟨((Seven.keep6[1]?).getD []),row6_1⟩,
  ⟨((Seven.keep6[2]?).getD []),row6_2⟩,
  ⟨((Seven.keep6[3]?).getD []),row6_3⟩,
  ⟨((Seven.keep6[4]?).getD []),row6_4⟩,
  ⟨((Seven.keep6[5]?).getD []),row6_5⟩,
  ⟨((Seven.keep6[6]?).getD []),row6_6⟩,
  ⟨((Seven.keep6[7]?).getD []),row6_7⟩,
  ⟨((Seven.keep6[8]?).getD []),row6_8⟩,
  ⟨((Seven.keep6[9]?).getD []),row6_9⟩,
  ⟨((Seven.keep6[10]?).getD []),row6_10⟩,
  ⟨((Seven.keep6[11]?).getD []),row6_11⟩,
  ⟨((Seven.keep6[12]?).getD []),row6_12⟩,
  ⟨((Seven.keep6[13]?).getD []),row6_13⟩,
  ⟨((Seven.keep6[14]?).getD []),row6_14⟩,
  ⟨((Seven.keep6[15]?).getD []),row6_15⟩,
  ⟨((Seven.keep6[16]?).getD []),row6_16⟩,
  ⟨((Seven.keep6[17]?).getD []),row6_17⟩,
  ⟨((Seven.keep6[18]?).getD []),row6_18⟩,
  ⟨((Seven.keep6[19]?).getD []),row6_19⟩,
  ⟨((Seven.keep6[20]?).getD []),row6_20⟩,
  ⟨((Seven.keep6[21]?).getD []),row6_21⟩,
  ⟨((Seven.keep6[22]?).getD []),row6_22⟩,
  ⟨((Seven.keep6[23]?).getD []),row6_23⟩,
  ⟨((Seven.keep6[24]?).getD []),row6_24⟩,
  ⟨((Seven.keep6[25]?).getD []),row6_25⟩,
  ⟨((Seven.keep6[26]?).getD []),row6_26⟩,
  ⟨((Seven.keep6[27]?).getD []),row6_27⟩,
  ⟨((Seven.keep6[28]?).getD []),row6_28⟩,
  ⟨((Seven.keep6[29]?).getD []),row6_29⟩,
  ⟨((Seven.keep6[30]?).getD []),row6_30⟩,
  ⟨((Seven.keep6[31]?).getD []),row6_31⟩,
  ⟨((Seven.keep6[32]?).getD []),row6_32⟩,
  ⟨((Seven.keep6[33]?).getD []),row6_33⟩,
  ⟨((Seven.keep6[34]?).getD []),row6_34⟩,
  ⟨((Seven.keep6[35]?).getD []),row6_35⟩,
  ⟨((Seven.keep6[36]?).getD []),row6_36⟩,
  ⟨((Seven.keep6[37]?).getD []),row6_37⟩,
  ⟨((Seven.keep6[38]?).getD []),row6_38⟩,
  ⟨((Seven.keep6[39]?).getD []),row6_39⟩,
  ⟨((Seven.keep6[40]?).getD []),row6_40⟩,
  ⟨((Seven.keep6[41]?).getD []),row6_41⟩,
  ⟨((Seven.keep6[42]?).getD []),row6_42⟩,
  ⟨((Seven.keep6[43]?).getD []),row6_43⟩,
  ⟨((Seven.keep6[44]?).getD []),row6_44⟩,
  ⟨((Seven.keep6[45]?).getD []),row6_45⟩,
  ⟨((Seven.keep6[46]?).getD []),row6_46⟩,
  ⟨((Seven.keep6[47]?).getD []),row6_47⟩,
  ⟨((Seven.keep6[48]?).getD []),row6_48⟩,
  ⟨((Seven.keep6[49]?).getD []),row6_49⟩,
  ⟨((Seven.keep6[50]?).getD []),row6_50⟩,
  ⟨((Seven.keep6[51]?).getD []),row6_51⟩,
  ⟨((Seven.keep6[52]?).getD []),row6_52⟩,
  ⟨((Seven.keep6[53]?).getD []),row6_53⟩,
  ⟨((Seven.keep6[54]?).getD []),row6_54⟩,
  ⟨((Seven.keep6[55]?).getD []),row6_55⟩,
  ⟨((Seven.keep6[56]?).getD []),row6_56⟩,
  ⟨((Seven.keep6[57]?).getD []),row6_57⟩,
  ⟨((Seven.keep6[58]?).getD []),row6_58⟩,
  ⟨((Seven.keep6[59]?).getD []),row6_59⟩,
  ⟨((Seven.keep6[60]?).getD []),row6_60⟩,
  ⟨((Seven.keep6[61]?).getD []),row6_61⟩,
  ⟨((Seven.keep6[62]?).getD []),row6_62⟩,
  ⟨((Seven.keep6[63]?).getD []),row6_63⟩,
  ⟨((Seven.keep6[64]?).getD []),row6_64⟩,
  ⟨((Seven.keep6[65]?).getD []),row6_65⟩,
  ⟨((Seven.keep6[66]?).getD []),row6_66⟩,
  ⟨((Seven.keep6[67]?).getD []),row6_67⟩,
  ⟨((Seven.keep6[68]?).getD []),row6_68⟩,
  ⟨((Seven.keep6[69]?).getD []),row6_69⟩,
  ⟨((Seven.keep6[70]?).getD []),row6_70⟩,
  ⟨((Seven.keep6[71]?).getD []),row6_71⟩,
  ⟨((Seven.keep6[72]?).getD []),row6_72⟩,
  ⟨((Seven.keep6[73]?).getD []),row6_73⟩,
  ⟨((Seven.keep6[74]?).getD []),row6_74⟩,
  ⟨((Seven.keep6[75]?).getD []),row6_75⟩,
  ⟨((Seven.keep6[76]?).getD []),row6_76⟩,
  ⟨((Seven.keep6[77]?).getD []),row6_77⟩,
  ⟨((Seven.keep6[78]?).getD []),row6_78⟩,
  ⟨((Seven.keep6[79]?).getD []),row6_79⟩,
  ⟨((Seven.keep6[80]?).getD []),row6_80⟩,
  ⟨((Seven.keep6[81]?).getD []),row6_81⟩,
  ⟨((Seven.keep6[82]?).getD []),row6_82⟩,
  ⟨((Seven.keep6[83]?).getD []),row6_83⟩,
  ⟨((Seven.keep6[84]?).getD []),row6_84⟩,
  ⟨((Seven.keep6[85]?).getD []),row6_85⟩,
  ⟨((Seven.keep6[86]?).getD []),row6_86⟩,
  ⟨((Seven.keep6[87]?).getD []),row6_87⟩,
  ⟨((Seven.keep6[88]?).getD []),row6_88⟩,
  ⟨((Seven.keep6[89]?).getD []),row6_89⟩,
  ⟨((Seven.keep6[90]?).getD []),row6_90⟩,
  ⟨((Seven.keep6[91]?).getD []),row6_91⟩,
  ⟨((Seven.keep6[92]?).getD []),row6_92⟩,
  ⟨((Seven.keep6[93]?).getD []),row6_93⟩,
  ⟨((Seven.keep6[94]?).getD []),row6_94⟩,
  ⟨((Seven.keep6[95]?).getD []),row6_95⟩,
  ⟨((Seven.keep6[96]?).getD []),row6_96⟩,
  ⟨((Seven.keep6[97]?).getD []),row6_97⟩,
  ⟨((Seven.keep6[98]?).getD []),row6_98⟩,
  ⟨((Seven.keep6[99]?).getD []),row6_99⟩,
  ⟨((Seven.keep6[100]?).getD []),row6_100⟩,
  ⟨((Seven.keep6[101]?).getD []),row6_101⟩,
  ⟨((Seven.keep6[102]?).getD []),row6_102⟩,
  ⟨((Seven.keep6[103]?).getD []),row6_103⟩,
  ⟨((Seven.keep6[104]?).getD []),row6_104⟩,
  ⟨((Seven.keep6[105]?).getD []),row6_105⟩,
  ⟨((Seven.keep6[106]?).getD []),row6_106⟩,
  ⟨((Seven.keep6[107]?).getD []),row6_107⟩,
  ⟨((Seven.keep6[108]?).getD []),row6_108⟩,
  ⟨((Seven.keep6[109]?).getD []),row6_109⟩,
  ⟨((Seven.keep6[110]?).getD []),row6_110⟩]

theorem complete6 (b7 : Bad7) (b8 : Bad8) : Good 8 6 Eight.codes8 Seven.keep6 :=
  complete_layer Seven.keep6 subjects (by decide +kernel) (by decide +kernel) b7 b8

end ThreeProblems.FCExact.Eight.S8
