import FCSeedEight.Batch5_00
import FCSeedEight.Batch5_01
import FCSeedEight.Batch5_02
import FCSeedEight.Batch5_03
import FCSeedEight.Batch5_04
import FCSeedEight.Batch5_05
import FCSeedEight.Batch5_06
import FCSeedEight.Batch5_07
import FCSeedEight.Batch5_08
import FCSeedEight.Batch5_09
import FCSeedEight.Batch5_10
import FCSeedEight.Batch5_11
import FCSeedEight.Batch5_12
import FCSeedEight.Batch5_13
import FCSeedEight.Batch5_14
import FCSeedEight.Batch5_15
import FCSeedEight.Batch5_16
import FCSeedEight.Batch5_17
import FCSeedEight.Batch5_18
import FCSeedEight.Batch5_19
import FCSeedEight.Batch5_20
import FCSeedEight.Batch5_21
import FCSeedEight.Batch5_22
import FCSeedEight.Batch5_23
import FCSeedEight.Batch5_24
import FCSeedEight.Batch5_25
import FCSeedEight.Batch5_26
import FCSeedEight.Batch5_27
import FCSeedEight.Batch5_28
import FCSeedEight.Batch5_29
import FCSeedEight.Batch5_30
import FCSeedEight.Batch5_31
import FCSeedEight.Reduction

namespace ThreeProblems.FCSeedEight
open ThreeProblems.FCExact
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem layer5 (b7 : Bad7) (b8 : Bad8) : GoodLayer 5 Seven.keep5 := by
  have checked : Seven.keep5.toList.all (fun r => r.all (fun a => decide (a<128))) := by decide +kernel
  intro row hm
  constructor
  · intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked row (by simpa using hm)) a ha)
  · obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hm
    have hc : ∀ j : Nat, j < 126 → RowCovered ((Seven.keep5[j]?).getD []) 4 := by
      intro j hj
      interval_cases j
      · exact row5_0 b7 b8
      · exact row5_1 b7 b8
      · exact row5_2 b7 b8
      · exact row5_3 b7 b8
      · exact row5_4 b7 b8
      · exact row5_5 b7 b8
      · exact row5_6 b7 b8
      · exact row5_7 b7 b8
      · exact row5_8 b7 b8
      · exact row5_9 b7 b8
      · exact row5_10 b7 b8
      · exact row5_11 b7 b8
      · exact row5_12 b7 b8
      · exact row5_13 b7 b8
      · exact row5_14 b7 b8
      · exact row5_15 b7 b8
      · exact row5_16 b7 b8
      · exact row5_17 b7 b8
      · exact row5_18 b7 b8
      · exact row5_19 b7 b8
      · exact row5_20 b7 b8
      · exact row5_21 b7 b8
      · exact row5_22 b7 b8
      · exact row5_23 b7 b8
      · exact row5_24 b7 b8
      · exact row5_25 b7 b8
      · exact row5_26 b7 b8
      · exact row5_27 b7 b8
      · exact row5_28 b7 b8
      · exact row5_29 b7 b8
      · exact row5_30 b7 b8
      · exact row5_31 b7 b8
      · exact row5_32 b7 b8
      · exact row5_33 b7 b8
      · exact row5_34 b7 b8
      · exact row5_35 b7 b8
      · exact row5_36 b7 b8
      · exact row5_37 b7 b8
      · exact row5_38 b7 b8
      · exact row5_39 b7 b8
      · exact row5_40 b7 b8
      · exact row5_41 b7 b8
      · exact row5_42 b7 b8
      · exact row5_43 b7 b8
      · exact row5_44 b7 b8
      · exact row5_45 b7 b8
      · exact row5_46 b7 b8
      · exact row5_47 b7 b8
      · exact row5_48 b7 b8
      · exact row5_49 b7 b8
      · exact row5_50 b7 b8
      · exact row5_51 b7 b8
      · exact row5_52 b7 b8
      · exact row5_53 b7 b8
      · exact row5_54 b7 b8
      · exact row5_55 b7 b8
      · exact row5_56 b7 b8
      · exact row5_57 b7 b8
      · exact row5_58 b7 b8
      · exact row5_59 b7 b8
      · exact row5_60 b7 b8
      · exact row5_61 b7 b8
      · exact row5_62 b7 b8
      · exact row5_63 b7 b8
      · exact row5_64 b7 b8
      · exact row5_65 b7 b8
      · exact row5_66 b7 b8
      · exact row5_67 b7 b8
      · exact row5_68 b7 b8
      · exact row5_69 b7 b8
      · exact row5_70 b7 b8
      · exact row5_71 b7 b8
      · exact row5_72 b7 b8
      · exact row5_73 b7 b8
      · exact row5_74 b7 b8
      · exact row5_75 b7 b8
      · exact row5_76 b7 b8
      · exact row5_77 b7 b8
      · exact row5_78 b7 b8
      · exact row5_79 b7 b8
      · exact row5_80 b7 b8
      · exact row5_81 b7 b8
      · exact row5_82 b7 b8
      · exact row5_83 b7 b8
      · exact row5_84 b7 b8
      · exact row5_85 b7 b8
      · exact row5_86 b7 b8
      · exact row5_87 b7 b8
      · exact row5_88 b7 b8
      · exact row5_89 b7 b8
      · exact row5_90 b7 b8
      · exact row5_91 b7 b8
      · exact row5_92 b7 b8
      · exact row5_93 b7 b8
      · exact row5_94 b7 b8
      · exact row5_95 b7 b8
      · exact row5_96 b7 b8
      · exact row5_97 b7 b8
      · exact row5_98 b7 b8
      · exact row5_99 b7 b8
      · exact row5_100 b7 b8
      · exact row5_101 b7 b8
      · exact row5_102 b7 b8
      · exact row5_103 b7 b8
      · exact row5_104 b7 b8
      · exact row5_105 b7 b8
      · exact row5_106 b7 b8
      · exact row5_107 b7 b8
      · exact row5_108 b7 b8
      · exact row5_109 b7 b8
      · exact row5_110 b7 b8
      · exact row5_111 b7 b8
      · exact row5_112 b7 b8
      · exact row5_113 b7 b8
      · exact row5_114 b7 b8
      · exact row5_115 b7 b8
      · exact row5_116 b7 b8
      · exact row5_117 b7 b8
      · exact row5_118 b7 b8
      · exact row5_119 b7 b8
      · exact row5_120 b7 b8
      · exact row5_121 b7 b8
      · exact row5_122 b7 b8
      · exact row5_123 b7 b8
      · exact row5_124 b7 b8
      · exact row5_125 b7 b8
    simpa only [Array.getElem?_eq_getElem hi,Option.getD_some] using hc i hi

end ThreeProblems.FCSeedEight
