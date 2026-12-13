import FCSeedEight.Batch6_00
import FCSeedEight.Batch6_01
import FCSeedEight.Batch6_02
import FCSeedEight.Batch6_03
import FCSeedEight.Batch6_04
import FCSeedEight.Batch6_05
import FCSeedEight.Batch6_06
import FCSeedEight.Batch6_07
import FCSeedEight.Batch6_08
import FCSeedEight.Batch6_09
import FCSeedEight.Batch6_10
import FCSeedEight.Batch6_11
import FCSeedEight.Batch6_12
import FCSeedEight.Batch6_13
import FCSeedEight.Batch6_14
import FCSeedEight.Batch6_15
import FCSeedEight.Batch6_16
import FCSeedEight.Batch6_17
import FCSeedEight.Batch6_18
import FCSeedEight.Batch6_19
import FCSeedEight.Batch6_20
import FCSeedEight.Batch6_21
import FCSeedEight.Batch6_22
import FCSeedEight.Batch6_23
import FCSeedEight.Batch6_24
import FCSeedEight.Batch6_25
import FCSeedEight.Batch6_26
import FCSeedEight.Batch6_27
import FCSeedEight.Reduction

namespace ThreeProblems.FCSeedEight
open ThreeProblems.FCExact
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem layer6 (b7 : Bad7) (b8 : Bad8) : GoodLayer 6 Seven.keep6 := by
  have checked : Seven.keep6.toList.all (fun r => r.all (fun a => decide (a<128))) := by decide +kernel
  intro row hm
  constructor
  · intro a ha
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked row (by simpa using hm)) a ha)
  · obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hm
    have hc : ∀ j : Nat, j < 111 → RowCovered ((Seven.keep6[j]?).getD []) 3 := by
      intro j hj
      interval_cases j
      · exact row6_0 b7 b8
      · exact row6_1 b7 b8
      · exact row6_2 b7 b8
      · exact row6_3 b7 b8
      · exact row6_4 b7 b8
      · exact row6_5 b7 b8
      · exact row6_6 b7 b8
      · exact row6_7 b7 b8
      · exact row6_8 b7 b8
      · exact row6_9 b7 b8
      · exact row6_10 b7 b8
      · exact row6_11 b7 b8
      · exact row6_12 b7 b8
      · exact row6_13 b7 b8
      · exact row6_14 b7 b8
      · exact row6_15 b7 b8
      · exact row6_16 b7 b8
      · exact row6_17 b7 b8
      · exact row6_18 b7 b8
      · exact row6_19 b7 b8
      · exact row6_20 b7 b8
      · exact row6_21 b7 b8
      · exact row6_22 b7 b8
      · exact row6_23 b7 b8
      · exact row6_24 b7 b8
      · exact row6_25 b7 b8
      · exact row6_26 b7 b8
      · exact row6_27 b7 b8
      · exact row6_28 b7 b8
      · exact row6_29 b7 b8
      · exact row6_30 b7 b8
      · exact row6_31 b7 b8
      · exact row6_32 b7 b8
      · exact row6_33 b7 b8
      · exact row6_34 b7 b8
      · exact row6_35 b7 b8
      · exact row6_36 b7 b8
      · exact row6_37 b7 b8
      · exact row6_38 b7 b8
      · exact row6_39 b7 b8
      · exact row6_40 b7 b8
      · exact row6_41 b7 b8
      · exact row6_42 b7 b8
      · exact row6_43 b7 b8
      · exact row6_44 b7 b8
      · exact row6_45 b7 b8
      · exact row6_46 b7 b8
      · exact row6_47 b7 b8
      · exact row6_48 b7 b8
      · exact row6_49 b7 b8
      · exact row6_50 b7 b8
      · exact row6_51 b7 b8
      · exact row6_52 b7 b8
      · exact row6_53 b7 b8
      · exact row6_54 b7 b8
      · exact row6_55 b7 b8
      · exact row6_56 b7 b8
      · exact row6_57 b7 b8
      · exact row6_58 b7 b8
      · exact row6_59 b7 b8
      · exact row6_60 b7 b8
      · exact row6_61 b7 b8
      · exact row6_62 b7 b8
      · exact row6_63 b7 b8
      · exact row6_64 b7 b8
      · exact row6_65 b7 b8
      · exact row6_66 b7 b8
      · exact row6_67 b7 b8
      · exact row6_68 b7 b8
      · exact row6_69 b7 b8
      · exact row6_70 b7 b8
      · exact row6_71 b7 b8
      · exact row6_72 b7 b8
      · exact row6_73 b7 b8
      · exact row6_74 b7 b8
      · exact row6_75 b7 b8
      · exact row6_76 b7 b8
      · exact row6_77 b7 b8
      · exact row6_78 b7 b8
      · exact row6_79 b7 b8
      · exact row6_80 b7 b8
      · exact row6_81 b7 b8
      · exact row6_82 b7 b8
      · exact row6_83 b7 b8
      · exact row6_84 b7 b8
      · exact row6_85 b7 b8
      · exact row6_86 b7 b8
      · exact row6_87 b7 b8
      · exact row6_88 b7 b8
      · exact row6_89 b7 b8
      · exact row6_90 b7 b8
      · exact row6_91 b7 b8
      · exact row6_92 b7 b8
      · exact row6_93 b7 b8
      · exact row6_94 b7 b8
      · exact row6_95 b7 b8
      · exact row6_96 b7 b8
      · exact row6_97 b7 b8
      · exact row6_98 b7 b8
      · exact row6_99 b7 b8
      · exact row6_100 b7 b8
      · exact row6_101 b7 b8
      · exact row6_102 b7 b8
      · exact row6_103 b7 b8
      · exact row6_104 b7 b8
      · exact row6_105 b7 b8
      · exact row6_106 b7 b8
      · exact row6_107 b7 b8
      · exact row6_108 b7 b8
      · exact row6_109 b7 b8
      · exact row6_110 b7 b8
    simpa only [Array.getElem?_eq_getElem hi,Option.getD_some] using hc i hi

end ThreeProblems.FCSeedEight
