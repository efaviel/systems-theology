import FCSearch.SixData
import FCSearch.HyperInputs
import FCSearch.ColorHarness
import FCSearch.SixStep56

namespace ThreeProblems.FCSearch.Six
open ThreeProblems.FCSearch.Hyper ThreeProblems.FCSearch.Colors
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private theorem inputs : Ready db 10 Five.pool R56 := (Bool.and_eq_true_iff.mp checked56).1

private theorem consistent : Fast.coherent R56.anchor 84 = true := by decide +kernel

private def colorTree0 : Colors.Tree :=
  (.split 20 (.restrict 0x320000000000000000000 [(0,0),(79,59),(83,60)] (.colors [[⟨77,[(80,2)]⟩,⟨80,[]⟩],[⟨81,[]⟩]])) (.split 83 (.restrict 0x320000000000000000000 [(0,7),(79,70)] (.split 81 (.colors [[⟨77,[(80,14)]⟩,⟨80,[]⟩]]) .few)) (.colors [[⟨80,[]⟩],[⟨81,[]⟩],[⟨0,[(77,5),(79,6)]⟩,⟨77,[(79,69)]⟩,⟨79,[]⟩]])))

private theorem colorRun0 : Colors.verify R56.anchor R56.cuts colorTree0 4 0x400000000000000400000 0xba0000000000000100001 = true :=
  by decide +kernel

private def colorTree1 : Colors.Tree :=
  (.split 20 (.restrict 0x2a0000000000000000000 [(1,16),(80,61),(83,62)] (.colors [[⟨77,[(79,17)]⟩,⟨79,[]⟩],[⟨81,[]⟩]])) (.split 83 (.restrict 0x2a0000000000000000000 [(1,22),(80,72)] (.split 81 (.colors [[⟨77,[(79,13)]⟩,⟨79,[]⟩]]) .few)) (.colors [[⟨79,[]⟩],[⟨81,[]⟩],[⟨1,[(77,20),(80,21)]⟩,⟨77,[(80,71)]⟩,⟨80,[]⟩]])))

private theorem colorRun1 : Colors.verify R56.anchor R56.cuts colorTree1 4 0x400000000000001000000 0xba0000000000000100002 = true :=
  by decide +kernel

private def colorTree2 : Colors.Tree :=
  (.split 20 (.restrict 0x1a0000000000000000000 [(4,34),(81,63),(83,64)] (.colors [[⟨77,[(79,17)]⟩,⟨79,[]⟩],[⟨80,[]⟩]])) (.split 83 (.restrict 0x1a0000000000000000000 [(4,38),(81,74)] (.split 80 (.colors [[⟨77,[(79,12)]⟩,⟨79,[]⟩]]) .few)) (.colors [[⟨79,[]⟩],[⟨80,[]⟩],[⟨4,[(77,36),(81,37)]⟩,⟨77,[(81,73)]⟩,⟨81,[]⟩]])))

private theorem colorRun2 : Colors.verify R56.anchor R56.cuts colorTree2 4 0x400000000000008000000 0xba0000000000000100010 = true :=
  by decide +kernel

private def colorTree3 : Colors.Tree :=
  (.restrict 0xba0000000000000100148 [(12,52),(14,55),(17,58)] (.split 80 (.restrict 0xaa0000000000000000000 [(3,32),(6,41),(8,42),(20,68)] (.split 83 (.colors [[⟨77,[(79,12),(81,14)]⟩,⟨79,[(81,15)]⟩,⟨81,[]⟩]]) (.split 81 (.colors [[⟨77,[(79,10)]⟩,⟨79,[]⟩]]) .few))) (.split 20 (.restrict 0xa20000000000000000000 [(79,67)] (.colors [[⟨83,[]⟩],[⟨77,[(81,3)]⟩,⟨81,[]⟩]])) (.split 81 (.restrict 0x8a0000000000000000000 [(3,33),(6,40),(8,43)] (.split 83 (.colors [[⟨77,[(79,13)]⟩,⟨79,[]⟩]]) .few)) (.colors [[⟨77,[]⟩],[⟨83,[]⟩],[⟨3,[(79,31)]⟩,⟨6,[(79,39)]⟩,⟨8,[(79,44)]⟩,⟨79,[]⟩]])))))

private theorem colorRun3 : Colors.verify R56.anchor R56.cuts colorTree3 4 0x440000000000000000000 0xba0000000000000125148 = true :=
  by decide +kernel

private def colorTree4 : Colors.Tree :=
  (.split 20 (.restrict 0xb20000000000000000000 [(79,1)] (.colors [[⟨77,[(81,3)]⟩,⟨81,[]⟩],[⟨80,[(83,4)]⟩,⟨83,[]⟩]])) (.split 83 (.split 81 (.colors [[⟨77,[(79,13),(80,14)]⟩,⟨79,[(80,15)]⟩,⟨80,[]⟩]]) (.split 80 (.colors [[⟨77,[(79,12)]⟩,⟨79,[]⟩]]) .few)) (.split 81 (.split 80 (.colors [[⟨77,[(79,10)]⟩,⟨79,[]⟩]]) .few) .few)))

private theorem colorRun4 : Colors.verify R56.anchor R56.cuts colorTree4 4 0x400000000000000000001 0xba0000000000000100000 = true :=
  by decide +kernel

private def colorTree5 : Colors.Tree :=
  (.split 20 (.restrict 0xaa0000000000000000000 [(80,18)] (.colors [[⟨77,[(81,3)]⟩,⟨81,[]⟩],[⟨79,[(83,19)]⟩,⟨83,[]⟩]])) (.split 83 (.split 81 (.colors [[⟨77,[(79,13),(80,14)]⟩,⟨79,[(80,15)]⟩,⟨80,[]⟩]]) (.split 80 (.colors [[⟨77,[(79,12)]⟩,⟨79,[]⟩]]) .few)) (.split 81 (.split 80 (.colors [[⟨77,[(79,10)]⟩,⟨79,[]⟩]]) .few) .few)))

private theorem colorRun5 : Colors.verify R56.anchor R56.cuts colorTree5 4 0x400000000000000000002 0xba0000000000000100000 = true :=
  by decide +kernel

private def colorTree6 : Colors.Tree :=
  (.restrict 0xba0000000000000000010 [(10,46),(31,65)] (.colors [[⟨4,[(81,35)]⟩,⟨81,[]⟩],[⟨79,[(83,19)]⟩,⟨83,[]⟩],[⟨77,[(80,2)]⟩,⟨80,[]⟩]]))

private theorem colorRun6 : Colors.verify R56.anchor R56.cuts colorTree6 4 0x400000000000000100000 0xba0000000000080000410 = true :=
  by decide +kernel

private def colorTree7 : Colors.Tree :=
  (.split 83 (.split 81 (.colors [[⟨77,[(79,13),(80,14)]⟩,⟨79,[(80,15)]⟩,⟨80,[]⟩]]) (.split 80 (.colors [[⟨77,[(79,12)]⟩,⟨79,[]⟩]]) .few)) (.split 81 (.split 80 (.colors [[⟨77,[(79,10)]⟩,⟨79,[]⟩]]) .few) .few))

private theorem colorRun7 : Colors.verify R56.anchor R56.cuts colorTree7 4 0x400000000000000000010 0xba0000000000000000000 = true :=
  by decide +kernel

private def colorTree8 : Colors.Tree :=
  (.restrict 0xba0000000000000000000 [(31,48)] (.split 83 (.split 81 (.colors [[⟨77,[(79,13),(80,14)]⟩,⟨79,[(80,15)]⟩,⟨80,[]⟩]]) (.split 80 (.colors [[⟨77,[(79,12)]⟩,⟨79,[]⟩]]) .few)) (.split 81 (.split 80 (.colors [[⟨77,[(79,10)]⟩,⟨79,[]⟩]]) .few) .few)))

private theorem colorRun8 : Colors.verify R56.anchor R56.cuts colorTree8 4 0x400000000000000000400 0xba0000000000080000000 = true :=
  by decide +kernel

private def colorTree9 : Colors.Tree :=
  (.split 80 (.restrict 0x8a0000000000000000000 [(81,51)] (.split 83 (.colors [[⟨77,[(79,12)]⟩,⟨79,[]⟩]]) .few)) (.split 83 (.split 81 (.colors [[⟨77,[(79,13)]⟩,⟨79,[]⟩]]) .few) .few))

private theorem colorRun9 : Colors.verify R56.anchor R56.cuts colorTree9 4 0x400000000000000001000 0xba0000000000000000000 = true :=
  by decide +kernel

private def colorTree10 : Colors.Tree :=
  (.split 14 (.split 79 (.restrict 0x920000000000000000000 [(81,54)] (.split 83 (.colors [[⟨77,[(80,12)]⟩,⟨80,[]⟩]]) .few)) (.split 83 (.split 81 (.colors [[⟨77,[(80,14)]⟩,⟨80,[]⟩]]) .few) .few)) (.split 17 (.split 79 (.restrict 0xa20000000000000000000 [(80,56)] (.split 83 (.colors [[⟨77,[(81,13)]⟩,⟨81,[]⟩]]) .few)) (.split 83 (.split 81 (.colors [[⟨77,[(80,14)]⟩,⟨80,[]⟩]]) .few) .few)) (.split 81 (.restrict 0x9a0000000000080000140 [(3,33)] (.split 83 (.restrict 0x1a0000000000000000140 [(31,76)] (.colors [[⟨6,[]⟩,⟨8,[]⟩],[⟨77,[(79,13),(80,14)]⟩,⟨79,[(80,15)]⟩,⟨80,[]⟩]])) (.colors [[⟨31,[(77,75)]⟩,⟨77,[]⟩],[⟨8,[(79,44)]⟩,⟨79,[]⟩],[⟨6,[(80,41)]⟩,⟨80,[]⟩]]))) (.split 3 (.split 83 (.split 80 (.colors [[⟨77,[(79,12)]⟩,⟨79,[]⟩]]) .few) .few) (.colors [[⟨31,[(77,75)]⟩,⟨77,[]⟩],[⟨83,[]⟩],[⟨8,[(79,44)]⟩,⟨46,[]⟩,⟨67,[]⟩,⟨79,[]⟩],[⟨6,[(80,41)]⟩,⟨80,[]⟩]])))))

private theorem colorRun10 : Colors.verify R56.anchor R56.cuts colorTree10 5 0x400000000000000000000 0xba0080000400080024148 = true :=
  by decide +kernel

private def colorTree11 : Colors.Tree :=
  (.split 12 colorTree9 colorTree10)

private theorem colorRun11 : Colors.verify R56.anchor R56.cuts colorTree11 5 0x400000000000000000000 0xba0080000400080025148 = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun9,colorRun10⟩

private def colorTree12 : Colors.Tree :=
  (.split 10 colorTree8 colorTree11)

private theorem colorRun12 : Colors.verify R56.anchor R56.cuts colorTree12 5 0x400000000000000000000 0xba0080000400080025548 = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun8,colorRun11⟩

private def colorTree13 : Colors.Tree :=
  (.split 4 colorTree7 colorTree12)

private theorem colorRun13 : Colors.verify R56.anchor R56.cuts colorTree13 5 0x400000000000000000000 0xba0080000400080025558 = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun7,colorRun12⟩

private def colorTree14 : Colors.Tree :=
  (.split 20 colorTree6 colorTree13)

private theorem colorRun14 : Colors.verify R56.anchor R56.cuts colorTree14 5 0x400000000000000000000 0xba0080000400080125558 = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun6,colorRun13⟩

private def colorTree15 : Colors.Tree :=
  (.split 1 colorTree5 colorTree14)

private theorem colorRun15 : Colors.verify R56.anchor R56.cuts colorTree15 5 0x400000000000000000000 0xba008000040008012555a = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun5,colorRun14⟩

private def colorTree16 : Colors.Tree :=
  (.split 0 colorTree4 colorTree15)

private theorem colorRun16 : Colors.verify R56.anchor R56.cuts colorTree16 5 0x400000000000000000000 0xba008000040008012555b = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun4,colorRun15⟩

private def colorTree17 : Colors.Tree :=
  (.split 78 colorTree3 colorTree16)

private theorem colorRun17 : Colors.verify R56.anchor R56.cuts colorTree17 5 0x400000000000000000000 0xbe008000040008012555b = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun3,colorRun16⟩

private def colorTree18 : Colors.Tree :=
  (.split 27 colorTree2 colorTree17)

private theorem colorRun18 : Colors.verify R56.anchor R56.cuts colorTree18 5 0x400000000000000000000 0xbe008000040008812555b = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun2,colorRun17⟩

private def colorTree19 : Colors.Tree :=
  (.split 24 colorTree1 colorTree18)

private theorem colorRun19 : Colors.verify R56.anchor R56.cuts colorTree19 5 0x400000000000000000000 0xbe008000040008912555b = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun1,colorRun18⟩

private def colorTree20 : Colors.Tree :=
  (.split 22 colorTree0 colorTree19)

private theorem colorRun20 : Colors.verify R56.anchor R56.cuts colorTree20 5 0x400000000000000000000 0xbe008000040008952555b = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun0,colorRun19⟩

private def colorTree21 : Colors.Tree :=
  (.colors [[⟨80,[]⟩],[⟨0,[(20,0),(77,5),(79,6)]⟩,⟨20,[(77,3),(79,59)]⟩,⟨77,[(79,69)]⟩,⟨79,[]⟩],[⟨83,[]⟩]])

private theorem colorRun21 : Colors.verify R56.anchor R56.cuts colorTree21 4 0x200000000000000400000 0x9a0000000000000100001 = true :=
  by decide +kernel

private def colorTree22 : Colors.Tree :=
  (.colors [[⟨79,[]⟩],[⟨1,[(20,16),(77,20),(80,21)]⟩,⟨20,[(77,3),(80,61)]⟩,⟨77,[(80,71)]⟩,⟨80,[]⟩],[⟨83,[]⟩]])

private theorem colorRun22 : Colors.verify R56.anchor R56.cuts colorTree22 4 0x200000000000001000000 0x9a0000000000000100002 = true :=
  by decide +kernel

private def colorTree23 : Colors.Tree :=
  (.split 83 (.restrict 0x1a0000000000000000000 [(10,49),(20,66)] (.split 80 (.colors [[⟨77,[(79,11)]⟩,⟨79,[]⟩]]) .few)) (.colors [[⟨79,[]⟩],[⟨80,[]⟩],[⟨10,[(20,45),(77,47)]⟩,⟨20,[(77,3)]⟩,⟨77,[]⟩]]))

private theorem colorRun23 : Colors.verify R56.anchor R56.cuts colorTree23 4 0x200000000000080000000 0x9a0000000000000100400 = true :=
  by decide +kernel

private def colorTree24 : Colors.Tree :=
  (.split 80 (.restrict 0x8a0000000000000000000 [(78,32)] (.split 83 (.colors [[⟨77,[(79,11)]⟩,⟨79,[]⟩]]) .few)) (.colors [[⟨77,[]⟩],[⟨83,[]⟩],[⟨78,[(79,31)]⟩,⟨79,[]⟩]]))

private theorem colorRun24 : Colors.verify R56.anchor R56.cuts colorTree24 4 0x200000000000000000008 0x9e0000000000000000000 = true :=
  by decide +kernel

private def colorTree25 : Colors.Tree :=
  (.restrict 0x9a0000000000000105000 [(6,40),(8,43),(17,57)] (.split 80 (.restrict 0x8a0000000000000000000 [(12,51),(14,53),(20,68)] (.split 83 (.colors [[⟨77,[(79,11)]⟩,⟨79,[]⟩]]) .few)) (.colors [[⟨83,[]⟩],[⟨20,[(77,3)]⟩,⟨77,[]⟩],[⟨12,[(79,50)]⟩,⟨14,[(79,54)]⟩,⟨79,[]⟩]])))

private theorem colorRun25 : Colors.verify R56.anchor R56.cuts colorTree25 4 0x240000000000000000000 0x9a0000000000000125140 = true :=
  by decide +kernel

private def colorTree26 : Colors.Tree :=
  (.split 79 (.restrict 0x920000000000000000000 [(20,1)] (.split 83 (.colors [[⟨77,[(80,11)]⟩,⟨80,[]⟩]]) .few)) (.colors [[⟨80,[]⟩],[⟨83,[]⟩],[⟨20,[(77,3)]⟩,⟨77,[]⟩]]))

private theorem colorRun26 : Colors.verify R56.anchor R56.cuts colorTree26 4 0x200000000000000000001 0x9a0000000000000100000 = true :=
  by decide +kernel

private def colorTree27 : Colors.Tree :=
  (.split 1 (.split 80 (.restrict 0x8a0000000000000000000 [(20,18)] (.split 83 (.colors [[⟨77,[(79,11)]⟩,⟨79,[]⟩]]) .few)) (.colors [[⟨79,[]⟩],[⟨83,[]⟩],[⟨20,[(77,3)]⟩,⟨77,[]⟩]])) (.split 10 (.split 20 (.restrict 0x980000000000000000000 [(77,3)] (.colors [[⟨79,[(83,19)]⟩,⟨83,[]⟩],[⟨80,[]⟩]])) (.split 83 (.split 80 (.colors [[⟨77,[(79,11)]⟩,⟨79,[]⟩]]) .few) .few)) (.split 4 (.restrict 0x9a0000000000000000000 [(20,35),(27,37)] (.split 83 (.split 80 (.colors [[⟨77,[(79,11)]⟩,⟨79,[]⟩]]) .few) .few)) (.split 6 (.split 83 (.split 80 (.colors [[⟨77,[(79,11)]⟩,⟨79,[]⟩]]) .few) .few) (.split 8 (.split 83 (.split 80 (.colors [[⟨77,[(79,11)]⟩,⟨79,[]⟩]]) .few) .few) (.split 17 (.colors [[⟨77,[]⟩],[⟨83,[]⟩],[⟨79,[(80,56)]⟩,⟨80,[]⟩]]) (.colors [[⟨27,[(83,74)]⟩,⟨83,[]⟩],[⟨20,[(77,3)]⟩,⟨77,[]⟩],[⟨14,[(79,54)]⟩,⟨42,[]⟩,⟨63,[]⟩,⟨79,[]⟩],[⟨12,[(80,51)]⟩,⟨80,[]⟩]])))))))

private theorem colorRun27 : Colors.verify R56.anchor R56.cuts colorTree27 5 0x200000000000000000000 0x9a0008000040008125552 = true :=
  by decide +kernel

private def colorTree28 : Colors.Tree :=
  (.split 0 colorTree26 colorTree27)

private theorem colorRun28 : Colors.verify R56.anchor R56.cuts colorTree28 5 0x200000000000000000000 0x9a0008000040008125553 = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun26,colorRun27⟩

private def colorTree29 : Colors.Tree :=
  (.split 78 colorTree25 colorTree28)

private theorem colorRun29 : Colors.verify R56.anchor R56.cuts colorTree29 5 0x200000000000000000000 0x9e0008000040008125553 = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun25,colorRun28⟩

private def colorTree30 : Colors.Tree :=
  (.split 3 colorTree24 colorTree29)

private theorem colorRun30 : Colors.verify R56.anchor R56.cuts colorTree30 5 0x200000000000000000000 0x9e000800004000812555b = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun24,colorRun29⟩

private def colorTree31 : Colors.Tree :=
  (.split 31 colorTree23 colorTree30)

private theorem colorRun31 : Colors.verify R56.anchor R56.cuts colorTree31 5 0x200000000000000000000 0x9e000800004008812555b = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun23,colorRun30⟩

private def colorTree32 : Colors.Tree :=
  (.split 24 colorTree22 colorTree31)

private theorem colorRun32 : Colors.verify R56.anchor R56.cuts colorTree32 5 0x200000000000000000000 0x9e000800004008912555b = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun22,colorRun31⟩

private def colorTree33 : Colors.Tree :=
  (.split 22 colorTree21 colorTree32)

private theorem colorRun33 : Colors.verify R56.anchor R56.cuts colorTree33 5 0x200000000000000000000 0x9e000800004008952555b = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun21,colorRun32⟩

private def colorTree34 : Colors.Tree :=
  (.split 22 (.colors [[⟨0,[(20,0),(77,5),(79,6)]⟩,⟨20,[(77,2),(79,59)]⟩,⟨77,[(79,69)]⟩,⟨79,[]⟩],[⟨83,[]⟩]]) (.split 27 (.colors [[⟨79,[]⟩],[⟨4,[(20,34),(77,36)]⟩,⟨20,[(77,2)]⟩,⟨77,[]⟩],[⟨83,[]⟩]]) (.split 31 (.colors [[⟨79,[]⟩],[⟨10,[(20,45),(77,47)]⟩,⟨20,[(77,2)]⟩,⟨77,[]⟩],[⟨83,[]⟩]]) (.split 6 (.colors [[⟨77,[]⟩],[⟨83,[]⟩],[⟨78,[(79,39)]⟩,⟨79,[]⟩]]) (.split 12 (.colors [[⟨77,[]⟩],[⟨83,[]⟩],[⟨78,[(79,50)]⟩,⟨79,[]⟩]]) (.colors [[⟨20,[(24,61),(77,2)]⟩,⟨24,[(77,71)]⟩,⟨77,[]⟩],[⟨83,[]⟩],[⟨17,[(79,56)]⟩,⟨39,[]⟩,⟨60,[]⟩,⟨79,[]⟩],[⟨0,[]⟩,⟨1,[]⟩,⟨3,[(78,32)]⟩,⟨4,[]⟩,⟨8,[(78,42)]⟩,⟨10,[]⟩,⟨14,[(78,53)]⟩,⟨78,[]⟩]]))))))

private theorem colorRun34 : Colors.verify R56.anchor R56.cuts colorTree34 5 0x100000000000000000000 0x8e000100000808952555b = true :=
  by decide +kernel

private def colorTree35 : Colors.Tree :=
  (.colors [[⟨20,[(22,59),(77,17)]⟩,⟨22,[(77,69)]⟩,⟨77,[]⟩],[⟨83,[]⟩],[⟨0,[]⟩,⟨1,[]⟩,⟨3,[(78,31)]⟩,⟨4,[]⟩,⟨6,[(78,39)]⟩,⟨10,[]⟩,⟨12,[(78,50)]⟩,⟨37,[]⟩,⟨58,[]⟩,⟨78,[]⟩],[⟨8,[]⟩,⟨14,[]⟩,⟨17,[]⟩,⟨24,[]⟩,⟨27,[]⟩,⟨31,[]⟩]])

private theorem colorRun35 : Colors.verify R56.anchor R56.cuts colorTree35 5 0x80000000000000000000 0x86000040000208952555b = true :=
  by decide +kernel

private def colorTree36 : Colors.Tree :=
  (.colors [[⟨35,[]⟩,⟨78,[]⟩],[⟨50,[]⟩,⟨77,[(83,8)]⟩,⟨83,[]⟩],[⟨25,[]⟩,⟨28,[]⟩,⟨29,[]⟩,⟨32,[]⟩,⟨33,[]⟩,⟨34,[]⟩],[⟨0,[]⟩,⟨1,[]⟩,⟨4,[]⟩,⟨10,[]⟩,⟨37,[]⟩,⟨39,[]⟩,⟨42,[]⟩,⟨46,[]⟩]])

private theorem colorRun36 : Colors.verify R56.anchor R56.cuts colorTree36 5 0x8000000000000 0x86000000444af32000413 = true :=
  by decide +kernel

private def colorTree37 : Colors.Tree :=
  (.split 4 (.split 72 (.colors [[⟨56,[]⟩],[⟨77,[(83,9)]⟩,⟨83,[]⟩]]) (.colors [[⟨35,[]⟩,⟨56,[]⟩],[⟨49,[]⟩,⟨70,[]⟩,⟨77,[]⟩],[⟨83,[]⟩]])) (.split 10 (.split 72 (.colors [[⟨56,[]⟩],[⟨77,[(83,9)]⟩,⟨83,[]⟩]]) (.colors [[⟨35,[]⟩,⟨56,[]⟩],[⟨49,[]⟩,⟨70,[]⟩,⟨77,[]⟩],[⟨83,[]⟩]])) (.split 58 (.colors [[⟨49,[]⟩,⟨83,[]⟩],[⟨16,[]⟩,⟨72,[]⟩],[⟨56,[(77,27)]⟩,⟨77,[]⟩]]) (.split 60 (.colors [[⟨49,[]⟩,⟨83,[]⟩],[⟨16,[]⟩,⟨72,[]⟩],[⟨56,[(77,28)]⟩,⟨77,[]⟩]]) (.split 37 (.colors [[⟨16,[]⟩,⟨70,[]⟩],[⟨83,[]⟩],[⟨35,[(77,23)]⟩,⟨77,[]⟩]]) (.split 39 (.colors [[⟨16,[]⟩,⟨70,[]⟩],[⟨83,[]⟩],[⟨35,[(77,24)]⟩,⟨77,[]⟩]]) (.split 63 (.colors [[⟨83,[]⟩],[⟨16,[]⟩,⟨72,[]⟩],[⟨56,[(77,29)]⟩,⟨77,[]⟩]]) (.split 67 (.colors [[⟨83,[]⟩],[⟨16,[]⟩,⟨72,[]⟩],[⟨56,[(77,30)]⟩,⟨77,[]⟩]]) (.split 42 (.colors [[⟨16,[]⟩],[⟨83,[]⟩],[⟨35,[(77,25)]⟩,⟨77,[]⟩]]) (.split 46 (.colors [[⟨16,[]⟩],[⟨83,[]⟩],[⟨35,[(77,26)]⟩,⟨77,[]⟩]]) (.colors [[⟨35,[]⟩,⟨56,[]⟩],[⟨49,[]⟩,⟨70,[]⟩,⟨77,[]⟩],[⟨83,[]⟩],[⟨16,[]⟩,⟨72,[]⟩]])))))))))))

private theorem colorRun37 : Colors.verify R56.anchor R56.cuts colorTree37 5 0x2000000 0x82148950244a800010410 = true :=
  by decide +kernel

private def colorTree38 : Colors.Tree :=
  (.split 1 (.split 72 (.colors [[⟨56,[]⟩],[⟨77,[(83,9)]⟩,⟨83,[]⟩]]) (.colors [[⟨35,[]⟩,⟨56,[]⟩],[⟨48,[]⟩,⟨69,[]⟩,⟨77,[]⟩],[⟨83,[]⟩]])) (.split 10 (.split 72 (.colors [[⟨56,[]⟩],[⟨77,[(83,9)]⟩,⟨83,[]⟩]]) (.colors [[⟨35,[]⟩,⟨56,[]⟩],[⟨48,[]⟩,⟨69,[]⟩,⟨77,[]⟩],[⟨83,[]⟩]])) (.split 58 (.colors [[⟨48,[]⟩,⟨83,[]⟩],[⟨13,[]⟩,⟨72,[]⟩],[⟨56,[(77,27)]⟩,⟨77,[]⟩]]) (.split 63 (.colors [[⟨48,[]⟩,⟨83,[]⟩],[⟨13,[]⟩,⟨72,[]⟩],[⟨56,[(77,29)]⟩,⟨77,[]⟩]]) (.split 37 (.colors [[⟨13,[]⟩,⟨69,[]⟩],[⟨83,[]⟩],[⟨35,[(77,23)]⟩,⟨77,[]⟩]]) (.split 42 (.colors [[⟨13,[]⟩,⟨69,[]⟩],[⟨83,[]⟩],[⟨35,[(77,25)]⟩,⟨77,[]⟩]]) (.split 60 (.colors [[⟨83,[]⟩],[⟨13,[]⟩,⟨72,[]⟩],[⟨56,[(77,28)]⟩,⟨77,[]⟩]]) (.split 67 (.colors [[⟨83,[]⟩],[⟨13,[]⟩,⟨72,[]⟩],[⟨56,[(77,30)]⟩,⟨77,[]⟩]]) (.split 39 (.colors [[⟨13,[]⟩],[⟨83,[]⟩],[⟨35,[(77,24)]⟩,⟨77,[]⟩]]) (.split 46 (.colors [[⟨13,[]⟩],[⟨83,[]⟩],[⟨35,[(77,26)]⟩,⟨77,[]⟩]]) (.colors [[⟨35,[]⟩,⟨56,[]⟩],[⟨48,[]⟩,⟨69,[]⟩,⟨77,[]⟩],[⟨83,[]⟩],[⟨13,[]⟩,⟨72,[]⟩]])))))))))))

private theorem colorRun38 : Colors.verify R56.anchor R56.cuts colorTree38 5 0x10000000 0x82128950144a800002402 = true :=
  by decide +kernel

private def colorTree39 : Colors.Tree :=
  (.split 0 (.split 72 (.colors [[⟨56,[]⟩],[⟨77,[(83,9)]⟩,⟨83,[]⟩]]) (.colors [[⟨35,[]⟩,⟨56,[]⟩],[⟨47,[]⟩,⟨68,[]⟩,⟨77,[]⟩],[⟨83,[]⟩]])) (.split 10 (.split 72 (.colors [[⟨56,[]⟩],[⟨77,[(83,9)]⟩,⟨83,[]⟩]]) (.colors [[⟨35,[]⟩,⟨56,[]⟩],[⟨47,[]⟩,⟨68,[]⟩,⟨77,[]⟩],[⟨83,[]⟩]])) (.split 60 (.colors [[⟨47,[]⟩,⟨83,[]⟩],[⟨11,[]⟩,⟨72,[]⟩],[⟨56,[(77,28)]⟩,⟨77,[]⟩]]) (.split 63 (.colors [[⟨47,[]⟩,⟨83,[]⟩],[⟨11,[]⟩,⟨72,[]⟩],[⟨56,[(77,29)]⟩,⟨77,[]⟩]]) (.split 39 (.colors [[⟨11,[]⟩,⟨68,[]⟩],[⟨83,[]⟩],[⟨35,[(77,24)]⟩,⟨77,[]⟩]]) (.split 42 (.colors [[⟨11,[]⟩,⟨68,[]⟩],[⟨83,[]⟩],[⟨35,[(77,25)]⟩,⟨77,[]⟩]]) (.split 58 (.colors [[⟨83,[]⟩],[⟨11,[]⟩,⟨72,[]⟩],[⟨56,[(77,27)]⟩,⟨77,[]⟩]]) (.split 67 (.colors [[⟨83,[]⟩],[⟨11,[]⟩,⟨72,[]⟩],[⟨56,[(77,30)]⟩,⟨77,[]⟩]]) (.split 37 (.colors [[⟨11,[]⟩],[⟨83,[]⟩],[⟨35,[(77,23)]⟩,⟨77,[]⟩]]) (.split 46 (.colors [[⟨11,[]⟩],[⟨83,[]⟩],[⟨35,[(77,26)]⟩,⟨77,[]⟩]]) (.colors [[⟨35,[]⟩,⟨56,[]⟩],[⟨47,[]⟩,⟨68,[]⟩,⟨77,[]⟩],[⟨83,[]⟩],[⟨11,[]⟩,⟨72,[]⟩]])))))))))))

private theorem colorRun39 : Colors.verify R56.anchor R56.cuts colorTree39 5 0x20000000 0x821189500c4a800000c01 = true :=
  by decide +kernel

private def colorTree40 : Colors.Tree :=
  (.split 1 (.split 72 (.colors [[⟨56,[]⟩],[⟨77,[(83,9)]⟩,⟨83,[]⟩]]) (.colors [[⟨35,[]⟩,⟨56,[]⟩],[⟨44,[]⟩,⟨65,[]⟩,⟨77,[]⟩],[⟨83,[]⟩]])) (.split 4 (.split 72 (.colors [[⟨56,[]⟩],[⟨77,[(83,9)]⟩,⟨83,[]⟩]]) (.colors [[⟨35,[]⟩,⟨56,[]⟩],[⟨44,[]⟩,⟨65,[]⟩,⟨77,[]⟩],[⟨83,[]⟩]])) (.split 58 (.colors [[⟨44,[]⟩,⟨83,[]⟩],[⟨7,[]⟩,⟨72,[]⟩],[⟨56,[(77,27)]⟩,⟨77,[]⟩]]) (.split 67 (.colors [[⟨44,[]⟩,⟨83,[]⟩],[⟨7,[]⟩,⟨72,[]⟩],[⟨56,[(77,30)]⟩,⟨77,[]⟩]]) (.split 37 (.colors [[⟨7,[]⟩,⟨65,[]⟩],[⟨83,[]⟩],[⟨35,[(77,23)]⟩,⟨77,[]⟩]]) (.split 46 (.colors [[⟨7,[]⟩,⟨65,[]⟩],[⟨83,[]⟩],[⟨35,[(77,26)]⟩,⟨77,[]⟩]]) (.split 60 (.colors [[⟨83,[]⟩],[⟨7,[]⟩,⟨72,[]⟩],[⟨56,[(77,28)]⟩,⟨77,[]⟩]]) (.split 63 (.colors [[⟨83,[]⟩],[⟨7,[]⟩,⟨72,[]⟩],[⟨56,[(77,29)]⟩,⟨77,[]⟩]]) (.split 39 (.colors [[⟨7,[]⟩],[⟨83,[]⟩],[⟨35,[(77,24)]⟩,⟨77,[]⟩]]) (.split 42 (.colors [[⟨7,[]⟩],[⟨83,[]⟩],[⟨35,[(77,25)]⟩,⟨77,[]⟩]]) (.colors [[⟨35,[]⟩,⟨56,[]⟩],[⟨44,[]⟩,⟨65,[]⟩,⟨77,[]⟩],[⟨83,[]⟩],[⟨7,[]⟩,⟨72,[]⟩]])))))))))))

private theorem colorRun40 : Colors.verify R56.anchor R56.cuts colorTree40 5 0x100000000 0x8210a950054a800000092 = true :=
  by decide +kernel

private def colorTree41 : Colors.Tree :=
  (.split 0 (.split 72 (.colors [[⟨56,[]⟩],[⟨77,[(83,9)]⟩,⟨83,[]⟩]]) (.colors [[⟨35,[]⟩,⟨56,[]⟩],[⟨43,[]⟩,⟨64,[]⟩,⟨77,[]⟩],[⟨83,[]⟩]])) (.split 4 (.split 72 (.colors [[⟨56,[]⟩],[⟨77,[(83,9)]⟩,⟨83,[]⟩]]) (.colors [[⟨35,[]⟩,⟨56,[]⟩],[⟨43,[]⟩,⟨64,[]⟩,⟨77,[]⟩],[⟨83,[]⟩]])) (.split 60 (.colors [[⟨43,[]⟩,⟨83,[]⟩],[⟨5,[]⟩,⟨72,[]⟩],[⟨56,[(77,28)]⟩,⟨77,[]⟩]]) (.split 67 (.colors [[⟨43,[]⟩,⟨83,[]⟩],[⟨5,[]⟩,⟨72,[]⟩],[⟨56,[(77,30)]⟩,⟨77,[]⟩]]) (.split 39 (.colors [[⟨5,[]⟩,⟨64,[]⟩],[⟨83,[]⟩],[⟨35,[(77,24)]⟩,⟨77,[]⟩]]) (.split 46 (.colors [[⟨5,[]⟩,⟨64,[]⟩],[⟨83,[]⟩],[⟨35,[(77,26)]⟩,⟨77,[]⟩]]) (.split 58 (.colors [[⟨83,[]⟩],[⟨5,[]⟩,⟨72,[]⟩],[⟨56,[(77,27)]⟩,⟨77,[]⟩]]) (.split 63 (.colors [[⟨83,[]⟩],[⟨5,[]⟩,⟨72,[]⟩],[⟨56,[(77,29)]⟩,⟨77,[]⟩]]) (.split 37 (.colors [[⟨5,[]⟩],[⟨83,[]⟩],[⟨35,[(77,23)]⟩,⟨77,[]⟩]]) (.split 42 (.colors [[⟨5,[]⟩],[⟨83,[]⟩],[⟨35,[(77,25)]⟩,⟨77,[]⟩]]) (.colors [[⟨35,[]⟩,⟨56,[]⟩],[⟨43,[]⟩,⟨64,[]⟩,⟨77,[]⟩],[⟨83,[]⟩],[⟨5,[]⟩,⟨72,[]⟩]])))))))))))

private theorem colorRun41 : Colors.verify R56.anchor R56.cuts colorTree41 5 0x200000000 0x8210995004ca800000031 = true :=
  by decide +kernel

private def colorTree42 : Colors.Tree :=
  (.split 34 (.split 0 (.split 72 (.colors [[⟨56,[]⟩],[⟨77,[(83,9)]⟩,⟨83,[]⟩]]) (.colors [[⟨35,[]⟩,⟨56,[]⟩],[⟨40,[]⟩,⟨61,[]⟩,⟨77,[]⟩],[⟨83,[]⟩]])) (.split 1 (.split 72 (.colors [[⟨56,[]⟩],[⟨77,[(83,9)]⟩,⟨83,[]⟩]]) (.colors [[⟨35,[]⟩,⟨56,[]⟩],[⟨40,[]⟩,⟨61,[]⟩,⟨77,[]⟩],[⟨83,[]⟩]])) (.split 63 (.colors [[⟨40,[]⟩,⟨83,[]⟩],[⟨2,[]⟩,⟨72,[]⟩],[⟨56,[(77,29)]⟩,⟨77,[]⟩]]) (.split 67 (.colors [[⟨40,[]⟩,⟨83,[]⟩],[⟨2,[]⟩,⟨72,[]⟩],[⟨56,[(77,30)]⟩,⟨77,[]⟩]]) (.split 42 (.colors [[⟨2,[]⟩,⟨61,[]⟩],[⟨83,[]⟩],[⟨35,[(77,25)]⟩,⟨77,[]⟩]]) (.split 46 (.colors [[⟨2,[]⟩,⟨61,[]⟩],[⟨83,[]⟩],[⟨35,[(77,26)]⟩,⟨77,[]⟩]]) (.split 58 (.colors [[⟨83,[]⟩],[⟨2,[]⟩,⟨72,[]⟩],[⟨56,[(77,27)]⟩,⟨77,[]⟩]]) (.split 60 (.colors [[⟨83,[]⟩],[⟨2,[]⟩,⟨72,[]⟩],[⟨56,[(77,28)]⟩,⟨77,[]⟩]]) (.split 37 (.colors [[⟨2,[]⟩],[⟨83,[]⟩],[⟨35,[(77,23)]⟩,⟨77,[]⟩]]) (.split 39 (.colors [[⟨2,[]⟩],[⟨83,[]⟩],[⟨35,[(77,24)]⟩,⟨77,[]⟩]]) (.colors [[⟨35,[]⟩,⟨56,[]⟩],[⟨40,[]⟩,⟨61,[]⟩,⟨77,[]⟩],[⟨83,[]⟩],[⟨2,[]⟩,⟨72,[]⟩]]))))))))))) (.colors [[⟨0,[]⟩,⟨1,[]⟩,⟨4,[]⟩,⟨10,[]⟩,⟨37,[]⟩,⟨39,[]⟩,⟨42,[]⟩,⟨46,[]⟩,⟨50,[]⟩,⟨58,[]⟩,⟨60,[]⟩,⟨63,[]⟩,⟨67,[]⟩,⟨71,[]⟩,⟨78,[]⟩],[⟨21,[]⟩,⟨23,[]⟩,⟨26,[]⟩,⟨30,[]⟩,⟨36,[]⟩,⟨38,[]⟩,⟨40,[]⟩,⟨41,[]⟩,⟨43,[]⟩,⟨44,[]⟩,⟨45,[]⟩,⟨47,[]⟩,⟨48,[]⟩,⟨49,[]⟩,⟨52,[]⟩,⟨53,[]⟩,⟨54,[]⟩,⟨55,[]⟩,⟨57,[]⟩,⟨59,[]⟩,⟨62,[]⟩,⟨66,[]⟩,⟨73,[]⟩,⟨74,[]⟩,⟨75,[]⟩,⟨76,[]⟩,⟨77,[]⟩],[⟨61,[]⟩,⟨64,[]⟩,⟨65,[]⟩,⟨68,[]⟩,⟨69,[]⟩,⟨70,[]⟩,⟨83,[]⟩],[⟨22,[]⟩,⟨24,[]⟩,⟨27,[]⟩,⟨31,[]⟩,⟨35,[]⟩,⟨56,[]⟩],[⟨2,[]⟩,⟨3,[]⟩,⟨5,[]⟩,⟨6,[]⟩,⟨7,[]⟩,⟨8,[]⟩,⟨11,[]⟩,⟨12,[]⟩,⟨13,[]⟩,⟨14,[]⟩,⟨16,[]⟩,⟨17,[]⟩,⟨20,[]⟩,⟨72,[]⟩]]))

private theorem colorRun42 : Colors.verify R56.anchor R56.cuts colorTree42 6 0x0 0x87ffffff7fffccdf37dff = true :=
  by decide +kernel

private def colorTree43 : Colors.Tree :=
  (.split 33 colorTree41 colorTree42)

private theorem colorRun43 : Colors.verify R56.anchor R56.cuts colorTree43 6 0x0 0x87ffffff7fffecdf37dff = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun41,colorRun42⟩

private def colorTree44 : Colors.Tree :=
  (.split 32 colorTree40 colorTree43)

private theorem colorRun44 : Colors.verify R56.anchor R56.cuts colorTree44 6 0x0 0x87ffffff7ffffcdf37dff = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun40,colorRun43⟩

private def colorTree45 : Colors.Tree :=
  (.split 29 colorTree39 colorTree44)

private theorem colorRun45 : Colors.verify R56.anchor R56.cuts colorTree45 6 0x0 0x87ffffff7ffffedf37dff = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun39,colorRun44⟩

private def colorTree46 : Colors.Tree :=
  (.split 28 colorTree38 colorTree45)

private theorem colorRun46 : Colors.verify R56.anchor R56.cuts colorTree46 6 0x0 0x87ffffff7fffffdf37dff = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun38,colorRun45⟩

private def colorTree47 : Colors.Tree :=
  (.split 25 colorTree37 colorTree46)

private theorem colorRun47 : Colors.verify R56.anchor R56.cuts colorTree47 6 0x0 0x87ffffff7fffffff37dff = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun37,colorRun46⟩

private def colorTree48 : Colors.Tree :=
  (.split 51 colorTree36 colorTree47)

private theorem colorRun48 : Colors.verify R56.anchor R56.cuts colorTree48 6 0x0 0x87ffffffffffffff37dff = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun36,colorRun47⟩

private def colorTree49 : Colors.Tree :=
  (.split 79 colorTree35 colorTree48)

private theorem colorRun49 : Colors.verify R56.anchor R56.cuts colorTree49 6 0x0 0x8fffffffffffffff37dff = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun35,colorRun48⟩

private def colorTree50 : Colors.Tree :=
  (.split 80 colorTree34 colorTree49)

private theorem colorRun50 : Colors.verify R56.anchor R56.cuts colorTree50 6 0x0 0x9fffffffffffffff37dff = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun34,colorRun49⟩

private def colorTree51 : Colors.Tree :=
  (.split 81 colorTree33 colorTree50)

private theorem colorRun51 : Colors.verify R56.anchor R56.cuts colorTree51 6 0x0 0xbfffffffffffffff37dff = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun33,colorRun50⟩

private def colorTree52 : Colors.Tree :=
  (.split 82 colorTree20 colorTree51)

private theorem colorRun52 : Colors.verify R56.anchor R56.cuts colorTree52 6 0x0 0xffffffffffffffff37dff = true :=
  Bool.and_eq_true_iff.mpr ⟨colorRun20,colorRun51⟩

theorem colored56 : Solved db 9 6 Five.pool R56 :=
  of_colors inputs consistent colorRun52

#print axioms colored56
end ThreeProblems.FCSearch.Six
