import FCNineCover.DoubleCutsCore
import FCNineCover.Ranges

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 131072
set_option maxHeartbeats 5000000

private theorem words789_0 : ((cutWords 789).toList.drop 0 |>.take 12).all (wordCheck 789) := by decide +kernel

private theorem checked789 : ValidWords 789 :=
  words789_0

private theorem words790_0 : ((cutWords 790).toList.drop 0 |>.take 5).all (wordCheck 790) := by decide +kernel

private theorem checked790 : ValidWords 790 :=
  words790_0

private theorem words793_0 : ((cutWords 793).toList.drop 0 |>.take 5).all (wordCheck 793) := by decide +kernel

private theorem checked793 : ValidWords 793 :=
  words793_0

private theorem words905_0 : ((cutWords 905).toList.drop 0 |>.take 1).all (wordCheck 905) := by decide +kernel

private theorem checked905 : ValidWords 905 :=
  words905_0

private theorem words1035_0 : ((cutWords 1035).toList.drop 0 |>.take 1).all (wordCheck 1035) := by decide +kernel

private theorem checked1035 : ValidWords 1035 :=
  words1035_0

private theorem words1036_0 : ((cutWords 1036).toList.drop 0 |>.take 2).all (wordCheck 1036) := by decide +kernel

private theorem checked1036 : ValidWords 1036 :=
  words1036_0

private theorem words1042_0 : ((cutWords 1042).toList.drop 0 |>.take 1).all (wordCheck 1042) := by decide +kernel

private theorem checked1042 : ValidWords 1042 :=
  words1042_0

private theorem words1043_0 : ((cutWords 1043).toList.drop 0 |>.take 2).all (wordCheck 1043) := by decide +kernel

private theorem checked1043 : ValidWords 1043 :=
  words1043_0

private theorem words1044_0 : ((cutWords 1044).toList.drop 0 |>.take 1).all (wordCheck 1044) := by decide +kernel

private theorem checked1044 : ValidWords 1044 :=
  words1044_0

private theorem words1045_0 : ((cutWords 1045).toList.drop 0 |>.take 2).all (wordCheck 1045) := by decide +kernel

private theorem checked1045 : ValidWords 1045 :=
  words1045_0

private theorem words1133_0 : ((cutWords 1133).toList.drop 0 |>.take 2).all (wordCheck 1133) := by decide +kernel

private theorem checked1133 : ValidWords 1133 :=
  words1133_0

private theorem words1136_0 : ((cutWords 1136).toList.drop 0 |>.take 6).all (wordCheck 1136) := by decide +kernel

private theorem checked1136 : ValidWords 1136 :=
  words1136_0

private theorem words1165_0 : ((cutWords 1165).toList.drop 0 |>.take 24).all (wordCheck 1165) := by decide +kernel

private theorem words1165_24 : ((cutWords 1165).toList.drop 24 |>.take 3).all (wordCheck 1165) := by decide +kernel

private theorem checked1165 : ValidWords 1165 :=
  (all_join words1165_0 words1165_24)

theorem cutPart8 : AllOn ValidWords [789,790,793,905,1035,1036,1042,1043,1044,1045,1133,1136,1165] :=
  ((((AllOn.one checked789).join ((AllOn.one checked790).join (AllOn.one checked793))).join ((AllOn.one checked905).join ((AllOn.one checked1035).join (AllOn.one checked1036)))).join (((AllOn.one checked1042).join ((AllOn.one checked1043).join (AllOn.one checked1044))).join (((AllOn.one checked1045).join (AllOn.one checked1133)).join ((AllOn.one checked1136).join (AllOn.one checked1165)))))

end ThreeProblems.FCNineCover.Double
