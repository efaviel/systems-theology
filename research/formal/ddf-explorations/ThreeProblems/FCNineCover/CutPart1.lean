import FCNineCover.DoubleCutsCore
import FCNineCover.Ranges

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 131072
set_option maxHeartbeats 5000000

private theorem words13_0 : ((cutWords 13).toList.drop 0 |>.take 24).all (wordCheck 13) := by decide +kernel

private theorem words13_24 : ((cutWords 13).toList.drop 24 |>.take 24).all (wordCheck 13) := by decide +kernel

private theorem words13_48 : ((cutWords 13).toList.drop 48 |>.take 24).all (wordCheck 13) := by decide +kernel

private theorem words13_72 : ((cutWords 13).toList.drop 72 |>.take 24).all (wordCheck 13) := by decide +kernel

private theorem words13_96 : ((cutWords 13).toList.drop 96 |>.take 24).all (wordCheck 13) := by decide +kernel

private theorem words13_120 : ((cutWords 13).toList.drop 120 |>.take 15).all (wordCheck 13) := by decide +kernel

private theorem checked13 : ValidWords 13 :=
  (all_join (all_join words13_0 (all_join words13_24 words13_48)) (all_join words13_72 (all_join words13_96 words13_120)))

private theorem words14_0 : ((cutWords 14).toList.drop 0 |>.take 24).all (wordCheck 14) := by decide +kernel

private theorem words14_24 : ((cutWords 14).toList.drop 24 |>.take 24).all (wordCheck 14) := by decide +kernel

private theorem words14_48 : ((cutWords 14).toList.drop 48 |>.take 24).all (wordCheck 14) := by decide +kernel

private theorem words14_72 : ((cutWords 14).toList.drop 72 |>.take 24).all (wordCheck 14) := by decide +kernel

private theorem words14_96 : ((cutWords 14).toList.drop 96 |>.take 24).all (wordCheck 14) := by decide +kernel

private theorem words14_120 : ((cutWords 14).toList.drop 120 |>.take 24).all (wordCheck 14) := by decide +kernel

private theorem words14_144 : ((cutWords 14).toList.drop 144 |>.take 24).all (wordCheck 14) := by decide +kernel

private theorem words14_168 : ((cutWords 14).toList.drop 168 |>.take 24).all (wordCheck 14) := by decide +kernel

private theorem words14_192 : ((cutWords 14).toList.drop 192 |>.take 24).all (wordCheck 14) := by decide +kernel

private theorem words14_216 : ((cutWords 14).toList.drop 216 |>.take 24).all (wordCheck 14) := by decide +kernel

private theorem words14_240 : ((cutWords 14).toList.drop 240 |>.take 24).all (wordCheck 14) := by decide +kernel

private theorem words14_264 : ((cutWords 14).toList.drop 264 |>.take 24).all (wordCheck 14) := by decide +kernel

private theorem words14_288 : ((cutWords 14).toList.drop 288 |>.take 17).all (wordCheck 14) := by decide +kernel

private theorem checked14 : ValidWords 14 :=
  (all_join (all_join (all_join words14_0 (all_join words14_24 words14_48)) (all_join words14_72 (all_join words14_96 words14_120))) (all_join (all_join words14_144 (all_join words14_168 words14_192)) (all_join (all_join words14_216 words14_240) (all_join words14_264 words14_288))))

private theorem words15_0 : ((cutWords 15).toList.drop 0 |>.take 24).all (wordCheck 15) := by decide +kernel

private theorem words15_24 : ((cutWords 15).toList.drop 24 |>.take 24).all (wordCheck 15) := by decide +kernel

private theorem words15_48 : ((cutWords 15).toList.drop 48 |>.take 24).all (wordCheck 15) := by decide +kernel

private theorem words15_72 : ((cutWords 15).toList.drop 72 |>.take 24).all (wordCheck 15) := by decide +kernel

private theorem words15_96 : ((cutWords 15).toList.drop 96 |>.take 24).all (wordCheck 15) := by decide +kernel

private theorem words15_120 : ((cutWords 15).toList.drop 120 |>.take 15).all (wordCheck 15) := by decide +kernel

private theorem checked15 : ValidWords 15 :=
  (all_join (all_join words15_0 (all_join words15_24 words15_48)) (all_join words15_72 (all_join words15_96 words15_120)))

private theorem words16_0 : ((cutWords 16).toList.drop 0 |>.take 24).all (wordCheck 16) := by decide +kernel

private theorem words16_24 : ((cutWords 16).toList.drop 24 |>.take 24).all (wordCheck 16) := by decide +kernel

private theorem words16_48 : ((cutWords 16).toList.drop 48 |>.take 24).all (wordCheck 16) := by decide +kernel

private theorem words16_72 : ((cutWords 16).toList.drop 72 |>.take 24).all (wordCheck 16) := by decide +kernel

private theorem words16_96 : ((cutWords 16).toList.drop 96 |>.take 24).all (wordCheck 16) := by decide +kernel

private theorem words16_120 : ((cutWords 16).toList.drop 120 |>.take 24).all (wordCheck 16) := by decide +kernel

private theorem words16_144 : ((cutWords 16).toList.drop 144 |>.take 24).all (wordCheck 16) := by decide +kernel

private theorem words16_168 : ((cutWords 16).toList.drop 168 |>.take 24).all (wordCheck 16) := by decide +kernel

private theorem words16_192 : ((cutWords 16).toList.drop 192 |>.take 24).all (wordCheck 16) := by decide +kernel

private theorem words16_216 : ((cutWords 16).toList.drop 216 |>.take 24).all (wordCheck 16) := by decide +kernel

private theorem words16_240 : ((cutWords 16).toList.drop 240 |>.take 24).all (wordCheck 16) := by decide +kernel

private theorem words16_264 : ((cutWords 16).toList.drop 264 |>.take 24).all (wordCheck 16) := by decide +kernel

private theorem words16_288 : ((cutWords 16).toList.drop 288 |>.take 17).all (wordCheck 16) := by decide +kernel

private theorem checked16 : ValidWords 16 :=
  (all_join (all_join (all_join words16_0 (all_join words16_24 words16_48)) (all_join words16_72 (all_join words16_96 words16_120))) (all_join (all_join words16_144 (all_join words16_168 words16_192)) (all_join (all_join words16_216 words16_240) (all_join words16_264 words16_288))))

private theorem words21_0 : ((cutWords 21).toList.drop 0 |>.take 1).all (wordCheck 21) := by decide +kernel

private theorem checked21 : ValidWords 21 :=
  words21_0

private theorem words22_0 : ((cutWords 22).toList.drop 0 |>.take 2).all (wordCheck 22) := by decide +kernel

private theorem checked22 : ValidWords 22 :=
  words22_0

private theorem words23_0 : ((cutWords 23).toList.drop 0 |>.take 2).all (wordCheck 23) := by decide +kernel

private theorem checked23 : ValidWords 23 :=
  words23_0

private theorem words25_0 : ((cutWords 25).toList.drop 0 |>.take 1).all (wordCheck 25) := by decide +kernel

private theorem checked25 : ValidWords 25 :=
  words25_0

private theorem words26_0 : ((cutWords 26).toList.drop 0 |>.take 3).all (wordCheck 26) := by decide +kernel

private theorem checked26 : ValidWords 26 :=
  words26_0

private theorem words27_0 : ((cutWords 27).toList.drop 0 |>.take 7).all (wordCheck 27) := by decide +kernel

private theorem checked27 : ValidWords 27 :=
  words27_0

private theorem words45_0 : ((cutWords 45).toList.drop 0 |>.take 3).all (wordCheck 45) := by decide +kernel

private theorem checked45 : ValidWords 45 :=
  words45_0

private theorem words46_0 : ((cutWords 46).toList.drop 0 |>.take 7).all (wordCheck 46) := by decide +kernel

private theorem checked46 : ValidWords 46 :=
  words46_0

private theorem words64_0 : ((cutWords 64).toList.drop 0 |>.take 1).all (wordCheck 64) := by decide +kernel

private theorem checked64 : ValidWords 64 :=
  words64_0

private theorem words65_0 : ((cutWords 65).toList.drop 0 |>.take 3).all (wordCheck 65) := by decide +kernel

private theorem checked65 : ValidWords 65 :=
  words65_0

private theorem words69_0 : ((cutWords 69).toList.drop 0 |>.take 5).all (wordCheck 69) := by decide +kernel

private theorem checked69 : ValidWords 69 :=
  words69_0

private theorem words70_0 : ((cutWords 70).toList.drop 0 |>.take 15).all (wordCheck 70) := by decide +kernel

private theorem checked70 : ValidWords 70 :=
  words70_0

private theorem words71_0 : ((cutWords 71).toList.drop 0 |>.take 5).all (wordCheck 71) := by decide +kernel

private theorem checked71 : ValidWords 71 :=
  words71_0

private theorem words74_0 : ((cutWords 74).toList.drop 0 |>.take 1).all (wordCheck 74) := by decide +kernel

private theorem checked74 : ValidWords 74 :=
  words74_0

private theorem words232_0 : ((cutWords 232).toList.drop 0 |>.take 1).all (wordCheck 232) := by decide +kernel

private theorem checked232 : ValidWords 232 :=
  words232_0

private theorem words233_0 : ((cutWords 233).toList.drop 0 |>.take 2).all (wordCheck 233) := by decide +kernel

private theorem checked233 : ValidWords 233 :=
  words233_0

private theorem words289_0 : ((cutWords 289).toList.drop 0 |>.take 24).all (wordCheck 289) := by decide +kernel

private theorem words289_24 : ((cutWords 289).toList.drop 24 |>.take 1).all (wordCheck 289) := by decide +kernel

private theorem checked289 : ValidWords 289 :=
  (all_join words289_0 words289_24)

private theorem words290_0 : ((cutWords 290).toList.drop 0 |>.take 1).all (wordCheck 290) := by decide +kernel

private theorem checked290 : ValidWords 290 :=
  words290_0

theorem cutPart1 : AllOn ValidWords [13,14,15,16,21,22,23,25,26,27,45,46,64,65,69,70,71,74,232,233,289,290] :=
  (((((AllOn.one checked13).join (AllOn.one checked14)).join ((AllOn.one checked15).join ((AllOn.one checked16).join (AllOn.one checked21)))).join (((AllOn.one checked22).join ((AllOn.one checked23).join (AllOn.one checked25))).join ((AllOn.one checked26).join ((AllOn.one checked27).join (AllOn.one checked45))))).join ((((AllOn.one checked46).join (AllOn.one checked64)).join ((AllOn.one checked65).join ((AllOn.one checked69).join (AllOn.one checked70)))).join (((AllOn.one checked71).join ((AllOn.one checked74).join (AllOn.one checked232))).join ((AllOn.one checked233).join ((AllOn.one checked289).join (AllOn.one checked290))))))

end ThreeProblems.FCNineCover.Double
