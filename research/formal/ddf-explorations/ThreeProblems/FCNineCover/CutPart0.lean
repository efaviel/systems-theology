import FCNineCover.DoubleCutsCore
import FCNineCover.Ranges

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 131072
set_option maxHeartbeats 5000000

private theorem words0_0 : ((cutWords 0).toList.drop 0 |>.take 24).all (wordCheck 0) := by decide +kernel

private theorem words0_24 : ((cutWords 0).toList.drop 24 |>.take 1).all (wordCheck 0) := by decide +kernel

private theorem checked0 : ValidWords 0 :=
  (all_join words0_0 words0_24)

private theorem words4_0 : ((cutWords 4).toList.drop 0 |>.take 24).all (wordCheck 4) := by decide +kernel

private theorem words4_24 : ((cutWords 4).toList.drop 24 |>.take 1).all (wordCheck 4) := by decide +kernel

private theorem checked4 : ValidWords 4 :=
  (all_join words4_0 words4_24)

private theorem words5_0 : ((cutWords 5).toList.drop 0 |>.take 24).all (wordCheck 5) := by decide +kernel

private theorem words5_24 : ((cutWords 5).toList.drop 24 |>.take 24).all (wordCheck 5) := by decide +kernel

private theorem words5_48 : ((cutWords 5).toList.drop 48 |>.take 17).all (wordCheck 5) := by decide +kernel

private theorem checked5 : ValidWords 5 :=
  (all_join words5_0 (all_join words5_24 words5_48))

private theorem words6_0 : ((cutWords 6).toList.drop 0 |>.take 24).all (wordCheck 6) := by decide +kernel

private theorem words6_24 : ((cutWords 6).toList.drop 24 |>.take 24).all (wordCheck 6) := by decide +kernel

private theorem words6_48 : ((cutWords 6).toList.drop 48 |>.take 24).all (wordCheck 6) := by decide +kernel

private theorem words6_72 : ((cutWords 6).toList.drop 72 |>.take 24).all (wordCheck 6) := by decide +kernel

private theorem words6_96 : ((cutWords 6).toList.drop 96 |>.take 24).all (wordCheck 6) := by decide +kernel

private theorem words6_120 : ((cutWords 6).toList.drop 120 |>.take 24).all (wordCheck 6) := by decide +kernel

private theorem words6_144 : ((cutWords 6).toList.drop 144 |>.take 24).all (wordCheck 6) := by decide +kernel

private theorem words6_168 : ((cutWords 6).toList.drop 168 |>.take 24).all (wordCheck 6) := by decide +kernel

private theorem words6_192 : ((cutWords 6).toList.drop 192 |>.take 24).all (wordCheck 6) := by decide +kernel

private theorem words6_216 : ((cutWords 6).toList.drop 216 |>.take 24).all (wordCheck 6) := by decide +kernel

private theorem words6_240 : ((cutWords 6).toList.drop 240 |>.take 5).all (wordCheck 6) := by decide +kernel

private theorem checked6 : ValidWords 6 :=
  (all_join (all_join (all_join words6_0 words6_24) (all_join words6_48 (all_join words6_72 words6_96))) (all_join (all_join words6_120 (all_join words6_144 words6_168)) (all_join words6_192 (all_join words6_216 words6_240))))

private theorem words7_0 : ((cutWords 7).toList.drop 0 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_24 : ((cutWords 7).toList.drop 24 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_48 : ((cutWords 7).toList.drop 48 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_72 : ((cutWords 7).toList.drop 72 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_96 : ((cutWords 7).toList.drop 96 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_120 : ((cutWords 7).toList.drop 120 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_144 : ((cutWords 7).toList.drop 144 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_168 : ((cutWords 7).toList.drop 168 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_192 : ((cutWords 7).toList.drop 192 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_216 : ((cutWords 7).toList.drop 216 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_240 : ((cutWords 7).toList.drop 240 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_264 : ((cutWords 7).toList.drop 264 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_288 : ((cutWords 7).toList.drop 288 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_312 : ((cutWords 7).toList.drop 312 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_336 : ((cutWords 7).toList.drop 336 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_360 : ((cutWords 7).toList.drop 360 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_384 : ((cutWords 7).toList.drop 384 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_408 : ((cutWords 7).toList.drop 408 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_432 : ((cutWords 7).toList.drop 432 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_456 : ((cutWords 7).toList.drop 456 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_480 : ((cutWords 7).toList.drop 480 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_504 : ((cutWords 7).toList.drop 504 |>.take 24).all (wordCheck 7) := by decide +kernel

private theorem words7_528 : ((cutWords 7).toList.drop 528 |>.take 12).all (wordCheck 7) := by decide +kernel

private theorem checked7 : ValidWords 7 :=
  (all_join (all_join (all_join (all_join words7_0 words7_24) (all_join words7_48 (all_join words7_72 words7_96))) (all_join (all_join words7_120 (all_join words7_144 words7_168)) (all_join words7_192 (all_join words7_216 words7_240)))) (all_join (all_join (all_join words7_264 (all_join words7_288 words7_312)) (all_join words7_336 (all_join words7_360 words7_384))) (all_join (all_join words7_408 (all_join words7_432 words7_456)) (all_join words7_480 (all_join words7_504 words7_528)))))

private theorem words8_0 : ((cutWords 8).toList.drop 0 |>.take 24).all (wordCheck 8) := by decide +kernel

private theorem words8_24 : ((cutWords 8).toList.drop 24 |>.take 1).all (wordCheck 8) := by decide +kernel

private theorem checked8 : ValidWords 8 :=
  (all_join words8_0 words8_24)

private theorem words9_0 : ((cutWords 9).toList.drop 0 |>.take 1).all (wordCheck 9) := by decide +kernel

private theorem checked9 : ValidWords 9 :=
  words9_0

private theorem words10_0 : ((cutWords 10).toList.drop 0 |>.take 2).all (wordCheck 10) := by decide +kernel

private theorem checked10 : ValidWords 10 :=
  words10_0

private theorem words11_0 : ((cutWords 11).toList.drop 0 |>.take 4).all (wordCheck 11) := by decide +kernel

private theorem checked11 : ValidWords 11 :=
  words11_0

private theorem words12_0 : ((cutWords 12).toList.drop 0 |>.take 9).all (wordCheck 12) := by decide +kernel

private theorem checked12 : ValidWords 12 :=
  words12_0

theorem cutPart0 : AllOn ValidWords [0,4,5,6,7,8,9,10,11,12] :=
  ((((AllOn.one checked0).join (AllOn.one checked4)).join ((AllOn.one checked5).join ((AllOn.one checked6).join (AllOn.one checked7)))).join (((AllOn.one checked8).join (AllOn.one checked9)).join ((AllOn.one checked10).join ((AllOn.one checked11).join (AllOn.one checked12)))))

end ThreeProblems.FCNineCover.Double
