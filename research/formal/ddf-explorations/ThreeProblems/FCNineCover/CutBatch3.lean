import FCNineCover.FastLeaf
import FCNineCover.Ranges

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 131072
set_option maxHeartbeats 5000000

private theorem words3200_0 : ((cutWords 3200).toList.drop 0 |>.take 24).all (wordCheck 3200) := words_of_fast (by decide +kernel)

private theorem words3200_24 : ((cutWords 3200).toList.drop 24 |>.take 24).all (wordCheck 3200) := words_of_fast (by decide +kernel)

private theorem words3200_48 : ((cutWords 3200).toList.drop 48 |>.take 15).all (wordCheck 3200) := words_of_fast (by decide +kernel)

private theorem checked3200 : ValidWords 3200 :=
  (all_join words3200_0 (all_join words3200_24 words3200_48))

private theorem words3203_0 : ((cutWords 3203).toList.drop 0 |>.take 24).all (wordCheck 3203) := words_of_fast (by decide +kernel)

private theorem words3203_24 : ((cutWords 3203).toList.drop 24 |>.take 24).all (wordCheck 3203) := words_of_fast (by decide +kernel)

private theorem words3203_48 : ((cutWords 3203).toList.drop 48 |>.take 15).all (wordCheck 3203) := words_of_fast (by decide +kernel)

private theorem checked3203 : ValidWords 3203 :=
  (all_join words3203_0 (all_join words3203_24 words3203_48))

private theorem words3204_0 : ((cutWords 3204).toList.drop 0 |>.take 24).all (wordCheck 3204) := words_of_fast (by decide +kernel)

private theorem words3204_24 : ((cutWords 3204).toList.drop 24 |>.take 24).all (wordCheck 3204) := words_of_fast (by decide +kernel)

private theorem words3204_48 : ((cutWords 3204).toList.drop 48 |>.take 15).all (wordCheck 3204) := words_of_fast (by decide +kernel)

private theorem checked3204 : ValidWords 3204 :=
  (all_join words3204_0 (all_join words3204_24 words3204_48))

private theorem words3234_0 : ((cutWords 3234).toList.drop 0 |>.take 1).all (wordCheck 3234) := words_of_fast (by decide +kernel)

private theorem checked3234 : ValidWords 3234 :=
  words3234_0

private theorem words3235_0 : ((cutWords 3235).toList.drop 0 |>.take 2).all (wordCheck 3235) := words_of_fast (by decide +kernel)

private theorem checked3235 : ValidWords 3235 :=
  words3235_0

private theorem words3236_0 : ((cutWords 3236).toList.drop 0 |>.take 1).all (wordCheck 3236) := words_of_fast (by decide +kernel)

private theorem checked3236 : ValidWords 3236 :=
  words3236_0

private theorem words3237_0 : ((cutWords 3237).toList.drop 0 |>.take 2).all (wordCheck 3237) := words_of_fast (by decide +kernel)

private theorem checked3237 : ValidWords 3237 :=
  words3237_0

private theorem words3238_0 : ((cutWords 3238).toList.drop 0 |>.take 2).all (wordCheck 3238) := words_of_fast (by decide +kernel)

private theorem checked3238 : ValidWords 3238 :=
  words3238_0

private theorem words3239_0 : ((cutWords 3239).toList.drop 0 |>.take 2).all (wordCheck 3239) := words_of_fast (by decide +kernel)

private theorem checked3239 : ValidWords 3239 :=
  words3239_0

private theorem words3240_0 : ((cutWords 3240).toList.drop 0 |>.take 2).all (wordCheck 3240) := words_of_fast (by decide +kernel)

private theorem checked3240 : ValidWords 3240 :=
  words3240_0

private theorem words3257_0 : ((cutWords 3257).toList.drop 0 |>.take 1).all (wordCheck 3257) := words_of_fast (by decide +kernel)

private theorem checked3257 : ValidWords 3257 :=
  words3257_0

private theorem words3260_0 : ((cutWords 3260).toList.drop 0 |>.take 1).all (wordCheck 3260) := words_of_fast (by decide +kernel)

private theorem checked3260 : ValidWords 3260 :=
  words3260_0

private theorem words3261_0 : ((cutWords 3261).toList.drop 0 |>.take 2).all (wordCheck 3261) := words_of_fast (by decide +kernel)

private theorem checked3261 : ValidWords 3261 :=
  words3261_0

private theorem words3262_0 : ((cutWords 3262).toList.drop 0 |>.take 2).all (wordCheck 3262) := words_of_fast (by decide +kernel)

private theorem checked3262 : ValidWords 3262 :=
  words3262_0

private theorem words3264_0 : ((cutWords 3264).toList.drop 0 |>.take 2).all (wordCheck 3264) := words_of_fast (by decide +kernel)

private theorem checked3264 : ValidWords 3264 :=
  words3264_0

private theorem words3266_0 : ((cutWords 3266).toList.drop 0 |>.take 2).all (wordCheck 3266) := words_of_fast (by decide +kernel)

private theorem checked3266 : ValidWords 3266 :=
  words3266_0

private theorem words3268_0 : ((cutWords 3268).toList.drop 0 |>.take 9).all (wordCheck 3268) := words_of_fast (by decide +kernel)

private theorem checked3268 : ValidWords 3268 :=
  words3268_0

private theorem words3270_0 : ((cutWords 3270).toList.drop 0 |>.take 9).all (wordCheck 3270) := words_of_fast (by decide +kernel)

private theorem checked3270 : ValidWords 3270 :=
  words3270_0

private theorem words3285_0 : ((cutWords 3285).toList.drop 0 |>.take 24).all (wordCheck 3285) := words_of_fast (by decide +kernel)

private theorem words3285_24 : ((cutWords 3285).toList.drop 24 |>.take 1).all (wordCheck 3285) := words_of_fast (by decide +kernel)

private theorem checked3285 : ValidWords 3285 :=
  (all_join words3285_0 words3285_24)

private theorem words3286_0 : ((cutWords 3286).toList.drop 0 |>.take 24).all (wordCheck 3286) := words_of_fast (by decide +kernel)

private theorem words3286_24 : ((cutWords 3286).toList.drop 24 |>.take 1).all (wordCheck 3286) := words_of_fast (by decide +kernel)

private theorem checked3286 : ValidWords 3286 :=
  (all_join words3286_0 words3286_24)

private theorem words3287_0 : ((cutWords 3287).toList.drop 0 |>.take 24).all (wordCheck 3287) := words_of_fast (by decide +kernel)

private theorem words3287_24 : ((cutWords 3287).toList.drop 24 |>.take 24).all (wordCheck 3287) := words_of_fast (by decide +kernel)

private theorem words3287_48 : ((cutWords 3287).toList.drop 48 |>.take 12).all (wordCheck 3287) := words_of_fast (by decide +kernel)

private theorem checked3287 : ValidWords 3287 :=
  (all_join words3287_0 (all_join words3287_24 words3287_48))

private theorem words3306_0 : ((cutWords 3306).toList.drop 0 |>.take 24).all (wordCheck 3306) := words_of_fast (by decide +kernel)

private theorem words3306_24 : ((cutWords 3306).toList.drop 24 |>.take 1).all (wordCheck 3306) := words_of_fast (by decide +kernel)

private theorem checked3306 : ValidWords 3306 :=
  (all_join words3306_0 words3306_24)

private theorem words3307_0 : ((cutWords 3307).toList.drop 0 |>.take 24).all (wordCheck 3307) := words_of_fast (by decide +kernel)

private theorem words3307_24 : ((cutWords 3307).toList.drop 24 |>.take 24).all (wordCheck 3307) := words_of_fast (by decide +kernel)

private theorem words3307_48 : ((cutWords 3307).toList.drop 48 |>.take 12).all (wordCheck 3307) := words_of_fast (by decide +kernel)

private theorem checked3307 : ValidWords 3307 :=
  (all_join words3307_0 (all_join words3307_24 words3307_48))

private theorem words3312_0 : ((cutWords 3312).toList.drop 0 |>.take 24).all (wordCheck 3312) := words_of_fast (by decide +kernel)

private theorem words3312_24 : ((cutWords 3312).toList.drop 24 |>.take 1).all (wordCheck 3312) := words_of_fast (by decide +kernel)

private theorem checked3312 : ValidWords 3312 :=
  (all_join words3312_0 words3312_24)

private theorem words5149_0 : ((cutWords 5149).toList.drop 0 |>.take 24).all (wordCheck 5149) := words_of_fast (by decide +kernel)

private theorem words5149_24 : ((cutWords 5149).toList.drop 24 |>.take 24).all (wordCheck 5149) := words_of_fast (by decide +kernel)

private theorem words5149_48 : ((cutWords 5149).toList.drop 48 |>.take 15).all (wordCheck 5149) := words_of_fast (by decide +kernel)

private theorem checked5149 : ValidWords 5149 :=
  (all_join words5149_0 (all_join words5149_24 words5149_48))

private theorem words5156_0 : ((cutWords 5156).toList.drop 0 |>.take 11).all (wordCheck 5156) := words_of_fast (by decide +kernel)

private theorem checked5156 : ValidWords 5156 :=
  words5156_0

private theorem words5157_0 : ((cutWords 5157).toList.drop 0 |>.take 24).all (wordCheck 5157) := words_of_fast (by decide +kernel)

private theorem words5157_24 : ((cutWords 5157).toList.drop 24 |>.take 3).all (wordCheck 5157) := words_of_fast (by decide +kernel)

private theorem checked5157 : ValidWords 5157 :=
  (all_join words5157_0 words5157_24)

private theorem words5158_0 : ((cutWords 5158).toList.drop 0 |>.take 24).all (wordCheck 5158) := words_of_fast (by decide +kernel)

private theorem words5158_24 : ((cutWords 5158).toList.drop 24 |>.take 9).all (wordCheck 5158) := words_of_fast (by decide +kernel)

private theorem checked5158 : ValidWords 5158 :=
  (all_join words5158_0 words5158_24)

private theorem words5159_0 : ((cutWords 5159).toList.drop 0 |>.take 24).all (wordCheck 5159) := words_of_fast (by decide +kernel)

private theorem words5159_24 : ((cutWords 5159).toList.drop 24 |>.take 24).all (wordCheck 5159) := words_of_fast (by decide +kernel)

private theorem words5159_48 : ((cutWords 5159).toList.drop 48 |>.take 15).all (wordCheck 5159) := words_of_fast (by decide +kernel)

private theorem checked5159 : ValidWords 5159 :=
  (all_join words5159_0 (all_join words5159_24 words5159_48))

private theorem words5160_0 : ((cutWords 5160).toList.drop 0 |>.take 11).all (wordCheck 5160) := words_of_fast (by decide +kernel)

private theorem checked5160 : ValidWords 5160 :=
  words5160_0

private theorem words5192_0 : ((cutWords 5192).toList.drop 0 |>.take 1).all (wordCheck 5192) := words_of_fast (by decide +kernel)

private theorem checked5192 : ValidWords 5192 :=
  words5192_0

private theorem words5194_0 : ((cutWords 5194).toList.drop 0 |>.take 2).all (wordCheck 5194) := words_of_fast (by decide +kernel)

private theorem checked5194 : ValidWords 5194 :=
  words5194_0

private theorem words5196_0 : ((cutWords 5196).toList.drop 0 |>.take 1).all (wordCheck 5196) := words_of_fast (by decide +kernel)

private theorem checked5196 : ValidWords 5196 :=
  words5196_0

private theorem words5197_0 : ((cutWords 5197).toList.drop 0 |>.take 2).all (wordCheck 5197) := words_of_fast (by decide +kernel)

private theorem checked5197 : ValidWords 5197 :=
  words5197_0

private theorem words5218_0 : ((cutWords 5218).toList.drop 0 |>.take 1).all (wordCheck 5218) := words_of_fast (by decide +kernel)

private theorem checked5218 : ValidWords 5218 :=
  words5218_0

private theorem words5219_0 : ((cutWords 5219).toList.drop 0 |>.take 2).all (wordCheck 5219) := words_of_fast (by decide +kernel)

private theorem checked5219 : ValidWords 5219 :=
  words5219_0

private theorem words5222_0 : ((cutWords 5222).toList.drop 0 |>.take 1).all (wordCheck 5222) := words_of_fast (by decide +kernel)

private theorem checked5222 : ValidWords 5222 :=
  words5222_0

private theorem words5223_0 : ((cutWords 5223).toList.drop 0 |>.take 6).all (wordCheck 5223) := words_of_fast (by decide +kernel)

private theorem checked5223 : ValidWords 5223 :=
  words5223_0

private theorem words5226_0 : ((cutWords 5226).toList.drop 0 |>.take 4).all (wordCheck 5226) := words_of_fast (by decide +kernel)

private theorem checked5226 : ValidWords 5226 :=
  words5226_0

private theorem words5227_0 : ((cutWords 5227).toList.drop 0 |>.take 24).all (wordCheck 5227) := words_of_fast (by decide +kernel)

private theorem words5227_24 : ((cutWords 5227).toList.drop 24 |>.take 1).all (wordCheck 5227) := words_of_fast (by decide +kernel)

private theorem checked5227 : ValidWords 5227 :=
  (all_join words5227_0 words5227_24)

private theorem words5242_0 : ((cutWords 5242).toList.drop 0 |>.take 2).all (wordCheck 5242) := words_of_fast (by decide +kernel)

private theorem checked5242 : ValidWords 5242 :=
  words5242_0

private theorem words5243_0 : ((cutWords 5243).toList.drop 0 |>.take 9).all (wordCheck 5243) := words_of_fast (by decide +kernel)

private theorem checked5243 : ValidWords 5243 :=
  words5243_0

private theorem words5244_0 : ((cutWords 5244).toList.drop 0 |>.take 24).all (wordCheck 5244) := words_of_fast (by decide +kernel)

private theorem words5244_24 : ((cutWords 5244).toList.drop 24 |>.take 1).all (wordCheck 5244) := words_of_fast (by decide +kernel)

private theorem checked5244 : ValidWords 5244 :=
  (all_join words5244_0 words5244_24)

private theorem words5263_0 : ((cutWords 5263).toList.drop 0 |>.take 24).all (wordCheck 5263) := words_of_fast (by decide +kernel)

private theorem words5263_24 : ((cutWords 5263).toList.drop 24 |>.take 1).all (wordCheck 5263) := words_of_fast (by decide +kernel)

private theorem checked5263 : ValidWords 5263 :=
  (all_join words5263_0 words5263_24)

private theorem words5267_0 : ((cutWords 5267).toList.drop 0 |>.take 2).all (wordCheck 5267) := words_of_fast (by decide +kernel)

private theorem checked5267 : ValidWords 5267 :=
  words5267_0

private theorem words5268_0 : ((cutWords 5268).toList.drop 0 |>.take 9).all (wordCheck 5268) := words_of_fast (by decide +kernel)

private theorem checked5268 : ValidWords 5268 :=
  words5268_0

private theorem words5347_0 : ((cutWords 5347).toList.drop 0 |>.take 1).all (wordCheck 5347) := words_of_fast (by decide +kernel)

private theorem checked5347 : ValidWords 5347 :=
  words5347_0

private theorem words5349_0 : ((cutWords 5349).toList.drop 0 |>.take 1).all (wordCheck 5349) := words_of_fast (by decide +kernel)

private theorem checked5349 : ValidWords 5349 :=
  words5349_0

private theorem words5350_0 : ((cutWords 5350).toList.drop 0 |>.take 1).all (wordCheck 5350) := words_of_fast (by decide +kernel)

private theorem checked5350 : ValidWords 5350 :=
  words5350_0

private theorem words5351_0 : ((cutWords 5351).toList.drop 0 |>.take 1).all (wordCheck 5351) := words_of_fast (by decide +kernel)

private theorem checked5351 : ValidWords 5351 :=
  words5351_0

private theorem words5352_0 : ((cutWords 5352).toList.drop 0 |>.take 3).all (wordCheck 5352) := words_of_fast (by decide +kernel)

private theorem checked5352 : ValidWords 5352 :=
  words5352_0

private theorem words5357_0 : ((cutWords 5357).toList.drop 0 |>.take 1).all (wordCheck 5357) := words_of_fast (by decide +kernel)

private theorem checked5357 : ValidWords 5357 :=
  words5357_0

private theorem words5358_0 : ((cutWords 5358).toList.drop 0 |>.take 1).all (wordCheck 5358) := words_of_fast (by decide +kernel)

private theorem checked5358 : ValidWords 5358 :=
  words5358_0

private theorem words5359_0 : ((cutWords 5359).toList.drop 0 |>.take 3).all (wordCheck 5359) := words_of_fast (by decide +kernel)

private theorem checked5359 : ValidWords 5359 :=
  words5359_0

private theorem words5361_0 : ((cutWords 5361).toList.drop 0 |>.take 1).all (wordCheck 5361) := words_of_fast (by decide +kernel)

private theorem checked5361 : ValidWords 5361 :=
  words5361_0

private theorem words5363_0 : ((cutWords 5363).toList.drop 0 |>.take 1).all (wordCheck 5363) := words_of_fast (by decide +kernel)

private theorem checked5363 : ValidWords 5363 :=
  words5363_0

private theorem words5364_0 : ((cutWords 5364).toList.drop 0 |>.take 5).all (wordCheck 5364) := words_of_fast (by decide +kernel)

private theorem checked5364 : ValidWords 5364 :=
  words5364_0

private theorem words5365_0 : ((cutWords 5365).toList.drop 0 |>.take 5).all (wordCheck 5365) := words_of_fast (by decide +kernel)

private theorem checked5365 : ValidWords 5365 :=
  words5365_0

private theorem words5366_0 : ((cutWords 5366).toList.drop 0 |>.take 15).all (wordCheck 5366) := words_of_fast (by decide +kernel)

private theorem checked5366 : ValidWords 5366 :=
  words5366_0

private theorem words5372_0 : ((cutWords 5372).toList.drop 0 |>.take 1).all (wordCheck 5372) := words_of_fast (by decide +kernel)

private theorem checked5372 : ValidWords 5372 :=
  words5372_0

private theorem words5388_0 : ((cutWords 5388).toList.drop 0 |>.take 15).all (wordCheck 5388) := words_of_fast (by decide +kernel)

private theorem checked5388 : ValidWords 5388 :=
  words5388_0

private theorem words5432_0 : ((cutWords 5432).toList.drop 0 |>.take 7).all (wordCheck 5432) := words_of_fast (by decide +kernel)

private theorem checked5432 : ValidWords 5432 :=
  words5432_0

private theorem words5433_0 : ((cutWords 5433).toList.drop 0 |>.take 21).all (wordCheck 5433) := words_of_fast (by decide +kernel)

private theorem checked5433 : ValidWords 5433 :=
  words5433_0

private theorem words5434_0 : ((cutWords 5434).toList.drop 0 |>.take 24).all (wordCheck 5434) := words_of_fast (by decide +kernel)

private theorem words5434_24 : ((cutWords 5434).toList.drop 24 |>.take 23).all (wordCheck 5434) := words_of_fast (by decide +kernel)

private theorem checked5434 : ValidWords 5434 :=
  (all_join words5434_0 words5434_24)

theorem cutPart11 : AllOn ValidWords [3200,3203,3204,3234,3235,3236,3237,3238,3239,3240,3257,3260,3261,3262,3264,3266,3268,3270,3285,3286,3287,3306,3307,3312,5149,5156,5157,5158,5159,5160,5192,5194,5196,5197,5218,5219,5222,5223,5226,5227,5242,5243,5244,5263,5267,5268,5347,5349,5350,5351,5352,5357,5358,5359,5361,5363,5364,5365,5366,5372,5388,5432,5433,5434] :=
  (((((((AllOn.one checked3200).join (AllOn.one checked3203)).join ((AllOn.one checked3204).join (AllOn.one checked3234))).join (((AllOn.one checked3235).join (AllOn.one checked3236)).join ((AllOn.one checked3237).join (AllOn.one checked3238)))).join ((((AllOn.one checked3239).join (AllOn.one checked3240)).join ((AllOn.one checked3257).join (AllOn.one checked3260))).join (((AllOn.one checked3261).join (AllOn.one checked3262)).join ((AllOn.one checked3264).join (AllOn.one checked3266))))).join (((((AllOn.one checked3268).join (AllOn.one checked3270)).join ((AllOn.one checked3285).join (AllOn.one checked3286))).join (((AllOn.one checked3287).join (AllOn.one checked3306)).join ((AllOn.one checked3307).join (AllOn.one checked3312)))).join ((((AllOn.one checked5149).join (AllOn.one checked5156)).join ((AllOn.one checked5157).join (AllOn.one checked5158))).join (((AllOn.one checked5159).join (AllOn.one checked5160)).join ((AllOn.one checked5192).join (AllOn.one checked5194)))))).join ((((((AllOn.one checked5196).join (AllOn.one checked5197)).join ((AllOn.one checked5218).join (AllOn.one checked5219))).join (((AllOn.one checked5222).join (AllOn.one checked5223)).join ((AllOn.one checked5226).join (AllOn.one checked5227)))).join ((((AllOn.one checked5242).join (AllOn.one checked5243)).join ((AllOn.one checked5244).join (AllOn.one checked5263))).join (((AllOn.one checked5267).join (AllOn.one checked5268)).join ((AllOn.one checked5347).join (AllOn.one checked5349))))).join (((((AllOn.one checked5350).join (AllOn.one checked5351)).join ((AllOn.one checked5352).join (AllOn.one checked5357))).join (((AllOn.one checked5358).join (AllOn.one checked5359)).join ((AllOn.one checked5361).join (AllOn.one checked5363)))).join ((((AllOn.one checked5364).join (AllOn.one checked5365)).join ((AllOn.one checked5366).join (AllOn.one checked5372))).join (((AllOn.one checked5388).join (AllOn.one checked5432)).join ((AllOn.one checked5433).join (AllOn.one checked5434)))))))

end ThreeProblems.FCNineCover.Double

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 131072
set_option maxHeartbeats 5000000

private theorem words5435_0 : ((cutWords 5435).toList.drop 0 |>.take 24).all (wordCheck 5435) := words_of_fast (by decide +kernel)

private theorem words5435_24 : ((cutWords 5435).toList.drop 24 |>.take 24).all (wordCheck 5435) := words_of_fast (by decide +kernel)

private theorem words5435_48 : ((cutWords 5435).toList.drop 48 |>.take 24).all (wordCheck 5435) := words_of_fast (by decide +kernel)

private theorem words5435_72 : ((cutWords 5435).toList.drop 72 |>.take 24).all (wordCheck 5435) := words_of_fast (by decide +kernel)

private theorem words5435_96 : ((cutWords 5435).toList.drop 96 |>.take 2).all (wordCheck 5435) := words_of_fast (by decide +kernel)

private theorem checked5435 : ValidWords 5435 :=
  (all_join (all_join words5435_0 words5435_24) (all_join words5435_48 (all_join words5435_72 words5435_96)))

private theorem words5452_0 : ((cutWords 5452).toList.drop 0 |>.take 1).all (wordCheck 5452) := words_of_fast (by decide +kernel)

private theorem checked5452 : ValidWords 5452 :=
  words5452_0

private theorem words5453_0 : ((cutWords 5453).toList.drop 0 |>.take 18).all (wordCheck 5453) := words_of_fast (by decide +kernel)

private theorem checked5453 : ValidWords 5453 :=
  words5453_0

private theorem words5454_0 : ((cutWords 5454).toList.drop 0 |>.take 24).all (wordCheck 5454) := words_of_fast (by decide +kernel)

private theorem words5454_24 : ((cutWords 5454).toList.drop 24 |>.take 23).all (wordCheck 5454) := words_of_fast (by decide +kernel)

private theorem checked5454 : ValidWords 5454 :=
  (all_join words5454_0 words5454_24)

private theorem words5686_0 : ((cutWords 5686).toList.drop 0 |>.take 11).all (wordCheck 5686) := words_of_fast (by decide +kernel)

private theorem checked5686 : ValidWords 5686 :=
  words5686_0

private theorem words5687_0 : ((cutWords 5687).toList.drop 0 |>.take 24).all (wordCheck 5687) := words_of_fast (by decide +kernel)

private theorem words5687_24 : ((cutWords 5687).toList.drop 24 |>.take 9).all (wordCheck 5687) := words_of_fast (by decide +kernel)

private theorem checked5687 : ValidWords 5687 :=
  (all_join words5687_0 words5687_24)

private theorem words5706_0 : ((cutWords 5706).toList.drop 0 |>.take 2).all (wordCheck 5706) := words_of_fast (by decide +kernel)

private theorem checked5706 : ValidWords 5706 :=
  words5706_0

private theorem words5708_0 : ((cutWords 5708).toList.drop 0 |>.take 2).all (wordCheck 5708) := words_of_fast (by decide +kernel)

private theorem checked5708 : ValidWords 5708 :=
  words5708_0

private theorem words5710_0 : ((cutWords 5710).toList.drop 0 |>.take 9).all (wordCheck 5710) := words_of_fast (by decide +kernel)

private theorem checked5710 : ValidWords 5710 :=
  words5710_0

private theorem words5712_0 : ((cutWords 5712).toList.drop 0 |>.take 9).all (wordCheck 5712) := words_of_fast (by decide +kernel)

private theorem checked5712 : ValidWords 5712 :=
  words5712_0

private theorem words5721_0 : ((cutWords 5721).toList.drop 0 |>.take 1).all (wordCheck 5721) := words_of_fast (by decide +kernel)

private theorem checked5721 : ValidWords 5721 :=
  words5721_0

private theorem words5722_0 : ((cutWords 5722).toList.drop 0 |>.take 6).all (wordCheck 5722) := words_of_fast (by decide +kernel)

private theorem checked5722 : ValidWords 5722 :=
  words5722_0

private theorem words5725_0 : ((cutWords 5725).toList.drop 0 |>.take 4).all (wordCheck 5725) := words_of_fast (by decide +kernel)

private theorem checked5725 : ValidWords 5725 :=
  words5725_0

private theorem words5726_0 : ((cutWords 5726).toList.drop 0 |>.take 24).all (wordCheck 5726) := words_of_fast (by decide +kernel)

private theorem words5726_24 : ((cutWords 5726).toList.drop 24 |>.take 1).all (wordCheck 5726) := words_of_fast (by decide +kernel)

private theorem checked5726 : ValidWords 5726 :=
  (all_join words5726_0 words5726_24)

private theorem words5729_0 : ((cutWords 5729).toList.drop 0 |>.take 15).all (wordCheck 5729) := words_of_fast (by decide +kernel)

private theorem checked5729 : ValidWords 5729 :=
  words5729_0

private theorem words5731_0 : ((cutWords 5731).toList.drop 0 |>.take 1).all (wordCheck 5731) := words_of_fast (by decide +kernel)

private theorem checked5731 : ValidWords 5731 :=
  words5731_0

private theorem words5732_0 : ((cutWords 5732).toList.drop 0 |>.take 24).all (wordCheck 5732) := words_of_fast (by decide +kernel)

private theorem words5732_24 : ((cutWords 5732).toList.drop 24 |>.take 24).all (wordCheck 5732) := words_of_fast (by decide +kernel)

private theorem words5732_48 : ((cutWords 5732).toList.drop 48 |>.take 12).all (wordCheck 5732) := words_of_fast (by decide +kernel)

private theorem checked5732 : ValidWords 5732 :=
  (all_join words5732_0 (all_join words5732_24 words5732_48))

private theorem words5741_0 : ((cutWords 5741).toList.drop 0 |>.take 2).all (wordCheck 5741) := words_of_fast (by decide +kernel)

private theorem checked5741 : ValidWords 5741 :=
  words5741_0

private theorem words5742_0 : ((cutWords 5742).toList.drop 0 |>.take 24).all (wordCheck 5742) := words_of_fast (by decide +kernel)

private theorem words5742_24 : ((cutWords 5742).toList.drop 24 |>.take 1).all (wordCheck 5742) := words_of_fast (by decide +kernel)

private theorem checked5742 : ValidWords 5742 :=
  (all_join words5742_0 words5742_24)

private theorem words5816_0 : ((cutWords 5816).toList.drop 0 |>.take 1).all (wordCheck 5816) := words_of_fast (by decide +kernel)

private theorem checked5816 : ValidWords 5816 :=
  words5816_0

private theorem words5818_0 : ((cutWords 5818).toList.drop 0 |>.take 1).all (wordCheck 5818) := words_of_fast (by decide +kernel)

private theorem checked5818 : ValidWords 5818 :=
  words5818_0

private theorem words5819_0 : ((cutWords 5819).toList.drop 0 |>.take 3).all (wordCheck 5819) := words_of_fast (by decide +kernel)

private theorem checked5819 : ValidWords 5819 :=
  words5819_0

private theorem words5821_0 : ((cutWords 5821).toList.drop 0 |>.take 1).all (wordCheck 5821) := words_of_fast (by decide +kernel)

private theorem checked5821 : ValidWords 5821 :=
  words5821_0

private theorem words5823_0 : ((cutWords 5823).toList.drop 0 |>.take 5).all (wordCheck 5823) := words_of_fast (by decide +kernel)

private theorem checked5823 : ValidWords 5823 :=
  words5823_0

private theorem words5824_0 : ((cutWords 5824).toList.drop 0 |>.take 1).all (wordCheck 5824) := words_of_fast (by decide +kernel)

private theorem checked5824 : ValidWords 5824 :=
  words5824_0

private theorem words5825_0 : ((cutWords 5825).toList.drop 0 |>.take 5).all (wordCheck 5825) := words_of_fast (by decide +kernel)

private theorem checked5825 : ValidWords 5825 :=
  words5825_0

private theorem words5826_0 : ((cutWords 5826).toList.drop 0 |>.take 15).all (wordCheck 5826) := words_of_fast (by decide +kernel)

private theorem checked5826 : ValidWords 5826 :=
  words5826_0

private theorem words5832_0 : ((cutWords 5832).toList.drop 0 |>.take 1).all (wordCheck 5832) := words_of_fast (by decide +kernel)

private theorem checked5832 : ValidWords 5832 :=
  words5832_0

private theorem words5833_0 : ((cutWords 5833).toList.drop 0 |>.take 3).all (wordCheck 5833) := words_of_fast (by decide +kernel)

private theorem checked5833 : ValidWords 5833 :=
  words5833_0

private theorem words5837_0 : ((cutWords 5837).toList.drop 0 |>.take 1).all (wordCheck 5837) := words_of_fast (by decide +kernel)

private theorem checked5837 : ValidWords 5837 :=
  words5837_0

private theorem words5838_0 : ((cutWords 5838).toList.drop 0 |>.take 1).all (wordCheck 5838) := words_of_fast (by decide +kernel)

private theorem checked5838 : ValidWords 5838 :=
  words5838_0

private theorem words5839_0 : ((cutWords 5839).toList.drop 0 |>.take 5).all (wordCheck 5839) := words_of_fast (by decide +kernel)

private theorem checked5839 : ValidWords 5839 :=
  words5839_0

private theorem words5840_0 : ((cutWords 5840).toList.drop 0 |>.take 15).all (wordCheck 5840) := words_of_fast (by decide +kernel)

private theorem checked5840 : ValidWords 5840 :=
  words5840_0

private theorem words5843_0 : ((cutWords 5843).toList.drop 0 |>.take 1).all (wordCheck 5843) := words_of_fast (by decide +kernel)

private theorem checked5843 : ValidWords 5843 :=
  words5843_0

private theorem words5846_0 : ((cutWords 5846).toList.drop 0 |>.take 5).all (wordCheck 5846) := words_of_fast (by decide +kernel)

private theorem checked5846 : ValidWords 5846 :=
  words5846_0

private theorem words5862_0 : ((cutWords 5862).toList.drop 0 |>.take 3).all (wordCheck 5862) := words_of_fast (by decide +kernel)

private theorem checked5862 : ValidWords 5862 :=
  words5862_0

private theorem words5878_0 : ((cutWords 5878).toList.drop 0 |>.take 24).all (wordCheck 5878) := words_of_fast (by decide +kernel)

private theorem words5878_24 : ((cutWords 5878).toList.drop 24 |>.take 24).all (wordCheck 5878) := words_of_fast (by decide +kernel)

private theorem words5878_48 : ((cutWords 5878).toList.drop 48 |>.take 15).all (wordCheck 5878) := words_of_fast (by decide +kernel)

private theorem checked5878 : ValidWords 5878 :=
  (all_join words5878_0 (all_join words5878_24 words5878_48))

private theorem words5881_0 : ((cutWords 5881).toList.drop 0 |>.take 11).all (wordCheck 5881) := words_of_fast (by decide +kernel)

private theorem checked5881 : ValidWords 5881 :=
  words5881_0

private theorem words5920_0 : ((cutWords 5920).toList.drop 0 |>.take 1).all (wordCheck 5920) := words_of_fast (by decide +kernel)

private theorem checked5920 : ValidWords 5920 :=
  words5920_0

private theorem words5923_0 : ((cutWords 5923).toList.drop 0 |>.take 1).all (wordCheck 5923) := words_of_fast (by decide +kernel)

private theorem checked5923 : ValidWords 5923 :=
  words5923_0

private theorem words5926_0 : ((cutWords 5926).toList.drop 0 |>.take 5).all (wordCheck 5926) := words_of_fast (by decide +kernel)

private theorem checked5926 : ValidWords 5926 :=
  words5926_0

private theorem words5941_0 : ((cutWords 5941).toList.drop 0 |>.take 3).all (wordCheck 5941) := words_of_fast (by decide +kernel)

private theorem checked5941 : ValidWords 5941 :=
  words5941_0

private theorem words6963_0 : ((cutWords 6963).toList.drop 0 |>.take 24).all (wordCheck 6963) := words_of_fast (by decide +kernel)

private theorem words6963_24 : ((cutWords 6963).toList.drop 24 |>.take 24).all (wordCheck 6963) := words_of_fast (by decide +kernel)

private theorem words6963_48 : ((cutWords 6963).toList.drop 48 |>.take 24).all (wordCheck 6963) := words_of_fast (by decide +kernel)

private theorem words6963_72 : ((cutWords 6963).toList.drop 72 |>.take 24).all (wordCheck 6963) := words_of_fast (by decide +kernel)

private theorem words6963_96 : ((cutWords 6963).toList.drop 96 |>.take 7).all (wordCheck 6963) := words_of_fast (by decide +kernel)

private theorem checked6963 : ValidWords 6963 :=
  (all_join (all_join words6963_0 words6963_24) (all_join words6963_48 (all_join words6963_72 words6963_96)))

private theorem words7065_0 : ((cutWords 7065).toList.drop 0 |>.take 24).all (wordCheck 7065) := words_of_fast (by decide +kernel)

private theorem words7065_24 : ((cutWords 7065).toList.drop 24 |>.take 1).all (wordCheck 7065) := words_of_fast (by decide +kernel)

private theorem checked7065 : ValidWords 7065 :=
  (all_join words7065_0 words7065_24)

private theorem words7066_0 : ((cutWords 7066).toList.drop 0 |>.take 24).all (wordCheck 7066) := words_of_fast (by decide +kernel)

private theorem words7066_24 : ((cutWords 7066).toList.drop 24 |>.take 1).all (wordCheck 7066) := words_of_fast (by decide +kernel)

private theorem checked7066 : ValidWords 7066 :=
  (all_join words7066_0 words7066_24)

private theorem words7067_0 : ((cutWords 7067).toList.drop 0 |>.take 24).all (wordCheck 7067) := words_of_fast (by decide +kernel)

private theorem words7067_24 : ((cutWords 7067).toList.drop 24 |>.take 24).all (wordCheck 7067) := words_of_fast (by decide +kernel)

private theorem words7067_48 : ((cutWords 7067).toList.drop 48 |>.take 12).all (wordCheck 7067) := words_of_fast (by decide +kernel)

private theorem checked7067 : ValidWords 7067 :=
  (all_join words7067_0 (all_join words7067_24 words7067_48))

private theorem words7071_0 : ((cutWords 7071).toList.drop 0 |>.take 2).all (wordCheck 7071) := words_of_fast (by decide +kernel)

private theorem checked7071 : ValidWords 7071 :=
  words7071_0

private theorem words7072_0 : ((cutWords 7072).toList.drop 0 |>.take 9).all (wordCheck 7072) := words_of_fast (by decide +kernel)

private theorem checked7072 : ValidWords 7072 :=
  words7072_0

private theorem words7073_0 : ((cutWords 7073).toList.drop 0 |>.take 24).all (wordCheck 7073) := words_of_fast (by decide +kernel)

private theorem words7073_24 : ((cutWords 7073).toList.drop 24 |>.take 1).all (wordCheck 7073) := words_of_fast (by decide +kernel)

private theorem checked7073 : ValidWords 7073 :=
  (all_join words7073_0 words7073_24)

private theorem words7074_0 : ((cutWords 7074).toList.drop 0 |>.take 2).all (wordCheck 7074) := words_of_fast (by decide +kernel)

private theorem checked7074 : ValidWords 7074 :=
  words7074_0

private theorem words7075_0 : ((cutWords 7075).toList.drop 0 |>.take 24).all (wordCheck 7075) := words_of_fast (by decide +kernel)

private theorem words7075_24 : ((cutWords 7075).toList.drop 24 |>.take 1).all (wordCheck 7075) := words_of_fast (by decide +kernel)

private theorem checked7075 : ValidWords 7075 :=
  (all_join words7075_0 words7075_24)

private theorem words7079_0 : ((cutWords 7079).toList.drop 0 |>.take 15).all (wordCheck 7079) := words_of_fast (by decide +kernel)

private theorem checked7079 : ValidWords 7079 :=
  words7079_0

private theorem words7080_0 : ((cutWords 7080).toList.drop 0 |>.take 24).all (wordCheck 7080) := words_of_fast (by decide +kernel)

private theorem words7080_24 : ((cutWords 7080).toList.drop 24 |>.take 24).all (wordCheck 7080) := words_of_fast (by decide +kernel)

private theorem words7080_48 : ((cutWords 7080).toList.drop 48 |>.take 12).all (wordCheck 7080) := words_of_fast (by decide +kernel)

private theorem checked7080 : ValidWords 7080 :=
  (all_join words7080_0 (all_join words7080_24 words7080_48))

private theorem words7091_0 : ((cutWords 7091).toList.drop 0 |>.take 15).all (wordCheck 7091) := words_of_fast (by decide +kernel)

private theorem checked7091 : ValidWords 7091 :=
  words7091_0

private theorem words7092_0 : ((cutWords 7092).toList.drop 0 |>.take 3).all (wordCheck 7092) := words_of_fast (by decide +kernel)

private theorem checked7092 : ValidWords 7092 :=
  words7092_0

private theorem words7093_0 : ((cutWords 7093).toList.drop 0 |>.take 3).all (wordCheck 7093) := words_of_fast (by decide +kernel)

private theorem checked7093 : ValidWords 7093 :=
  words7093_0

private theorem words7096_0 : ((cutWords 7096).toList.drop 0 |>.take 15).all (wordCheck 7096) := words_of_fast (by decide +kernel)

private theorem checked7096 : ValidWords 7096 :=
  words7096_0

private theorem words7685_0 : ((cutWords 7685).toList.drop 0 |>.take 1).all (wordCheck 7685) := words_of_fast (by decide +kernel)

private theorem checked7685 : ValidWords 7685 :=
  words7685_0

theorem cutPart12 : AllOn ValidWords [5435,5452,5453,5454,5686,5687,5706,5708,5710,5712,5721,5722,5725,5726,5729,5731,5732,5741,5742,5816,5818,5819,5821,5823,5824,5825,5826,5832,5833,5837,5838,5839,5840,5843,5846,5862,5878,5881,5920,5923,5926,5941,6963,7065,7066,7067,7071,7072,7073,7074,7075,7079,7080,7091,7092,7093,7096,7685] :=
  ((((((AllOn.one checked5435).join ((AllOn.one checked5452).join (AllOn.one checked5453))).join (((AllOn.one checked5454).join (AllOn.one checked5686)).join ((AllOn.one checked5687).join (AllOn.one checked5706)))).join (((AllOn.one checked5708).join ((AllOn.one checked5710).join (AllOn.one checked5712))).join (((AllOn.one checked5721).join (AllOn.one checked5722)).join ((AllOn.one checked5725).join (AllOn.one checked5726))))).join ((((AllOn.one checked5729).join ((AllOn.one checked5731).join (AllOn.one checked5732))).join (((AllOn.one checked5741).join (AllOn.one checked5742)).join ((AllOn.one checked5816).join (AllOn.one checked5818)))).join ((((AllOn.one checked5819).join (AllOn.one checked5821)).join ((AllOn.one checked5823).join (AllOn.one checked5824))).join (((AllOn.one checked5825).join (AllOn.one checked5826)).join ((AllOn.one checked5832).join (AllOn.one checked5833)))))).join (((((AllOn.one checked5837).join ((AllOn.one checked5838).join (AllOn.one checked5839))).join (((AllOn.one checked5840).join (AllOn.one checked5843)).join ((AllOn.one checked5846).join (AllOn.one checked5862)))).join (((AllOn.one checked5878).join ((AllOn.one checked5881).join (AllOn.one checked5920))).join (((AllOn.one checked5923).join (AllOn.one checked5926)).join ((AllOn.one checked5941).join (AllOn.one checked6963))))).join ((((AllOn.one checked7065).join ((AllOn.one checked7066).join (AllOn.one checked7067))).join (((AllOn.one checked7071).join (AllOn.one checked7072)).join ((AllOn.one checked7073).join (AllOn.one checked7074)))).join ((((AllOn.one checked7075).join (AllOn.one checked7079)).join ((AllOn.one checked7080).join (AllOn.one checked7091))).join (((AllOn.one checked7092).join (AllOn.one checked7093)).join ((AllOn.one checked7096).join (AllOn.one checked7685)))))))

end ThreeProblems.FCNineCover.Double

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 131072
set_option maxHeartbeats 5000000

private theorem words7686_0 : ((cutWords 7686).toList.drop 0 |>.take 24).all (wordCheck 7686) := words_of_fast (by decide +kernel)

private theorem words7686_24 : ((cutWords 7686).toList.drop 24 |>.take 24).all (wordCheck 7686) := words_of_fast (by decide +kernel)

private theorem words7686_48 : ((cutWords 7686).toList.drop 48 |>.take 24).all (wordCheck 7686) := words_of_fast (by decide +kernel)

private theorem words7686_72 : ((cutWords 7686).toList.drop 72 |>.take 24).all (wordCheck 7686) := words_of_fast (by decide +kernel)

private theorem words7686_96 : ((cutWords 7686).toList.drop 96 |>.take 24).all (wordCheck 7686) := words_of_fast (by decide +kernel)

private theorem words7686_120 : ((cutWords 7686).toList.drop 120 |>.take 24).all (wordCheck 7686) := words_of_fast (by decide +kernel)

private theorem words7686_144 : ((cutWords 7686).toList.drop 144 |>.take 24).all (wordCheck 7686) := words_of_fast (by decide +kernel)

private theorem words7686_168 : ((cutWords 7686).toList.drop 168 |>.take 24).all (wordCheck 7686) := words_of_fast (by decide +kernel)

private theorem words7686_192 : ((cutWords 7686).toList.drop 192 |>.take 24).all (wordCheck 7686) := words_of_fast (by decide +kernel)

private theorem words7686_216 : ((cutWords 7686).toList.drop 216 |>.take 24).all (wordCheck 7686) := words_of_fast (by decide +kernel)

private theorem words7686_240 : ((cutWords 7686).toList.drop 240 |>.take 24).all (wordCheck 7686) := words_of_fast (by decide +kernel)

private theorem words7686_264 : ((cutWords 7686).toList.drop 264 |>.take 24).all (wordCheck 7686) := words_of_fast (by decide +kernel)

private theorem words7686_288 : ((cutWords 7686).toList.drop 288 |>.take 17).all (wordCheck 7686) := words_of_fast (by decide +kernel)

private theorem checked7686 : ValidWords 7686 :=
  (all_join (all_join (all_join words7686_0 (all_join words7686_24 words7686_48)) (all_join words7686_72 (all_join words7686_96 words7686_120))) (all_join (all_join words7686_144 (all_join words7686_168 words7686_192)) (all_join (all_join words7686_216 words7686_240) (all_join words7686_264 words7686_288))))

private theorem words7687_0 : ((cutWords 7687).toList.drop 0 |>.take 24).all (wordCheck 7687) := words_of_fast (by decide +kernel)

private theorem words7687_24 : ((cutWords 7687).toList.drop 24 |>.take 24).all (wordCheck 7687) := words_of_fast (by decide +kernel)

private theorem words7687_48 : ((cutWords 7687).toList.drop 48 |>.take 24).all (wordCheck 7687) := words_of_fast (by decide +kernel)

private theorem words7687_72 : ((cutWords 7687).toList.drop 72 |>.take 24).all (wordCheck 7687) := words_of_fast (by decide +kernel)

private theorem words7687_96 : ((cutWords 7687).toList.drop 96 |>.take 24).all (wordCheck 7687) := words_of_fast (by decide +kernel)

private theorem words7687_120 : ((cutWords 7687).toList.drop 120 |>.take 24).all (wordCheck 7687) := words_of_fast (by decide +kernel)

private theorem words7687_144 : ((cutWords 7687).toList.drop 144 |>.take 7).all (wordCheck 7687) := words_of_fast (by decide +kernel)

private theorem checked7687 : ValidWords 7687 :=
  (all_join (all_join words7687_0 (all_join words7687_24 words7687_48)) (all_join (all_join words7687_72 words7687_96) (all_join words7687_120 words7687_144)))

private theorem words7691_0 : ((cutWords 7691).toList.drop 0 |>.take 24).all (wordCheck 7691) := words_of_fast (by decide +kernel)

private theorem words7691_24 : ((cutWords 7691).toList.drop 24 |>.take 24).all (wordCheck 7691) := words_of_fast (by decide +kernel)

private theorem words7691_48 : ((cutWords 7691).toList.drop 48 |>.take 24).all (wordCheck 7691) := words_of_fast (by decide +kernel)

private theorem words7691_72 : ((cutWords 7691).toList.drop 72 |>.take 24).all (wordCheck 7691) := words_of_fast (by decide +kernel)

private theorem words7691_96 : ((cutWords 7691).toList.drop 96 |>.take 24).all (wordCheck 7691) := words_of_fast (by decide +kernel)

private theorem words7691_120 : ((cutWords 7691).toList.drop 120 |>.take 24).all (wordCheck 7691) := words_of_fast (by decide +kernel)

private theorem words7691_144 : ((cutWords 7691).toList.drop 144 |>.take 24).all (wordCheck 7691) := words_of_fast (by decide +kernel)

private theorem words7691_168 : ((cutWords 7691).toList.drop 168 |>.take 24).all (wordCheck 7691) := words_of_fast (by decide +kernel)

private theorem words7691_192 : ((cutWords 7691).toList.drop 192 |>.take 18).all (wordCheck 7691) := words_of_fast (by decide +kernel)

private theorem checked7691 : ValidWords 7691 :=
  (all_join (all_join (all_join words7691_0 words7691_24) (all_join words7691_48 words7691_72)) (all_join (all_join words7691_96 words7691_120) (all_join words7691_144 (all_join words7691_168 words7691_192))))

private theorem words7692_0 : ((cutWords 7692).toList.drop 0 |>.take 5).all (wordCheck 7692) := words_of_fast (by decide +kernel)

private theorem checked7692 : ValidWords 7692 :=
  words7692_0

private theorem words7693_0 : ((cutWords 7693).toList.drop 0 |>.take 15).all (wordCheck 7693) := words_of_fast (by decide +kernel)

private theorem checked7693 : ValidWords 7693 :=
  words7693_0

private theorem words7694_0 : ((cutWords 7694).toList.drop 0 |>.take 15).all (wordCheck 7694) := words_of_fast (by decide +kernel)

private theorem checked7694 : ValidWords 7694 :=
  words7694_0

private theorem words7695_0 : ((cutWords 7695).toList.drop 0 |>.take 24).all (wordCheck 7695) := words_of_fast (by decide +kernel)

private theorem words7695_24 : ((cutWords 7695).toList.drop 24 |>.take 21).all (wordCheck 7695) := words_of_fast (by decide +kernel)

private theorem checked7695 : ValidWords 7695 :=
  (all_join words7695_0 words7695_24)

private theorem words7696_0 : ((cutWords 7696).toList.drop 0 |>.take 1).all (wordCheck 7696) := words_of_fast (by decide +kernel)

private theorem checked7696 : ValidWords 7696 :=
  words7696_0

private theorem words7701_0 : ((cutWords 7701).toList.drop 0 |>.take 15).all (wordCheck 7701) := words_of_fast (by decide +kernel)

private theorem checked7701 : ValidWords 7701 :=
  words7701_0

private theorem words7702_0 : ((cutWords 7702).toList.drop 0 |>.take 24).all (wordCheck 7702) := words_of_fast (by decide +kernel)

private theorem words7702_24 : ((cutWords 7702).toList.drop 24 |>.take 21).all (wordCheck 7702) := words_of_fast (by decide +kernel)

private theorem checked7702 : ValidWords 7702 :=
  (all_join words7702_0 words7702_24)

private theorem words7703_0 : ((cutWords 7703).toList.drop 0 |>.take 15).all (wordCheck 7703) := words_of_fast (by decide +kernel)

private theorem checked7703 : ValidWords 7703 :=
  words7703_0

private theorem words7704_0 : ((cutWords 7704).toList.drop 0 |>.take 24).all (wordCheck 7704) := words_of_fast (by decide +kernel)

private theorem words7704_24 : ((cutWords 7704).toList.drop 24 |>.take 21).all (wordCheck 7704) := words_of_fast (by decide +kernel)

private theorem checked7704 : ValidWords 7704 :=
  (all_join words7704_0 words7704_24)

private theorem words7739_0 : ((cutWords 7739).toList.drop 0 |>.take 6).all (wordCheck 7739) := words_of_fast (by decide +kernel)

private theorem checked7739 : ValidWords 7739 :=
  words7739_0

private theorem words7740_0 : ((cutWords 7740).toList.drop 0 |>.take 21).all (wordCheck 7740) := words_of_fast (by decide +kernel)

private theorem checked7740 : ValidWords 7740 :=
  words7740_0

private theorem words7741_0 : ((cutWords 7741).toList.drop 0 |>.take 6).all (wordCheck 7741) := words_of_fast (by decide +kernel)

private theorem checked7741 : ValidWords 7741 :=
  words7741_0

private theorem words7742_0 : ((cutWords 7742).toList.drop 0 |>.take 21).all (wordCheck 7742) := words_of_fast (by decide +kernel)

private theorem checked7742 : ValidWords 7742 :=
  words7742_0

private theorem words7744_0 : ((cutWords 7744).toList.drop 0 |>.take 1).all (wordCheck 7744) := words_of_fast (by decide +kernel)

private theorem checked7744 : ValidWords 7744 :=
  words7744_0

private theorem words7745_0 : ((cutWords 7745).toList.drop 0 |>.take 6).all (wordCheck 7745) := words_of_fast (by decide +kernel)

private theorem checked7745 : ValidWords 7745 :=
  words7745_0

private theorem words7746_0 : ((cutWords 7746).toList.drop 0 |>.take 6).all (wordCheck 7746) := words_of_fast (by decide +kernel)

private theorem checked7746 : ValidWords 7746 :=
  words7746_0

private theorem words7821_0 : ((cutWords 7821).toList.drop 0 |>.take 9).all (wordCheck 7821) := words_of_fast (by decide +kernel)

private theorem checked7821 : ValidWords 7821 :=
  words7821_0

private theorem words7822_0 : ((cutWords 7822).toList.drop 0 |>.take 24).all (wordCheck 7822) := words_of_fast (by decide +kernel)

private theorem words7822_24 : ((cutWords 7822).toList.drop 24 |>.take 1).all (wordCheck 7822) := words_of_fast (by decide +kernel)

private theorem checked7822 : ValidWords 7822 :=
  (all_join words7822_0 words7822_24)

private theorem words7861_0 : ((cutWords 7861).toList.drop 0 |>.take 1).all (wordCheck 7861) := words_of_fast (by decide +kernel)

private theorem checked7861 : ValidWords 7861 :=
  words7861_0

private theorem words7912_0 : ((cutWords 7912).toList.drop 0 |>.take 3).all (wordCheck 7912) := words_of_fast (by decide +kernel)

private theorem checked7912 : ValidWords 7912 :=
  words7912_0

private theorem words7939_0 : ((cutWords 7939).toList.drop 0 |>.take 6).all (wordCheck 7939) := words_of_fast (by decide +kernel)

private theorem checked7939 : ValidWords 7939 :=
  words7939_0

private theorem words7940_0 : ((cutWords 7940).toList.drop 0 |>.take 6).all (wordCheck 7940) := words_of_fast (by decide +kernel)

private theorem checked7940 : ValidWords 7940 :=
  words7940_0

theorem cutPart13 : AllOn ValidWords [7686,7687,7691,7692,7693,7694,7695,7696,7701,7702,7703,7704,7739,7740,7741,7742,7744,7745,7746,7821,7822,7861,7912,7939,7940] :=
  (((((AllOn.one checked7686).join ((AllOn.one checked7687).join (AllOn.one checked7691))).join ((AllOn.one checked7692).join ((AllOn.one checked7693).join (AllOn.one checked7694)))).join (((AllOn.one checked7695).join ((AllOn.one checked7696).join (AllOn.one checked7701))).join ((AllOn.one checked7702).join ((AllOn.one checked7703).join (AllOn.one checked7704))))).join ((((AllOn.one checked7739).join ((AllOn.one checked7740).join (AllOn.one checked7741))).join ((AllOn.one checked7742).join ((AllOn.one checked7744).join (AllOn.one checked7745)))).join (((AllOn.one checked7746).join ((AllOn.one checked7821).join (AllOn.one checked7822))).join (((AllOn.one checked7861).join (AllOn.one checked7912)).join ((AllOn.one checked7939).join (AllOn.one checked7940))))))

end ThreeProblems.FCNineCover.Double
