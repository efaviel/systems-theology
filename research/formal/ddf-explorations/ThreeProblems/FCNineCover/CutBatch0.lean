import FCNineCover.FastLeaf
import FCNineCover.Ranges

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 131072
set_option maxHeartbeats 5000000

private theorem words292_0 : ((cutWords 292).toList.drop 0 |>.take 24).all (wordCheck 292) := words_of_fast (by decide +kernel)

private theorem words292_24 : ((cutWords 292).toList.drop 24 |>.take 24).all (wordCheck 292) := words_of_fast (by decide +kernel)

private theorem words292_48 : ((cutWords 292).toList.drop 48 |>.take 17).all (wordCheck 292) := words_of_fast (by decide +kernel)

private theorem checked292 : ValidWords 292 :=
  (all_join words292_0 (all_join words292_24 words292_48))

private theorem words333_0 : ((cutWords 333).toList.drop 0 |>.take 24).all (wordCheck 333) := words_of_fast (by decide +kernel)

private theorem words333_24 : ((cutWords 333).toList.drop 24 |>.take 24).all (wordCheck 333) := words_of_fast (by decide +kernel)

private theorem words333_48 : ((cutWords 333).toList.drop 48 |>.take 18).all (wordCheck 333) := words_of_fast (by decide +kernel)

private theorem checked333 : ValidWords 333 :=
  (all_join words333_0 (all_join words333_24 words333_48))

private theorem words334_0 : ((cutWords 334).toList.drop 0 |>.take 24).all (wordCheck 334) := words_of_fast (by decide +kernel)

private theorem words334_24 : ((cutWords 334).toList.drop 24 |>.take 3).all (wordCheck 334) := words_of_fast (by decide +kernel)

private theorem checked334 : ValidWords 334 :=
  (all_join words334_0 words334_24)

private theorem words338_0 : ((cutWords 338).toList.drop 0 |>.take 1).all (wordCheck 338) := words_of_fast (by decide +kernel)

private theorem checked338 : ValidWords 338 :=
  words338_0

private theorem words339_0 : ((cutWords 339).toList.drop 0 |>.take 2).all (wordCheck 339) := words_of_fast (by decide +kernel)

private theorem checked339 : ValidWords 339 :=
  words339_0

private theorem words340_0 : ((cutWords 340).toList.drop 0 |>.take 4).all (wordCheck 340) := words_of_fast (by decide +kernel)

private theorem checked340 : ValidWords 340 :=
  words340_0

private theorem words341_0 : ((cutWords 341).toList.drop 0 |>.take 9).all (wordCheck 341) := words_of_fast (by decide +kernel)

private theorem checked341 : ValidWords 341 :=
  words341_0

private theorem words347_0 : ((cutWords 347).toList.drop 0 |>.take 4).all (wordCheck 347) := words_of_fast (by decide +kernel)

private theorem checked347 : ValidWords 347 :=
  words347_0

private theorem words348_0 : ((cutWords 348).toList.drop 0 |>.take 9).all (wordCheck 348) := words_of_fast (by decide +kernel)

private theorem checked348 : ValidWords 348 :=
  words348_0

private theorem words349_0 : ((cutWords 349).toList.drop 0 |>.take 4).all (wordCheck 349) := words_of_fast (by decide +kernel)

private theorem checked349 : ValidWords 349 :=
  words349_0

private theorem words350_0 : ((cutWords 350).toList.drop 0 |>.take 9).all (wordCheck 350) := words_of_fast (by decide +kernel)

private theorem checked350 : ValidWords 350 :=
  words350_0

private theorem words448_0 : ((cutWords 448).toList.drop 0 |>.take 24).all (wordCheck 448) := words_of_fast (by decide +kernel)

private theorem words448_24 : ((cutWords 448).toList.drop 24 |>.take 24).all (wordCheck 448) := words_of_fast (by decide +kernel)

private theorem words448_48 : ((cutWords 448).toList.drop 48 |>.take 24).all (wordCheck 448) := words_of_fast (by decide +kernel)

private theorem words448_72 : ((cutWords 448).toList.drop 72 |>.take 24).all (wordCheck 448) := words_of_fast (by decide +kernel)

private theorem words448_96 : ((cutWords 448).toList.drop 96 |>.take 24).all (wordCheck 448) := words_of_fast (by decide +kernel)

private theorem words448_120 : ((cutWords 448).toList.drop 120 |>.take 24).all (wordCheck 448) := words_of_fast (by decide +kernel)

private theorem words448_144 : ((cutWords 448).toList.drop 144 |>.take 7).all (wordCheck 448) := words_of_fast (by decide +kernel)

private theorem checked448 : ValidWords 448 :=
  (all_join (all_join words448_0 (all_join words448_24 words448_48)) (all_join (all_join words448_72 words448_96) (all_join words448_120 words448_144)))

private theorem words452_0 : ((cutWords 452).toList.drop 0 |>.take 5).all (wordCheck 452) := words_of_fast (by decide +kernel)

private theorem checked452 : ValidWords 452 :=
  words452_0

private theorem words453_0 : ((cutWords 453).toList.drop 0 |>.take 15).all (wordCheck 453) := words_of_fast (by decide +kernel)

private theorem checked453 : ValidWords 453 :=
  words453_0

private theorem words454_0 : ((cutWords 454).toList.drop 0 |>.take 15).all (wordCheck 454) := words_of_fast (by decide +kernel)

private theorem checked454 : ValidWords 454 :=
  words454_0

private theorem words455_0 : ((cutWords 455).toList.drop 0 |>.take 24).all (wordCheck 455) := words_of_fast (by decide +kernel)

private theorem words455_24 : ((cutWords 455).toList.drop 24 |>.take 21).all (wordCheck 455) := words_of_fast (by decide +kernel)

private theorem checked455 : ValidWords 455 :=
  (all_join words455_0 words455_24)

private theorem words493_0 : ((cutWords 493).toList.drop 0 |>.take 1).all (wordCheck 493) := words_of_fast (by decide +kernel)

private theorem checked493 : ValidWords 493 :=
  words493_0

private theorem words550_0 : ((cutWords 550).toList.drop 0 |>.take 24).all (wordCheck 550) := words_of_fast (by decide +kernel)

private theorem words550_24 : ((cutWords 550).toList.drop 24 |>.take 24).all (wordCheck 550) := words_of_fast (by decide +kernel)

private theorem words550_48 : ((cutWords 550).toList.drop 48 |>.take 17).all (wordCheck 550) := words_of_fast (by decide +kernel)

private theorem checked550 : ValidWords 550 :=
  (all_join words550_0 (all_join words550_24 words550_48))

private theorem words555_0 : ((cutWords 555).toList.drop 0 |>.take 24).all (wordCheck 555) := words_of_fast (by decide +kernel)

private theorem words555_24 : ((cutWords 555).toList.drop 24 |>.take 24).all (wordCheck 555) := words_of_fast (by decide +kernel)

private theorem words555_48 : ((cutWords 555).toList.drop 48 |>.take 24).all (wordCheck 555) := words_of_fast (by decide +kernel)

private theorem words555_72 : ((cutWords 555).toList.drop 72 |>.take 24).all (wordCheck 555) := words_of_fast (by decide +kernel)

private theorem words555_96 : ((cutWords 555).toList.drop 96 |>.take 24).all (wordCheck 555) := words_of_fast (by decide +kernel)

private theorem words555_120 : ((cutWords 555).toList.drop 120 |>.take 15).all (wordCheck 555) := words_of_fast (by decide +kernel)

private theorem checked555 : ValidWords 555 :=
  (all_join (all_join words555_0 (all_join words555_24 words555_48)) (all_join words555_72 (all_join words555_96 words555_120)))

private theorem words556_0 : ((cutWords 556).toList.drop 0 |>.take 24).all (wordCheck 556) := words_of_fast (by decide +kernel)

private theorem words556_24 : ((cutWords 556).toList.drop 24 |>.take 24).all (wordCheck 556) := words_of_fast (by decide +kernel)

private theorem words556_48 : ((cutWords 556).toList.drop 48 |>.take 24).all (wordCheck 556) := words_of_fast (by decide +kernel)

private theorem words556_72 : ((cutWords 556).toList.drop 72 |>.take 24).all (wordCheck 556) := words_of_fast (by decide +kernel)

private theorem words556_96 : ((cutWords 556).toList.drop 96 |>.take 24).all (wordCheck 556) := words_of_fast (by decide +kernel)

private theorem words556_120 : ((cutWords 556).toList.drop 120 |>.take 24).all (wordCheck 556) := words_of_fast (by decide +kernel)

private theorem words556_144 : ((cutWords 556).toList.drop 144 |>.take 24).all (wordCheck 556) := words_of_fast (by decide +kernel)

private theorem words556_168 : ((cutWords 556).toList.drop 168 |>.take 24).all (wordCheck 556) := words_of_fast (by decide +kernel)

private theorem words556_192 : ((cutWords 556).toList.drop 192 |>.take 24).all (wordCheck 556) := words_of_fast (by decide +kernel)

private theorem words556_216 : ((cutWords 556).toList.drop 216 |>.take 24).all (wordCheck 556) := words_of_fast (by decide +kernel)

private theorem words556_240 : ((cutWords 556).toList.drop 240 |>.take 24).all (wordCheck 556) := words_of_fast (by decide +kernel)

private theorem words556_264 : ((cutWords 556).toList.drop 264 |>.take 24).all (wordCheck 556) := words_of_fast (by decide +kernel)

private theorem words556_288 : ((cutWords 556).toList.drop 288 |>.take 17).all (wordCheck 556) := words_of_fast (by decide +kernel)

private theorem checked556 : ValidWords 556 :=
  (all_join (all_join (all_join words556_0 (all_join words556_24 words556_48)) (all_join words556_72 (all_join words556_96 words556_120))) (all_join (all_join words556_144 (all_join words556_168 words556_192)) (all_join (all_join words556_216 words556_240) (all_join words556_264 words556_288))))

theorem cutPart2 : AllOn ValidWords [292,333,334,338,339,340,341,347,348,349,350,448,452,453,454,455,493,550,555,556] :=
  (((((AllOn.one checked292).join (AllOn.one checked333)).join ((AllOn.one checked334).join ((AllOn.one checked338).join (AllOn.one checked339)))).join (((AllOn.one checked340).join (AllOn.one checked341)).join ((AllOn.one checked347).join ((AllOn.one checked348).join (AllOn.one checked349))))).join ((((AllOn.one checked350).join (AllOn.one checked448)).join ((AllOn.one checked452).join ((AllOn.one checked453).join (AllOn.one checked454)))).join (((AllOn.one checked455).join (AllOn.one checked493)).join ((AllOn.one checked550).join ((AllOn.one checked555).join (AllOn.one checked556))))))

end ThreeProblems.FCNineCover.Double

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 131072
set_option maxHeartbeats 5000000

private theorem words557_0 : ((cutWords 557).toList.drop 0 |>.take 24).all (wordCheck 557) := words_of_fast (by decide +kernel)

private theorem words557_24 : ((cutWords 557).toList.drop 24 |>.take 24).all (wordCheck 557) := words_of_fast (by decide +kernel)

private theorem words557_48 : ((cutWords 557).toList.drop 48 |>.take 24).all (wordCheck 557) := words_of_fast (by decide +kernel)

private theorem words557_72 : ((cutWords 557).toList.drop 72 |>.take 24).all (wordCheck 557) := words_of_fast (by decide +kernel)

private theorem words557_96 : ((cutWords 557).toList.drop 96 |>.take 24).all (wordCheck 557) := words_of_fast (by decide +kernel)

private theorem words557_120 : ((cutWords 557).toList.drop 120 |>.take 15).all (wordCheck 557) := words_of_fast (by decide +kernel)

private theorem checked557 : ValidWords 557 :=
  (all_join (all_join words557_0 (all_join words557_24 words557_48)) (all_join words557_72 (all_join words557_96 words557_120)))

private theorem words558_0 : ((cutWords 558).toList.drop 0 |>.take 24).all (wordCheck 558) := words_of_fast (by decide +kernel)

private theorem words558_24 : ((cutWords 558).toList.drop 24 |>.take 24).all (wordCheck 558) := words_of_fast (by decide +kernel)

private theorem words558_48 : ((cutWords 558).toList.drop 48 |>.take 24).all (wordCheck 558) := words_of_fast (by decide +kernel)

private theorem words558_72 : ((cutWords 558).toList.drop 72 |>.take 24).all (wordCheck 558) := words_of_fast (by decide +kernel)

private theorem words558_96 : ((cutWords 558).toList.drop 96 |>.take 24).all (wordCheck 558) := words_of_fast (by decide +kernel)

private theorem words558_120 : ((cutWords 558).toList.drop 120 |>.take 24).all (wordCheck 558) := words_of_fast (by decide +kernel)

private theorem words558_144 : ((cutWords 558).toList.drop 144 |>.take 24).all (wordCheck 558) := words_of_fast (by decide +kernel)

private theorem words558_168 : ((cutWords 558).toList.drop 168 |>.take 24).all (wordCheck 558) := words_of_fast (by decide +kernel)

private theorem words558_192 : ((cutWords 558).toList.drop 192 |>.take 24).all (wordCheck 558) := words_of_fast (by decide +kernel)

private theorem words558_216 : ((cutWords 558).toList.drop 216 |>.take 24).all (wordCheck 558) := words_of_fast (by decide +kernel)

private theorem words558_240 : ((cutWords 558).toList.drop 240 |>.take 24).all (wordCheck 558) := words_of_fast (by decide +kernel)

private theorem words558_264 : ((cutWords 558).toList.drop 264 |>.take 24).all (wordCheck 558) := words_of_fast (by decide +kernel)

private theorem words558_288 : ((cutWords 558).toList.drop 288 |>.take 17).all (wordCheck 558) := words_of_fast (by decide +kernel)

private theorem checked558 : ValidWords 558 :=
  (all_join (all_join (all_join words558_0 (all_join words558_24 words558_48)) (all_join words558_72 (all_join words558_96 words558_120))) (all_join (all_join words558_144 (all_join words558_168 words558_192)) (all_join (all_join words558_216 words558_240) (all_join words558_264 words558_288))))

private theorem words559_0 : ((cutWords 559).toList.drop 0 |>.take 24).all (wordCheck 559) := words_of_fast (by decide +kernel)

private theorem words559_24 : ((cutWords 559).toList.drop 24 |>.take 24).all (wordCheck 559) := words_of_fast (by decide +kernel)

private theorem words559_48 : ((cutWords 559).toList.drop 48 |>.take 17).all (wordCheck 559) := words_of_fast (by decide +kernel)

private theorem checked559 : ValidWords 559 :=
  (all_join words559_0 (all_join words559_24 words559_48))

private theorem words560_0 : ((cutWords 560).toList.drop 0 |>.take 4).all (wordCheck 560) := words_of_fast (by decide +kernel)

private theorem checked560 : ValidWords 560 :=
  words560_0

private theorem words561_0 : ((cutWords 561).toList.drop 0 |>.take 9).all (wordCheck 561) := words_of_fast (by decide +kernel)

private theorem checked561 : ValidWords 561 :=
  words561_0

private theorem words562_0 : ((cutWords 562).toList.drop 0 |>.take 4).all (wordCheck 562) := words_of_fast (by decide +kernel)

private theorem checked562 : ValidWords 562 :=
  words562_0

private theorem words563_0 : ((cutWords 563).toList.drop 0 |>.take 9).all (wordCheck 563) := words_of_fast (by decide +kernel)

private theorem checked563 : ValidWords 563 :=
  words563_0

private theorem words564_0 : ((cutWords 564).toList.drop 0 |>.take 24).all (wordCheck 564) := words_of_fast (by decide +kernel)

private theorem words564_24 : ((cutWords 564).toList.drop 24 |>.take 24).all (wordCheck 564) := words_of_fast (by decide +kernel)

private theorem words564_48 : ((cutWords 564).toList.drop 48 |>.take 24).all (wordCheck 564) := words_of_fast (by decide +kernel)

private theorem words564_72 : ((cutWords 564).toList.drop 72 |>.take 24).all (wordCheck 564) := words_of_fast (by decide +kernel)

private theorem words564_96 : ((cutWords 564).toList.drop 96 |>.take 24).all (wordCheck 564) := words_of_fast (by decide +kernel)

private theorem words564_120 : ((cutWords 564).toList.drop 120 |>.take 24).all (wordCheck 564) := words_of_fast (by decide +kernel)

private theorem words564_144 : ((cutWords 564).toList.drop 144 |>.take 24).all (wordCheck 564) := words_of_fast (by decide +kernel)

private theorem words564_168 : ((cutWords 564).toList.drop 168 |>.take 24).all (wordCheck 564) := words_of_fast (by decide +kernel)

private theorem words564_192 : ((cutWords 564).toList.drop 192 |>.take 24).all (wordCheck 564) := words_of_fast (by decide +kernel)

private theorem words564_216 : ((cutWords 564).toList.drop 216 |>.take 24).all (wordCheck 564) := words_of_fast (by decide +kernel)

private theorem words564_240 : ((cutWords 564).toList.drop 240 |>.take 5).all (wordCheck 564) := words_of_fast (by decide +kernel)

private theorem checked564 : ValidWords 564 :=
  (all_join (all_join (all_join words564_0 words564_24) (all_join words564_48 (all_join words564_72 words564_96))) (all_join (all_join words564_120 (all_join words564_144 words564_168)) (all_join words564_192 (all_join words564_216 words564_240))))

theorem cutPart3 : AllOn ValidWords [557,558,559,560,561,562,563,564] :=
  ((((AllOn.one checked557).join (AllOn.one checked558)).join ((AllOn.one checked559).join (AllOn.one checked560))).join (((AllOn.one checked561).join (AllOn.one checked562)).join ((AllOn.one checked563).join (AllOn.one checked564))))

end ThreeProblems.FCNineCover.Double

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 131072
set_option maxHeartbeats 5000000

private theorem words565_0 : ((cutWords 565).toList.drop 0 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_24 : ((cutWords 565).toList.drop 24 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_48 : ((cutWords 565).toList.drop 48 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_72 : ((cutWords 565).toList.drop 72 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_96 : ((cutWords 565).toList.drop 96 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_120 : ((cutWords 565).toList.drop 120 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_144 : ((cutWords 565).toList.drop 144 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_168 : ((cutWords 565).toList.drop 168 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_192 : ((cutWords 565).toList.drop 192 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_216 : ((cutWords 565).toList.drop 216 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_240 : ((cutWords 565).toList.drop 240 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_264 : ((cutWords 565).toList.drop 264 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_288 : ((cutWords 565).toList.drop 288 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_312 : ((cutWords 565).toList.drop 312 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_336 : ((cutWords 565).toList.drop 336 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_360 : ((cutWords 565).toList.drop 360 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_384 : ((cutWords 565).toList.drop 384 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_408 : ((cutWords 565).toList.drop 408 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_432 : ((cutWords 565).toList.drop 432 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_456 : ((cutWords 565).toList.drop 456 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_480 : ((cutWords 565).toList.drop 480 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_504 : ((cutWords 565).toList.drop 504 |>.take 24).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem words565_528 : ((cutWords 565).toList.drop 528 |>.take 12).all (wordCheck 565) := words_of_fast (by decide +kernel)

private theorem checked565 : ValidWords 565 :=
  (all_join (all_join (all_join (all_join words565_0 words565_24) (all_join words565_48 (all_join words565_72 words565_96))) (all_join (all_join words565_120 (all_join words565_144 words565_168)) (all_join words565_192 (all_join words565_216 words565_240)))) (all_join (all_join (all_join words565_264 (all_join words565_288 words565_312)) (all_join words565_336 (all_join words565_360 words565_384))) (all_join (all_join words565_408 (all_join words565_432 words565_456)) (all_join words565_480 (all_join words565_504 words565_528)))))

private theorem words566_0 : ((cutWords 566).toList.drop 0 |>.take 24).all (wordCheck 566) := words_of_fast (by decide +kernel)

private theorem words566_24 : ((cutWords 566).toList.drop 24 |>.take 24).all (wordCheck 566) := words_of_fast (by decide +kernel)

private theorem words566_48 : ((cutWords 566).toList.drop 48 |>.take 24).all (wordCheck 566) := words_of_fast (by decide +kernel)

private theorem words566_72 : ((cutWords 566).toList.drop 72 |>.take 24).all (wordCheck 566) := words_of_fast (by decide +kernel)

private theorem words566_96 : ((cutWords 566).toList.drop 96 |>.take 24).all (wordCheck 566) := words_of_fast (by decide +kernel)

private theorem words566_120 : ((cutWords 566).toList.drop 120 |>.take 24).all (wordCheck 566) := words_of_fast (by decide +kernel)

private theorem words566_144 : ((cutWords 566).toList.drop 144 |>.take 24).all (wordCheck 566) := words_of_fast (by decide +kernel)

private theorem words566_168 : ((cutWords 566).toList.drop 168 |>.take 24).all (wordCheck 566) := words_of_fast (by decide +kernel)

private theorem words566_192 : ((cutWords 566).toList.drop 192 |>.take 24).all (wordCheck 566) := words_of_fast (by decide +kernel)

private theorem words566_216 : ((cutWords 566).toList.drop 216 |>.take 24).all (wordCheck 566) := words_of_fast (by decide +kernel)

private theorem words566_240 : ((cutWords 566).toList.drop 240 |>.take 5).all (wordCheck 566) := words_of_fast (by decide +kernel)

private theorem checked566 : ValidWords 566 :=
  (all_join (all_join (all_join words566_0 words566_24) (all_join words566_48 (all_join words566_72 words566_96))) (all_join (all_join words566_120 (all_join words566_144 words566_168)) (all_join words566_192 (all_join words566_216 words566_240))))

theorem cutPart4 : AllOn ValidWords [565,566] :=
  ((AllOn.one checked565).join (AllOn.one checked566))

end ThreeProblems.FCNineCover.Double

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 131072
set_option maxHeartbeats 5000000

private theorem words567_0 : ((cutWords 567).toList.drop 0 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_24 : ((cutWords 567).toList.drop 24 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_48 : ((cutWords 567).toList.drop 48 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_72 : ((cutWords 567).toList.drop 72 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_96 : ((cutWords 567).toList.drop 96 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_120 : ((cutWords 567).toList.drop 120 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_144 : ((cutWords 567).toList.drop 144 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_168 : ((cutWords 567).toList.drop 168 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_192 : ((cutWords 567).toList.drop 192 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_216 : ((cutWords 567).toList.drop 216 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_240 : ((cutWords 567).toList.drop 240 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_264 : ((cutWords 567).toList.drop 264 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_288 : ((cutWords 567).toList.drop 288 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_312 : ((cutWords 567).toList.drop 312 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_336 : ((cutWords 567).toList.drop 336 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_360 : ((cutWords 567).toList.drop 360 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_384 : ((cutWords 567).toList.drop 384 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_408 : ((cutWords 567).toList.drop 408 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_432 : ((cutWords 567).toList.drop 432 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_456 : ((cutWords 567).toList.drop 456 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_480 : ((cutWords 567).toList.drop 480 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_504 : ((cutWords 567).toList.drop 504 |>.take 24).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem words567_528 : ((cutWords 567).toList.drop 528 |>.take 12).all (wordCheck 567) := words_of_fast (by decide +kernel)

private theorem checked567 : ValidWords 567 :=
  (all_join (all_join (all_join (all_join words567_0 words567_24) (all_join words567_48 (all_join words567_72 words567_96))) (all_join (all_join words567_120 (all_join words567_144 words567_168)) (all_join words567_192 (all_join words567_216 words567_240)))) (all_join (all_join (all_join words567_264 (all_join words567_288 words567_312)) (all_join words567_336 (all_join words567_360 words567_384))) (all_join (all_join words567_408 (all_join words567_432 words567_456)) (all_join words567_480 (all_join words567_504 words567_528)))))

private theorem words569_0 : ((cutWords 569).toList.drop 0 |>.take 1).all (wordCheck 569) := words_of_fast (by decide +kernel)

private theorem checked569 : ValidWords 569 :=
  words569_0

private theorem words570_0 : ((cutWords 570).toList.drop 0 |>.take 1).all (wordCheck 570) := words_of_fast (by decide +kernel)

private theorem checked570 : ValidWords 570 :=
  words570_0

private theorem words571_0 : ((cutWords 571).toList.drop 0 |>.take 2).all (wordCheck 571) := words_of_fast (by decide +kernel)

private theorem checked571 : ValidWords 571 :=
  words571_0

private theorem words572_0 : ((cutWords 572).toList.drop 0 |>.take 1).all (wordCheck 572) := words_of_fast (by decide +kernel)

private theorem checked572 : ValidWords 572 :=
  words572_0

private theorem words573_0 : ((cutWords 573).toList.drop 0 |>.take 2).all (wordCheck 573) := words_of_fast (by decide +kernel)

private theorem checked573 : ValidWords 573 :=
  words573_0

private theorem words574_0 : ((cutWords 574).toList.drop 0 |>.take 6).all (wordCheck 574) := words_of_fast (by decide +kernel)

private theorem checked574 : ValidWords 574 :=
  words574_0

private theorem words575_0 : ((cutWords 575).toList.drop 0 |>.take 3).all (wordCheck 575) := words_of_fast (by decide +kernel)

private theorem checked575 : ValidWords 575 :=
  words575_0

private theorem words576_0 : ((cutWords 576).toList.drop 0 |>.take 7).all (wordCheck 576) := words_of_fast (by decide +kernel)

private theorem checked576 : ValidWords 576 :=
  words576_0

private theorem words577_0 : ((cutWords 577).toList.drop 0 |>.take 3).all (wordCheck 577) := words_of_fast (by decide +kernel)

private theorem checked577 : ValidWords 577 :=
  words577_0

private theorem words578_0 : ((cutWords 578).toList.drop 0 |>.take 7).all (wordCheck 578) := words_of_fast (by decide +kernel)

private theorem checked578 : ValidWords 578 :=
  words578_0

private theorem words594_0 : ((cutWords 594).toList.drop 0 |>.take 1).all (wordCheck 594) := words_of_fast (by decide +kernel)

private theorem checked594 : ValidWords 594 :=
  words594_0

private theorem words595_0 : ((cutWords 595).toList.drop 0 |>.take 3).all (wordCheck 595) := words_of_fast (by decide +kernel)

private theorem checked595 : ValidWords 595 :=
  words595_0

private theorem words596_0 : ((cutWords 596).toList.drop 0 |>.take 1).all (wordCheck 596) := words_of_fast (by decide +kernel)

private theorem checked596 : ValidWords 596 :=
  words596_0

private theorem words597_0 : ((cutWords 597).toList.drop 0 |>.take 3).all (wordCheck 597) := words_of_fast (by decide +kernel)

private theorem checked597 : ValidWords 597 :=
  words597_0

private theorem words602_0 : ((cutWords 602).toList.drop 0 |>.take 5).all (wordCheck 602) := words_of_fast (by decide +kernel)

private theorem checked602 : ValidWords 602 :=
  words602_0

private theorem words603_0 : ((cutWords 603).toList.drop 0 |>.take 15).all (wordCheck 603) := words_of_fast (by decide +kernel)

private theorem checked603 : ValidWords 603 :=
  words603_0

private theorem words607_0 : ((cutWords 607).toList.drop 0 |>.take 5).all (wordCheck 607) := words_of_fast (by decide +kernel)

private theorem checked607 : ValidWords 607 :=
  words607_0

private theorem words608_0 : ((cutWords 608).toList.drop 0 |>.take 15).all (wordCheck 608) := words_of_fast (by decide +kernel)

private theorem checked608 : ValidWords 608 :=
  words608_0

private theorem words609_0 : ((cutWords 609).toList.drop 0 |>.take 5).all (wordCheck 609) := words_of_fast (by decide +kernel)

private theorem checked609 : ValidWords 609 :=
  words609_0

private theorem words612_0 : ((cutWords 612).toList.drop 0 |>.take 5).all (wordCheck 612) := words_of_fast (by decide +kernel)

private theorem checked612 : ValidWords 612 :=
  words612_0

private theorem words784_0 : ((cutWords 784).toList.drop 0 |>.take 24).all (wordCheck 784) := words_of_fast (by decide +kernel)

private theorem words784_24 : ((cutWords 784).toList.drop 24 |>.take 24).all (wordCheck 784) := words_of_fast (by decide +kernel)

private theorem words784_48 : ((cutWords 784).toList.drop 48 |>.take 18).all (wordCheck 784) := words_of_fast (by decide +kernel)

private theorem checked784 : ValidWords 784 :=
  (all_join words784_0 (all_join words784_24 words784_48))

theorem cutPart5 : AllOn ValidWords [567,569,570,571,572,573,574,575,576,577,578,594,595,596,597,602,603,607,608,609,612,784] :=
  (((((AllOn.one checked567).join (AllOn.one checked569)).join ((AllOn.one checked570).join ((AllOn.one checked571).join (AllOn.one checked572)))).join (((AllOn.one checked573).join ((AllOn.one checked574).join (AllOn.one checked575))).join ((AllOn.one checked576).join ((AllOn.one checked577).join (AllOn.one checked578))))).join ((((AllOn.one checked594).join (AllOn.one checked595)).join ((AllOn.one checked596).join ((AllOn.one checked597).join (AllOn.one checked602)))).join (((AllOn.one checked603).join ((AllOn.one checked607).join (AllOn.one checked608))).join ((AllOn.one checked609).join ((AllOn.one checked612).join (AllOn.one checked784))))))

end ThreeProblems.FCNineCover.Double
