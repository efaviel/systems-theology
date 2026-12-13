import DeckFour.FivePredicate9

namespace FiveCover

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

private theorem checked_9_4096_4160 : Section checkRow9 4096 4160 :=
  test_section (by decide +kernel)

private theorem checked_9_4160_4224 : Section checkRow9 4160 4224 :=
  test_section (by decide +kernel)

private theorem checked_9_4224_4288 : Section checkRow9 4224 4288 :=
  test_section (by decide +kernel)

private theorem checked_9_4288_4352 : Section checkRow9 4288 4352 :=
  test_section (by decide +kernel)

private theorem checked_9_4352_4416 : Section checkRow9 4352 4416 :=
  test_section (by decide +kernel)

private theorem checked_9_4416_4480 : Section checkRow9 4416 4480 :=
  test_section (by decide +kernel)

private theorem checked_9_4480_4544 : Section checkRow9 4480 4544 :=
  test_section (by decide +kernel)

private theorem checked_9_4544_4608 : Section checkRow9 4544 4608 :=
  test_section (by decide +kernel)

private theorem checked_9_4608_4672 : Section checkRow9 4608 4672 :=
  test_section (by decide +kernel)

private theorem checked_9_4672_4736 : Section checkRow9 4672 4736 :=
  test_section (by decide +kernel)

private theorem checked_9_4736_4800 : Section checkRow9 4736 4800 :=
  test_section (by decide +kernel)

private theorem checked_9_4800_4864 : Section checkRow9 4800 4864 :=
  test_section (by decide +kernel)

private theorem checked_9_4864_4928 : Section checkRow9 4864 4928 :=
  test_section (by decide +kernel)

private theorem checked_9_4928_4992 : Section checkRow9 4928 4992 :=
  test_section (by decide +kernel)

private theorem checked_9_4992_5056 : Section checkRow9 4992 5056 :=
  test_section (by decide +kernel)

private theorem checked_9_5056_5120 : Section checkRow9 5056 5120 :=
  test_section (by decide +kernel)

private theorem checked_9_5120_5184 : Section checkRow9 5120 5184 :=
  test_section (by decide +kernel)

private theorem checked_9_5184_5248 : Section checkRow9 5184 5248 :=
  test_section (by decide +kernel)

private theorem checked_9_5248_5312 : Section checkRow9 5248 5312 :=
  test_section (by decide +kernel)

private theorem checked_9_5312_5376 : Section checkRow9 5312 5376 :=
  test_section (by decide +kernel)

private theorem checked_9_5376_5440 : Section checkRow9 5376 5440 :=
  test_section (by decide +kernel)

private theorem checked_9_5440_5504 : Section checkRow9 5440 5504 :=
  test_section (by decide +kernel)

private theorem checked_9_5504_5568 : Section checkRow9 5504 5568 :=
  test_section (by decide +kernel)

private theorem checked_9_5568_5632 : Section checkRow9 5568 5632 :=
  test_section (by decide +kernel)

private theorem checked_9_5632_5696 : Section checkRow9 5632 5696 :=
  test_section (by decide +kernel)

private theorem checked_9_5696_5760 : Section checkRow9 5696 5760 :=
  test_section (by decide +kernel)

private theorem checked_9_5760_5824 : Section checkRow9 5760 5824 :=
  test_section (by decide +kernel)

private theorem checked_9_5824_5888 : Section checkRow9 5824 5888 :=
  test_section (by decide +kernel)

private theorem checked_9_5888_5952 : Section checkRow9 5888 5952 :=
  test_section (by decide +kernel)

private theorem checked_9_5952_6016 : Section checkRow9 5952 6016 :=
  test_section (by decide +kernel)

private theorem checked_9_6016_6080 : Section checkRow9 6016 6080 :=
  test_section (by decide +kernel)

private theorem checked_9_6080_6144 : Section checkRow9 6080 6144 :=
  test_section (by decide +kernel)

theorem range_9_2 : Section checkRow9 4096 6144 :=
  (combine_sections (combine_sections (combine_sections (combine_sections (combine_sections checked_9_4096_4160 checked_9_4160_4224) (combine_sections checked_9_4224_4288 checked_9_4288_4352)) (combine_sections (combine_sections checked_9_4352_4416 checked_9_4416_4480) (combine_sections checked_9_4480_4544 checked_9_4544_4608))) (combine_sections (combine_sections (combine_sections checked_9_4608_4672 checked_9_4672_4736) (combine_sections checked_9_4736_4800 checked_9_4800_4864)) (combine_sections (combine_sections checked_9_4864_4928 checked_9_4928_4992) (combine_sections checked_9_4992_5056 checked_9_5056_5120)))) (combine_sections (combine_sections (combine_sections (combine_sections checked_9_5120_5184 checked_9_5184_5248) (combine_sections checked_9_5248_5312 checked_9_5312_5376)) (combine_sections (combine_sections checked_9_5376_5440 checked_9_5440_5504) (combine_sections checked_9_5504_5568 checked_9_5568_5632))) (combine_sections (combine_sections (combine_sections checked_9_5632_5696 checked_9_5696_5760) (combine_sections checked_9_5760_5824 checked_9_5824_5888)) (combine_sections (combine_sections checked_9_5888_5952 checked_9_5952_6016) (combine_sections checked_9_6016_6080 checked_9_6080_6144)))))

end FiveCover
