import DeckFour.FivePredicate9

namespace FiveCover

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

private theorem checked_9_12288_12352 : Section checkRow9 12288 12352 :=
  test_section (by decide +kernel)

private theorem checked_9_12352_12416 : Section checkRow9 12352 12416 :=
  test_section (by decide +kernel)

private theorem checked_9_12416_12480 : Section checkRow9 12416 12480 :=
  test_section (by decide +kernel)

private theorem checked_9_12480_12544 : Section checkRow9 12480 12544 :=
  test_section (by decide +kernel)

private theorem checked_9_12544_12608 : Section checkRow9 12544 12608 :=
  test_section (by decide +kernel)

private theorem checked_9_12608_12672 : Section checkRow9 12608 12672 :=
  test_section (by decide +kernel)

private theorem checked_9_12672_12736 : Section checkRow9 12672 12736 :=
  test_section (by decide +kernel)

private theorem checked_9_12736_12800 : Section checkRow9 12736 12800 :=
  test_section (by decide +kernel)

private theorem checked_9_12800_12864 : Section checkRow9 12800 12864 :=
  test_section (by decide +kernel)

private theorem checked_9_12864_12928 : Section checkRow9 12864 12928 :=
  test_section (by decide +kernel)

private theorem checked_9_12928_12992 : Section checkRow9 12928 12992 :=
  test_section (by decide +kernel)

private theorem checked_9_12992_13056 : Section checkRow9 12992 13056 :=
  test_section (by decide +kernel)

private theorem checked_9_13056_13120 : Section checkRow9 13056 13120 :=
  test_section (by decide +kernel)

private theorem checked_9_13120_13184 : Section checkRow9 13120 13184 :=
  test_section (by decide +kernel)

private theorem checked_9_13184_13248 : Section checkRow9 13184 13248 :=
  test_section (by decide +kernel)

private theorem checked_9_13248_13312 : Section checkRow9 13248 13312 :=
  test_section (by decide +kernel)

private theorem checked_9_13312_13376 : Section checkRow9 13312 13376 :=
  test_section (by decide +kernel)

private theorem checked_9_13376_13440 : Section checkRow9 13376 13440 :=
  test_section (by decide +kernel)

private theorem checked_9_13440_13504 : Section checkRow9 13440 13504 :=
  test_section (by decide +kernel)

private theorem checked_9_13504_13568 : Section checkRow9 13504 13568 :=
  test_section (by decide +kernel)

private theorem checked_9_13568_13632 : Section checkRow9 13568 13632 :=
  test_section (by decide +kernel)

private theorem checked_9_13632_13696 : Section checkRow9 13632 13696 :=
  test_section (by decide +kernel)

private theorem checked_9_13696_13760 : Section checkRow9 13696 13760 :=
  test_section (by decide +kernel)

private theorem checked_9_13760_13824 : Section checkRow9 13760 13824 :=
  test_section (by decide +kernel)

private theorem checked_9_13824_13888 : Section checkRow9 13824 13888 :=
  test_section (by decide +kernel)

private theorem checked_9_13888_13952 : Section checkRow9 13888 13952 :=
  test_section (by decide +kernel)

private theorem checked_9_13952_14016 : Section checkRow9 13952 14016 :=
  test_section (by decide +kernel)

private theorem checked_9_14016_14080 : Section checkRow9 14016 14080 :=
  test_section (by decide +kernel)

private theorem checked_9_14080_14144 : Section checkRow9 14080 14144 :=
  test_section (by decide +kernel)

private theorem checked_9_14144_14208 : Section checkRow9 14144 14208 :=
  test_section (by decide +kernel)

private theorem checked_9_14208_14272 : Section checkRow9 14208 14272 :=
  test_section (by decide +kernel)

private theorem checked_9_14272_14336 : Section checkRow9 14272 14336 :=
  test_section (by decide +kernel)

theorem range_9_6 : Section checkRow9 12288 14336 :=
  (combine_sections (combine_sections (combine_sections (combine_sections (combine_sections checked_9_12288_12352 checked_9_12352_12416) (combine_sections checked_9_12416_12480 checked_9_12480_12544)) (combine_sections (combine_sections checked_9_12544_12608 checked_9_12608_12672) (combine_sections checked_9_12672_12736 checked_9_12736_12800))) (combine_sections (combine_sections (combine_sections checked_9_12800_12864 checked_9_12864_12928) (combine_sections checked_9_12928_12992 checked_9_12992_13056)) (combine_sections (combine_sections checked_9_13056_13120 checked_9_13120_13184) (combine_sections checked_9_13184_13248 checked_9_13248_13312)))) (combine_sections (combine_sections (combine_sections (combine_sections checked_9_13312_13376 checked_9_13376_13440) (combine_sections checked_9_13440_13504 checked_9_13504_13568)) (combine_sections (combine_sections checked_9_13568_13632 checked_9_13632_13696) (combine_sections checked_9_13696_13760 checked_9_13760_13824))) (combine_sections (combine_sections (combine_sections checked_9_13824_13888 checked_9_13888_13952) (combine_sections checked_9_13952_14016 checked_9_14016_14080)) (combine_sections (combine_sections checked_9_14080_14144 checked_9_14144_14208) (combine_sections checked_9_14208_14272 checked_9_14272_14336)))))

end FiveCover
