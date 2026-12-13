import DeckFour.FivePredicate9

namespace FiveCover

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

private theorem checked_9_2048_2112 : Section checkRow9 2048 2112 :=
  test_section (by decide +kernel)

private theorem checked_9_2112_2176 : Section checkRow9 2112 2176 :=
  test_section (by decide +kernel)

private theorem checked_9_2176_2240 : Section checkRow9 2176 2240 :=
  test_section (by decide +kernel)

private theorem checked_9_2240_2304 : Section checkRow9 2240 2304 :=
  test_section (by decide +kernel)

private theorem checked_9_2304_2368 : Section checkRow9 2304 2368 :=
  test_section (by decide +kernel)

private theorem checked_9_2368_2432 : Section checkRow9 2368 2432 :=
  test_section (by decide +kernel)

private theorem checked_9_2432_2496 : Section checkRow9 2432 2496 :=
  test_section (by decide +kernel)

private theorem checked_9_2496_2560 : Section checkRow9 2496 2560 :=
  test_section (by decide +kernel)

private theorem checked_9_2560_2624 : Section checkRow9 2560 2624 :=
  test_section (by decide +kernel)

private theorem checked_9_2624_2688 : Section checkRow9 2624 2688 :=
  test_section (by decide +kernel)

private theorem checked_9_2688_2752 : Section checkRow9 2688 2752 :=
  test_section (by decide +kernel)

private theorem checked_9_2752_2816 : Section checkRow9 2752 2816 :=
  test_section (by decide +kernel)

private theorem checked_9_2816_2880 : Section checkRow9 2816 2880 :=
  test_section (by decide +kernel)

private theorem checked_9_2880_2944 : Section checkRow9 2880 2944 :=
  test_section (by decide +kernel)

private theorem checked_9_2944_3008 : Section checkRow9 2944 3008 :=
  test_section (by decide +kernel)

private theorem checked_9_3008_3072 : Section checkRow9 3008 3072 :=
  test_section (by decide +kernel)

private theorem checked_9_3072_3136 : Section checkRow9 3072 3136 :=
  test_section (by decide +kernel)

private theorem checked_9_3136_3200 : Section checkRow9 3136 3200 :=
  test_section (by decide +kernel)

private theorem checked_9_3200_3264 : Section checkRow9 3200 3264 :=
  test_section (by decide +kernel)

private theorem checked_9_3264_3328 : Section checkRow9 3264 3328 :=
  test_section (by decide +kernel)

private theorem checked_9_3328_3392 : Section checkRow9 3328 3392 :=
  test_section (by decide +kernel)

private theorem checked_9_3392_3456 : Section checkRow9 3392 3456 :=
  test_section (by decide +kernel)

private theorem checked_9_3456_3520 : Section checkRow9 3456 3520 :=
  test_section (by decide +kernel)

private theorem checked_9_3520_3584 : Section checkRow9 3520 3584 :=
  test_section (by decide +kernel)

private theorem checked_9_3584_3648 : Section checkRow9 3584 3648 :=
  test_section (by decide +kernel)

private theorem checked_9_3648_3712 : Section checkRow9 3648 3712 :=
  test_section (by decide +kernel)

private theorem checked_9_3712_3776 : Section checkRow9 3712 3776 :=
  test_section (by decide +kernel)

private theorem checked_9_3776_3840 : Section checkRow9 3776 3840 :=
  test_section (by decide +kernel)

private theorem checked_9_3840_3904 : Section checkRow9 3840 3904 :=
  test_section (by decide +kernel)

private theorem checked_9_3904_3968 : Section checkRow9 3904 3968 :=
  test_section (by decide +kernel)

private theorem checked_9_3968_4032 : Section checkRow9 3968 4032 :=
  test_section (by decide +kernel)

private theorem checked_9_4032_4096 : Section checkRow9 4032 4096 :=
  test_section (by decide +kernel)

theorem range_9_1 : Section checkRow9 2048 4096 :=
  (combine_sections (combine_sections (combine_sections (combine_sections (combine_sections checked_9_2048_2112 checked_9_2112_2176) (combine_sections checked_9_2176_2240 checked_9_2240_2304)) (combine_sections (combine_sections checked_9_2304_2368 checked_9_2368_2432) (combine_sections checked_9_2432_2496 checked_9_2496_2560))) (combine_sections (combine_sections (combine_sections checked_9_2560_2624 checked_9_2624_2688) (combine_sections checked_9_2688_2752 checked_9_2752_2816)) (combine_sections (combine_sections checked_9_2816_2880 checked_9_2880_2944) (combine_sections checked_9_2944_3008 checked_9_3008_3072)))) (combine_sections (combine_sections (combine_sections (combine_sections checked_9_3072_3136 checked_9_3136_3200) (combine_sections checked_9_3200_3264 checked_9_3264_3328)) (combine_sections (combine_sections checked_9_3328_3392 checked_9_3392_3456) (combine_sections checked_9_3456_3520 checked_9_3520_3584))) (combine_sections (combine_sections (combine_sections checked_9_3584_3648 checked_9_3648_3712) (combine_sections checked_9_3712_3776 checked_9_3776_3840)) (combine_sections (combine_sections checked_9_3840_3904 checked_9_3904_3968) (combine_sections checked_9_3968_4032 checked_9_4032_4096)))))

end FiveCover
