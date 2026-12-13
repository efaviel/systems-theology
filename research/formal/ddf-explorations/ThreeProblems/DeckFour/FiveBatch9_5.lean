import DeckFour.FivePredicate9

namespace FiveCover

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

private theorem checked_9_10240_10304 : Section checkRow9 10240 10304 :=
  test_section (by decide +kernel)

private theorem checked_9_10304_10368 : Section checkRow9 10304 10368 :=
  test_section (by decide +kernel)

private theorem checked_9_10368_10432 : Section checkRow9 10368 10432 :=
  test_section (by decide +kernel)

private theorem checked_9_10432_10496 : Section checkRow9 10432 10496 :=
  test_section (by decide +kernel)

private theorem checked_9_10496_10560 : Section checkRow9 10496 10560 :=
  test_section (by decide +kernel)

private theorem checked_9_10560_10624 : Section checkRow9 10560 10624 :=
  test_section (by decide +kernel)

private theorem checked_9_10624_10688 : Section checkRow9 10624 10688 :=
  test_section (by decide +kernel)

private theorem checked_9_10688_10752 : Section checkRow9 10688 10752 :=
  test_section (by decide +kernel)

private theorem checked_9_10752_10816 : Section checkRow9 10752 10816 :=
  test_section (by decide +kernel)

private theorem checked_9_10816_10880 : Section checkRow9 10816 10880 :=
  test_section (by decide +kernel)

private theorem checked_9_10880_10944 : Section checkRow9 10880 10944 :=
  test_section (by decide +kernel)

private theorem checked_9_10944_11008 : Section checkRow9 10944 11008 :=
  test_section (by decide +kernel)

private theorem checked_9_11008_11072 : Section checkRow9 11008 11072 :=
  test_section (by decide +kernel)

private theorem checked_9_11072_11136 : Section checkRow9 11072 11136 :=
  test_section (by decide +kernel)

private theorem checked_9_11136_11200 : Section checkRow9 11136 11200 :=
  test_section (by decide +kernel)

private theorem checked_9_11200_11264 : Section checkRow9 11200 11264 :=
  test_section (by decide +kernel)

private theorem checked_9_11264_11328 : Section checkRow9 11264 11328 :=
  test_section (by decide +kernel)

private theorem checked_9_11328_11392 : Section checkRow9 11328 11392 :=
  test_section (by decide +kernel)

private theorem checked_9_11392_11456 : Section checkRow9 11392 11456 :=
  test_section (by decide +kernel)

private theorem checked_9_11456_11520 : Section checkRow9 11456 11520 :=
  test_section (by decide +kernel)

private theorem checked_9_11520_11584 : Section checkRow9 11520 11584 :=
  test_section (by decide +kernel)

private theorem checked_9_11584_11648 : Section checkRow9 11584 11648 :=
  test_section (by decide +kernel)

private theorem checked_9_11648_11712 : Section checkRow9 11648 11712 :=
  test_section (by decide +kernel)

private theorem checked_9_11712_11776 : Section checkRow9 11712 11776 :=
  test_section (by decide +kernel)

private theorem checked_9_11776_11840 : Section checkRow9 11776 11840 :=
  test_section (by decide +kernel)

private theorem checked_9_11840_11904 : Section checkRow9 11840 11904 :=
  test_section (by decide +kernel)

private theorem checked_9_11904_11968 : Section checkRow9 11904 11968 :=
  test_section (by decide +kernel)

private theorem checked_9_11968_12032 : Section checkRow9 11968 12032 :=
  test_section (by decide +kernel)

private theorem checked_9_12032_12096 : Section checkRow9 12032 12096 :=
  test_section (by decide +kernel)

private theorem checked_9_12096_12160 : Section checkRow9 12096 12160 :=
  test_section (by decide +kernel)

private theorem checked_9_12160_12224 : Section checkRow9 12160 12224 :=
  test_section (by decide +kernel)

private theorem checked_9_12224_12288 : Section checkRow9 12224 12288 :=
  test_section (by decide +kernel)

theorem range_9_5 : Section checkRow9 10240 12288 :=
  (combine_sections (combine_sections (combine_sections (combine_sections (combine_sections checked_9_10240_10304 checked_9_10304_10368) (combine_sections checked_9_10368_10432 checked_9_10432_10496)) (combine_sections (combine_sections checked_9_10496_10560 checked_9_10560_10624) (combine_sections checked_9_10624_10688 checked_9_10688_10752))) (combine_sections (combine_sections (combine_sections checked_9_10752_10816 checked_9_10816_10880) (combine_sections checked_9_10880_10944 checked_9_10944_11008)) (combine_sections (combine_sections checked_9_11008_11072 checked_9_11072_11136) (combine_sections checked_9_11136_11200 checked_9_11200_11264)))) (combine_sections (combine_sections (combine_sections (combine_sections checked_9_11264_11328 checked_9_11328_11392) (combine_sections checked_9_11392_11456 checked_9_11456_11520)) (combine_sections (combine_sections checked_9_11520_11584 checked_9_11584_11648) (combine_sections checked_9_11648_11712 checked_9_11712_11776))) (combine_sections (combine_sections (combine_sections checked_9_11776_11840 checked_9_11840_11904) (combine_sections checked_9_11904_11968 checked_9_11968_12032)) (combine_sections (combine_sections checked_9_12032_12096 checked_9_12096_12160) (combine_sections checked_9_12160_12224 checked_9_12224_12288)))))

end FiveCover
