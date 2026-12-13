import DeckFour.FivePredicate8

namespace FiveCover

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

private theorem checked_8_0_64 : Section checkRow8 0 64 :=
  test_section (by decide +kernel)

private theorem checked_8_64_128 : Section checkRow8 64 128 :=
  test_section (by decide +kernel)

private theorem checked_8_128_192 : Section checkRow8 128 192 :=
  test_section (by decide +kernel)

private theorem checked_8_192_256 : Section checkRow8 192 256 :=
  test_section (by decide +kernel)

private theorem checked_8_256_320 : Section checkRow8 256 320 :=
  test_section (by decide +kernel)

private theorem checked_8_320_384 : Section checkRow8 320 384 :=
  test_section (by decide +kernel)

private theorem checked_8_384_448 : Section checkRow8 384 448 :=
  test_section (by decide +kernel)

private theorem checked_8_448_512 : Section checkRow8 448 512 :=
  test_section (by decide +kernel)

private theorem checked_8_512_576 : Section checkRow8 512 576 :=
  test_section (by decide +kernel)

private theorem checked_8_576_640 : Section checkRow8 576 640 :=
  test_section (by decide +kernel)

private theorem checked_8_640_704 : Section checkRow8 640 704 :=
  test_section (by decide +kernel)

private theorem checked_8_704_768 : Section checkRow8 704 768 :=
  test_section (by decide +kernel)

private theorem checked_8_768_832 : Section checkRow8 768 832 :=
  test_section (by decide +kernel)

private theorem checked_8_832_896 : Section checkRow8 832 896 :=
  test_section (by decide +kernel)

private theorem checked_8_896_960 : Section checkRow8 896 960 :=
  test_section (by decide +kernel)

private theorem checked_8_960_1024 : Section checkRow8 960 1024 :=
  test_section (by decide +kernel)

private theorem checked_8_1024_1088 : Section checkRow8 1024 1088 :=
  test_section (by decide +kernel)

private theorem checked_8_1088_1152 : Section checkRow8 1088 1152 :=
  test_section (by decide +kernel)

private theorem checked_8_1152_1216 : Section checkRow8 1152 1216 :=
  test_section (by decide +kernel)

private theorem checked_8_1216_1280 : Section checkRow8 1216 1280 :=
  test_section (by decide +kernel)

private theorem checked_8_1280_1344 : Section checkRow8 1280 1344 :=
  test_section (by decide +kernel)

private theorem checked_8_1344_1408 : Section checkRow8 1344 1408 :=
  test_section (by decide +kernel)

private theorem checked_8_1408_1472 : Section checkRow8 1408 1472 :=
  test_section (by decide +kernel)

private theorem checked_8_1472_1536 : Section checkRow8 1472 1536 :=
  test_section (by decide +kernel)

private theorem checked_8_1536_1600 : Section checkRow8 1536 1600 :=
  test_section (by decide +kernel)

private theorem checked_8_1600_1664 : Section checkRow8 1600 1664 :=
  test_section (by decide +kernel)

private theorem checked_8_1664_1728 : Section checkRow8 1664 1728 :=
  test_section (by decide +kernel)

private theorem checked_8_1728_1792 : Section checkRow8 1728 1792 :=
  test_section (by decide +kernel)

private theorem checked_8_1792_1856 : Section checkRow8 1792 1856 :=
  test_section (by decide +kernel)

private theorem checked_8_1856_1920 : Section checkRow8 1856 1920 :=
  test_section (by decide +kernel)

private theorem checked_8_1920_1984 : Section checkRow8 1920 1984 :=
  test_section (by decide +kernel)

private theorem checked_8_1984_2045 : Section checkRow8 1984 2045 :=
  test_section (by decide +kernel)

theorem range_8_0 : Section checkRow8 0 2045 :=
  (combine_sections (combine_sections (combine_sections (combine_sections (combine_sections checked_8_0_64 checked_8_64_128) (combine_sections checked_8_128_192 checked_8_192_256)) (combine_sections (combine_sections checked_8_256_320 checked_8_320_384) (combine_sections checked_8_384_448 checked_8_448_512))) (combine_sections (combine_sections (combine_sections checked_8_512_576 checked_8_576_640) (combine_sections checked_8_640_704 checked_8_704_768)) (combine_sections (combine_sections checked_8_768_832 checked_8_832_896) (combine_sections checked_8_896_960 checked_8_960_1024)))) (combine_sections (combine_sections (combine_sections (combine_sections checked_8_1024_1088 checked_8_1088_1152) (combine_sections checked_8_1152_1216 checked_8_1216_1280)) (combine_sections (combine_sections checked_8_1280_1344 checked_8_1344_1408) (combine_sections checked_8_1408_1472 checked_8_1472_1536))) (combine_sections (combine_sections (combine_sections checked_8_1536_1600 checked_8_1600_1664) (combine_sections checked_8_1664_1728 checked_8_1728_1792)) (combine_sections (combine_sections checked_8_1792_1856 checked_8_1856_1920) (combine_sections checked_8_1920_1984 checked_8_1984_2045)))))

end FiveCover
