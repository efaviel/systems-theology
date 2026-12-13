import DeckFour.FivePredicate9

namespace FiveCover

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

private theorem checked_9_0_64 : Section checkRow9 0 64 :=
  test_section (by decide +kernel)

private theorem checked_9_64_128 : Section checkRow9 64 128 :=
  test_section (by decide +kernel)

private theorem checked_9_128_192 : Section checkRow9 128 192 :=
  test_section (by decide +kernel)

private theorem checked_9_192_256 : Section checkRow9 192 256 :=
  test_section (by decide +kernel)

private theorem checked_9_256_320 : Section checkRow9 256 320 :=
  test_section (by decide +kernel)

private theorem checked_9_320_384 : Section checkRow9 320 384 :=
  test_section (by decide +kernel)

private theorem checked_9_384_448 : Section checkRow9 384 448 :=
  test_section (by decide +kernel)

private theorem checked_9_448_512 : Section checkRow9 448 512 :=
  test_section (by decide +kernel)

private theorem checked_9_512_576 : Section checkRow9 512 576 :=
  test_section (by decide +kernel)

private theorem checked_9_576_640 : Section checkRow9 576 640 :=
  test_section (by decide +kernel)

private theorem checked_9_640_704 : Section checkRow9 640 704 :=
  test_section (by decide +kernel)

private theorem checked_9_704_768 : Section checkRow9 704 768 :=
  test_section (by decide +kernel)

private theorem checked_9_768_832 : Section checkRow9 768 832 :=
  test_section (by decide +kernel)

private theorem checked_9_832_896 : Section checkRow9 832 896 :=
  test_section (by decide +kernel)

private theorem checked_9_896_960 : Section checkRow9 896 960 :=
  test_section (by decide +kernel)

private theorem checked_9_960_1024 : Section checkRow9 960 1024 :=
  test_section (by decide +kernel)

private theorem checked_9_1024_1088 : Section checkRow9 1024 1088 :=
  test_section (by decide +kernel)

private theorem checked_9_1088_1152 : Section checkRow9 1088 1152 :=
  test_section (by decide +kernel)

private theorem checked_9_1152_1216 : Section checkRow9 1152 1216 :=
  test_section (by decide +kernel)

private theorem checked_9_1216_1280 : Section checkRow9 1216 1280 :=
  test_section (by decide +kernel)

private theorem checked_9_1280_1344 : Section checkRow9 1280 1344 :=
  test_section (by decide +kernel)

private theorem checked_9_1344_1408 : Section checkRow9 1344 1408 :=
  test_section (by decide +kernel)

private theorem checked_9_1408_1472 : Section checkRow9 1408 1472 :=
  test_section (by decide +kernel)

private theorem checked_9_1472_1536 : Section checkRow9 1472 1536 :=
  test_section (by decide +kernel)

private theorem checked_9_1536_1600 : Section checkRow9 1536 1600 :=
  test_section (by decide +kernel)

private theorem checked_9_1600_1664 : Section checkRow9 1600 1664 :=
  test_section (by decide +kernel)

private theorem checked_9_1664_1728 : Section checkRow9 1664 1728 :=
  test_section (by decide +kernel)

private theorem checked_9_1728_1792 : Section checkRow9 1728 1792 :=
  test_section (by decide +kernel)

private theorem checked_9_1792_1856 : Section checkRow9 1792 1856 :=
  test_section (by decide +kernel)

private theorem checked_9_1856_1920 : Section checkRow9 1856 1920 :=
  test_section (by decide +kernel)

private theorem checked_9_1920_1984 : Section checkRow9 1920 1984 :=
  test_section (by decide +kernel)

private theorem checked_9_1984_2048 : Section checkRow9 1984 2048 :=
  test_section (by decide +kernel)

theorem range_9_0 : Section checkRow9 0 2048 :=
  (combine_sections (combine_sections (combine_sections (combine_sections (combine_sections checked_9_0_64 checked_9_64_128) (combine_sections checked_9_128_192 checked_9_192_256)) (combine_sections (combine_sections checked_9_256_320 checked_9_320_384) (combine_sections checked_9_384_448 checked_9_448_512))) (combine_sections (combine_sections (combine_sections checked_9_512_576 checked_9_576_640) (combine_sections checked_9_640_704 checked_9_704_768)) (combine_sections (combine_sections checked_9_768_832 checked_9_832_896) (combine_sections checked_9_896_960 checked_9_960_1024)))) (combine_sections (combine_sections (combine_sections (combine_sections checked_9_1024_1088 checked_9_1088_1152) (combine_sections checked_9_1152_1216 checked_9_1216_1280)) (combine_sections (combine_sections checked_9_1280_1344 checked_9_1344_1408) (combine_sections checked_9_1408_1472 checked_9_1472_1536))) (combine_sections (combine_sections (combine_sections checked_9_1536_1600 checked_9_1600_1664) (combine_sections checked_9_1664_1728 checked_9_1728_1792)) (combine_sections (combine_sections checked_9_1792_1856 checked_9_1856_1920) (combine_sections checked_9_1920_1984 checked_9_1984_2048)))))

end FiveCover
