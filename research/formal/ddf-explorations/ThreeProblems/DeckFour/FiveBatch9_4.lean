import DeckFour.FivePredicate9

namespace FiveCover

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

private theorem checked_9_8192_8256 : Section checkRow9 8192 8256 :=
  test_section (by decide +kernel)

private theorem checked_9_8256_8320 : Section checkRow9 8256 8320 :=
  test_section (by decide +kernel)

private theorem checked_9_8320_8384 : Section checkRow9 8320 8384 :=
  test_section (by decide +kernel)

private theorem checked_9_8384_8448 : Section checkRow9 8384 8448 :=
  test_section (by decide +kernel)

private theorem checked_9_8448_8512 : Section checkRow9 8448 8512 :=
  test_section (by decide +kernel)

private theorem checked_9_8512_8576 : Section checkRow9 8512 8576 :=
  test_section (by decide +kernel)

private theorem checked_9_8576_8640 : Section checkRow9 8576 8640 :=
  test_section (by decide +kernel)

private theorem checked_9_8640_8704 : Section checkRow9 8640 8704 :=
  test_section (by decide +kernel)

private theorem checked_9_8704_8768 : Section checkRow9 8704 8768 :=
  test_section (by decide +kernel)

private theorem checked_9_8768_8832 : Section checkRow9 8768 8832 :=
  test_section (by decide +kernel)

private theorem checked_9_8832_8896 : Section checkRow9 8832 8896 :=
  test_section (by decide +kernel)

private theorem checked_9_8896_8960 : Section checkRow9 8896 8960 :=
  test_section (by decide +kernel)

private theorem checked_9_8960_9024 : Section checkRow9 8960 9024 :=
  test_section (by decide +kernel)

private theorem checked_9_9024_9088 : Section checkRow9 9024 9088 :=
  test_section (by decide +kernel)

private theorem checked_9_9088_9152 : Section checkRow9 9088 9152 :=
  test_section (by decide +kernel)

private theorem checked_9_9152_9216 : Section checkRow9 9152 9216 :=
  test_section (by decide +kernel)

private theorem checked_9_9216_9280 : Section checkRow9 9216 9280 :=
  test_section (by decide +kernel)

private theorem checked_9_9280_9344 : Section checkRow9 9280 9344 :=
  test_section (by decide +kernel)

private theorem checked_9_9344_9408 : Section checkRow9 9344 9408 :=
  test_section (by decide +kernel)

private theorem checked_9_9408_9472 : Section checkRow9 9408 9472 :=
  test_section (by decide +kernel)

private theorem checked_9_9472_9536 : Section checkRow9 9472 9536 :=
  test_section (by decide +kernel)

private theorem checked_9_9536_9600 : Section checkRow9 9536 9600 :=
  test_section (by decide +kernel)

private theorem checked_9_9600_9664 : Section checkRow9 9600 9664 :=
  test_section (by decide +kernel)

private theorem checked_9_9664_9728 : Section checkRow9 9664 9728 :=
  test_section (by decide +kernel)

private theorem checked_9_9728_9792 : Section checkRow9 9728 9792 :=
  test_section (by decide +kernel)

private theorem checked_9_9792_9856 : Section checkRow9 9792 9856 :=
  test_section (by decide +kernel)

private theorem checked_9_9856_9920 : Section checkRow9 9856 9920 :=
  test_section (by decide +kernel)

private theorem checked_9_9920_9984 : Section checkRow9 9920 9984 :=
  test_section (by decide +kernel)

private theorem checked_9_9984_10048 : Section checkRow9 9984 10048 :=
  test_section (by decide +kernel)

private theorem checked_9_10048_10112 : Section checkRow9 10048 10112 :=
  test_section (by decide +kernel)

private theorem checked_9_10112_10176 : Section checkRow9 10112 10176 :=
  test_section (by decide +kernel)

private theorem checked_9_10176_10240 : Section checkRow9 10176 10240 :=
  test_section (by decide +kernel)

theorem range_9_4 : Section checkRow9 8192 10240 :=
  (combine_sections (combine_sections (combine_sections (combine_sections (combine_sections checked_9_8192_8256 checked_9_8256_8320) (combine_sections checked_9_8320_8384 checked_9_8384_8448)) (combine_sections (combine_sections checked_9_8448_8512 checked_9_8512_8576) (combine_sections checked_9_8576_8640 checked_9_8640_8704))) (combine_sections (combine_sections (combine_sections checked_9_8704_8768 checked_9_8768_8832) (combine_sections checked_9_8832_8896 checked_9_8896_8960)) (combine_sections (combine_sections checked_9_8960_9024 checked_9_9024_9088) (combine_sections checked_9_9088_9152 checked_9_9152_9216)))) (combine_sections (combine_sections (combine_sections (combine_sections checked_9_9216_9280 checked_9_9280_9344) (combine_sections checked_9_9344_9408 checked_9_9408_9472)) (combine_sections (combine_sections checked_9_9472_9536 checked_9_9536_9600) (combine_sections checked_9_9600_9664 checked_9_9664_9728))) (combine_sections (combine_sections (combine_sections checked_9_9728_9792 checked_9_9792_9856) (combine_sections checked_9_9856_9920 checked_9_9920_9984)) (combine_sections (combine_sections checked_9_9984_10048 checked_9_10048_10112) (combine_sections checked_9_10112_10176 checked_9_10176_10240)))))

end FiveCover
