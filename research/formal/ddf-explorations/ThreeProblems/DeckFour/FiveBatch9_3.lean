import DeckFour.FivePredicate9

namespace FiveCover

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

private theorem checked_9_6144_6208 : Section checkRow9 6144 6208 :=
  test_section (by decide +kernel)

private theorem checked_9_6208_6272 : Section checkRow9 6208 6272 :=
  test_section (by decide +kernel)

private theorem checked_9_6272_6336 : Section checkRow9 6272 6336 :=
  test_section (by decide +kernel)

private theorem checked_9_6336_6400 : Section checkRow9 6336 6400 :=
  test_section (by decide +kernel)

private theorem checked_9_6400_6464 : Section checkRow9 6400 6464 :=
  test_section (by decide +kernel)

private theorem checked_9_6464_6528 : Section checkRow9 6464 6528 :=
  test_section (by decide +kernel)

private theorem checked_9_6528_6592 : Section checkRow9 6528 6592 :=
  test_section (by decide +kernel)

private theorem checked_9_6592_6656 : Section checkRow9 6592 6656 :=
  test_section (by decide +kernel)

private theorem checked_9_6656_6720 : Section checkRow9 6656 6720 :=
  test_section (by decide +kernel)

private theorem checked_9_6720_6784 : Section checkRow9 6720 6784 :=
  test_section (by decide +kernel)

private theorem checked_9_6784_6848 : Section checkRow9 6784 6848 :=
  test_section (by decide +kernel)

private theorem checked_9_6848_6912 : Section checkRow9 6848 6912 :=
  test_section (by decide +kernel)

private theorem checked_9_6912_6976 : Section checkRow9 6912 6976 :=
  test_section (by decide +kernel)

private theorem checked_9_6976_7040 : Section checkRow9 6976 7040 :=
  test_section (by decide +kernel)

private theorem checked_9_7040_7104 : Section checkRow9 7040 7104 :=
  test_section (by decide +kernel)

private theorem checked_9_7104_7168 : Section checkRow9 7104 7168 :=
  test_section (by decide +kernel)

private theorem checked_9_7168_7232 : Section checkRow9 7168 7232 :=
  test_section (by decide +kernel)

private theorem checked_9_7232_7296 : Section checkRow9 7232 7296 :=
  test_section (by decide +kernel)

private theorem checked_9_7296_7360 : Section checkRow9 7296 7360 :=
  test_section (by decide +kernel)

private theorem checked_9_7360_7424 : Section checkRow9 7360 7424 :=
  test_section (by decide +kernel)

private theorem checked_9_7424_7488 : Section checkRow9 7424 7488 :=
  test_section (by decide +kernel)

private theorem checked_9_7488_7552 : Section checkRow9 7488 7552 :=
  test_section (by decide +kernel)

private theorem checked_9_7552_7616 : Section checkRow9 7552 7616 :=
  test_section (by decide +kernel)

private theorem checked_9_7616_7680 : Section checkRow9 7616 7680 :=
  test_section (by decide +kernel)

private theorem checked_9_7680_7744 : Section checkRow9 7680 7744 :=
  test_section (by decide +kernel)

private theorem checked_9_7744_7808 : Section checkRow9 7744 7808 :=
  test_section (by decide +kernel)

private theorem checked_9_7808_7872 : Section checkRow9 7808 7872 :=
  test_section (by decide +kernel)

private theorem checked_9_7872_7936 : Section checkRow9 7872 7936 :=
  test_section (by decide +kernel)

private theorem checked_9_7936_8000 : Section checkRow9 7936 8000 :=
  test_section (by decide +kernel)

private theorem checked_9_8000_8064 : Section checkRow9 8000 8064 :=
  test_section (by decide +kernel)

private theorem checked_9_8064_8128 : Section checkRow9 8064 8128 :=
  test_section (by decide +kernel)

private theorem checked_9_8128_8192 : Section checkRow9 8128 8192 :=
  test_section (by decide +kernel)

theorem range_9_3 : Section checkRow9 6144 8192 :=
  (combine_sections (combine_sections (combine_sections (combine_sections (combine_sections checked_9_6144_6208 checked_9_6208_6272) (combine_sections checked_9_6272_6336 checked_9_6336_6400)) (combine_sections (combine_sections checked_9_6400_6464 checked_9_6464_6528) (combine_sections checked_9_6528_6592 checked_9_6592_6656))) (combine_sections (combine_sections (combine_sections checked_9_6656_6720 checked_9_6720_6784) (combine_sections checked_9_6784_6848 checked_9_6848_6912)) (combine_sections (combine_sections checked_9_6912_6976 checked_9_6976_7040) (combine_sections checked_9_7040_7104 checked_9_7104_7168)))) (combine_sections (combine_sections (combine_sections (combine_sections checked_9_7168_7232 checked_9_7232_7296) (combine_sections checked_9_7296_7360 checked_9_7360_7424)) (combine_sections (combine_sections checked_9_7424_7488 checked_9_7488_7552) (combine_sections checked_9_7552_7616 checked_9_7616_7680))) (combine_sections (combine_sections (combine_sections checked_9_7680_7744 checked_9_7744_7808) (combine_sections checked_9_7808_7872 checked_9_7872_7936)) (combine_sections (combine_sections checked_9_7936_8000 checked_9_8000_8064) (combine_sections checked_9_8064_8128 checked_9_8128_8192)))))

end FiveCover
