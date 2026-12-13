import DeckFour.FivePredicate9

namespace FiveCover

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

private theorem checked_9_14336_14400 : Section checkRow9 14336 14400 :=
  test_section (by decide +kernel)

private theorem checked_9_14400_14464 : Section checkRow9 14400 14464 :=
  test_section (by decide +kernel)

private theorem checked_9_14464_14528 : Section checkRow9 14464 14528 :=
  test_section (by decide +kernel)

private theorem checked_9_14528_14592 : Section checkRow9 14528 14592 :=
  test_section (by decide +kernel)

private theorem checked_9_14592_14656 : Section checkRow9 14592 14656 :=
  test_section (by decide +kernel)

private theorem checked_9_14656_14720 : Section checkRow9 14656 14720 :=
  test_section (by decide +kernel)

private theorem checked_9_14720_14784 : Section checkRow9 14720 14784 :=
  test_section (by decide +kernel)

private theorem checked_9_14784_14848 : Section checkRow9 14784 14848 :=
  test_section (by decide +kernel)

private theorem checked_9_14848_14912 : Section checkRow9 14848 14912 :=
  test_section (by decide +kernel)

private theorem checked_9_14912_14976 : Section checkRow9 14912 14976 :=
  test_section (by decide +kernel)

private theorem checked_9_14976_15040 : Section checkRow9 14976 15040 :=
  test_section (by decide +kernel)

private theorem checked_9_15040_15104 : Section checkRow9 15040 15104 :=
  test_section (by decide +kernel)

private theorem checked_9_15104_15168 : Section checkRow9 15104 15168 :=
  test_section (by decide +kernel)

private theorem checked_9_15168_15232 : Section checkRow9 15168 15232 :=
  test_section (by decide +kernel)

private theorem checked_9_15232_15296 : Section checkRow9 15232 15296 :=
  test_section (by decide +kernel)

private theorem checked_9_15296_15360 : Section checkRow9 15296 15360 :=
  test_section (by decide +kernel)

private theorem checked_9_15360_15424 : Section checkRow9 15360 15424 :=
  test_section (by decide +kernel)

private theorem checked_9_15424_15488 : Section checkRow9 15424 15488 :=
  test_section (by decide +kernel)

private theorem checked_9_15488_15552 : Section checkRow9 15488 15552 :=
  test_section (by decide +kernel)

private theorem checked_9_15552_15616 : Section checkRow9 15552 15616 :=
  test_section (by decide +kernel)

private theorem checked_9_15616_15680 : Section checkRow9 15616 15680 :=
  test_section (by decide +kernel)

private theorem checked_9_15680_15744 : Section checkRow9 15680 15744 :=
  test_section (by decide +kernel)

private theorem checked_9_15744_15808 : Section checkRow9 15744 15808 :=
  test_section (by decide +kernel)

private theorem checked_9_15808_15872 : Section checkRow9 15808 15872 :=
  test_section (by decide +kernel)

private theorem checked_9_15872_15936 : Section checkRow9 15872 15936 :=
  test_section (by decide +kernel)

private theorem checked_9_15936_16000 : Section checkRow9 15936 16000 :=
  test_section (by decide +kernel)

private theorem checked_9_16000_16064 : Section checkRow9 16000 16064 :=
  test_section (by decide +kernel)

private theorem checked_9_16064_16128 : Section checkRow9 16064 16128 :=
  test_section (by decide +kernel)

private theorem checked_9_16128_16192 : Section checkRow9 16128 16192 :=
  test_section (by decide +kernel)

private theorem checked_9_16192_16256 : Section checkRow9 16192 16256 :=
  test_section (by decide +kernel)

private theorem checked_9_16256_16320 : Section checkRow9 16256 16320 :=
  test_section (by decide +kernel)

private theorem checked_9_16320_16384 : Section checkRow9 16320 16384 :=
  test_section (by decide +kernel)

theorem range_9_7 : Section checkRow9 14336 16384 :=
  (combine_sections (combine_sections (combine_sections (combine_sections (combine_sections checked_9_14336_14400 checked_9_14400_14464) (combine_sections checked_9_14464_14528 checked_9_14528_14592)) (combine_sections (combine_sections checked_9_14592_14656 checked_9_14656_14720) (combine_sections checked_9_14720_14784 checked_9_14784_14848))) (combine_sections (combine_sections (combine_sections checked_9_14848_14912 checked_9_14912_14976) (combine_sections checked_9_14976_15040 checked_9_15040_15104)) (combine_sections (combine_sections checked_9_15104_15168 checked_9_15168_15232) (combine_sections checked_9_15232_15296 checked_9_15296_15360)))) (combine_sections (combine_sections (combine_sections (combine_sections checked_9_15360_15424 checked_9_15424_15488) (combine_sections checked_9_15488_15552 checked_9_15552_15616)) (combine_sections (combine_sections checked_9_15616_15680 checked_9_15680_15744) (combine_sections checked_9_15744_15808 checked_9_15808_15872))) (combine_sections (combine_sections (combine_sections checked_9_15872_15936 checked_9_15936_16000) (combine_sections checked_9_16000_16064 checked_9_16064_16128)) (combine_sections (combine_sections checked_9_16128_16192 checked_9_16192_16256) (combine_sections checked_9_16256_16320 checked_9_16320_16384)))))

end FiveCover
