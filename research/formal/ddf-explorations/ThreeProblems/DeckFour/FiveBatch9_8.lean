import DeckFour.FivePredicate9

namespace FiveCover

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

private theorem checked_9_16384_16448 : Section checkRow9 16384 16448 :=
  test_section (by decide +kernel)

private theorem checked_9_16448_16512 : Section checkRow9 16448 16512 :=
  test_section (by decide +kernel)

private theorem checked_9_16512_16576 : Section checkRow9 16512 16576 :=
  test_section (by decide +kernel)

private theorem checked_9_16576_16640 : Section checkRow9 16576 16640 :=
  test_section (by decide +kernel)

private theorem checked_9_16640_16704 : Section checkRow9 16640 16704 :=
  test_section (by decide +kernel)

private theorem checked_9_16704_16768 : Section checkRow9 16704 16768 :=
  test_section (by decide +kernel)

private theorem checked_9_16768_16832 : Section checkRow9 16768 16832 :=
  test_section (by decide +kernel)

private theorem checked_9_16832_16896 : Section checkRow9 16832 16896 :=
  test_section (by decide +kernel)

private theorem checked_9_16896_16960 : Section checkRow9 16896 16960 :=
  test_section (by decide +kernel)

private theorem checked_9_16960_16999 : Section checkRow9 16960 16999 :=
  test_section (by decide +kernel)

theorem range_9_8 : Section checkRow9 16384 16999 :=
  (combine_sections (combine_sections (combine_sections checked_9_16384_16448 checked_9_16448_16512) (combine_sections checked_9_16512_16576 (combine_sections checked_9_16576_16640 checked_9_16640_16704))) (combine_sections (combine_sections checked_9_16704_16768 checked_9_16768_16832) (combine_sections checked_9_16832_16896 (combine_sections checked_9_16896_16960 checked_9_16960_16999))))

end FiveCover
