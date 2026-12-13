import DeckLocal.EightAtSeventeenUniverseRuns

namespace DeckLocal.EightAtSeventeen.Universe

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem ok4096 : run 4096 64 = true := by decide +kernel
private theorem ok4160 : run 4160 64 = true := by decide +kernel
private theorem ok4224 : run 4224 64 = true := by decide +kernel
private theorem ok4288 : run 4288 64 = true := by decide +kernel
private theorem ok4352 : run 4352 64 = true := by decide +kernel
private theorem ok4416 : run 4416 64 = true := by decide +kernel
private theorem ok4480 : run 4480 64 = true := by decide +kernel
private theorem ok4544 : run 4544 64 = true := by decide +kernel
private theorem ok4608 : run 4608 64 = true := by decide +kernel
private theorem ok4672 : run 4672 64 = true := by decide +kernel
private theorem ok4736 : run 4736 64 = true := by decide +kernel
private theorem ok4800 : run 4800 64 = true := by decide +kernel
private theorem ok4864 : run 4864 64 = true := by decide +kernel
private theorem ok4928 : run 4928 64 = true := by decide +kernel
private theorem ok4992 : run 4992 64 = true := by decide +kernel
private theorem ok5056 : run 5056 64 = true := by decide +kernel
private theorem ok5120 : run 5120 64 = true := by decide +kernel
private theorem ok5184 : run 5184 64 = true := by decide +kernel
private theorem ok5248 : run 5248 64 = true := by decide +kernel
private theorem ok5312 : run 5312 64 = true := by decide +kernel
private theorem ok5376 : run 5376 64 = true := by decide +kernel
private theorem ok5440 : run 5440 64 = true := by decide +kernel
private theorem ok5504 : run 5504 64 = true := by decide +kernel
private theorem ok5568 : run 5568 64 = true := by decide +kernel
private theorem ok5632 : run 5632 64 = true := by decide +kernel
private theorem ok5696 : run 5696 64 = true := by decide +kernel
private theorem ok5760 : run 5760 64 = true := by decide +kernel
private theorem ok5824 : run 5824 64 = true := by decide +kernel
private theorem ok5888 : run 5888 64 = true := by decide +kernel
private theorem ok5952 : run 5952 64 = true := by decide +kernel
private theorem ok6016 : run 6016 64 = true := by decide +kernel
private theorem ok6080 : run 6080 64 = true := by decide +kernel
private theorem ok6144 : run 6144 64 = true := by decide +kernel
private theorem ok6208 : run 6208 64 = true := by decide +kernel
private theorem ok6272 : run 6272 64 = true := by decide +kernel
private theorem ok6336 : run 6336 64 = true := by decide +kernel
private theorem ok6400 : run 6400 64 = true := by decide +kernel
private theorem ok6464 : run 6464 64 = true := by decide +kernel
private theorem ok6528 : run 6528 64 = true := by decide +kernel
private theorem ok6592 : run 6592 64 = true := by decide +kernel
private theorem ok6656 : run 6656 64 = true := by decide +kernel
private theorem ok6720 : run 6720 64 = true := by decide +kernel
private theorem ok6784 : run 6784 64 = true := by decide +kernel
private theorem ok6848 : run 6848 64 = true := by decide +kernel
private theorem ok6912 : run 6912 64 = true := by decide +kernel
private theorem ok6976 : run 6976 64 = true := by decide +kernel
private theorem ok7040 : run 7040 64 = true := by decide +kernel
private theorem ok7104 : run 7104 64 = true := by decide +kernel
private theorem ok7168 : run 7168 64 = true := by decide +kernel
private theorem ok7232 : run 7232 64 = true := by decide +kernel
private theorem ok7296 : run 7296 64 = true := by decide +kernel
private theorem ok7360 : run 7360 64 = true := by decide +kernel
private theorem ok7424 : run 7424 64 = true := by decide +kernel
private theorem ok7488 : run 7488 64 = true := by decide +kernel
private theorem ok7552 : run 7552 64 = true := by decide +kernel
private theorem ok7616 : run 7616 64 = true := by decide +kernel
private theorem ok7680 : run 7680 64 = true := by decide +kernel
private theorem ok7744 : run 7744 64 = true := by decide +kernel
private theorem ok7808 : run 7808 64 = true := by decide +kernel
private theorem ok7872 : run 7872 64 = true := by decide +kernel
private theorem ok7936 : run 7936 64 = true := by decide +kernel
private theorem ok8000 : run 8000 64 = true := by decide +kernel
private theorem ok8064 : run 8064 64 = true := by decide +kernel
private theorem ok8128 : run 8128 64 = true := by decide +kernel

theorem range1 (i : ℕ) (lo : 4096 ≤ i) (hi : i < 8192) : rowOK i = true := by
  by_cases h2 : i < 6144
  · by_cases h4 : i < 5120
    · by_cases h6 : i < 4608
      · by_cases h8 : i < 4352
        · by_cases h10 : i < 4224
          · by_cases h12 : i < 4160
            · exact from_run ok4096 (by omega) (by omega)
            · exact from_run ok4160 (by omega) (by omega)
          · by_cases h12 : i < 4288
            · exact from_run ok4224 (by omega) (by omega)
            · exact from_run ok4288 (by omega) (by omega)
        · by_cases h10 : i < 4480
          · by_cases h12 : i < 4416
            · exact from_run ok4352 (by omega) (by omega)
            · exact from_run ok4416 (by omega) (by omega)
          · by_cases h12 : i < 4544
            · exact from_run ok4480 (by omega) (by omega)
            · exact from_run ok4544 (by omega) (by omega)
      · by_cases h8 : i < 4864
        · by_cases h10 : i < 4736
          · by_cases h12 : i < 4672
            · exact from_run ok4608 (by omega) (by omega)
            · exact from_run ok4672 (by omega) (by omega)
          · by_cases h12 : i < 4800
            · exact from_run ok4736 (by omega) (by omega)
            · exact from_run ok4800 (by omega) (by omega)
        · by_cases h10 : i < 4992
          · by_cases h12 : i < 4928
            · exact from_run ok4864 (by omega) (by omega)
            · exact from_run ok4928 (by omega) (by omega)
          · by_cases h12 : i < 5056
            · exact from_run ok4992 (by omega) (by omega)
            · exact from_run ok5056 (by omega) (by omega)
    · by_cases h6 : i < 5632
      · by_cases h8 : i < 5376
        · by_cases h10 : i < 5248
          · by_cases h12 : i < 5184
            · exact from_run ok5120 (by omega) (by omega)
            · exact from_run ok5184 (by omega) (by omega)
          · by_cases h12 : i < 5312
            · exact from_run ok5248 (by omega) (by omega)
            · exact from_run ok5312 (by omega) (by omega)
        · by_cases h10 : i < 5504
          · by_cases h12 : i < 5440
            · exact from_run ok5376 (by omega) (by omega)
            · exact from_run ok5440 (by omega) (by omega)
          · by_cases h12 : i < 5568
            · exact from_run ok5504 (by omega) (by omega)
            · exact from_run ok5568 (by omega) (by omega)
      · by_cases h8 : i < 5888
        · by_cases h10 : i < 5760
          · by_cases h12 : i < 5696
            · exact from_run ok5632 (by omega) (by omega)
            · exact from_run ok5696 (by omega) (by omega)
          · by_cases h12 : i < 5824
            · exact from_run ok5760 (by omega) (by omega)
            · exact from_run ok5824 (by omega) (by omega)
        · by_cases h10 : i < 6016
          · by_cases h12 : i < 5952
            · exact from_run ok5888 (by omega) (by omega)
            · exact from_run ok5952 (by omega) (by omega)
          · by_cases h12 : i < 6080
            · exact from_run ok6016 (by omega) (by omega)
            · exact from_run ok6080 (by omega) (by omega)
  · by_cases h4 : i < 7168
    · by_cases h6 : i < 6656
      · by_cases h8 : i < 6400
        · by_cases h10 : i < 6272
          · by_cases h12 : i < 6208
            · exact from_run ok6144 (by omega) (by omega)
            · exact from_run ok6208 (by omega) (by omega)
          · by_cases h12 : i < 6336
            · exact from_run ok6272 (by omega) (by omega)
            · exact from_run ok6336 (by omega) (by omega)
        · by_cases h10 : i < 6528
          · by_cases h12 : i < 6464
            · exact from_run ok6400 (by omega) (by omega)
            · exact from_run ok6464 (by omega) (by omega)
          · by_cases h12 : i < 6592
            · exact from_run ok6528 (by omega) (by omega)
            · exact from_run ok6592 (by omega) (by omega)
      · by_cases h8 : i < 6912
        · by_cases h10 : i < 6784
          · by_cases h12 : i < 6720
            · exact from_run ok6656 (by omega) (by omega)
            · exact from_run ok6720 (by omega) (by omega)
          · by_cases h12 : i < 6848
            · exact from_run ok6784 (by omega) (by omega)
            · exact from_run ok6848 (by omega) (by omega)
        · by_cases h10 : i < 7040
          · by_cases h12 : i < 6976
            · exact from_run ok6912 (by omega) (by omega)
            · exact from_run ok6976 (by omega) (by omega)
          · by_cases h12 : i < 7104
            · exact from_run ok7040 (by omega) (by omega)
            · exact from_run ok7104 (by omega) (by omega)
    · by_cases h6 : i < 7680
      · by_cases h8 : i < 7424
        · by_cases h10 : i < 7296
          · by_cases h12 : i < 7232
            · exact from_run ok7168 (by omega) (by omega)
            · exact from_run ok7232 (by omega) (by omega)
          · by_cases h12 : i < 7360
            · exact from_run ok7296 (by omega) (by omega)
            · exact from_run ok7360 (by omega) (by omega)
        · by_cases h10 : i < 7552
          · by_cases h12 : i < 7488
            · exact from_run ok7424 (by omega) (by omega)
            · exact from_run ok7488 (by omega) (by omega)
          · by_cases h12 : i < 7616
            · exact from_run ok7552 (by omega) (by omega)
            · exact from_run ok7616 (by omega) (by omega)
      · by_cases h8 : i < 7936
        · by_cases h10 : i < 7808
          · by_cases h12 : i < 7744
            · exact from_run ok7680 (by omega) (by omega)
            · exact from_run ok7744 (by omega) (by omega)
          · by_cases h12 : i < 7872
            · exact from_run ok7808 (by omega) (by omega)
            · exact from_run ok7872 (by omega) (by omega)
        · by_cases h10 : i < 8064
          · by_cases h12 : i < 8000
            · exact from_run ok7936 (by omega) (by omega)
            · exact from_run ok8000 (by omega) (by omega)
          · by_cases h12 : i < 8128
            · exact from_run ok8064 (by omega) (by omega)
            · exact from_run ok8128 (by omega) (by omega)

end DeckLocal.EightAtSeventeen.Universe
