import DeckLocal.EightAtSeventeenUniverseRuns

namespace DeckLocal.EightAtSeventeen.Universe

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem ok12288 : run 12288 64 = true := by decide +kernel
private theorem ok12352 : run 12352 64 = true := by decide +kernel
private theorem ok12416 : run 12416 64 = true := by decide +kernel
private theorem ok12480 : run 12480 64 = true := by decide +kernel
private theorem ok12544 : run 12544 64 = true := by decide +kernel
private theorem ok12608 : run 12608 64 = true := by decide +kernel
private theorem ok12672 : run 12672 64 = true := by decide +kernel
private theorem ok12736 : run 12736 64 = true := by decide +kernel
private theorem ok12800 : run 12800 64 = true := by decide +kernel
private theorem ok12864 : run 12864 64 = true := by decide +kernel
private theorem ok12928 : run 12928 64 = true := by decide +kernel
private theorem ok12992 : run 12992 64 = true := by decide +kernel
private theorem ok13056 : run 13056 64 = true := by decide +kernel
private theorem ok13120 : run 13120 64 = true := by decide +kernel
private theorem ok13184 : run 13184 64 = true := by decide +kernel
private theorem ok13248 : run 13248 64 = true := by decide +kernel
private theorem ok13312 : run 13312 64 = true := by decide +kernel
private theorem ok13376 : run 13376 64 = true := by decide +kernel
private theorem ok13440 : run 13440 64 = true := by decide +kernel
private theorem ok13504 : run 13504 64 = true := by decide +kernel
private theorem ok13568 : run 13568 64 = true := by decide +kernel
private theorem ok13632 : run 13632 64 = true := by decide +kernel
private theorem ok13696 : run 13696 64 = true := by decide +kernel
private theorem ok13760 : run 13760 64 = true := by decide +kernel
private theorem ok13824 : run 13824 64 = true := by decide +kernel
private theorem ok13888 : run 13888 64 = true := by decide +kernel
private theorem ok13952 : run 13952 64 = true := by decide +kernel
private theorem ok14016 : run 14016 64 = true := by decide +kernel
private theorem ok14080 : run 14080 64 = true := by decide +kernel
private theorem ok14144 : run 14144 64 = true := by decide +kernel
private theorem ok14208 : run 14208 64 = true := by decide +kernel
private theorem ok14272 : run 14272 64 = true := by decide +kernel
private theorem ok14336 : run 14336 64 = true := by decide +kernel
private theorem ok14400 : run 14400 64 = true := by decide +kernel
private theorem ok14464 : run 14464 64 = true := by decide +kernel
private theorem ok14528 : run 14528 64 = true := by decide +kernel
private theorem ok14592 : run 14592 64 = true := by decide +kernel
private theorem ok14656 : run 14656 64 = true := by decide +kernel
private theorem ok14720 : run 14720 64 = true := by decide +kernel
private theorem ok14784 : run 14784 64 = true := by decide +kernel
private theorem ok14848 : run 14848 64 = true := by decide +kernel
private theorem ok14912 : run 14912 64 = true := by decide +kernel
private theorem ok14976 : run 14976 64 = true := by decide +kernel
private theorem ok15040 : run 15040 64 = true := by decide +kernel
private theorem ok15104 : run 15104 64 = true := by decide +kernel
private theorem ok15168 : run 15168 64 = true := by decide +kernel
private theorem ok15232 : run 15232 64 = true := by decide +kernel
private theorem ok15296 : run 15296 64 = true := by decide +kernel
private theorem ok15360 : run 15360 64 = true := by decide +kernel
private theorem ok15424 : run 15424 64 = true := by decide +kernel
private theorem ok15488 : run 15488 64 = true := by decide +kernel
private theorem ok15552 : run 15552 64 = true := by decide +kernel
private theorem ok15616 : run 15616 64 = true := by decide +kernel
private theorem ok15680 : run 15680 64 = true := by decide +kernel
private theorem ok15744 : run 15744 64 = true := by decide +kernel
private theorem ok15808 : run 15808 64 = true := by decide +kernel
private theorem ok15872 : run 15872 64 = true := by decide +kernel
private theorem ok15936 : run 15936 64 = true := by decide +kernel
private theorem ok16000 : run 16000 64 = true := by decide +kernel
private theorem ok16064 : run 16064 64 = true := by decide +kernel
private theorem ok16128 : run 16128 64 = true := by decide +kernel
private theorem ok16192 : run 16192 64 = true := by decide +kernel
private theorem ok16256 : run 16256 64 = true := by decide +kernel
private theorem ok16320 : run 16320 64 = true := by decide +kernel

theorem range3 (i : ℕ) (lo : 12288 ≤ i) (hi : i < 16384) : rowOK i = true := by
  by_cases h2 : i < 14336
  · by_cases h4 : i < 13312
    · by_cases h6 : i < 12800
      · by_cases h8 : i < 12544
        · by_cases h10 : i < 12416
          · by_cases h12 : i < 12352
            · exact from_run ok12288 (by omega) (by omega)
            · exact from_run ok12352 (by omega) (by omega)
          · by_cases h12 : i < 12480
            · exact from_run ok12416 (by omega) (by omega)
            · exact from_run ok12480 (by omega) (by omega)
        · by_cases h10 : i < 12672
          · by_cases h12 : i < 12608
            · exact from_run ok12544 (by omega) (by omega)
            · exact from_run ok12608 (by omega) (by omega)
          · by_cases h12 : i < 12736
            · exact from_run ok12672 (by omega) (by omega)
            · exact from_run ok12736 (by omega) (by omega)
      · by_cases h8 : i < 13056
        · by_cases h10 : i < 12928
          · by_cases h12 : i < 12864
            · exact from_run ok12800 (by omega) (by omega)
            · exact from_run ok12864 (by omega) (by omega)
          · by_cases h12 : i < 12992
            · exact from_run ok12928 (by omega) (by omega)
            · exact from_run ok12992 (by omega) (by omega)
        · by_cases h10 : i < 13184
          · by_cases h12 : i < 13120
            · exact from_run ok13056 (by omega) (by omega)
            · exact from_run ok13120 (by omega) (by omega)
          · by_cases h12 : i < 13248
            · exact from_run ok13184 (by omega) (by omega)
            · exact from_run ok13248 (by omega) (by omega)
    · by_cases h6 : i < 13824
      · by_cases h8 : i < 13568
        · by_cases h10 : i < 13440
          · by_cases h12 : i < 13376
            · exact from_run ok13312 (by omega) (by omega)
            · exact from_run ok13376 (by omega) (by omega)
          · by_cases h12 : i < 13504
            · exact from_run ok13440 (by omega) (by omega)
            · exact from_run ok13504 (by omega) (by omega)
        · by_cases h10 : i < 13696
          · by_cases h12 : i < 13632
            · exact from_run ok13568 (by omega) (by omega)
            · exact from_run ok13632 (by omega) (by omega)
          · by_cases h12 : i < 13760
            · exact from_run ok13696 (by omega) (by omega)
            · exact from_run ok13760 (by omega) (by omega)
      · by_cases h8 : i < 14080
        · by_cases h10 : i < 13952
          · by_cases h12 : i < 13888
            · exact from_run ok13824 (by omega) (by omega)
            · exact from_run ok13888 (by omega) (by omega)
          · by_cases h12 : i < 14016
            · exact from_run ok13952 (by omega) (by omega)
            · exact from_run ok14016 (by omega) (by omega)
        · by_cases h10 : i < 14208
          · by_cases h12 : i < 14144
            · exact from_run ok14080 (by omega) (by omega)
            · exact from_run ok14144 (by omega) (by omega)
          · by_cases h12 : i < 14272
            · exact from_run ok14208 (by omega) (by omega)
            · exact from_run ok14272 (by omega) (by omega)
  · by_cases h4 : i < 15360
    · by_cases h6 : i < 14848
      · by_cases h8 : i < 14592
        · by_cases h10 : i < 14464
          · by_cases h12 : i < 14400
            · exact from_run ok14336 (by omega) (by omega)
            · exact from_run ok14400 (by omega) (by omega)
          · by_cases h12 : i < 14528
            · exact from_run ok14464 (by omega) (by omega)
            · exact from_run ok14528 (by omega) (by omega)
        · by_cases h10 : i < 14720
          · by_cases h12 : i < 14656
            · exact from_run ok14592 (by omega) (by omega)
            · exact from_run ok14656 (by omega) (by omega)
          · by_cases h12 : i < 14784
            · exact from_run ok14720 (by omega) (by omega)
            · exact from_run ok14784 (by omega) (by omega)
      · by_cases h8 : i < 15104
        · by_cases h10 : i < 14976
          · by_cases h12 : i < 14912
            · exact from_run ok14848 (by omega) (by omega)
            · exact from_run ok14912 (by omega) (by omega)
          · by_cases h12 : i < 15040
            · exact from_run ok14976 (by omega) (by omega)
            · exact from_run ok15040 (by omega) (by omega)
        · by_cases h10 : i < 15232
          · by_cases h12 : i < 15168
            · exact from_run ok15104 (by omega) (by omega)
            · exact from_run ok15168 (by omega) (by omega)
          · by_cases h12 : i < 15296
            · exact from_run ok15232 (by omega) (by omega)
            · exact from_run ok15296 (by omega) (by omega)
    · by_cases h6 : i < 15872
      · by_cases h8 : i < 15616
        · by_cases h10 : i < 15488
          · by_cases h12 : i < 15424
            · exact from_run ok15360 (by omega) (by omega)
            · exact from_run ok15424 (by omega) (by omega)
          · by_cases h12 : i < 15552
            · exact from_run ok15488 (by omega) (by omega)
            · exact from_run ok15552 (by omega) (by omega)
        · by_cases h10 : i < 15744
          · by_cases h12 : i < 15680
            · exact from_run ok15616 (by omega) (by omega)
            · exact from_run ok15680 (by omega) (by omega)
          · by_cases h12 : i < 15808
            · exact from_run ok15744 (by omega) (by omega)
            · exact from_run ok15808 (by omega) (by omega)
      · by_cases h8 : i < 16128
        · by_cases h10 : i < 16000
          · by_cases h12 : i < 15936
            · exact from_run ok15872 (by omega) (by omega)
            · exact from_run ok15936 (by omega) (by omega)
          · by_cases h12 : i < 16064
            · exact from_run ok16000 (by omega) (by omega)
            · exact from_run ok16064 (by omega) (by omega)
        · by_cases h10 : i < 16256
          · by_cases h12 : i < 16192
            · exact from_run ok16128 (by omega) (by omega)
            · exact from_run ok16192 (by omega) (by omega)
          · by_cases h12 : i < 16320
            · exact from_run ok16256 (by omega) (by omega)
            · exact from_run ok16320 (by omega) (by omega)

end DeckLocal.EightAtSeventeen.Universe
