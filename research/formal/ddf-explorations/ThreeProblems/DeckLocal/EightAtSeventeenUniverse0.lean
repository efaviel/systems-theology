import DeckLocal.EightAtSeventeenUniverseRuns

namespace DeckLocal.EightAtSeventeen.Universe

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem ok0 : run 0 64 = true := by decide +kernel
private theorem ok64 : run 64 64 = true := by decide +kernel
private theorem ok128 : run 128 64 = true := by decide +kernel
private theorem ok192 : run 192 64 = true := by decide +kernel
private theorem ok256 : run 256 64 = true := by decide +kernel
private theorem ok320 : run 320 64 = true := by decide +kernel
private theorem ok384 : run 384 64 = true := by decide +kernel
private theorem ok448 : run 448 64 = true := by decide +kernel
private theorem ok512 : run 512 64 = true := by decide +kernel
private theorem ok576 : run 576 64 = true := by decide +kernel
private theorem ok640 : run 640 64 = true := by decide +kernel
private theorem ok704 : run 704 64 = true := by decide +kernel
private theorem ok768 : run 768 64 = true := by decide +kernel
private theorem ok832 : run 832 64 = true := by decide +kernel
private theorem ok896 : run 896 64 = true := by decide +kernel
private theorem ok960 : run 960 64 = true := by decide +kernel
private theorem ok1024 : run 1024 64 = true := by decide +kernel
private theorem ok1088 : run 1088 64 = true := by decide +kernel
private theorem ok1152 : run 1152 64 = true := by decide +kernel
private theorem ok1216 : run 1216 64 = true := by decide +kernel
private theorem ok1280 : run 1280 64 = true := by decide +kernel
private theorem ok1344 : run 1344 64 = true := by decide +kernel
private theorem ok1408 : run 1408 64 = true := by decide +kernel
private theorem ok1472 : run 1472 64 = true := by decide +kernel
private theorem ok1536 : run 1536 64 = true := by decide +kernel
private theorem ok1600 : run 1600 64 = true := by decide +kernel
private theorem ok1664 : run 1664 64 = true := by decide +kernel
private theorem ok1728 : run 1728 64 = true := by decide +kernel
private theorem ok1792 : run 1792 64 = true := by decide +kernel
private theorem ok1856 : run 1856 64 = true := by decide +kernel
private theorem ok1920 : run 1920 64 = true := by decide +kernel
private theorem ok1984 : run 1984 64 = true := by decide +kernel
private theorem ok2048 : run 2048 64 = true := by decide +kernel
private theorem ok2112 : run 2112 64 = true := by decide +kernel
private theorem ok2176 : run 2176 64 = true := by decide +kernel
private theorem ok2240 : run 2240 64 = true := by decide +kernel
private theorem ok2304 : run 2304 64 = true := by decide +kernel
private theorem ok2368 : run 2368 64 = true := by decide +kernel
private theorem ok2432 : run 2432 64 = true := by decide +kernel
private theorem ok2496 : run 2496 64 = true := by decide +kernel
private theorem ok2560 : run 2560 64 = true := by decide +kernel
private theorem ok2624 : run 2624 64 = true := by decide +kernel
private theorem ok2688 : run 2688 64 = true := by decide +kernel
private theorem ok2752 : run 2752 64 = true := by decide +kernel
private theorem ok2816 : run 2816 64 = true := by decide +kernel
private theorem ok2880 : run 2880 64 = true := by decide +kernel
private theorem ok2944 : run 2944 64 = true := by decide +kernel
private theorem ok3008 : run 3008 64 = true := by decide +kernel
private theorem ok3072 : run 3072 64 = true := by decide +kernel
private theorem ok3136 : run 3136 64 = true := by decide +kernel
private theorem ok3200 : run 3200 64 = true := by decide +kernel
private theorem ok3264 : run 3264 64 = true := by decide +kernel
private theorem ok3328 : run 3328 64 = true := by decide +kernel
private theorem ok3392 : run 3392 64 = true := by decide +kernel
private theorem ok3456 : run 3456 64 = true := by decide +kernel
private theorem ok3520 : run 3520 64 = true := by decide +kernel
private theorem ok3584 : run 3584 64 = true := by decide +kernel
private theorem ok3648 : run 3648 64 = true := by decide +kernel
private theorem ok3712 : run 3712 64 = true := by decide +kernel
private theorem ok3776 : run 3776 64 = true := by decide +kernel
private theorem ok3840 : run 3840 64 = true := by decide +kernel
private theorem ok3904 : run 3904 64 = true := by decide +kernel
private theorem ok3968 : run 3968 64 = true := by decide +kernel
private theorem ok4032 : run 4032 64 = true := by decide +kernel

theorem range0 (i : ℕ) (lo : 0 ≤ i) (hi : i < 4096) : rowOK i = true := by
  by_cases h2 : i < 2048
  · by_cases h4 : i < 1024
    · by_cases h6 : i < 512
      · by_cases h8 : i < 256
        · by_cases h10 : i < 128
          · by_cases h12 : i < 64
            · exact from_run ok0 (by omega) (by omega)
            · exact from_run ok64 (by omega) (by omega)
          · by_cases h12 : i < 192
            · exact from_run ok128 (by omega) (by omega)
            · exact from_run ok192 (by omega) (by omega)
        · by_cases h10 : i < 384
          · by_cases h12 : i < 320
            · exact from_run ok256 (by omega) (by omega)
            · exact from_run ok320 (by omega) (by omega)
          · by_cases h12 : i < 448
            · exact from_run ok384 (by omega) (by omega)
            · exact from_run ok448 (by omega) (by omega)
      · by_cases h8 : i < 768
        · by_cases h10 : i < 640
          · by_cases h12 : i < 576
            · exact from_run ok512 (by omega) (by omega)
            · exact from_run ok576 (by omega) (by omega)
          · by_cases h12 : i < 704
            · exact from_run ok640 (by omega) (by omega)
            · exact from_run ok704 (by omega) (by omega)
        · by_cases h10 : i < 896
          · by_cases h12 : i < 832
            · exact from_run ok768 (by omega) (by omega)
            · exact from_run ok832 (by omega) (by omega)
          · by_cases h12 : i < 960
            · exact from_run ok896 (by omega) (by omega)
            · exact from_run ok960 (by omega) (by omega)
    · by_cases h6 : i < 1536
      · by_cases h8 : i < 1280
        · by_cases h10 : i < 1152
          · by_cases h12 : i < 1088
            · exact from_run ok1024 (by omega) (by omega)
            · exact from_run ok1088 (by omega) (by omega)
          · by_cases h12 : i < 1216
            · exact from_run ok1152 (by omega) (by omega)
            · exact from_run ok1216 (by omega) (by omega)
        · by_cases h10 : i < 1408
          · by_cases h12 : i < 1344
            · exact from_run ok1280 (by omega) (by omega)
            · exact from_run ok1344 (by omega) (by omega)
          · by_cases h12 : i < 1472
            · exact from_run ok1408 (by omega) (by omega)
            · exact from_run ok1472 (by omega) (by omega)
      · by_cases h8 : i < 1792
        · by_cases h10 : i < 1664
          · by_cases h12 : i < 1600
            · exact from_run ok1536 (by omega) (by omega)
            · exact from_run ok1600 (by omega) (by omega)
          · by_cases h12 : i < 1728
            · exact from_run ok1664 (by omega) (by omega)
            · exact from_run ok1728 (by omega) (by omega)
        · by_cases h10 : i < 1920
          · by_cases h12 : i < 1856
            · exact from_run ok1792 (by omega) (by omega)
            · exact from_run ok1856 (by omega) (by omega)
          · by_cases h12 : i < 1984
            · exact from_run ok1920 (by omega) (by omega)
            · exact from_run ok1984 (by omega) (by omega)
  · by_cases h4 : i < 3072
    · by_cases h6 : i < 2560
      · by_cases h8 : i < 2304
        · by_cases h10 : i < 2176
          · by_cases h12 : i < 2112
            · exact from_run ok2048 (by omega) (by omega)
            · exact from_run ok2112 (by omega) (by omega)
          · by_cases h12 : i < 2240
            · exact from_run ok2176 (by omega) (by omega)
            · exact from_run ok2240 (by omega) (by omega)
        · by_cases h10 : i < 2432
          · by_cases h12 : i < 2368
            · exact from_run ok2304 (by omega) (by omega)
            · exact from_run ok2368 (by omega) (by omega)
          · by_cases h12 : i < 2496
            · exact from_run ok2432 (by omega) (by omega)
            · exact from_run ok2496 (by omega) (by omega)
      · by_cases h8 : i < 2816
        · by_cases h10 : i < 2688
          · by_cases h12 : i < 2624
            · exact from_run ok2560 (by omega) (by omega)
            · exact from_run ok2624 (by omega) (by omega)
          · by_cases h12 : i < 2752
            · exact from_run ok2688 (by omega) (by omega)
            · exact from_run ok2752 (by omega) (by omega)
        · by_cases h10 : i < 2944
          · by_cases h12 : i < 2880
            · exact from_run ok2816 (by omega) (by omega)
            · exact from_run ok2880 (by omega) (by omega)
          · by_cases h12 : i < 3008
            · exact from_run ok2944 (by omega) (by omega)
            · exact from_run ok3008 (by omega) (by omega)
    · by_cases h6 : i < 3584
      · by_cases h8 : i < 3328
        · by_cases h10 : i < 3200
          · by_cases h12 : i < 3136
            · exact from_run ok3072 (by omega) (by omega)
            · exact from_run ok3136 (by omega) (by omega)
          · by_cases h12 : i < 3264
            · exact from_run ok3200 (by omega) (by omega)
            · exact from_run ok3264 (by omega) (by omega)
        · by_cases h10 : i < 3456
          · by_cases h12 : i < 3392
            · exact from_run ok3328 (by omega) (by omega)
            · exact from_run ok3392 (by omega) (by omega)
          · by_cases h12 : i < 3520
            · exact from_run ok3456 (by omega) (by omega)
            · exact from_run ok3520 (by omega) (by omega)
      · by_cases h8 : i < 3840
        · by_cases h10 : i < 3712
          · by_cases h12 : i < 3648
            · exact from_run ok3584 (by omega) (by omega)
            · exact from_run ok3648 (by omega) (by omega)
          · by_cases h12 : i < 3776
            · exact from_run ok3712 (by omega) (by omega)
            · exact from_run ok3776 (by omega) (by omega)
        · by_cases h10 : i < 3968
          · by_cases h12 : i < 3904
            · exact from_run ok3840 (by omega) (by omega)
            · exact from_run ok3904 (by omega) (by omega)
          · by_cases h12 : i < 4032
            · exact from_run ok3968 (by omega) (by omega)
            · exact from_run ok4032 (by omega) (by omega)

end DeckLocal.EightAtSeventeen.Universe
