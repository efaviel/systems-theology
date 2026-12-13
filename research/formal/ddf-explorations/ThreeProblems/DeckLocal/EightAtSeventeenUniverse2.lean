import DeckLocal.EightAtSeventeenUniverseRuns

namespace DeckLocal.EightAtSeventeen.Universe

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem ok8192 : run 8192 64 = true := by decide +kernel
private theorem ok8256 : run 8256 64 = true := by decide +kernel
private theorem ok8320 : run 8320 64 = true := by decide +kernel
private theorem ok8384 : run 8384 64 = true := by decide +kernel
private theorem ok8448 : run 8448 64 = true := by decide +kernel
private theorem ok8512 : run 8512 64 = true := by decide +kernel
private theorem ok8576 : run 8576 64 = true := by decide +kernel
private theorem ok8640 : run 8640 64 = true := by decide +kernel
private theorem ok8704 : run 8704 64 = true := by decide +kernel
private theorem ok8768 : run 8768 64 = true := by decide +kernel
private theorem ok8832 : run 8832 64 = true := by decide +kernel
private theorem ok8896 : run 8896 64 = true := by decide +kernel
private theorem ok8960 : run 8960 64 = true := by decide +kernel
private theorem ok9024 : run 9024 64 = true := by decide +kernel
private theorem ok9088 : run 9088 64 = true := by decide +kernel
private theorem ok9152 : run 9152 64 = true := by decide +kernel
private theorem ok9216 : run 9216 64 = true := by decide +kernel
private theorem ok9280 : run 9280 64 = true := by decide +kernel
private theorem ok9344 : run 9344 64 = true := by decide +kernel
private theorem ok9408 : run 9408 64 = true := by decide +kernel
private theorem ok9472 : run 9472 64 = true := by decide +kernel
private theorem ok9536 : run 9536 64 = true := by decide +kernel
private theorem ok9600 : run 9600 64 = true := by decide +kernel
private theorem ok9664 : run 9664 64 = true := by decide +kernel
private theorem ok9728 : run 9728 64 = true := by decide +kernel
private theorem ok9792 : run 9792 64 = true := by decide +kernel
private theorem ok9856 : run 9856 64 = true := by decide +kernel
private theorem ok9920 : run 9920 64 = true := by decide +kernel
private theorem ok9984 : run 9984 64 = true := by decide +kernel
private theorem ok10048 : run 10048 64 = true := by decide +kernel
private theorem ok10112 : run 10112 64 = true := by decide +kernel
private theorem ok10176 : run 10176 64 = true := by decide +kernel
private theorem ok10240 : run 10240 64 = true := by decide +kernel
private theorem ok10304 : run 10304 64 = true := by decide +kernel
private theorem ok10368 : run 10368 64 = true := by decide +kernel
private theorem ok10432 : run 10432 64 = true := by decide +kernel
private theorem ok10496 : run 10496 64 = true := by decide +kernel
private theorem ok10560 : run 10560 64 = true := by decide +kernel
private theorem ok10624 : run 10624 64 = true := by decide +kernel
private theorem ok10688 : run 10688 64 = true := by decide +kernel
private theorem ok10752 : run 10752 64 = true := by decide +kernel
private theorem ok10816 : run 10816 64 = true := by decide +kernel
private theorem ok10880 : run 10880 64 = true := by decide +kernel
private theorem ok10944 : run 10944 64 = true := by decide +kernel
private theorem ok11008 : run 11008 64 = true := by decide +kernel
private theorem ok11072 : run 11072 64 = true := by decide +kernel
private theorem ok11136 : run 11136 64 = true := by decide +kernel
private theorem ok11200 : run 11200 64 = true := by decide +kernel
private theorem ok11264 : run 11264 64 = true := by decide +kernel
private theorem ok11328 : run 11328 64 = true := by decide +kernel
private theorem ok11392 : run 11392 64 = true := by decide +kernel
private theorem ok11456 : run 11456 64 = true := by decide +kernel
private theorem ok11520 : run 11520 64 = true := by decide +kernel
private theorem ok11584 : run 11584 64 = true := by decide +kernel
private theorem ok11648 : run 11648 64 = true := by decide +kernel
private theorem ok11712 : run 11712 64 = true := by decide +kernel
private theorem ok11776 : run 11776 64 = true := by decide +kernel
private theorem ok11840 : run 11840 64 = true := by decide +kernel
private theorem ok11904 : run 11904 64 = true := by decide +kernel
private theorem ok11968 : run 11968 64 = true := by decide +kernel
private theorem ok12032 : run 12032 64 = true := by decide +kernel
private theorem ok12096 : run 12096 64 = true := by decide +kernel
private theorem ok12160 : run 12160 64 = true := by decide +kernel
private theorem ok12224 : run 12224 64 = true := by decide +kernel

theorem range2 (i : ℕ) (lo : 8192 ≤ i) (hi : i < 12288) : rowOK i = true := by
  by_cases h2 : i < 10240
  · by_cases h4 : i < 9216
    · by_cases h6 : i < 8704
      · by_cases h8 : i < 8448
        · by_cases h10 : i < 8320
          · by_cases h12 : i < 8256
            · exact from_run ok8192 (by omega) (by omega)
            · exact from_run ok8256 (by omega) (by omega)
          · by_cases h12 : i < 8384
            · exact from_run ok8320 (by omega) (by omega)
            · exact from_run ok8384 (by omega) (by omega)
        · by_cases h10 : i < 8576
          · by_cases h12 : i < 8512
            · exact from_run ok8448 (by omega) (by omega)
            · exact from_run ok8512 (by omega) (by omega)
          · by_cases h12 : i < 8640
            · exact from_run ok8576 (by omega) (by omega)
            · exact from_run ok8640 (by omega) (by omega)
      · by_cases h8 : i < 8960
        · by_cases h10 : i < 8832
          · by_cases h12 : i < 8768
            · exact from_run ok8704 (by omega) (by omega)
            · exact from_run ok8768 (by omega) (by omega)
          · by_cases h12 : i < 8896
            · exact from_run ok8832 (by omega) (by omega)
            · exact from_run ok8896 (by omega) (by omega)
        · by_cases h10 : i < 9088
          · by_cases h12 : i < 9024
            · exact from_run ok8960 (by omega) (by omega)
            · exact from_run ok9024 (by omega) (by omega)
          · by_cases h12 : i < 9152
            · exact from_run ok9088 (by omega) (by omega)
            · exact from_run ok9152 (by omega) (by omega)
    · by_cases h6 : i < 9728
      · by_cases h8 : i < 9472
        · by_cases h10 : i < 9344
          · by_cases h12 : i < 9280
            · exact from_run ok9216 (by omega) (by omega)
            · exact from_run ok9280 (by omega) (by omega)
          · by_cases h12 : i < 9408
            · exact from_run ok9344 (by omega) (by omega)
            · exact from_run ok9408 (by omega) (by omega)
        · by_cases h10 : i < 9600
          · by_cases h12 : i < 9536
            · exact from_run ok9472 (by omega) (by omega)
            · exact from_run ok9536 (by omega) (by omega)
          · by_cases h12 : i < 9664
            · exact from_run ok9600 (by omega) (by omega)
            · exact from_run ok9664 (by omega) (by omega)
      · by_cases h8 : i < 9984
        · by_cases h10 : i < 9856
          · by_cases h12 : i < 9792
            · exact from_run ok9728 (by omega) (by omega)
            · exact from_run ok9792 (by omega) (by omega)
          · by_cases h12 : i < 9920
            · exact from_run ok9856 (by omega) (by omega)
            · exact from_run ok9920 (by omega) (by omega)
        · by_cases h10 : i < 10112
          · by_cases h12 : i < 10048
            · exact from_run ok9984 (by omega) (by omega)
            · exact from_run ok10048 (by omega) (by omega)
          · by_cases h12 : i < 10176
            · exact from_run ok10112 (by omega) (by omega)
            · exact from_run ok10176 (by omega) (by omega)
  · by_cases h4 : i < 11264
    · by_cases h6 : i < 10752
      · by_cases h8 : i < 10496
        · by_cases h10 : i < 10368
          · by_cases h12 : i < 10304
            · exact from_run ok10240 (by omega) (by omega)
            · exact from_run ok10304 (by omega) (by omega)
          · by_cases h12 : i < 10432
            · exact from_run ok10368 (by omega) (by omega)
            · exact from_run ok10432 (by omega) (by omega)
        · by_cases h10 : i < 10624
          · by_cases h12 : i < 10560
            · exact from_run ok10496 (by omega) (by omega)
            · exact from_run ok10560 (by omega) (by omega)
          · by_cases h12 : i < 10688
            · exact from_run ok10624 (by omega) (by omega)
            · exact from_run ok10688 (by omega) (by omega)
      · by_cases h8 : i < 11008
        · by_cases h10 : i < 10880
          · by_cases h12 : i < 10816
            · exact from_run ok10752 (by omega) (by omega)
            · exact from_run ok10816 (by omega) (by omega)
          · by_cases h12 : i < 10944
            · exact from_run ok10880 (by omega) (by omega)
            · exact from_run ok10944 (by omega) (by omega)
        · by_cases h10 : i < 11136
          · by_cases h12 : i < 11072
            · exact from_run ok11008 (by omega) (by omega)
            · exact from_run ok11072 (by omega) (by omega)
          · by_cases h12 : i < 11200
            · exact from_run ok11136 (by omega) (by omega)
            · exact from_run ok11200 (by omega) (by omega)
    · by_cases h6 : i < 11776
      · by_cases h8 : i < 11520
        · by_cases h10 : i < 11392
          · by_cases h12 : i < 11328
            · exact from_run ok11264 (by omega) (by omega)
            · exact from_run ok11328 (by omega) (by omega)
          · by_cases h12 : i < 11456
            · exact from_run ok11392 (by omega) (by omega)
            · exact from_run ok11456 (by omega) (by omega)
        · by_cases h10 : i < 11648
          · by_cases h12 : i < 11584
            · exact from_run ok11520 (by omega) (by omega)
            · exact from_run ok11584 (by omega) (by omega)
          · by_cases h12 : i < 11712
            · exact from_run ok11648 (by omega) (by omega)
            · exact from_run ok11712 (by omega) (by omega)
      · by_cases h8 : i < 12032
        · by_cases h10 : i < 11904
          · by_cases h12 : i < 11840
            · exact from_run ok11776 (by omega) (by omega)
            · exact from_run ok11840 (by omega) (by omega)
          · by_cases h12 : i < 11968
            · exact from_run ok11904 (by omega) (by omega)
            · exact from_run ok11968 (by omega) (by omega)
        · by_cases h10 : i < 12160
          · by_cases h12 : i < 12096
            · exact from_run ok12032 (by omega) (by omega)
            · exact from_run ok12096 (by omega) (by omega)
          · by_cases h12 : i < 12224
            · exact from_run ok12160 (by omega) (by omega)
            · exact from_run ok12224 (by omega) (by omega)

end DeckLocal.EightAtSeventeen.Universe
