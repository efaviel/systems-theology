import FCDeficit.Dispatch

/-! Kernel replay of normalized pair indices from 5120 through 6143. -/

namespace ThreeProblems.FCDeficit.Block5

open Dispatch
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem r5120 : window 5120 29 = true := by decide +kernel

private theorem r5149 : window 5149 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,1,1,2,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5150 : window 5150 6 = true := by decide +kernel

private theorem r5156 : window 5156 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,1,0,2,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5157 : window 5157 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,1,0,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5158 : window 5158 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,1,1,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5159 : window 5159 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,1,1,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5160 : window 5160 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,1,0,1,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5161 : window 5161 30 = true := by decide +kernel

private theorem r5191 : window 5191 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5192 : window 5192 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5193 : window 5193 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5194 : window 5194 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5195 : window 5195 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5196 : window 5196 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5197 : window 5197 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5198 : window 5198 17 = true := by decide +kernel

private theorem r5215 : window 5215 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,0,3,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5216 : window 5216 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,0,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5217 : window 5217 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,2,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5218 : window 5218 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5219 : window 5219 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,2,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5220 : window 5220 2 = true := by decide +kernel

private theorem r5222 : window 5222 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,1,0,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5223 : window 5223 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,1,2,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r5224 : window 5224 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,0,3,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5225 : window 5225 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,2,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5226 : window 5226 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,0,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5227 : window 5227 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,2,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r5228 : window 5228 14 = true := by decide +kernel

private theorem r5242 : window 5242 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5243 : window 5243 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,0,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5244 : window 5244 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5245 : window 5245 18 = true := by decide +kernel

private theorem r5263 : window 5263 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5264 : window 5264 3 = true := by decide +kernel

private theorem r5267 : window 5267 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5268 : window 5268 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,0,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5269 : window 5269 32 = true := by decide +kernel

private theorem r5301 : window 5301 32 = true := by decide +kernel

private theorem r5333 : window 5333 13 = true := by decide +kernel

private theorem r5346 : window 5346 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5347 : window 5347 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5348 : window 5348 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5349 : window 5349 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,1,0,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5350 : window 5350 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5351 : window 5351 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,1,0,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5352 : window 5352 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,1,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r5353 : window 5353 4 = true := by decide +kernel

private theorem r5357 : window 5357 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,1,0,1,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5358 : window 5358 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,1,1,0,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5359 : window 5359 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,1,1,1,0,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r5360 : window 5360 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5361 : window 5361 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5362 : window 5362 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5363 : window 5363 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,1,0,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5364 : window 5364 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,1,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5365 : window 5365 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,1,0,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5366 : window 5366 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,1,1,0,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r5367 : window 5367 5 = true := by decide +kernel

private theorem r5372 : window 5372 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,1,1,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5373 : window 5373 15 = true := by decide +kernel

private theorem r5388 : window 5388 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,1,0,0,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r5389 : window 5389 32 = true := by decide +kernel

private theorem r5421 : window 5421 11 = true := by decide +kernel

private theorem r5432 : window 5432 1 = true :=
  one_window (from_state (left:=5) (v:=⟨0,0,0,3,1,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5433 : window 5433 1 = true :=
  one_window (from_state (left:=5) (v:=⟨0,0,0,3,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5434 : window 5434 1 = true :=
  one_window (from_state (left:=5) (v:=⟨0,0,1,2,1,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5435 : window 5435 1 = true :=
  one_window (from_state (left:=5) (v:=⟨0,0,1,2,2,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5436 : window 5436 15 = true := by decide +kernel

private theorem r5451 : window 5451 1 = true :=
  one_window (from_state (left:=5) (v:=⟨0,0,0,3,1,3,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5452 : window 5452 1 = true :=
  one_window (from_state (left:=5) (v:=⟨0,0,0,3,2,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5453 : window 5453 1 = true :=
  one_window (from_state (left:=5) (v:=⟨0,0,1,1,1,3,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5454 : window 5454 1 = true :=
  one_window (from_state (left:=5) (v:=⟨0,0,1,1,2,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5455 : window 5455 32 = true := by decide +kernel

private theorem r5487 : window 5487 32 = true := by decide +kernel

private theorem r5519 : window 5519 32 = true := by decide +kernel

private theorem r5551 : window 5551 32 = true := by decide +kernel

private theorem r5583 : window 5583 32 = true := by decide +kernel

private theorem r5615 : window 5615 32 = true := by decide +kernel

private theorem r5647 : window 5647 32 = true := by decide +kernel

private theorem r5679 : window 5679 7 = true := by decide +kernel

private theorem r5686 : window 5686 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,1,1,0,0,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5687 : window 5687 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,1,1,0,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5688 : window 5688 17 = true := by decide +kernel

private theorem r5705 : window 5705 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,0,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5706 : window 5706 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5707 : window 5707 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,0,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5708 : window 5708 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5709 : window 5709 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,0,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5710 : window 5710 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5711 : window 5711 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,0,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5712 : window 5712 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5713 : window 5713 8 = true := by decide +kernel

private theorem r5721 : window 5721 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5722 : window 5722 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,1,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5723 : window 5723 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,0,3,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5724 : window 5724 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5725 : window 5725 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,0,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5726 : window 5726 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5727 : window 5727 2 = true := by decide +kernel

private theorem r5729 : window 5729 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,1,1,1,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r5730 : window 5730 1 = true := by decide +kernel

private theorem r5731 : window 5731 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,0,1,1,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5732 : window 5732 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,1,1,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r5733 : window 5733 8 = true := by decide +kernel

private theorem r5741 : window 5741 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,1,1,0,0,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5742 : window 5742 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,1,1,0,0,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5743 : window 5743 32 = true := by decide +kernel

private theorem r5775 : window 5775 32 = true := by decide +kernel

private theorem r5807 : window 5807 9 = true := by decide +kernel

private theorem r5816 : window 5816 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,1,0,0,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5817 : window 5817 1 = true := by decide +kernel

private theorem r5818 : window 5818 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,1,0,0,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5819 : window 5819 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,1,0,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r5820 : window 5820 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5821 : window 5821 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5822 : window 5822 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5823 : window 5823 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5824 : window 5824 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5825 : window 5825 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5826 : window 5826 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r5827 : window 5827 5 = true := by decide +kernel

private theorem r5832 : window 5832 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,1,1,0,0,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5833 : window 5833 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,1,1,0,1,0,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r5834 : window 5834 3 = true := by decide +kernel

private theorem r5837 : window 5837 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,1,0,0,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5838 : window 5838 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,1,0,1,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5839 : window 5839 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,1,0,0,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5840 : window 5840 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,1,0,1,0,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r5841 : window 5841 2 = true := by decide +kernel

private theorem r5843 : window 5843 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,1,0,1,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5844 : window 5844 1 = true := by decide +kernel

private theorem r5845 : window 5845 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5846 : window 5846 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,1,0,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5847 : window 5847 15 = true := by decide +kernel

private theorem r5862 : window 5862 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,1,1,0,0,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r5863 : window 5863 15 = true := by decide +kernel

private theorem r5878 : window 5878 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,1,1,1,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5879 : window 5879 2 = true := by decide +kernel

private theorem r5881 : window 5881 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,1,0,1,2,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5882 : window 5882 1 = true :=
  one_window (from_state (left:=4) (v:=⟨0,0,1,0,0,3,3⟩) (by decide +kernel) (by decide +kernel))

private theorem r5883 : window 5883 32 = true := by decide +kernel

private theorem r5915 : window 5915 5 = true := by decide +kernel

private theorem r5920 : window 5920 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,1,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5921 : window 5921 2 = true := by decide +kernel

private theorem r5923 : window 5923 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,1,0,0,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5924 : window 5924 1 = true := by decide +kernel

private theorem r5925 : window 5925 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5926 : window 5926 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,1,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5927 : window 5927 3 = true := by decide +kernel

private theorem r5930 : window 5930 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,0,0,0,2,2⟩) (by decide +kernel) (by decide +kernel))

private theorem r5931 : window 5931 10 = true := by decide +kernel

private theorem r5941 : window 5941 1 = true :=
  one_window (from_state (left:=2) (v:=⟨0,0,1,0,1,1,1⟩) (by decide +kernel) (by decide +kernel))

private theorem r5942 : window 5942 32 = true := by decide +kernel

private theorem r5974 : window 5974 32 = true := by decide +kernel

private theorem r6006 : window 6006 32 = true := by decide +kernel

private theorem r6038 : window 6038 32 = true := by decide +kernel

private theorem r6070 : window 6070 32 = true := by decide +kernel

private theorem r6102 : window 6102 32 = true := by decide +kernel

private theorem r6134 : window 6134 10 = true := by decide +kernel

theorem checked : window 5120 1024 = true :=
  (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows r5120 r5149) (concat_windows r5150 (concat_windows r5156 r5157))) (concat_windows (concat_windows r5158 r5159) (concat_windows r5160 (concat_windows r5161 r5191)))) (concat_windows (concat_windows (concat_windows r5192 r5193) (concat_windows r5194 (concat_windows r5195 r5196))) (concat_windows (concat_windows r5197 r5198) (concat_windows r5215 (concat_windows r5216 r5217))))) (concat_windows (concat_windows (concat_windows (concat_windows r5218 r5219) (concat_windows r5220 (concat_windows r5222 r5223))) (concat_windows (concat_windows r5224 r5225) (concat_windows r5226 (concat_windows r5227 r5228)))) (concat_windows (concat_windows (concat_windows r5242 r5243) (concat_windows r5244 (concat_windows r5245 r5263))) (concat_windows (concat_windows r5264 r5267) (concat_windows r5268 (concat_windows r5269 r5301)))))) (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows r5333 r5346) (concat_windows r5347 (concat_windows r5348 r5349))) (concat_windows (concat_windows r5350 r5351) (concat_windows r5352 (concat_windows r5353 r5357)))) (concat_windows (concat_windows (concat_windows r5358 r5359) (concat_windows r5360 (concat_windows r5361 r5362))) (concat_windows (concat_windows r5363 r5364) (concat_windows r5365 (concat_windows r5366 r5367))))) (concat_windows (concat_windows (concat_windows (concat_windows r5372 r5373) (concat_windows r5388 (concat_windows r5389 r5421))) (concat_windows (concat_windows r5432 r5433) (concat_windows r5434 (concat_windows r5435 r5436)))) (concat_windows (concat_windows (concat_windows r5451 r5452) (concat_windows r5453 (concat_windows r5454 r5455))) (concat_windows (concat_windows r5487 r5519) (concat_windows r5551 (concat_windows r5583 r5615))))))) (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows r5647 r5679) (concat_windows r5686 (concat_windows r5687 r5688))) (concat_windows (concat_windows r5705 r5706) (concat_windows r5707 (concat_windows r5708 r5709)))) (concat_windows (concat_windows (concat_windows r5710 r5711) (concat_windows r5712 (concat_windows r5713 r5721))) (concat_windows (concat_windows r5722 r5723) (concat_windows r5724 (concat_windows r5725 r5726))))) (concat_windows (concat_windows (concat_windows (concat_windows r5727 r5729) (concat_windows r5730 (concat_windows r5731 r5732))) (concat_windows (concat_windows r5733 r5741) (concat_windows r5742 (concat_windows r5743 r5775)))) (concat_windows (concat_windows (concat_windows r5807 r5816) (concat_windows r5817 (concat_windows r5818 r5819))) (concat_windows (concat_windows r5820 r5821) (concat_windows r5822 (concat_windows r5823 r5824)))))) (concat_windows (concat_windows (concat_windows (concat_windows (concat_windows r5825 r5826) (concat_windows r5827 (concat_windows r5832 r5833))) (concat_windows (concat_windows r5834 r5837) (concat_windows r5838 (concat_windows r5839 r5840)))) (concat_windows (concat_windows (concat_windows r5841 r5843) (concat_windows r5844 (concat_windows r5845 r5846))) (concat_windows (concat_windows r5847 r5862) (concat_windows r5863 (concat_windows r5878 r5879))))) (concat_windows (concat_windows (concat_windows (concat_windows r5881 r5882) (concat_windows r5883 (concat_windows r5915 r5920))) (concat_windows (concat_windows r5921 r5923) (concat_windows r5924 (concat_windows r5925 r5926)))) (concat_windows (concat_windows (concat_windows r5927 r5930) (concat_windows r5931 (concat_windows r5941 r5942))) (concat_windows (concat_windows r5974 (concat_windows r6006 r6038)) (concat_windows r6070 (concat_windows r6102 r6134))))))))

#print axioms checked

end ThreeProblems.FCDeficit.Block5
