import FCSearch.SixData
import FCSearch.HyperShards
import FCSearch.HyperInputs

namespace ThreeProblems.FCSearch.Six
open ThreeProblems.FCSearch.Hyper
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private theorem pairs0 : RangePasses (pairAt db 10 Five.pool R22.anchor) 0 4 :=
  passes_of_range (by decide +kernel)

private theorem pairs4 : RangePasses (pairAt db 10 Five.pool R22.anchor) 4 8 :=
  passes_of_range (by decide +kernel)

private theorem pairs8 : RangePasses (pairAt db 10 Five.pool R22.anchor) 8 12 :=
  passes_of_range (by decide +kernel)

private theorem pairs12 : RangePasses (pairAt db 10 Five.pool R22.anchor) 12 16 :=
  passes_of_range (by decide +kernel)

private theorem pairs16 : RangePasses (pairAt db 10 Five.pool R22.anchor) 16 20 :=
  passes_of_range (by decide +kernel)

private theorem pairs20 : RangePasses (pairAt db 10 Five.pool R22.anchor) 20 24 :=
  passes_of_range (by decide +kernel)

private theorem pairs24 : RangePasses (pairAt db 10 Five.pool R22.anchor) 24 28 :=
  passes_of_range (by decide +kernel)

private theorem pairs28 : RangePasses (pairAt db 10 Five.pool R22.anchor) 28 32 :=
  passes_of_range (by decide +kernel)

private theorem pairs32 : RangePasses (pairAt db 10 Five.pool R22.anchor) 32 36 :=
  passes_of_range (by decide +kernel)

private theorem pairs36 : RangePasses (pairAt db 10 Five.pool R22.anchor) 36 40 :=
  passes_of_range (by decide +kernel)

private theorem pairs40 : RangePasses (pairAt db 10 Five.pool R22.anchor) 40 44 :=
  passes_of_range (by decide +kernel)

private theorem pairs44 : RangePasses (pairAt db 10 Five.pool R22.anchor) 44 48 :=
  passes_of_range (by decide +kernel)

private theorem pairs48 : RangePasses (pairAt db 10 Five.pool R22.anchor) 48 52 :=
  passes_of_range (by decide +kernel)

private theorem pairs52 : RangePasses (pairAt db 10 Five.pool R22.anchor) 52 56 :=
  passes_of_range (by decide +kernel)

private theorem pairs56 : RangePasses (pairAt db 10 Five.pool R22.anchor) 56 60 :=
  passes_of_range (by decide +kernel)

private theorem pairs60 : RangePasses (pairAt db 10 Five.pool R22.anchor) 60 64 :=
  passes_of_range (by decide +kernel)

private theorem pairs64 : RangePasses (pairAt db 10 Five.pool R22.anchor) 64 68 :=
  passes_of_range (by decide +kernel)

private theorem pairs68 : RangePasses (pairAt db 10 Five.pool R22.anchor) 68 72 :=
  passes_of_range (by decide +kernel)

private theorem pairs72 : RangePasses (pairAt db 10 Five.pool R22.anchor) 72 76 :=
  passes_of_range (by decide +kernel)

private theorem pairs76 : RangePasses (pairAt db 10 Five.pool R22.anchor) 76 80 :=
  passes_of_range (by decide +kernel)

private theorem pairs80 : RangePasses (pairAt db 10 Five.pool R22.anchor) 80 84 :=
  passes_of_range (by decide +kernel)

private theorem cuts0 : RangePasses (cutAt db 10 Five.pool R22) 0 50 :=
  passes_of_range (by decide +kernel)

private theorem cuts50 : RangePasses (cutAt db 10 Five.pool R22) 50 100 :=
  passes_of_range (by decide +kernel)

private theorem cuts100 : RangePasses (cutAt db 10 Five.pool R22) 100 150 :=
  passes_of_range (by decide +kernel)

private theorem cuts150 : RangePasses (cutAt db 10 Five.pool R22) 150 200 :=
  passes_of_range (by decide +kernel)

private theorem cuts200 : RangePasses (cutAt db 10 Five.pool R22) 200 250 :=
  passes_of_range (by decide +kernel)

private theorem cuts250 : RangePasses (cutAt db 10 Five.pool R22) 250 300 :=
  passes_of_range (by decide +kernel)

private theorem cuts300 : RangePasses (cutAt db 10 Five.pool R22) 300 350 :=
  passes_of_range (by decide +kernel)

private theorem cuts350 : RangePasses (cutAt db 10 Five.pool R22) 350 400 :=
  passes_of_range (by decide +kernel)

private theorem cuts400 : RangePasses (cutAt db 10 Five.pool R22) 400 450 :=
  passes_of_range (by decide +kernel)

private theorem cuts450 : RangePasses (cutAt db 10 Five.pool R22) 450 500 :=
  passes_of_range (by decide +kernel)

private theorem cuts500 : RangePasses (cutAt db 10 Five.pool R22) 500 550 :=
  passes_of_range (by decide +kernel)

private theorem cuts550 : RangePasses (cutAt db 10 Five.pool R22) 550 600 :=
  passes_of_range (by decide +kernel)

private theorem cuts600 : RangePasses (cutAt db 10 Five.pool R22) 600 650 :=
  passes_of_range (by decide +kernel)

private theorem cuts650 : RangePasses (cutAt db 10 Five.pool R22) 650 700 :=
  passes_of_range (by decide +kernel)

private theorem cuts700 : RangePasses (cutAt db 10 Five.pool R22) 700 750 :=
  passes_of_range (by decide +kernel)

private theorem cuts750 : RangePasses (cutAt db 10 Five.pool R22) 750 800 :=
  passes_of_range (by decide +kernel)

private theorem cuts800 : RangePasses (cutAt db 10 Five.pool R22) 800 850 :=
  passes_of_range (by decide +kernel)

private theorem cuts850 : RangePasses (cutAt db 10 Five.pool R22) 850 900 :=
  passes_of_range (by decide +kernel)

private theorem cuts900 : RangePasses (cutAt db 10 Five.pool R22) 900 950 :=
  passes_of_range (by decide +kernel)

private theorem cuts950 : RangePasses (cutAt db 10 Five.pool R22) 950 1000 :=
  passes_of_range (by decide +kernel)

private theorem cuts1000 : RangePasses (cutAt db 10 Five.pool R22) 1000 1050 :=
  passes_of_range (by decide +kernel)

private theorem cuts1050 : RangePasses (cutAt db 10 Five.pool R22) 1050 1100 :=
  passes_of_range (by decide +kernel)

private theorem cuts1100 : RangePasses (cutAt db 10 Five.pool R22) 1100 1150 :=
  passes_of_range (by decide +kernel)

private theorem cuts1150 : RangePasses (cutAt db 10 Five.pool R22) 1150 1200 :=
  passes_of_range (by decide +kernel)

private theorem cuts1200 : RangePasses (cutAt db 10 Five.pool R22) 1200 1250 :=
  passes_of_range (by decide +kernel)

private theorem cuts1250 : RangePasses (cutAt db 10 Five.pool R22) 1250 1300 :=
  passes_of_range (by decide +kernel)

private theorem cuts1300 : RangePasses (cutAt db 10 Five.pool R22) 1300 1350 :=
  passes_of_range (by decide +kernel)

private theorem cuts1350 : RangePasses (cutAt db 10 Five.pool R22) 1350 1400 :=
  passes_of_range (by decide +kernel)

private theorem cuts1400 : RangePasses (cutAt db 10 Five.pool R22) 1400 1450 :=
  passes_of_range (by decide +kernel)

private theorem cuts1450 : RangePasses (cutAt db 10 Five.pool R22) 1450 1500 :=
  passes_of_range (by decide +kernel)

private theorem cuts1500 : RangePasses (cutAt db 10 Five.pool R22) 1500 1550 :=
  passes_of_range (by decide +kernel)

private theorem cuts1550 : RangePasses (cutAt db 10 Five.pool R22) 1550 1600 :=
  passes_of_range (by decide +kernel)

private theorem cuts1600 : RangePasses (cutAt db 10 Five.pool R22) 1600 1617 :=
  passes_of_range (by decide +kernel)

private theorem inputs : (Screen.checkSingles db 10 Five.pool R22.anchor &&
    Screen.checkPairs db 10 Five.pool R22.anchor &&
    R22.cuts.all (cutOK db 10 Five.pool R22.anchor.base)) = true :=
  inputs_of_ranges (by decide +kernel) (join_ranges (mid := 40) (join_ranges (mid := 20) (join_ranges (mid := 8) (join_ranges (mid := 4) pairs0 pairs4) (join_ranges (mid := 12) pairs8 (join_ranges (mid := 16) pairs12 pairs16))) (join_ranges (mid := 28) (join_ranges (mid := 24) pairs20 pairs24) (join_ranges (mid := 32) pairs28 (join_ranges (mid := 36) pairs32 pairs36)))) (join_ranges (mid := 60) (join_ranges (mid := 48) (join_ranges (mid := 44) pairs40 pairs44) (join_ranges (mid := 52) pairs48 (join_ranges (mid := 56) pairs52 pairs56))) (join_ranges (mid := 72) (join_ranges (mid := 64) pairs60 (join_ranges (mid := 68) pairs64 pairs68)) (join_ranges (mid := 76) pairs72 (join_ranges (mid := 80) pairs76 pairs80))))) (join_ranges (mid := 800) (join_ranges (mid := 400) (join_ranges (mid := 200) (join_ranges (mid := 100) (join_ranges (mid := 50) cuts0 cuts50) (join_ranges (mid := 150) cuts100 cuts150)) (join_ranges (mid := 300) (join_ranges (mid := 250) cuts200 cuts250) (join_ranges (mid := 350) cuts300 cuts350))) (join_ranges (mid := 600) (join_ranges (mid := 500) (join_ranges (mid := 450) cuts400 cuts450) (join_ranges (mid := 550) cuts500 cuts550)) (join_ranges (mid := 700) (join_ranges (mid := 650) cuts600 cuts650) (join_ranges (mid := 750) cuts700 cuts750)))) (join_ranges (mid := 1200) (join_ranges (mid := 1000) (join_ranges (mid := 900) (join_ranges (mid := 850) cuts800 cuts850) (join_ranges (mid := 950) cuts900 cuts950)) (join_ranges (mid := 1100) (join_ranges (mid := 1050) cuts1000 cuts1050) (join_ranges (mid := 1150) cuts1100 cuts1150))) (join_ranges (mid := 1400) (join_ranges (mid := 1300) (join_ranges (mid := 1250) cuts1200 cuts1250) (join_ranges (mid := 1350) cuts1300 cuts1350)) (join_ranges (mid := 1500) (join_ranges (mid := 1450) cuts1400 cuts1450) (join_ranges (mid := 1550) cuts1500 (join_ranges (mid := 1600) cuts1550 cuts1600))))))

private theorem part0 : replay R22.anchor R22.cuts R22.tape 82 4 0x3 2 [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,34,40,41,42,43,44,49,54,61,62,63,64,65,70,75,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part1 : replay R22.anchor R22.cuts R22.tape 81 4 0x5 170 [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,34,39,41,42,43,44,49,54,60,62,63,64,65,70,75,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part2 : replay R22.anchor R22.cuts R22.tape 80 4 0x9 338 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,34,38,41,42,43,44,49,54,59,62,63,64,65,70,75,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part3 : replay R22.anchor R22.cuts R22.tape 79 4 0x11 504 [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,33,38,39,40,43,44,48,53,59,60,61,64,65,69,74,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part4 : replay R22.anchor R22.cuts R22.tape 78 4 0x21 708 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,33,38,39,40,42,44,48,53,59,60,61,63,65,69,74,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part5 : replay R22.anchor R22.cuts R22.tape 77 4 0x41 912 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,33,38,39,40,41,44,48,53,59,60,61,62,65,69,74,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part6 : replay R22.anchor R22.cuts R22.tape 77 5 0x1 1113 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,33,34,38,39,40,41,42,43,44,48,49,53,54,59,60,61,62,63,64,65,69,70,74,75,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part7 : replay R22.anchor R22.cuts R22.tape 78 5 0x1 911 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,33,34,38,39,40,41,42,43,44,48,49,53,54,59,60,61,62,63,64,65,69,70,74,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 6) (pc := 911) (by decide +kernel) (by decide +kernel) part5 part6

private theorem part8 : replay R22.anchor R22.cuts R22.tape 79 5 0x1 707 [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,33,34,38,39,40,41,42,43,44,48,49,53,54,59,60,61,62,63,64,65,69,70,74,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 5) (pc := 707) (by decide +kernel) (by decide +kernel) part4 part7

private theorem part9 : replay R22.anchor R22.cuts R22.tape 80 5 0x1 503 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,33,34,38,39,40,41,42,43,44,48,49,53,54,59,60,61,62,63,64,65,69,70,74,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 4) (pc := 503) (by decide +kernel) (by decide +kernel) part3 part8

private theorem part10 : replay R22.anchor R22.cuts R22.tape 81 5 0x1 337 [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,33,34,38,39,40,41,42,43,44,48,49,53,54,59,60,61,62,63,64,65,69,70,74,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 3) (pc := 337) (by decide +kernel) (by decide +kernel) part2 part9

private theorem part11 : replay R22.anchor R22.cuts R22.tape 82 5 0x1 169 [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,33,34,38,39,40,41,42,43,44,48,49,53,54,59,60,61,62,63,64,65,69,70,74,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 2) (pc := 169) (by decide +kernel) (by decide +kernel) part1 part10

private theorem part12 : replay R22.anchor R22.cuts R22.tape 83 5 0x1 1 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,33,34,38,39,40,41,42,43,44,48,49,53,54,59,60,61,62,63,64,65,69,70,74,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 1) (pc := 1) (by decide +kernel) (by decide +kernel) part0 part11

private theorem part13 : replay R22.anchor R22.cuts R22.tape 81 4 0x6 2115 [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,34,37,41,42,43,44,49,54,58,62,63,64,65,70,75,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part14 : replay R22.anchor R22.cuts R22.tape 80 4 0xa 3075 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,34,36,41,42,43,44,49,54,57,62,63,64,65,70,75,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part15 : replay R22.anchor R22.cuts R22.tape 79 4 0x12 3791 [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,36,37,40,43,44,47,52,57,58,61,64,65,68,73,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part16 : replay R22.anchor R22.cuts R22.tape 78 4 0x22 4027 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,37,40,42,44,58,61,63,65,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part17 : replay R22.anchor R22.cuts R22.tape 77 4 0x42 4393 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,36,40,41,44,57,61,62,65,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part18 : replay R22.anchor R22.cuts R22.tape 76 4 0x82 4741 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,36,37,40,42,43,47,52,57,58,61,63,64,68,73,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part19 : replay R22.anchor R22.cuts R22.tape 75 4 0x102 5066 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,36,37,40,41,43,47,52,57,58,61,62,64,68,73,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part20 : replay R22.anchor R22.cuts R22.tape 75 5 0x2 5388 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,34,36,37,40,41,42,43,44,47,49,52,54,57,58,61,62,63,64,65,68,70,73,75,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part21 : replay R22.anchor R22.cuts R22.tape 76 5 0x2 5065 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,34,36,37,40,41,42,43,44,47,49,52,54,57,58,61,62,63,64,65,68,70,73,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 8) (pc := 5065) (by decide +kernel) (by decide +kernel) part19 part20

private theorem part22 : replay R22.anchor R22.cuts R22.tape 77 5 0x2 4740 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,34,36,37,40,41,42,43,44,47,49,52,54,57,58,61,62,63,64,65,68,70,73,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 7) (pc := 4740) (by decide +kernel) (by decide +kernel) part18 part21

private theorem part23 : replay R22.anchor R22.cuts R22.tape 78 5 0x2 4392 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,34,36,37,40,41,42,43,44,47,49,52,54,57,58,61,62,63,64,65,68,70,73,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 6) (pc := 4392) (by decide +kernel) (by decide +kernel) part17 part22

private theorem part24 : replay R22.anchor R22.cuts R22.tape 79 5 0x2 4026 [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,34,36,37,40,41,42,43,44,47,49,52,54,57,58,61,62,63,64,65,68,70,73,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 5) (pc := 4026) (by decide +kernel) (by decide +kernel) part16 part23

private theorem part25 : replay R22.anchor R22.cuts R22.tape 80 5 0x2 3790 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,34,36,37,40,41,42,43,44,47,49,52,54,57,58,61,62,63,64,65,68,70,73,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 4) (pc := 3790) (by decide +kernel) (by decide +kernel) part15 part24

private theorem part26 : replay R22.anchor R22.cuts R22.tape 81 5 0x2 3074 [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,34,36,37,40,41,42,43,44,47,49,52,54,57,58,61,62,63,64,65,68,70,73,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 3) (pc := 3074) (by decide +kernel) (by decide +kernel) part14 part25

private theorem part27 : replay R22.anchor R22.cuts R22.tape 82 5 0x2 2114 [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,34,36,37,40,41,42,43,44,47,49,52,54,57,58,61,62,63,64,65,68,70,73,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 2) (pc := 2114) (by decide +kernel) (by decide +kernel) part13 part26

private theorem part28 : replay R22.anchor R22.cuts R22.tape 80 4 0xc 6250 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,34,35,41,42,43,44,49,54,56,62,63,64,65,70,75,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part29 : replay R22.anchor R22.cuts R22.tape 79 4 0x14 6956 [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,37,39,43,44,58,60,64,65,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part30 : replay R22.anchor R22.cuts R22.tape 78 4 0x24 7324 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,35,37,39,42,44,46,51,56,58,60,63,65,67,72,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part31 : replay R22.anchor R22.cuts R22.tape 77 4 0x44 7560 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,35,39,41,44,56,60,62,65,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part32 : replay R22.anchor R22.cuts R22.tape 76 4 0x84 7894 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,35,37,39,42,43,46,51,56,58,60,63,64,67,72,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part33 : replay R22.anchor R22.cuts R22.tape 75 4 0x104 8215 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,35,37,41,43,56,58,62,64,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part34 : replay R22.anchor R22.cuts R22.tape 75 5 0x4 8752 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,34,35,37,39,41,42,43,44,46,49,51,54,56,58,60,62,63,64,65,67,70,72,75,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part35 : replay R22.anchor R22.cuts R22.tape 76 5 0x4 8214 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,34,35,37,39,41,42,43,44,46,49,51,54,56,58,60,62,63,64,65,67,70,72,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 8) (pc := 8214) (by decide +kernel) (by decide +kernel) part33 part34

private theorem part36 : replay R22.anchor R22.cuts R22.tape 77 5 0x4 7893 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,34,35,37,39,41,42,43,44,46,49,51,54,56,58,60,62,63,64,65,67,70,72,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 7) (pc := 7893) (by decide +kernel) (by decide +kernel) part32 part35

private theorem part37 : replay R22.anchor R22.cuts R22.tape 78 5 0x4 7559 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,34,35,37,39,41,42,43,44,46,49,51,54,56,58,60,62,63,64,65,67,70,72,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 6) (pc := 7559) (by decide +kernel) (by decide +kernel) part31 part36

private theorem part38 : replay R22.anchor R22.cuts R22.tape 79 5 0x4 7323 [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,34,35,37,39,41,42,43,44,46,49,51,54,56,58,60,62,63,64,65,67,70,72,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 5) (pc := 7323) (by decide +kernel) (by decide +kernel) part30 part37

private theorem part39 : replay R22.anchor R22.cuts R22.tape 80 5 0x4 6955 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,34,35,37,39,41,42,43,44,46,49,51,54,56,58,60,62,63,64,65,67,70,72,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 4) (pc := 6955) (by decide +kernel) (by decide +kernel) part29 part38

private theorem part40 : replay R22.anchor R22.cuts R22.tape 81 5 0x4 6249 [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,34,35,37,39,41,42,43,44,46,49,51,54,56,58,60,62,63,64,65,67,70,72,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 3) (pc := 6249) (by decide +kernel) (by decide +kernel) part28 part39

private theorem part41 : replay R22.anchor R22.cuts R22.tape 79 4 0x18 9401 [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,36,38,43,44,57,59,64,65,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part42 : replay R22.anchor R22.cuts R22.tape 78 4 0x28 9753 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,35,38,42,44,56,59,63,65,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part43 : replay R22.anchor R22.cuts R22.tape 77 4 0x48 10089 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,35,36,38,41,44,45,50,56,57,59,62,65,66,71,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part44 : replay R22.anchor R22.cuts R22.tape 76 4 0x88 10323 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,35,36,42,43,56,57,63,64,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part45 : replay R22.anchor R22.cuts R22.tape 76 5 0x8 11021 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,34,35,36,38,41,42,43,44,45,49,50,54,56,57,59,62,63,64,65,66,70,71,75,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part46 : replay R22.anchor R22.cuts R22.tape 77 5 0x8 10322 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,34,35,36,38,41,42,43,44,45,49,50,54,56,57,59,62,63,64,65,66,70,71,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 7) (pc := 10322) (by decide +kernel) (by decide +kernel) part44 part45

private theorem part47 : replay R22.anchor R22.cuts R22.tape 78 5 0x8 10088 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,34,35,36,38,41,42,43,44,45,49,50,54,56,57,59,62,63,64,65,66,70,71,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 6) (pc := 10088) (by decide +kernel) (by decide +kernel) part43 part46

private theorem part48 : replay R22.anchor R22.cuts R22.tape 79 5 0x8 9752 [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,34,35,36,38,41,42,43,44,45,49,50,54,56,57,59,62,63,64,65,66,70,71,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 5) (pc := 9752) (by decide +kernel) (by decide +kernel) part42 part47

private theorem part49 : replay R22.anchor R22.cuts R22.tape 80 5 0x8 9400 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,34,35,36,38,41,42,43,44,45,49,50,54,56,57,59,62,63,64,65,66,70,71,75,77,78,79,80,81,82,83] = true :=
  replay_join (x := 4) (pc := 9400) (by decide +kernel) (by decide +kernel) part41 part48

private theorem part50 : replay R22.anchor R22.cuts R22.tape 78 4 0x30 11820 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,33,37,38,39,40,44,48,53,58,59,60,61,65,69,74,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part51 : replay R22.anchor R22.cuts R22.tape 77 4 0x50 12682 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,33,36,38,39,40,44,48,53,57,59,60,61,65,69,74,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part52 : replay R22.anchor R22.cuts R22.tape 76 4 0x90 13336 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,36,37,39,40,43,47,52,57,58,60,61,64,68,73,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part53 : replay R22.anchor R22.cuts R22.tape 75 4 0x110 13618 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,36,37,38,40,43,47,52,57,58,59,61,64,68,73,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part54 : replay R22.anchor R22.cuts R22.tape 75 5 0x10 13897 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,33,36,37,38,39,40,43,44,47,48,52,53,57,58,59,60,61,64,65,68,69,73,74,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part55 : replay R22.anchor R22.cuts R22.tape 76 5 0x10 13617 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,33,36,37,38,39,40,43,44,47,48,52,53,57,58,59,60,61,64,65,68,69,73,74,77,78,79,80,81,82,83] = true :=
  replay_join (x := 8) (pc := 13617) (by decide +kernel) (by decide +kernel) part53 part54

private theorem part56 : replay R22.anchor R22.cuts R22.tape 77 5 0x10 13335 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,33,36,37,38,39,40,43,44,47,48,52,53,57,58,59,60,61,64,65,68,69,73,74,77,78,79,80,81,82,83] = true :=
  replay_join (x := 7) (pc := 13335) (by decide +kernel) (by decide +kernel) part52 part55

private theorem part57 : replay R22.anchor R22.cuts R22.tape 78 5 0x10 12681 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,33,36,37,38,39,40,43,44,47,48,52,53,57,58,59,60,61,64,65,68,69,73,74,77,78,79,80,81,82,83] = true :=
  replay_join (x := 6) (pc := 12681) (by decide +kernel) (by decide +kernel) part51 part56

private theorem part58 : replay R22.anchor R22.cuts R22.tape 79 5 0x10 11819 [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,33,36,37,38,39,40,43,44,47,48,52,53,57,58,59,60,61,64,65,68,69,73,74,77,78,79,80,81,82,83] = true :=
  replay_join (x := 5) (pc := 11819) (by decide +kernel) (by decide +kernel) part50 part57

private theorem part59 : replay R22.anchor R22.cuts R22.tape 77 4 0x60 14728 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,33,35,38,39,40,44,48,53,56,59,60,61,65,69,74,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part60 : replay R22.anchor R22.cuts R22.tape 76 4 0xa0 15372 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,35,37,39,40,42,46,51,56,58,60,61,63,67,72,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part61 : replay R22.anchor R22.cuts R22.tape 75 4 0x120 15650 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,35,37,38,40,56,58,59,61,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part62 : replay R22.anchor R22.cuts R22.tape 75 5 0x20 16153 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,33,35,37,38,39,40,42,44,46,48,51,53,56,58,59,60,61,63,65,67,69,72,74,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part63 : replay R22.anchor R22.cuts R22.tape 76 5 0x20 15649 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,33,35,37,38,39,40,42,44,46,48,51,53,56,58,59,60,61,63,65,67,69,72,74,77,78,79,80,81,82,83] = true :=
  replay_join (x := 8) (pc := 15649) (by decide +kernel) (by decide +kernel) part61 part62

private theorem part64 : replay R22.anchor R22.cuts R22.tape 77 5 0x20 15371 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,33,35,37,38,39,40,42,44,46,48,51,53,56,58,59,60,61,63,65,67,69,72,74,77,78,79,80,81,82,83] = true :=
  replay_join (x := 7) (pc := 15371) (by decide +kernel) (by decide +kernel) part60 part63

private theorem part65 : replay R22.anchor R22.cuts R22.tape 78 5 0x20 14727 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,33,35,37,38,39,40,42,44,46,48,51,53,56,58,59,60,61,63,65,67,69,72,74,77,78,79,80,81,82,83] = true :=
  replay_join (x := 6) (pc := 14727) (by decide +kernel) (by decide +kernel) part59 part64

private theorem part66 : replay R22.anchor R22.cuts R22.tape 76 4 0xc0 16774 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,35,36,39,40,56,57,60,61,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part67 : replay R22.anchor R22.cuts R22.tape 76 5 0x40 17416 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,33,35,36,38,39,40,41,44,45,48,50,53,56,57,59,60,61,62,65,66,69,71,74,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part68 : replay R22.anchor R22.cuts R22.tape 77 5 0x40 16773 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,33,35,36,38,39,40,41,44,45,48,50,53,56,57,59,60,61,62,65,66,69,71,74,77,78,79,80,81,82,83] = true :=
  replay_join (x := 7) (pc := 16773) (by decide +kernel) (by decide +kernel) part66 part67

private theorem part69 : replay R22.anchor R22.cuts R22.tape 75 4 0x180 18178 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,35,36,37,40,43,47,52,56,57,58,61,64,68,73,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part70 : replay R22.anchor R22.cuts R22.tape 74 4 0x280 18973 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,35,36,37,39,42,46,51,56,57,58,60,63,67,72,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part71 : replay R22.anchor R22.cuts R22.tape 74 5 0x80 19455 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,35,36,37,39,40,42,43,46,47,51,52,56,57,58,60,61,63,64,67,68,72,73,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part72 : replay R22.anchor R22.cuts R22.tape 75 5 0x80 18972 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,35,36,37,39,40,42,43,46,47,51,52,56,57,58,60,61,63,64,67,68,72,73,77,78,79,80,81,82,83] = true :=
  replay_join (x := 9) (pc := 18972) (by decide +kernel) (by decide +kernel) part70 part71

private theorem part73 : replay R22.anchor R22.cuts R22.tape 76 5 0x80 18177 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,31,32,35,36,37,39,40,42,43,46,47,51,52,56,57,58,60,61,63,64,67,68,72,73,77,78,79,80,81,82,83] = true :=
  replay_join (x := 8) (pc := 18177) (by decide +kernel) (by decide +kernel) part69 part72

private theorem part74 : replay R22.anchor R22.cuts R22.tape 74 4 0x300 20081 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,35,36,37,38,41,45,50,56,57,58,59,62,66,71,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part75 : replay R22.anchor R22.cuts R22.tape 74 5 0x100 20563 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32,35,36,37,38,40,41,43,45,47,50,52,56,57,58,59,61,62,64,66,68,71,73,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part76 : replay R22.anchor R22.cuts R22.tape 75 5 0x100 20080 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32,35,36,37,38,40,41,43,45,47,50,52,56,57,58,59,61,62,64,66,68,71,73,77,78,79,80,81,82,83] = true :=
  replay_join (x := 9) (pc := 20080) (by decide +kernel) (by decide +kernel) part74 part75

private theorem part77 : replay R22.anchor R22.cuts R22.tape 74 5 0x200 21192 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,35,36,37,38,39,41,42,45,46,50,51,56,57,58,59,60,62,63,66,67,71,72,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part78 : replay R22.anchor R22.cuts R22.tape 73 5 0x400 21833 [11,12,13,14,15,16,17,18,19,25,28,29,40,43,44,61,64,65,82,83] = true :=
  by decide +kernel

private theorem part79 : replay R22.anchor R22.cuts R22.tape 72 5 0x800 21992 [12,13,14,15,16,17,18,19,24,27,29,39,42,44,60,63,65,82,83] = true :=
  by decide +kernel

private theorem part80 : replay R22.anchor R22.cuts R22.tape 72 6 0x0 22107 [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  by decide +kernel

private theorem part81 : replay R22.anchor R22.cuts R22.tape 73 6 0x0 21991 [11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 11) (pc := 21991) (by decide +kernel) (by decide +kernel) part79 part80

private theorem part82 : replay R22.anchor R22.cuts R22.tape 74 6 0x0 21832 [10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 10) (pc := 21832) (by decide +kernel) (by decide +kernel) part78 part81

private theorem part83 : replay R22.anchor R22.cuts R22.tape 75 6 0x0 21191 [9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 9) (pc := 21191) (by decide +kernel) (by decide +kernel) part77 part82

private theorem part84 : replay R22.anchor R22.cuts R22.tape 76 6 0x0 20079 [8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 8) (pc := 20079) (by decide +kernel) (by decide +kernel) part76 part83

private theorem part85 : replay R22.anchor R22.cuts R22.tape 77 6 0x0 18176 [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 7) (pc := 18176) (by decide +kernel) (by decide +kernel) part73 part84

private theorem part86 : replay R22.anchor R22.cuts R22.tape 78 6 0x0 16772 [6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 6) (pc := 16772) (by decide +kernel) (by decide +kernel) part68 part85

private theorem part87 : replay R22.anchor R22.cuts R22.tape 79 6 0x0 14726 [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 5) (pc := 14726) (by decide +kernel) (by decide +kernel) part65 part86

private theorem part88 : replay R22.anchor R22.cuts R22.tape 80 6 0x0 11818 [4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 4) (pc := 11818) (by decide +kernel) (by decide +kernel) part58 part87

private theorem part89 : replay R22.anchor R22.cuts R22.tape 81 6 0x0 9399 [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 3) (pc := 9399) (by decide +kernel) (by decide +kernel) part49 part88

private theorem part90 : replay R22.anchor R22.cuts R22.tape 82 6 0x0 6248 [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 2) (pc := 6248) (by decide +kernel) (by decide +kernel) part40 part89

private theorem part91 : replay R22.anchor R22.cuts R22.tape 83 6 0x0 2113 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 1) (pc := 2113) (by decide +kernel) (by decide +kernel) part27 part90

private theorem part92 : replay R22.anchor R22.cuts R22.tape 84 6 0x0 0 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 0) (pc := 0) (by decide +kernel) (by decide +kernel) part12 part91

theorem checked22 : check db 10 6 Five.pool R22 = true :=
  Bool.and_eq_true_iff.mpr ⟨inputs,part92⟩

end ThreeProblems.FCSearch.Six
