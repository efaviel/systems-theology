import FCSearch.SixData
import FCSearch.FastReplay
import FCSearch.HyperInputs

namespace ThreeProblems.FCSearch.Six
open ThreeProblems.FCSearch.Hyper
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private theorem good : Fast.coherent R215.anchor 84 = true := by decide +kernel

private theorem pairs0 : RangePasses (pairAt db 10 Five.pool R215.anchor) 0 4 :=
  passes_of_range (by decide +kernel)

private theorem pairs4 : RangePasses (pairAt db 10 Five.pool R215.anchor) 4 8 :=
  passes_of_range (by decide +kernel)

private theorem pairs8 : RangePasses (pairAt db 10 Five.pool R215.anchor) 8 12 :=
  passes_of_range (by decide +kernel)

private theorem pairs12 : RangePasses (pairAt db 10 Five.pool R215.anchor) 12 16 :=
  passes_of_range (by decide +kernel)

private theorem pairs16 : RangePasses (pairAt db 10 Five.pool R215.anchor) 16 20 :=
  passes_of_range (by decide +kernel)

private theorem pairs20 : RangePasses (pairAt db 10 Five.pool R215.anchor) 20 24 :=
  passes_of_range (by decide +kernel)

private theorem pairs24 : RangePasses (pairAt db 10 Five.pool R215.anchor) 24 28 :=
  passes_of_range (by decide +kernel)

private theorem pairs28 : RangePasses (pairAt db 10 Five.pool R215.anchor) 28 32 :=
  passes_of_range (by decide +kernel)

private theorem pairs32 : RangePasses (pairAt db 10 Five.pool R215.anchor) 32 36 :=
  passes_of_range (by decide +kernel)

private theorem pairs36 : RangePasses (pairAt db 10 Five.pool R215.anchor) 36 40 :=
  passes_of_range (by decide +kernel)

private theorem pairs40 : RangePasses (pairAt db 10 Five.pool R215.anchor) 40 44 :=
  passes_of_range (by decide +kernel)

private theorem pairs44 : RangePasses (pairAt db 10 Five.pool R215.anchor) 44 48 :=
  passes_of_range (by decide +kernel)

private theorem pairs48 : RangePasses (pairAt db 10 Five.pool R215.anchor) 48 52 :=
  passes_of_range (by decide +kernel)

private theorem pairs52 : RangePasses (pairAt db 10 Five.pool R215.anchor) 52 56 :=
  passes_of_range (by decide +kernel)

private theorem pairs56 : RangePasses (pairAt db 10 Five.pool R215.anchor) 56 60 :=
  passes_of_range (by decide +kernel)

private theorem pairs60 : RangePasses (pairAt db 10 Five.pool R215.anchor) 60 64 :=
  passes_of_range (by decide +kernel)

private theorem pairs64 : RangePasses (pairAt db 10 Five.pool R215.anchor) 64 68 :=
  passes_of_range (by decide +kernel)

private theorem pairs68 : RangePasses (pairAt db 10 Five.pool R215.anchor) 68 72 :=
  passes_of_range (by decide +kernel)

private theorem pairs72 : RangePasses (pairAt db 10 Five.pool R215.anchor) 72 76 :=
  passes_of_range (by decide +kernel)

private theorem pairs76 : RangePasses (pairAt db 10 Five.pool R215.anchor) 76 80 :=
  passes_of_range (by decide +kernel)

private theorem pairs80 : RangePasses (pairAt db 10 Five.pool R215.anchor) 80 84 :=
  passes_of_range (by decide +kernel)

private theorem cuts0 : RangePasses (cutAt db 10 Five.pool R215) 0 50 :=
  passes_of_range (by decide +kernel)

private theorem cuts50 : RangePasses (cutAt db 10 Five.pool R215) 50 100 :=
  passes_of_range (by decide +kernel)

private theorem cuts100 : RangePasses (cutAt db 10 Five.pool R215) 100 150 :=
  passes_of_range (by decide +kernel)

private theorem cuts150 : RangePasses (cutAt db 10 Five.pool R215) 150 200 :=
  passes_of_range (by decide +kernel)

private theorem cuts200 : RangePasses (cutAt db 10 Five.pool R215) 200 250 :=
  passes_of_range (by decide +kernel)

private theorem cuts250 : RangePasses (cutAt db 10 Five.pool R215) 250 300 :=
  passes_of_range (by decide +kernel)

private theorem cuts300 : RangePasses (cutAt db 10 Five.pool R215) 300 350 :=
  passes_of_range (by decide +kernel)

private theorem cuts350 : RangePasses (cutAt db 10 Five.pool R215) 350 400 :=
  passes_of_range (by decide +kernel)

private theorem cuts400 : RangePasses (cutAt db 10 Five.pool R215) 400 450 :=
  passes_of_range (by decide +kernel)

private theorem cuts450 : RangePasses (cutAt db 10 Five.pool R215) 450 500 :=
  passes_of_range (by decide +kernel)

private theorem cuts500 : RangePasses (cutAt db 10 Five.pool R215) 500 550 :=
  passes_of_range (by decide +kernel)

private theorem cuts550 : RangePasses (cutAt db 10 Five.pool R215) 550 600 :=
  passes_of_range (by decide +kernel)

private theorem cuts600 : RangePasses (cutAt db 10 Five.pool R215) 600 650 :=
  passes_of_range (by decide +kernel)

private theorem cuts650 : RangePasses (cutAt db 10 Five.pool R215) 650 700 :=
  passes_of_range (by decide +kernel)

private theorem cuts700 : RangePasses (cutAt db 10 Five.pool R215) 700 750 :=
  passes_of_range (by decide +kernel)

private theorem cuts750 : RangePasses (cutAt db 10 Five.pool R215) 750 800 :=
  passes_of_range (by decide +kernel)

private theorem cuts800 : RangePasses (cutAt db 10 Five.pool R215) 800 850 :=
  passes_of_range (by decide +kernel)

private theorem cuts850 : RangePasses (cutAt db 10 Five.pool R215) 850 900 :=
  passes_of_range (by decide +kernel)

private theorem cuts900 : RangePasses (cutAt db 10 Five.pool R215) 900 950 :=
  passes_of_range (by decide +kernel)

private theorem cuts950 : RangePasses (cutAt db 10 Five.pool R215) 950 1000 :=
  passes_of_range (by decide +kernel)

private theorem cuts1000 : RangePasses (cutAt db 10 Five.pool R215) 1000 1050 :=
  passes_of_range (by decide +kernel)

private theorem cuts1050 : RangePasses (cutAt db 10 Five.pool R215) 1050 1100 :=
  passes_of_range (by decide +kernel)

private theorem cuts1100 : RangePasses (cutAt db 10 Five.pool R215) 1100 1150 :=
  passes_of_range (by decide +kernel)

private theorem cuts1150 : RangePasses (cutAt db 10 Five.pool R215) 1150 1200 :=
  passes_of_range (by decide +kernel)

private theorem cuts1200 : RangePasses (cutAt db 10 Five.pool R215) 1200 1250 :=
  passes_of_range (by decide +kernel)

private theorem cuts1250 : RangePasses (cutAt db 10 Five.pool R215) 1250 1300 :=
  passes_of_range (by decide +kernel)

private theorem cuts1300 : RangePasses (cutAt db 10 Five.pool R215) 1300 1350 :=
  passes_of_range (by decide +kernel)

private theorem cuts1350 : RangePasses (cutAt db 10 Five.pool R215) 1350 1364 :=
  passes_of_range (by decide +kernel)

private theorem inputs : (Screen.checkSingles db 10 Five.pool R215.anchor &&
    Screen.checkPairs db 10 Five.pool R215.anchor &&
    R215.cuts.all (cutOK db 10 Five.pool R215.anchor.base)) = true :=
  inputs_of_ranges (by decide +kernel) (join_ranges (mid := 40) (join_ranges (mid := 20) (join_ranges (mid := 8) (join_ranges (mid := 4) pairs0 pairs4) (join_ranges (mid := 12) pairs8 (join_ranges (mid := 16) pairs12 pairs16))) (join_ranges (mid := 28) (join_ranges (mid := 24) pairs20 pairs24) (join_ranges (mid := 32) pairs28 (join_ranges (mid := 36) pairs32 pairs36)))) (join_ranges (mid := 60) (join_ranges (mid := 48) (join_ranges (mid := 44) pairs40 pairs44) (join_ranges (mid := 52) pairs48 (join_ranges (mid := 56) pairs52 pairs56))) (join_ranges (mid := 72) (join_ranges (mid := 64) pairs60 (join_ranges (mid := 68) pairs64 pairs68)) (join_ranges (mid := 76) pairs72 (join_ranges (mid := 80) pairs76 pairs80))))) (join_ranges (mid := 700) (join_ranges (mid := 350) (join_ranges (mid := 150) (join_ranges (mid := 50) cuts0 (join_ranges (mid := 100) cuts50 cuts100)) (join_ranges (mid := 250) (join_ranges (mid := 200) cuts150 cuts200) (join_ranges (mid := 300) cuts250 cuts300))) (join_ranges (mid := 500) (join_ranges (mid := 400) cuts350 (join_ranges (mid := 450) cuts400 cuts450)) (join_ranges (mid := 600) (join_ranges (mid := 550) cuts500 cuts550) (join_ranges (mid := 650) cuts600 cuts650)))) (join_ranges (mid := 1050) (join_ranges (mid := 850) (join_ranges (mid := 750) cuts700 (join_ranges (mid := 800) cuts750 cuts800)) (join_ranges (mid := 950) (join_ranges (mid := 900) cuts850 cuts900) (join_ranges (mid := 1000) cuts950 cuts1000))) (join_ranges (mid := 1200) (join_ranges (mid := 1100) cuts1050 (join_ranges (mid := 1150) cuts1100 cuts1150)) (join_ranges (mid := 1300) (join_ranges (mid := 1250) cuts1200 cuts1250) (join_ranges (mid := 1350) cuts1300 cuts1350)))))

private theorem part0 : replay R215.anchor R215.cuts R215.tape 83 5 0x1 1 [1,2,3,4,5,6,10,11,12,20,21,22,29,33,34,44,48,49,53,54,55,65,69,70,74,75,76,77,78,79] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part1 : replay R215.anchor R215.cuts R215.tape 82 5 0x2 461 [2,3,4,7,8,10,13,14,20,23,24,28,32,34,43,47,49,52,54,55,64,68,70,73,75,76,77,78,80] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part2 : replay R215.anchor R215.cuts R215.tape 79 3 0x2000000000c 871 [42,43,44,45,46,47,48,49,50,51,52,53,54,55,63,67,68,69,72,73,74,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part3 : replay R215.anchor R215.cuts R215.tape 79 4 0xc 1241 [42,43,44,45,46,47,48,49,50,51,52,53,54,55,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part4 : replay R215.anchor R215.cuts R215.tape 80 4 0xc 870 [41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 41) (pc := 870) (by decide +kernel) (by decide +kernel) part2 part3

private theorem part5 : replay R215.anchor R215.cuts R215.tape 79 4 0x20004 3520 [43,44,47,48,50,51,52,53,54,55,64,65,68,69,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part6 : replay R215.anchor R215.cuts R215.tape 78 4 0x8000004 3760 [43,44,45,46,47,48,49,52,53,55,64,65,66,67,68,69,70,73,74,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part7 : replay R215.anchor R215.cuts R215.tape 78 5 0x4 3981 [31,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part8 : replay R215.anchor R215.cuts R215.tape 79 5 0x4 3759 [27,31,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 27) (pc := 3759) (by decide +kernel) (by decide +kernel) part6 part7

private theorem part9 : replay R215.anchor R215.cuts R215.tape 80 5 0x4 3519 [17,27,31,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 17) (pc := 3519) (by decide +kernel) (by decide +kernel) part5 part8

private theorem part10 : replay R215.anchor R215.cuts R215.tape 81 5 0x4 869 [3,17,27,31,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 3) (pc := 869) (by decide +kernel) (by decide +kernel) part4 part9

private theorem part11 : replay R215.anchor R215.cuts R215.tape 79 4 0x10008 6254 [43,44,47,48,50,51,52,53,54,55,64,65,68,69,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part12 : replay R215.anchor R215.cuts R215.tape 78 4 0x4000008 6494 [43,44,45,46,47,48,49,52,53,55,64,65,66,67,68,69,70,73,74,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part13 : replay R215.anchor R215.cuts R215.tape 78 5 0x8 6715 [30,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part14 : replay R215.anchor R215.cuts R215.tape 79 5 0x8 6493 [26,30,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 26) (pc := 6493) (by decide +kernel) (by decide +kernel) part12 part13

private theorem part15 : replay R215.anchor R215.cuts R215.tape 80 5 0x8 6253 [16,26,30,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 16) (pc := 6253) (by decide +kernel) (by decide +kernel) part11 part14

private theorem part16 : replay R215.anchor R215.cuts R215.tape 79 5 0x10 8987 [5,6,7,8,10,16,17,20,25,26,27,32,33,40,47,48,52,53,55,61,68,69,73,74,76,77,78,81] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part17 : replay R215.anchor R215.cuts R215.tape 76 3 0x4000000060 9359 [39,40,44,45,46,47,48,49,50,51,52,53,54,55,60,67,68,70,72,73,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part18 : replay R215.anchor R215.cuts R215.tape 76 4 0x60 9729 [39,40,44,45,46,47,48,49,50,51,52,53,54,55,59,60,61,65,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part19 : replay R215.anchor R215.cuts R215.tape 77 4 0x60 9358 [38,39,40,44,45,46,47,48,49,50,51,52,53,54,55,59,60,61,65,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 38) (pc := 9358) (by decide +kernel) (by decide +kernel) part17 part18

private theorem part20 : replay R215.anchor R215.cuts R215.tape 76 4 0x4020 12008 [40,44,47,49,50,51,52,53,54,55,61,65,68,70,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part21 : replay R215.anchor R215.cuts R215.tape 75 4 0x1000020 12248 [40,44,45,46,47,48,49,52,54,55,61,65,66,67,68,69,70,73,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part22 : replay R215.anchor R215.cuts R215.tape 75 5 0x20 12469 [31,38,39,40,44,45,46,47,48,49,50,51,52,53,54,55,59,60,61,65,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part23 : replay R215.anchor R215.cuts R215.tape 76 5 0x20 12247 [24,31,38,39,40,44,45,46,47,48,49,50,51,52,53,54,55,59,60,61,65,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 24) (pc := 12247) (by decide +kernel) (by decide +kernel) part21 part22

private theorem part24 : replay R215.anchor R215.cuts R215.tape 77 5 0x20 12007 [14,24,31,38,39,40,44,45,46,47,48,49,50,51,52,53,54,55,59,60,61,65,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 14) (pc := 12007) (by decide +kernel) (by decide +kernel) part20 part23

private theorem part25 : replay R215.anchor R215.cuts R215.tape 78 5 0x20 9357 [6,14,24,31,38,39,40,44,45,46,47,48,49,50,51,52,53,54,55,59,60,61,65,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 6) (pc := 9357) (by decide +kernel) (by decide +kernel) part19 part24

private theorem part26 : replay R215.anchor R215.cuts R215.tape 76 4 0x2040 14742 [40,44,47,49,50,51,52,53,54,55,61,65,68,70,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part27 : replay R215.anchor R215.cuts R215.tape 75 4 0x800040 14982 [40,44,45,46,47,48,49,52,54,55,61,65,66,67,68,69,70,73,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part28 : replay R215.anchor R215.cuts R215.tape 75 5 0x40 15203 [30,38,39,40,44,45,46,47,48,49,50,51,52,53,54,55,59,60,61,65,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part29 : replay R215.anchor R215.cuts R215.tape 76 5 0x40 14981 [23,30,38,39,40,44,45,46,47,48,49,50,51,52,53,54,55,59,60,61,65,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 23) (pc := 14981) (by decide +kernel) (by decide +kernel) part27 part28

private theorem part30 : replay R215.anchor R215.cuts R215.tape 77 5 0x40 14741 [13,23,30,38,39,40,44,45,46,47,48,49,50,51,52,53,54,55,59,60,61,65,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 13) (pc := 14741) (by decide +kernel) (by decide +kernel) part26 part29

private theorem part31 : replay R215.anchor R215.cuts R215.tape 74 3 0x1000000180 17477 [37,40,43,45,46,47,48,49,50,51,52,53,54,55,58,67,69,70,72,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part32 : replay R215.anchor R215.cuts R215.tape 74 4 0x180 17847 [37,40,43,45,46,47,48,49,50,51,52,53,54,55,57,58,61,64,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part33 : replay R215.anchor R215.cuts R215.tape 75 4 0x180 17476 [36,37,40,43,45,46,47,48,49,50,51,52,53,54,55,57,58,61,64,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 36) (pc := 17476) (by decide +kernel) (by decide +kernel) part31 part32

private theorem part34 : replay R215.anchor R215.cuts R215.tape 74 4 0x1080 20126 [40,43,48,49,50,51,52,53,54,55,61,64,69,70,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part35 : replay R215.anchor R215.cuts R215.tape 73 4 0x400080 20366 [40,43,45,46,47,48,49,53,54,55,61,64,66,67,68,69,70,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part36 : replay R215.anchor R215.cuts R215.tape 73 5 0x80 20587 [31,36,37,40,43,45,46,47,48,49,50,51,52,53,54,55,57,58,61,64,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part37 : replay R215.anchor R215.cuts R215.tape 74 5 0x80 20365 [22,31,36,37,40,43,45,46,47,48,49,50,51,52,53,54,55,57,58,61,64,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 22) (pc := 20365) (by decide +kernel) (by decide +kernel) part35 part36

private theorem part38 : replay R215.anchor R215.cuts R215.tape 75 5 0x80 20125 [12,22,31,36,37,40,43,45,46,47,48,49,50,51,52,53,54,55,57,58,61,64,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 12) (pc := 20125) (by decide +kernel) (by decide +kernel) part34 part37

private theorem part39 : replay R215.anchor R215.cuts R215.tape 76 5 0x80 17475 [8,12,22,31,36,37,40,43,45,46,47,48,49,50,51,52,53,54,55,57,58,61,64,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 8) (pc := 17475) (by decide +kernel) (by decide +kernel) part33 part38

private theorem part40 : replay R215.anchor R215.cuts R215.tape 74 4 0x900 22860 [40,43,48,49,50,51,52,53,54,55,61,64,69,70,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part41 : replay R215.anchor R215.cuts R215.tape 73 4 0x200100 23100 [40,43,45,46,47,48,49,53,54,55,61,64,66,67,68,69,70,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part42 : replay R215.anchor R215.cuts R215.tape 73 5 0x100 23321 [30,36,37,40,43,45,46,47,48,49,50,51,52,53,54,55,57,58,61,64,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part43 : replay R215.anchor R215.cuts R215.tape 74 5 0x100 23099 [21,30,36,37,40,43,45,46,47,48,49,50,51,52,53,54,55,57,58,61,64,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 21) (pc := 23099) (by decide +kernel) (by decide +kernel) part41 part42

private theorem part44 : replay R215.anchor R215.cuts R215.tape 75 5 0x100 22859 [11,21,30,36,37,40,43,45,46,47,48,49,50,51,52,53,54,55,57,58,61,64,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 11) (pc := 22859) (by decide +kernel) (by decide +kernel) part40 part43

private theorem part45 : replay R215.anchor R215.cuts R215.tape 74 5 0x400 25593 [11,12,13,14,16,17,20,25,28,29,30,31,40,43,44,52,53,54,61,64,65,73,74,75,77,78,82] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part46 : replay R215.anchor R215.cuts R215.tape 71 3 0x4000001800 25933 [39,40,41,42,43,44,48,49,50,51,52,53,54,55,60,63,64,70,72,73,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part47 : replay R215.anchor R215.cuts R215.tape 71 4 0x1800 26307 [39,40,41,42,43,44,48,49,50,51,52,53,54,55,59,60,61,62,63,64,65,69,70,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part48 : replay R215.anchor R215.cuts R215.tape 72 4 0x1800 25932 [38,39,40,41,42,43,44,48,49,50,51,52,53,54,55,59,60,61,62,63,64,65,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 38) (pc := 25932) (by decide +kernel) (by decide +kernel) part46 part47

private theorem part49 : replay R215.anchor R215.cuts R215.tape 71 4 0x1000800 28597 [40,41,42,43,44,48,49,52,54,55,61,62,63,64,65,69,70,73,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part50 : replay R215.anchor R215.cuts R215.tape 71 5 0x800 28814 [27,38,39,40,41,42,43,44,48,49,50,51,52,53,54,55,59,60,61,62,63,64,65,69,70,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part51 : replay R215.anchor R215.cuts R215.tape 72 5 0x800 28596 [24,27,38,39,40,41,42,43,44,48,49,50,51,52,53,54,55,59,60,61,62,63,64,65,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 24) (pc := 28596) (by decide +kernel) (by decide +kernel) part49 part50

private theorem part52 : replay R215.anchor R215.cuts R215.tape 73 5 0x800 25931 [12,24,27,38,39,40,41,42,43,44,48,49,50,51,52,53,54,55,59,60,61,62,63,64,65,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 12) (pc := 25931) (by decide +kernel) (by decide +kernel) part48 part51

private theorem part53 : replay R215.anchor R215.cuts R215.tape 71 4 0x801000 31092 [40,41,42,43,44,48,49,52,54,55,61,62,63,64,65,69,70,73,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part54 : replay R215.anchor R215.cuts R215.tape 71 5 0x1000 31309 [26,38,39,40,41,42,43,44,48,49,50,51,52,53,54,55,59,60,61,62,63,64,65,69,70,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part55 : replay R215.anchor R215.cuts R215.tape 72 5 0x1000 31091 [23,26,38,39,40,41,42,43,44,48,49,50,51,52,53,54,55,59,60,61,62,63,64,65,69,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 23) (pc := 31091) (by decide +kernel) (by decide +kernel) part53 part54

private theorem part56 : replay R215.anchor R215.cuts R215.tape 69 3 0x1000006000 33588 [37,40,41,42,43,44,47,49,50,51,52,53,54,55,58,63,65,70,72,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part57 : replay R215.anchor R215.cuts R215.tape 69 4 0x6000 33962 [37,40,41,42,43,44,47,49,50,51,52,53,54,55,57,58,61,62,63,64,65,68,70,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part58 : replay R215.anchor R215.cuts R215.tape 70 4 0x6000 33587 [36,37,40,41,42,43,44,47,49,50,51,52,53,54,55,57,58,61,62,63,64,65,68,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 36) (pc := 33587) (by decide +kernel) (by decide +kernel) part56 part57

private theorem part59 : replay R215.anchor R215.cuts R215.tape 69 4 0x402000 36252 [40,41,42,43,44,47,49,53,54,55,61,62,63,64,65,68,70,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part60 : replay R215.anchor R215.cuts R215.tape 69 5 0x2000 36469 [27,36,37,40,41,42,43,44,47,49,50,51,52,53,54,55,57,58,61,62,63,64,65,68,70,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part61 : replay R215.anchor R215.cuts R215.tape 70 5 0x2000 36251 [22,27,36,37,40,41,42,43,44,47,49,50,51,52,53,54,55,57,58,61,62,63,64,65,68,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 22) (pc := 36251) (by decide +kernel) (by decide +kernel) part59 part60

private theorem part62 : replay R215.anchor R215.cuts R215.tape 71 5 0x2000 33586 [14,22,27,36,37,40,41,42,43,44,47,49,50,51,52,53,54,55,57,58,61,62,63,64,65,68,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 14) (pc := 33586) (by decide +kernel) (by decide +kernel) part58 part61

private theorem part63 : replay R215.anchor R215.cuts R215.tape 69 4 0x204000 38747 [40,41,42,43,44,47,49,53,54,55,61,62,63,64,65,68,70,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part64 : replay R215.anchor R215.cuts R215.tape 69 5 0x4000 38964 [26,36,37,40,41,42,43,44,47,49,50,51,52,53,54,55,57,58,61,62,63,64,65,68,70,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part65 : replay R215.anchor R215.cuts R215.tape 70 5 0x4000 38746 [21,26,36,37,40,41,42,43,44,47,49,50,51,52,53,54,55,57,58,61,62,63,64,65,68,70,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 21) (pc := 38746) (by decide +kernel) (by decide +kernel) part63 part64

private theorem part66 : replay R215.anchor R215.cuts R215.tape 67 3 0x1000030000 41243 [37,38,39,40,43,44,47,48,50,51,52,53,54,55,58,60,65,69,72,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part67 : replay R215.anchor R215.cuts R215.tape 67 4 0x30000 41621 [37,38,39,40,43,44,47,48,50,51,52,53,54,55,57,58,59,60,61,64,65,68,69,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part68 : replay R215.anchor R215.cuts R215.tape 68 4 0x30000 41242 [36,37,38,39,40,43,44,47,48,50,51,52,53,54,55,57,58,59,60,61,64,65,68,69,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 36) (pc := 41242) (by decide +kernel) (by decide +kernel) part66 part67

private theorem part69 : replay R215.anchor R215.cuts R215.tape 67 4 0x410000 43922 [38,39,40,43,44,47,48,53,54,55,59,60,61,64,65,68,69,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part70 : replay R215.anchor R215.cuts R215.tape 67 5 0x10000 44135 [24,36,37,38,39,40,43,44,47,48,50,51,52,53,54,55,57,58,59,60,61,64,65,68,69,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part71 : replay R215.anchor R215.cuts R215.tape 68 5 0x10000 43921 [22,24,36,37,38,39,40,43,44,47,48,50,51,52,53,54,55,57,58,59,60,61,64,65,68,69,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 22) (pc := 43921) (by decide +kernel) (by decide +kernel) part69 part70

private theorem part72 : replay R215.anchor R215.cuts R215.tape 69 5 0x10000 41241 [17,22,24,36,37,38,39,40,43,44,47,48,50,51,52,53,54,55,57,58,59,60,61,64,65,68,69,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 17) (pc := 41241) (by decide +kernel) (by decide +kernel) part68 part71

private theorem part73 : replay R215.anchor R215.cuts R215.tape 67 4 0x220000 46414 [38,39,40,43,44,47,48,53,54,55,59,60,61,64,65,68,69,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part74 : replay R215.anchor R215.cuts R215.tape 67 5 0x20000 46627 [23,36,37,38,39,40,43,44,47,48,50,51,52,53,54,55,57,58,59,60,61,64,65,68,69,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part75 : replay R215.anchor R215.cuts R215.tape 68 5 0x20000 46413 [21,23,36,37,38,39,40,43,44,47,48,50,51,52,53,54,55,57,58,59,60,61,64,65,68,69,71,72,73,74,75,76,77,78] = true :=
  replay_join (x := 21) (pc := 46413) (by decide +kernel) (by decide +kernel) part73 part74

private theorem part76 : replay R215.anchor R215.cuts R215.tape 67 5 0x100000 48905 [21,22,23,24,26,27,30,31,40,43,44,47,48,49,61,64,65,68,69,70,77,78,83] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part77 : replay R215.anchor R215.cuts R215.tape 64 3 0x4000600000 49179 [39,40,41,42,43,44,45,46,47,48,49,53,54,55,60,63,64,67,68,70,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part78 : replay R215.anchor R215.cuts R215.tape 63 3 0x8000600000 49582 [40,41,42,43,44,45,46,47,48,49,53,54,55,59,62,64,66,68,70,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part79 : replay R215.anchor R215.cuts R215.tape 63 4 0x600000 49949 [40,41,42,43,44,45,46,47,48,49,53,54,55,59,60,61,62,63,64,65,66,67,68,69,70,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part80 : replay R215.anchor R215.cuts R215.tape 64 4 0x600000 49581 [39,40,41,42,43,44,45,46,47,48,49,53,54,55,59,60,61,62,63,64,65,66,67,68,69,70,74,75,76,77,78] = true :=
  replay_join (x := 39) (pc := 49581) (by decide +kernel) (by decide +kernel) part78 part79

private theorem part81 : replay R215.anchor R215.cuts R215.tape 65 4 0x600000 49178 [38,39,40,41,42,43,44,45,46,47,48,49,53,54,55,59,60,61,62,63,64,65,66,67,68,69,70,74,75,76,77,78] = true :=
  replay_join (x := 38) (pc := 49178) (by decide +kernel) (by decide +kernel) part77 part80

private theorem part82 : replay R215.anchor R215.cuts R215.tape 65 5 0x200000 52086 [38,39,40,41,42,43,44,45,46,47,48,49,53,54,55,59,60,61,62,63,64,65,66,67,68,69,70,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part83 : replay R215.anchor R215.cuts R215.tape 66 5 0x200000 49177 [22,38,39,40,41,42,43,44,45,46,47,48,49,53,54,55,59,60,61,62,63,64,65,66,67,68,69,70,74,75,76,77,78] = true :=
  replay_join (x := 22) (pc := 49177) (by decide +kernel) (by decide +kernel) part81 part82

private theorem part84 : replay R215.anchor R215.cuts R215.tape 65 5 0x400000 54393 [38,39,40,41,42,43,44,45,46,47,48,49,53,54,55,59,60,61,62,63,64,65,66,67,68,69,70,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part85 : replay R215.anchor R215.cuts R215.tape 62 3 0x1001800000 56702 [37,40,41,42,43,44,45,46,47,48,49,52,54,55,58,63,65,67,69,70,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part86 : replay R215.anchor R215.cuts R215.tape 61 3 0x2001800000 57105 [40,41,42,43,44,45,46,47,48,49,52,54,55,57,62,65,66,69,70,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part87 : replay R215.anchor R215.cuts R215.tape 61 4 0x1800000 57472 [40,41,42,43,44,45,46,47,48,49,52,54,55,57,58,61,62,63,64,65,66,67,68,69,70,73,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part88 : replay R215.anchor R215.cuts R215.tape 62 4 0x1800000 57104 [37,40,41,42,43,44,45,46,47,48,49,52,54,55,57,58,61,62,63,64,65,66,67,68,69,70,73,75,76,77,78] = true :=
  replay_join (x := 37) (pc := 57104) (by decide +kernel) (by decide +kernel) part86 part87

private theorem part89 : replay R215.anchor R215.cuts R215.tape 63 4 0x1800000 56701 [36,37,40,41,42,43,44,45,46,47,48,49,52,54,55,57,58,61,62,63,64,65,66,67,68,69,70,73,75,76,77,78] = true :=
  replay_join (x := 36) (pc := 56701) (by decide +kernel) (by decide +kernel) part85 part88

private theorem part90 : replay R215.anchor R215.cuts R215.tape 63 5 0x800000 59609 [36,37,40,41,42,43,44,45,46,47,48,49,52,54,55,57,58,61,62,63,64,65,66,67,68,69,70,73,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part91 : replay R215.anchor R215.cuts R215.tape 64 5 0x800000 56700 [24,36,37,40,41,42,43,44,45,46,47,48,49,52,54,55,57,58,61,62,63,64,65,66,67,68,69,70,73,75,76,77,78] = true :=
  replay_join (x := 24) (pc := 56700) (by decide +kernel) (by decide +kernel) part89 part90

private theorem part92 : replay R215.anchor R215.cuts R215.tape 63 5 0x1000000 61916 [36,37,40,41,42,43,44,45,46,47,48,49,52,54,55,57,58,61,62,63,64,65,66,67,68,69,70,73,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part93 : replay R215.anchor R215.cuts R215.tape 62 5 0x2000000 64223 [41,42,45,46,62,63,66,67,77,78,79,80,81,82,83] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part94 : replay R215.anchor R215.cuts R215.tape 59 3 0x100c000000 64301 [37,38,39,40,43,44,45,46,47,48,49,52,53,55,58,60,65,67,69,70,74,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part95 : replay R215.anchor R215.cuts R215.tape 58 3 0x200c000000 64708 [38,39,40,43,44,45,46,47,48,49,52,53,55,57,59,65,66,69,70,74,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part96 : replay R215.anchor R215.cuts R215.tape 58 4 0xc000000 65079 [38,39,40,43,44,45,46,47,48,49,52,53,55,57,58,59,60,61,64,65,66,67,68,69,70,73,74,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part97 : replay R215.anchor R215.cuts R215.tape 59 4 0xc000000 64707 [37,38,39,40,43,44,45,46,47,48,49,52,53,55,57,58,59,60,61,64,65,66,67,68,69,70,73,74,76,77,78] = true :=
  replay_join (x := 37) (pc := 64707) (by decide +kernel) (by decide +kernel) part95 part96

private theorem part98 : replay R215.anchor R215.cuts R215.tape 60 4 0xc000000 64300 [36,37,38,39,40,43,44,45,46,47,48,49,52,53,55,57,58,59,60,61,64,65,66,67,68,69,70,73,74,76,77,78] = true :=
  replay_join (x := 36) (pc := 64300) (by decide +kernel) (by decide +kernel) part94 part97

private theorem part99 : replay R215.anchor R215.cuts R215.tape 60 5 0x4000000 67239 [36,37,38,39,40,43,44,45,46,47,48,49,52,53,55,57,58,59,60,61,64,65,66,67,68,69,70,73,74,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part100 : replay R215.anchor R215.cuts R215.tape 61 5 0x4000000 64299 [27,36,37,38,39,40,43,44,45,46,47,48,49,52,53,55,57,58,59,60,61,64,65,66,67,68,69,70,73,74,76,77,78] = true :=
  replay_join (x := 27) (pc := 64299) (by decide +kernel) (by decide +kernel) part98 part99

private theorem part101 : replay R215.anchor R215.cuts R215.tape 60 5 0x8000000 69561 [36,37,38,39,40,43,44,45,46,47,48,49,52,53,55,57,58,59,60,61,64,65,66,67,68,69,70,73,74,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part102 : replay R215.anchor R215.cuts R215.tape 59 5 0x10000000 71883 [38,39,45,46,59,60,66,67,77,78,79,80,81,82,83] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part103 : replay R215.anchor R215.cuts R215.tape 58 5 0x20000000 71964 [36,37,45,46,57,58,66,67,77,78,79,80,81,82,83] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part104 : replay R215.anchor R215.cuts R215.tape 55 3 0x10c0000000 72053 [37,38,39,40,41,42,43,44,47,48,49,52,53,54,58,60,63,65,69,70,74,75,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part105 : replay R215.anchor R215.cuts R215.tape 54 3 0x20c0000000 72478 [38,39,40,41,42,43,44,47,48,49,52,53,54,57,59,62,65,69,70,74,75,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part106 : replay R215.anchor R215.cuts R215.tape 54 4 0xc0000000 72867 [38,39,40,41,42,43,44,47,48,49,52,53,54,57,58,59,60,61,62,63,64,65,68,69,70,73,74,75,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part107 : replay R215.anchor R215.cuts R215.tape 55 4 0xc0000000 72477 [37,38,39,40,41,42,43,44,47,48,49,52,53,54,57,58,59,60,61,62,63,64,65,68,69,70,73,74,75,77,78] = true :=
  replay_join (x := 37) (pc := 72477) (by decide +kernel) (by decide +kernel) part105 part106

private theorem part108 : replay R215.anchor R215.cuts R215.tape 56 4 0xc0000000 72052 [36,37,38,39,40,41,42,43,44,47,48,49,52,53,54,57,58,59,60,61,62,63,64,65,68,69,70,73,74,75,77,78] = true :=
  replay_join (x := 36) (pc := 72052) (by decide +kernel) (by decide +kernel) part104 part107

private theorem part109 : replay R215.anchor R215.cuts R215.tape 56 5 0x40000000 75081 [36,37,38,39,40,41,42,43,44,47,48,49,52,53,54,57,58,59,60,61,62,63,64,65,68,69,70,73,74,75,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part110 : replay R215.anchor R215.cuts R215.tape 57 5 0x40000000 72051 [31,36,37,38,39,40,41,42,43,44,47,48,49,52,53,54,57,58,59,60,61,62,63,64,65,68,69,70,73,74,75,77,78] = true :=
  replay_join (x := 31) (pc := 72051) (by decide +kernel) (by decide +kernel) part108 part109

private theorem part111 : replay R215.anchor R215.cuts R215.tape 56 5 0x80000000 77443 [36,37,38,39,40,41,42,43,44,47,48,49,52,53,54,57,58,59,60,61,62,63,64,65,68,69,70,73,74,75,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part112 : replay R215.anchor R215.cuts R215.tape 55 5 0x100000000 79805 [38,39,41,42,59,60,62,63,77,78,79,80,81,82,83] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part113 : replay R215.anchor R215.cuts R215.tape 54 5 0x200000000 79892 [36,37,41,42,57,58,62,63,77,78,79,80,81,82,83] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part114 : replay R215.anchor R215.cuts R215.tape 53 5 0x400000000 79985 [36,37,38,39,57,58,59,60,77,78,79,80,81,82,83] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part115 : replay R215.anchor R215.cuts R215.tape 52 5 0x800000000 80088 [36,37,38,39,41,42,45,46,50,51,77,78,79,80,81,82,83] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part116 : replay R215.anchor R215.cuts R215.tape 50 4 0x3000000000 80277 [38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,65,69,70,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part117 : replay R215.anchor R215.cuts R215.tape 49 4 0x5000000000 80356 [39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,58,60,63,67,70,72,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part118 : replay R215.anchor R215.cuts R215.tape 49 5 0x1000000000 81251 [39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,58,60,63,65,67,69,70,72,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part119 : replay R215.anchor R215.cuts R215.tape 50 5 0x1000000000 80355 [38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,58,60,63,65,67,69,70,72,74,75,76,77,78] = true :=
  replay_join (x := 38) (pc := 80355) (by decide +kernel) (by decide +kernel) part117 part118

private theorem part120 : replay R215.anchor R215.cuts R215.tape 51 5 0x1000000000 80276 [37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,58,60,63,65,67,69,70,72,74,75,76,77,78] = true :=
  replay_join (x := 37) (pc := 80276) (by decide +kernel) (by decide +kernel) part116 part119

private theorem part121 : replay R215.anchor R215.cuts R215.tape 49 4 0x6000000000 83354 [39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,70,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part122 : replay R215.anchor R215.cuts R215.tape 48 4 0xa000000000 83748 [40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,57,59,62,66,70,71,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part123 : replay R215.anchor R215.cuts R215.tape 48 5 0x2000000000 84640 [40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,57,59,62,65,66,69,70,71,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part124 : replay R215.anchor R215.cuts R215.tape 49 5 0x2000000000 83747 [39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,57,59,62,65,66,69,70,71,74,75,76,77,78] = true :=
  replay_join (x := 39) (pc := 83747) (by decide +kernel) (by decide +kernel) part122 part123

private theorem part125 : replay R215.anchor R215.cuts R215.tape 50 5 0x2000000000 83353 [38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,57,59,62,65,66,69,70,71,74,75,76,77,78] = true :=
  replay_join (x := 38) (pc := 83353) (by decide +kernel) (by decide +kernel) part121 part124

private theorem part126 : replay R215.anchor R215.cuts R215.tape 49 5 0x4000000000 86348 [39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,58,60,63,64,67,68,70,72,73,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part127 : replay R215.anchor R215.cuts R215.tape 48 5 0x8000000000 88173 [40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,57,59,62,64,66,68,70,71,73,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part128 : replay R215.anchor R215.cuts R215.tape 47 5 0x10000000000 89921 [41,42,45,46,50,51,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part129 : replay R215.anchor R215.cuts R215.tape 46 5 0x20000000000 90335 [42,43,44,45,46,47,48,49,50,51,52,53,54,55,58,60,61,63,67,68,69,72,73,74,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part130 : replay R215.anchor R215.cuts R215.tape 45 5 0x40000000000 91503 [43,44,45,46,47,48,49,50,51,52,53,54,55,57,59,61,62,66,68,69,71,73,74,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part131 : replay R215.anchor R215.cuts R215.tape 44 5 0x80000000000 92602 [45,46,50,51,59,60,61,65,66,67,68,69,70,71,72,73,74,75,76] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part132 : replay R215.anchor R215.cuts R215.tape 43 5 0x100000000000 92925 [45,46,50,51,57,58,61,64,66,67,68,69,70,71,72,73,74,75,76] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part133 : replay R215.anchor R215.cuts R215.tape 42 5 0x200000000000 93248 [46,47,48,49,50,51,52,53,54,55,58,60,61,63,64,65,67,72,73,74,75,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part134 : replay R215.anchor R215.cuts R215.tape 41 5 0x400000000000 93974 [47,48,49,50,51,52,53,54,55,57,59,61,62,64,65,66,71,73,74,75,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part135 : replay R215.anchor R215.cuts R215.tape 40 5 0x800000000000 94639 [50,51,59,60,61,62,63,64,65,69,70,71,72,73,74,75,76] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part136 : replay R215.anchor R215.cuts R215.tape 39 5 0x1000000000000 94901 [50,51,57,58,61,62,63,64,65,68,70,71,72,73,74,75,76] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part137 : replay R215.anchor R215.cuts R215.tape 38 5 0x2000000000000 95163 [50,51,57,58,59,60,61,64,65,68,69,71,72,73,74,75,76] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part138 : replay R215.anchor R215.cuts R215.tape 37 5 0x4000000000000 95436 [51,52,53,54,55,58,60,61,63,64,65,67,68,69,70,72,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part139 : replay R215.anchor R215.cuts R215.tape 36 5 0x8000000000000 95769 [52,53,54,55,57,59,61,62,64,65,66,68,69,70,71,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part140 : replay R215.anchor R215.cuts R215.tape 35 5 0x10000000000000 96088 [59,60,61,62,63,64,65,66,67,68,69,70,74,75,76] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part141 : replay R215.anchor R215.cuts R215.tape 34 5 0x20000000000000 96314 [57,58,61,62,63,64,65,66,67,68,69,70,73,75,76] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part142 : replay R215.anchor R215.cuts R215.tape 33 5 0x40000000000000 96540 [57,58,59,60,61,64,65,66,67,68,69,70,73,74,76] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part143 : replay R215.anchor R215.cuts R215.tape 32 5 0x80000000000000 96773 [57,58,59,60,61,62,63,64,65,68,69,70,73,74,75] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part144 : replay R215.anchor R215.cuts R215.tape 31 5 0x100000000000000 97032 [57,58,59,60,62,63,66,67,71,72,77,78,79,80,81,82,83] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part145 : replay R215.anchor R215.cuts R215.tape 30 5 0x200000000000000 97220 [58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part146 : replay R215.anchor R215.cuts R215.tape 30 6 0x0 98230 [58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  Fast.certify good (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem part147 : replay R215.anchor R215.cuts R215.tape 31 6 0x0 97219 [57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 57) (pc := 97219) (by decide +kernel) (by decide +kernel) part145 part146

private theorem part148 : replay R215.anchor R215.cuts R215.tape 32 6 0x0 97031 [56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 56) (pc := 97031) (by decide +kernel) (by decide +kernel) part144 part147

private theorem part149 : replay R215.anchor R215.cuts R215.tape 33 6 0x0 96772 [55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 55) (pc := 96772) (by decide +kernel) (by decide +kernel) part143 part148

private theorem part150 : replay R215.anchor R215.cuts R215.tape 34 6 0x0 96539 [54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 54) (pc := 96539) (by decide +kernel) (by decide +kernel) part142 part149

private theorem part151 : replay R215.anchor R215.cuts R215.tape 35 6 0x0 96313 [53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 53) (pc := 96313) (by decide +kernel) (by decide +kernel) part141 part150

private theorem part152 : replay R215.anchor R215.cuts R215.tape 36 6 0x0 96087 [52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 52) (pc := 96087) (by decide +kernel) (by decide +kernel) part140 part151

private theorem part153 : replay R215.anchor R215.cuts R215.tape 37 6 0x0 95768 [51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 51) (pc := 95768) (by decide +kernel) (by decide +kernel) part139 part152

private theorem part154 : replay R215.anchor R215.cuts R215.tape 38 6 0x0 95435 [50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 50) (pc := 95435) (by decide +kernel) (by decide +kernel) part138 part153

private theorem part155 : replay R215.anchor R215.cuts R215.tape 39 6 0x0 95162 [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 49) (pc := 95162) (by decide +kernel) (by decide +kernel) part137 part154

private theorem part156 : replay R215.anchor R215.cuts R215.tape 40 6 0x0 94900 [48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 48) (pc := 94900) (by decide +kernel) (by decide +kernel) part136 part155

private theorem part157 : replay R215.anchor R215.cuts R215.tape 41 6 0x0 94638 [47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 47) (pc := 94638) (by decide +kernel) (by decide +kernel) part135 part156

private theorem part158 : replay R215.anchor R215.cuts R215.tape 42 6 0x0 93973 [46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 46) (pc := 93973) (by decide +kernel) (by decide +kernel) part134 part157

private theorem part159 : replay R215.anchor R215.cuts R215.tape 43 6 0x0 93247 [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 45) (pc := 93247) (by decide +kernel) (by decide +kernel) part133 part158

private theorem part160 : replay R215.anchor R215.cuts R215.tape 44 6 0x0 92924 [44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 44) (pc := 92924) (by decide +kernel) (by decide +kernel) part132 part159

private theorem part161 : replay R215.anchor R215.cuts R215.tape 45 6 0x0 92601 [43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 43) (pc := 92601) (by decide +kernel) (by decide +kernel) part131 part160

private theorem part162 : replay R215.anchor R215.cuts R215.tape 46 6 0x0 91502 [42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 42) (pc := 91502) (by decide +kernel) (by decide +kernel) part130 part161

private theorem part163 : replay R215.anchor R215.cuts R215.tape 47 6 0x0 90334 [41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 41) (pc := 90334) (by decide +kernel) (by decide +kernel) part129 part162

private theorem part164 : replay R215.anchor R215.cuts R215.tape 48 6 0x0 89920 [40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 40) (pc := 89920) (by decide +kernel) (by decide +kernel) part128 part163

private theorem part165 : replay R215.anchor R215.cuts R215.tape 49 6 0x0 88172 [39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 39) (pc := 88172) (by decide +kernel) (by decide +kernel) part127 part164

private theorem part166 : replay R215.anchor R215.cuts R215.tape 50 6 0x0 86347 [38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 38) (pc := 86347) (by decide +kernel) (by decide +kernel) part126 part165

private theorem part167 : replay R215.anchor R215.cuts R215.tape 51 6 0x0 83352 [37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 37) (pc := 83352) (by decide +kernel) (by decide +kernel) part125 part166

private theorem part168 : replay R215.anchor R215.cuts R215.tape 52 6 0x0 80275 [36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 36) (pc := 80275) (by decide +kernel) (by decide +kernel) part120 part167

private theorem part169 : replay R215.anchor R215.cuts R215.tape 53 6 0x0 80087 [35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 35) (pc := 80087) (by decide +kernel) (by decide +kernel) part115 part168

private theorem part170 : replay R215.anchor R215.cuts R215.tape 54 6 0x0 79984 [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 34) (pc := 79984) (by decide +kernel) (by decide +kernel) part114 part169

private theorem part171 : replay R215.anchor R215.cuts R215.tape 55 6 0x0 79891 [33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 33) (pc := 79891) (by decide +kernel) (by decide +kernel) part113 part170

private theorem part172 : replay R215.anchor R215.cuts R215.tape 56 6 0x0 79804 [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 32) (pc := 79804) (by decide +kernel) (by decide +kernel) part112 part171

private theorem part173 : replay R215.anchor R215.cuts R215.tape 57 6 0x0 77442 [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 31) (pc := 77442) (by decide +kernel) (by decide +kernel) part111 part172

private theorem part174 : replay R215.anchor R215.cuts R215.tape 58 6 0x0 72050 [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 30) (pc := 72050) (by decide +kernel) (by decide +kernel) part110 part173

private theorem part175 : replay R215.anchor R215.cuts R215.tape 59 6 0x0 71963 [29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 29) (pc := 71963) (by decide +kernel) (by decide +kernel) part103 part174

private theorem part176 : replay R215.anchor R215.cuts R215.tape 60 6 0x0 71882 [28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 28) (pc := 71882) (by decide +kernel) (by decide +kernel) part102 part175

private theorem part177 : replay R215.anchor R215.cuts R215.tape 61 6 0x0 69560 [27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 27) (pc := 69560) (by decide +kernel) (by decide +kernel) part101 part176

private theorem part178 : replay R215.anchor R215.cuts R215.tape 62 6 0x0 64298 [26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 26) (pc := 64298) (by decide +kernel) (by decide +kernel) part100 part177

private theorem part179 : replay R215.anchor R215.cuts R215.tape 63 6 0x0 64222 [25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 25) (pc := 64222) (by decide +kernel) (by decide +kernel) part93 part178

private theorem part180 : replay R215.anchor R215.cuts R215.tape 64 6 0x0 61915 [24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 24) (pc := 61915) (by decide +kernel) (by decide +kernel) part92 part179

private theorem part181 : replay R215.anchor R215.cuts R215.tape 65 6 0x0 56699 [23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 23) (pc := 56699) (by decide +kernel) (by decide +kernel) part91 part180

private theorem part182 : replay R215.anchor R215.cuts R215.tape 66 6 0x0 54392 [22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 22) (pc := 54392) (by decide +kernel) (by decide +kernel) part84 part181

private theorem part183 : replay R215.anchor R215.cuts R215.tape 67 6 0x0 49176 [21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 21) (pc := 49176) (by decide +kernel) (by decide +kernel) part83 part182

private theorem part184 : replay R215.anchor R215.cuts R215.tape 68 6 0x0 48904 [20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 20) (pc := 48904) (by decide +kernel) (by decide +kernel) part76 part183

private theorem part185 : replay R215.anchor R215.cuts R215.tape 69 6 0x0 46412 [17,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 17) (pc := 46412) (by decide +kernel) (by decide +kernel) part75 part184

private theorem part186 : replay R215.anchor R215.cuts R215.tape 70 6 0x0 41240 [16,17,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 16) (pc := 41240) (by decide +kernel) (by decide +kernel) part72 part185

private theorem part187 : replay R215.anchor R215.cuts R215.tape 71 6 0x0 38745 [14,16,17,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 14) (pc := 38745) (by decide +kernel) (by decide +kernel) part65 part186

private theorem part188 : replay R215.anchor R215.cuts R215.tape 72 6 0x0 33585 [13,14,16,17,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 13) (pc := 33585) (by decide +kernel) (by decide +kernel) part62 part187

private theorem part189 : replay R215.anchor R215.cuts R215.tape 73 6 0x0 31090 [12,13,14,16,17,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 12) (pc := 31090) (by decide +kernel) (by decide +kernel) part55 part188

private theorem part190 : replay R215.anchor R215.cuts R215.tape 74 6 0x0 25930 [11,12,13,14,16,17,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 11) (pc := 25930) (by decide +kernel) (by decide +kernel) part52 part189

private theorem part191 : replay R215.anchor R215.cuts R215.tape 75 6 0x0 25592 [10,11,12,13,14,16,17,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 10) (pc := 25592) (by decide +kernel) (by decide +kernel) part45 part190

private theorem part192 : replay R215.anchor R215.cuts R215.tape 76 6 0x0 22858 [8,10,11,12,13,14,16,17,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 8) (pc := 22858) (by decide +kernel) (by decide +kernel) part44 part191

private theorem part193 : replay R215.anchor R215.cuts R215.tape 77 6 0x0 17474 [7,8,10,11,12,13,14,16,17,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 7) (pc := 17474) (by decide +kernel) (by decide +kernel) part39 part192

private theorem part194 : replay R215.anchor R215.cuts R215.tape 78 6 0x0 14740 [6,7,8,10,11,12,13,14,16,17,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 6) (pc := 14740) (by decide +kernel) (by decide +kernel) part30 part193

private theorem part195 : replay R215.anchor R215.cuts R215.tape 79 6 0x0 9356 [5,6,7,8,10,11,12,13,14,16,17,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 5) (pc := 9356) (by decide +kernel) (by decide +kernel) part25 part194

private theorem part196 : replay R215.anchor R215.cuts R215.tape 80 6 0x0 8986 [4,5,6,7,8,10,11,12,13,14,16,17,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 4) (pc := 8986) (by decide +kernel) (by decide +kernel) part16 part195

private theorem part197 : replay R215.anchor R215.cuts R215.tape 81 6 0x0 6252 [3,4,5,6,7,8,10,11,12,13,14,16,17,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 3) (pc := 6252) (by decide +kernel) (by decide +kernel) part15 part196

private theorem part198 : replay R215.anchor R215.cuts R215.tape 82 6 0x0 868 [2,3,4,5,6,7,8,10,11,12,13,14,16,17,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 2) (pc := 868) (by decide +kernel) (by decide +kernel) part10 part197

private theorem part199 : replay R215.anchor R215.cuts R215.tape 83 6 0x0 460 [1,2,3,4,5,6,7,8,10,11,12,13,14,16,17,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 1) (pc := 460) (by decide +kernel) (by decide +kernel) part1 part198

private theorem part200 : replay R215.anchor R215.cuts R215.tape 84 6 0x0 0 [0,1,2,3,4,5,6,7,8,10,11,12,13,14,16,17,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83] = true :=
  replay_join (x := 0) (pc := 0) (by decide +kernel) (by decide +kernel) part0 part199

theorem checked215 : check db 10 6 Five.pool R215 = true :=
  Bool.and_eq_true_iff.mpr ⟨inputs,part200⟩

end ThreeProblems.FCSearch.Six
