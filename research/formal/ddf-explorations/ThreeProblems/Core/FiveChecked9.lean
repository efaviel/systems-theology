import Core.FivePart9_000
import Core.FivePart9_001
import Core.FivePart9_002
import Core.FivePart9_003
import Core.FivePart9_004
import Core.FivePart9_005
import Core.FivePart9_006
import Core.FivePart9_007
import Core.FivePart9_008
import Core.FivePart9_009
import Core.FivePart9_010
import Core.FivePart9_011
import Core.FivePart9_012
import Core.FivePart9_013
import Core.FivePart9_014
import Core.FivePart9_015
import Core.FivePart9_016
import Core.FivePart9_017
import Core.FivePart9_018
import Core.FivePart9_019
import Core.FivePart9_020
import Core.FivePart9_021
import Core.FivePart9_022
import Core.FivePart9_023
import Core.FivePart9_024
import Core.FivePart9_025
import Core.FivePart9_026
import Core.FivePart9_027
import Core.FivePart9_028
import Core.FivePart9_029
import Core.FivePart9_030
import Core.FivePart9_031
import Core.FivePart9_032
import Core.FivePart9_033
import Core.FivePart9_034
import Core.FivePart9_035
import Core.FivePart9_036
import Core.FivePart9_037
import Core.FivePart9_038
import Core.FivePart9_039
import Core.FivePart9_040
import Core.FivePart9_041
import Core.FivePart9_042
import Core.FivePart9_043
import Core.FivePart9_044
import Core.FivePart9_045
import Core.FivePart9_046
import Core.FivePart9_047
import Core.FivePart9_048
import Core.FivePart9_049
import Core.FivePart9_050
import Core.FivePart9_051
import Core.FivePart9_052
import Core.FivePart9_053
import Core.FivePart9_054
import Core.FivePart9_055
import Core.FivePart9_056
import Core.FivePart9_057
import Core.FivePart9_058
import Core.FivePart9_059
import Core.FivePart9_060
import Core.FivePart9_061
import Core.FivePart9_062
import Core.FivePart9_063
import Core.FivePart9_064
import Core.FivePart9_065
import Core.FivePart9_066
import Core.FivePart9_067
import Core.FivePart9_068
import Core.FivePart9_069
import Core.FivePart9_070
import Core.FivePart9_071
import Core.FivePart9_072
import Core.FivePart9_073
import Core.FivePart9_074
import Core.FivePart9_075
import Core.FivePart9_076
import Core.FivePart9_077
import Core.FivePart9_078
import Core.FivePart9_079
import Core.FivePart9_080
import Core.FivePart9_081
import Core.FivePart9_082
import Core.FivePart9_083
import Core.FivePart9_084
import Core.FivePart9_085
import Core.FivePart9_086
import Core.FivePart9_087
import Core.FivePart9_088
import Core.FivePart9_089

namespace ThreeProblems.FiveOrder

set_option maxHeartbeats 1000000000
set_option maxRecDepth 16384

theorem checked9 : Span (fun i => test9 i = true) 0 183231 :=
  (join (mid := 92160) (join (mid := 45056) (join (mid := 22528) (join (mid := 10240) (join (mid := 4096) (join (mid := 2048) rows9_000 rows9_001) (join (mid := 6144) rows9_002 (join (mid := 8192) rows9_003 rows9_004))) (join (mid := 16384) (join (mid := 12288) rows9_005 (join (mid := 14336) rows9_006 rows9_007)) (join (mid := 18432) rows9_008 (join (mid := 20480) rows9_009 rows9_010)))) (join (mid := 32768) (join (mid := 26624) (join (mid := 24576) rows9_011 rows9_012) (join (mid := 28672) rows9_013 (join (mid := 30720) rows9_014 rows9_015))) (join (mid := 38912) (join (mid := 34816) rows9_016 (join (mid := 36864) rows9_017 rows9_018)) (join (mid := 40960) rows9_019 (join (mid := 43008) rows9_020 rows9_021))))) (join (mid := 67584) (join (mid := 55296) (join (mid := 49152) (join (mid := 47104) rows9_022 rows9_023) (join (mid := 51200) rows9_024 (join (mid := 53248) rows9_025 rows9_026))) (join (mid := 61440) (join (mid := 57344) rows9_027 (join (mid := 59392) rows9_028 rows9_029)) (join (mid := 63488) rows9_030 (join (mid := 65536) rows9_031 rows9_032)))) (join (mid := 79872) (join (mid := 73728) (join (mid := 69632) rows9_033 (join (mid := 71680) rows9_034 rows9_035)) (join (mid := 75776) rows9_036 (join (mid := 77824) rows9_037 rows9_038))) (join (mid := 86016) (join (mid := 81920) rows9_039 (join (mid := 83968) rows9_040 rows9_041)) (join (mid := 88064) rows9_042 (join (mid := 90112) rows9_043 rows9_044)))))) (join (mid := 137216) (join (mid := 114688) (join (mid := 102400) (join (mid := 96256) (join (mid := 94208) rows9_045 rows9_046) (join (mid := 98304) rows9_047 (join (mid := 100352) rows9_048 rows9_049))) (join (mid := 108544) (join (mid := 104448) rows9_050 (join (mid := 106496) rows9_051 rows9_052)) (join (mid := 110592) rows9_053 (join (mid := 112640) rows9_054 rows9_055)))) (join (mid := 124928) (join (mid := 118784) (join (mid := 116736) rows9_056 rows9_057) (join (mid := 120832) rows9_058 (join (mid := 122880) rows9_059 rows9_060))) (join (mid := 131072) (join (mid := 126976) rows9_061 (join (mid := 129024) rows9_062 rows9_063)) (join (mid := 133120) rows9_064 (join (mid := 135168) rows9_065 rows9_066))))) (join (mid := 159744) (join (mid := 147456) (join (mid := 141312) (join (mid := 139264) rows9_067 rows9_068) (join (mid := 143360) rows9_069 (join (mid := 145408) rows9_070 rows9_071))) (join (mid := 153600) (join (mid := 149504) rows9_072 (join (mid := 151552) rows9_073 rows9_074)) (join (mid := 155648) rows9_075 (join (mid := 157696) rows9_076 rows9_077)))) (join (mid := 172032) (join (mid := 165888) (join (mid := 161792) rows9_078 (join (mid := 163840) rows9_079 rows9_080)) (join (mid := 167936) rows9_081 (join (mid := 169984) rows9_082 rows9_083))) (join (mid := 178176) (join (mid := 174080) rows9_084 (join (mid := 176128) rows9_085 rows9_086)) (join (mid := 180224) rows9_087 (join (mid := 182272) rows9_088 rows9_089)))))))

#print axioms checked9

end ThreeProblems.FiveOrder
