import FCExact.TwelveSATData

namespace ThreeProblems.FCExact.Twelve.TwelveSat6_048

open ThreeProblems.FCExact.CardSAT Std.Tactic.BVDecide

set_option maxRecDepth 200000

set_option maxHeartbeats 0

def positions : List Nat := [1275,1279,1281,1286,1290,1293,1296,1300,1303,1309,1310,1315,1317,1322,1324,1329,1331,1336,1338,1343,1345,1352,1353,1359,1366,1373,1380,1387,1394,1401,1408,1415,1425,1431,1438,1445,1452,1459,1466,1473,1480,1487,1494,1501,1508,1515,1522,1524]

def keys : List Nat := [8,17,18,64,256,1025,1026,4096,16384,131072,4194304,16777216,134217728,2147483648]

def trace : Array LRAT.IntAction := #[
  .addRup 63 #[-1069,1] #[1,2],
  .addRup 64 #[-1070] #[1,3],
  .addRup 65 #[-1079] #[64,5],
  .addRup 66 #[-1087] #[65,7],
  .addRup 67 #[-1095,4] #[66,9],
  .addRup 68 #[1336] #[48,47],
  .addRup 69 #[1328] #[68,46],
  .addRup 70 #[1320] #[69,45],
  .addRup 71 #[-1095] #[49,67],
  .addRup 72 #[1312] #[62,70,44],
  .addRup 73 #[1304] #[72,43],
  .addRup 74 #[1296] #[73,42],
  .addRup 75 #[1288] #[74,41],
  .addRup 76 #[1280] #[75,61,40],
  .addRup 77 #[1272] #[76,39],
  .addRup 78 #[1264] #[77,38],
  .addRup 79 #[1256] #[78,60,37],
  .addRup 80 #[1248] #[79,36],
  .addRup 81 #[1240] #[80,59,35],
  .addRup 82 #[1232] #[81,34],
  .addRup 83 #[1223] #[82,33],
  .addRup 84 #[1215] #[83,32],
  .addRup 85 #[1207] #[84,31],
  .addRup 86 #[1199] #[85,58,30],
  .addRup 87 #[1191] #[86,29],
  .addRup 88 #[1183] #[87,28],
  .addRup 89 #[1175] #[88,57,27],
  .addRup 90 #[1167] #[89,26],
  .addRup 91 #[1159] #[90,56,25],
  .addRup 92 #[1151] #[91,24],
  .addRup 93 #[1142] #[92,23],
  .addRup 94 #[1134] #[93,20],
  .addRup 95 #[1126] #[94,53,18],
  .addRup 96 #[1118] #[95,16],
  .addRup 97 #[1110] #[96,52,14],
  .addRup 98 #[1102] #[97,12],
  .addRup 99 #[1093] #[98,10],
  .addRup 100 #[1085] #[99,49,8],
  .addRup 101 #[1077] #[100,6],
  .addRup 102 #[-11] #[101,54,55,63,4],
  .addRup 103 #[1143] #[102,92,22],
  .addRup 104 #[1135] #[103,21],
  .addRup 105 #[1127] #[104,53,19],
  .addRup 106 #[1119] #[105,17],
  .addRup 107 #[1111] #[106,52,15],
  .addRup 108 #[1103] #[107,13],
  .addRup 109 #[5] #[108,71,11],
  .addRup 110 #[-1] #[109,50],
  .addRup 111 #[-2] #[109,51],
  .addRup 112 #[-1069] #[110,63],
  .addEmpty 113 #[112,111,101,4]]

def base : List Nat := [60,78,113,114,116,120]

theorem checked : LRAT.check trace (cnf (raw test (lower 6 base) positions keys)) = true := by decide +kernel

#print axioms checked

end ThreeProblems.FCExact.Twelve.TwelveSat6_048
