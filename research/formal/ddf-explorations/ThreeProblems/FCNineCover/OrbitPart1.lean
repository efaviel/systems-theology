import FCNineCover.OrbitData

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private theorem markCheck27 : NumRange (fun i => markOK i = true) 27 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck29 : NumRange (fun i => markOK i = true) 29 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck31 : NumRange (fun i => markOK i = true) 31 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck33 : NumRange (fun i => markOK i = true) 33 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck35 : NumRange (fun i => markOK i = true) 35 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck37 : NumRange (fun i => markOK i = true) 37 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck39 : NumRange (fun i => markOK i = true) 39 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck41 : NumRange (fun i => markOK i = true) 41 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck43 : NumRange (fun i => markOK i = true) 43 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck45 : NumRange (fun i => markOK i = true) 45 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck47 : NumRange (fun i => markOK i = true) 47 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck49 : NumRange (fun i => markOK i = true) 49 2 :=
  range_of_check (by decide +kernel)

theorem markPart1 : NumRange (fun i => markOK i=true) 27 24 :=
  (((markCheck27.join (markCheck29.join markCheck31)).join (markCheck33.join (markCheck35.join markCheck37))).join ((markCheck39.join (markCheck41.join markCheck43)).join (markCheck45.join (markCheck47.join markCheck49))))

private theorem moveCheck27 : NumRange (fun i => transportsOK i = true) 27 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck29 : NumRange (fun i => transportsOK i = true) 29 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck31 : NumRange (fun i => transportsOK i = true) 31 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck33 : NumRange (fun i => transportsOK i = true) 33 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck35 : NumRange (fun i => transportsOK i = true) 35 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck37 : NumRange (fun i => transportsOK i = true) 37 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck39 : NumRange (fun i => transportsOK i = true) 39 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck41 : NumRange (fun i => transportsOK i = true) 41 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck43 : NumRange (fun i => transportsOK i = true) 43 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck45 : NumRange (fun i => transportsOK i = true) 45 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck47 : NumRange (fun i => transportsOK i = true) 47 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck49 : NumRange (fun i => transportsOK i = true) 49 2 :=
  range_of_check (by decide +kernel)

theorem movePart1 : NumRange (fun i => transportsOK i=true) 27 24 :=
  (((moveCheck27.join (moveCheck29.join moveCheck31)).join (moveCheck33.join (moveCheck35.join moveCheck37))).join ((moveCheck39.join (moveCheck41.join moveCheck43)).join (moveCheck45.join (moveCheck47.join moveCheck49))))

end ThreeProblems.FCNineCover.Double

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private theorem markCheck51 : NumRange (fun i => markOK i = true) 51 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck53 : NumRange (fun i => markOK i = true) 53 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck55 : NumRange (fun i => markOK i = true) 55 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck57 : NumRange (fun i => markOK i = true) 57 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck59 : NumRange (fun i => markOK i = true) 59 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck61 : NumRange (fun i => markOK i = true) 61 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck63 : NumRange (fun i => markOK i = true) 63 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck65 : NumRange (fun i => markOK i = true) 65 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck67 : NumRange (fun i => markOK i = true) 67 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck69 : NumRange (fun i => markOK i = true) 69 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck71 : NumRange (fun i => markOK i = true) 71 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck73 : NumRange (fun i => markOK i = true) 73 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck75 : NumRange (fun i => markOK i = true) 75 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck77 : NumRange (fun i => markOK i = true) 77 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck79 : NumRange (fun i => markOK i = true) 79 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck81 : NumRange (fun i => markOK i = true) 81 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck83 : NumRange (fun i => markOK i = true) 83 2 :=
  range_of_check (by decide +kernel)

theorem markPart2 : NumRange (fun i => markOK i=true) 51 34 :=
  ((((markCheck51.join markCheck53).join (markCheck55.join markCheck57)).join ((markCheck59.join markCheck61).join (markCheck63.join markCheck65))).join (((markCheck67.join markCheck69).join (markCheck71.join markCheck73)).join ((markCheck75.join markCheck77).join (markCheck79.join (markCheck81.join markCheck83)))))

private theorem moveCheck51 : NumRange (fun i => transportsOK i = true) 51 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck53 : NumRange (fun i => transportsOK i = true) 53 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck55 : NumRange (fun i => transportsOK i = true) 55 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck57 : NumRange (fun i => transportsOK i = true) 57 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck59 : NumRange (fun i => transportsOK i = true) 59 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck61 : NumRange (fun i => transportsOK i = true) 61 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck63 : NumRange (fun i => transportsOK i = true) 63 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck65 : NumRange (fun i => transportsOK i = true) 65 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck67 : NumRange (fun i => transportsOK i = true) 67 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck69 : NumRange (fun i => transportsOK i = true) 69 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck71 : NumRange (fun i => transportsOK i = true) 71 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck73 : NumRange (fun i => transportsOK i = true) 73 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck75 : NumRange (fun i => transportsOK i = true) 75 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck77 : NumRange (fun i => transportsOK i = true) 77 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck79 : NumRange (fun i => transportsOK i = true) 79 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck81 : NumRange (fun i => transportsOK i = true) 81 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck83 : NumRange (fun i => transportsOK i = true) 83 2 :=
  range_of_check (by decide +kernel)

theorem movePart2 : NumRange (fun i => transportsOK i=true) 51 34 :=
  ((((moveCheck51.join moveCheck53).join (moveCheck55.join moveCheck57)).join ((moveCheck59.join moveCheck61).join (moveCheck63.join moveCheck65))).join (((moveCheck67.join moveCheck69).join (moveCheck71.join moveCheck73)).join ((moveCheck75.join moveCheck77).join (moveCheck79.join (moveCheck81.join moveCheck83)))))

end ThreeProblems.FCNineCover.Double

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private theorem markCheck85 : NumRange (fun i => markOK i = true) 85 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck87 : NumRange (fun i => markOK i = true) 87 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck89 : NumRange (fun i => markOK i = true) 89 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck91 : NumRange (fun i => markOK i = true) 91 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck93 : NumRange (fun i => markOK i = true) 93 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck95 : NumRange (fun i => markOK i = true) 95 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck97 : NumRange (fun i => markOK i = true) 97 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck99 : NumRange (fun i => markOK i = true) 99 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck101 : NumRange (fun i => markOK i = true) 101 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck103 : NumRange (fun i => markOK i = true) 103 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck105 : NumRange (fun i => markOK i = true) 105 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck107 : NumRange (fun i => markOK i = true) 107 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck109 : NumRange (fun i => markOK i = true) 109 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck111 : NumRange (fun i => markOK i = true) 111 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck113 : NumRange (fun i => markOK i = true) 113 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck115 : NumRange (fun i => markOK i = true) 115 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck117 : NumRange (fun i => markOK i = true) 117 1 :=
  range_of_check (by decide +kernel)

theorem markPart3 : NumRange (fun i => markOK i=true) 85 33 :=
  ((((markCheck85.join markCheck87).join (markCheck89.join markCheck91)).join ((markCheck93.join markCheck95).join (markCheck97.join markCheck99))).join (((markCheck101.join markCheck103).join (markCheck105.join markCheck107)).join ((markCheck109.join markCheck111).join (markCheck113.join (markCheck115.join markCheck117)))))

private theorem moveCheck85 : NumRange (fun i => transportsOK i = true) 85 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck87 : NumRange (fun i => transportsOK i = true) 87 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck89 : NumRange (fun i => transportsOK i = true) 89 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck91 : NumRange (fun i => transportsOK i = true) 91 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck93 : NumRange (fun i => transportsOK i = true) 93 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck95 : NumRange (fun i => transportsOK i = true) 95 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck97 : NumRange (fun i => transportsOK i = true) 97 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck99 : NumRange (fun i => transportsOK i = true) 99 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck101 : NumRange (fun i => transportsOK i = true) 101 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck103 : NumRange (fun i => transportsOK i = true) 103 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck105 : NumRange (fun i => transportsOK i = true) 105 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck107 : NumRange (fun i => transportsOK i = true) 107 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck109 : NumRange (fun i => transportsOK i = true) 109 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck111 : NumRange (fun i => transportsOK i = true) 111 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck113 : NumRange (fun i => transportsOK i = true) 113 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck115 : NumRange (fun i => transportsOK i = true) 115 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck117 : NumRange (fun i => transportsOK i = true) 117 1 :=
  range_of_check (by decide +kernel)

theorem movePart3 : NumRange (fun i => transportsOK i=true) 85 33 :=
  ((((moveCheck85.join moveCheck87).join (moveCheck89.join moveCheck91)).join ((moveCheck93.join moveCheck95).join (moveCheck97.join moveCheck99))).join (((moveCheck101.join moveCheck103).join (moveCheck105.join moveCheck107)).join ((moveCheck109.join moveCheck111).join (moveCheck113.join (moveCheck115.join moveCheck117)))))

end ThreeProblems.FCNineCover.Double

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private theorem markCheck118 : NumRange (fun i => markOK i = true) 118 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck120 : NumRange (fun i => markOK i = true) 120 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck122 : NumRange (fun i => markOK i = true) 122 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck124 : NumRange (fun i => markOK i = true) 124 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck126 : NumRange (fun i => markOK i = true) 126 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck128 : NumRange (fun i => markOK i = true) 128 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck130 : NumRange (fun i => markOK i = true) 130 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck132 : NumRange (fun i => markOK i = true) 132 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck134 : NumRange (fun i => markOK i = true) 134 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck136 : NumRange (fun i => markOK i = true) 136 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck138 : NumRange (fun i => markOK i = true) 138 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck140 : NumRange (fun i => markOK i = true) 140 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck142 : NumRange (fun i => markOK i = true) 142 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck144 : NumRange (fun i => markOK i = true) 144 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck146 : NumRange (fun i => markOK i = true) 146 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck148 : NumRange (fun i => markOK i = true) 148 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck150 : NumRange (fun i => markOK i = true) 150 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck152 : NumRange (fun i => markOK i = true) 152 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck154 : NumRange (fun i => markOK i = true) 154 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck156 : NumRange (fun i => markOK i = true) 156 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck158 : NumRange (fun i => markOK i = true) 158 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck160 : NumRange (fun i => markOK i = true) 160 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck162 : NumRange (fun i => markOK i = true) 162 2 :=
  range_of_check (by decide +kernel)

theorem markPart4 : NumRange (fun i => markOK i=true) 118 46 :=
  ((((markCheck118.join markCheck120).join (markCheck122.join (markCheck124.join markCheck126))).join ((markCheck128.join (markCheck130.join markCheck132)).join (markCheck134.join (markCheck136.join markCheck138)))).join (((markCheck140.join (markCheck142.join markCheck144)).join (markCheck146.join (markCheck148.join markCheck150))).join ((markCheck152.join (markCheck154.join markCheck156)).join (markCheck158.join (markCheck160.join markCheck162)))))

private theorem moveCheck118 : NumRange (fun i => transportsOK i = true) 118 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck120 : NumRange (fun i => transportsOK i = true) 120 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck122 : NumRange (fun i => transportsOK i = true) 122 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck124 : NumRange (fun i => transportsOK i = true) 124 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck126 : NumRange (fun i => transportsOK i = true) 126 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck128 : NumRange (fun i => transportsOK i = true) 128 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck130 : NumRange (fun i => transportsOK i = true) 130 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck132 : NumRange (fun i => transportsOK i = true) 132 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck134 : NumRange (fun i => transportsOK i = true) 134 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck136 : NumRange (fun i => transportsOK i = true) 136 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck138 : NumRange (fun i => transportsOK i = true) 138 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck140 : NumRange (fun i => transportsOK i = true) 140 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck142 : NumRange (fun i => transportsOK i = true) 142 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck144 : NumRange (fun i => transportsOK i = true) 144 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck146 : NumRange (fun i => transportsOK i = true) 146 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck148 : NumRange (fun i => transportsOK i = true) 148 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck150 : NumRange (fun i => transportsOK i = true) 150 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck152 : NumRange (fun i => transportsOK i = true) 152 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck154 : NumRange (fun i => transportsOK i = true) 154 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck156 : NumRange (fun i => transportsOK i = true) 156 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck158 : NumRange (fun i => transportsOK i = true) 158 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck160 : NumRange (fun i => transportsOK i = true) 160 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck162 : NumRange (fun i => transportsOK i = true) 162 2 :=
  range_of_check (by decide +kernel)

theorem movePart4 : NumRange (fun i => transportsOK i=true) 118 46 :=
  ((((moveCheck118.join moveCheck120).join (moveCheck122.join (moveCheck124.join moveCheck126))).join ((moveCheck128.join (moveCheck130.join moveCheck132)).join (moveCheck134.join (moveCheck136.join moveCheck138)))).join (((moveCheck140.join (moveCheck142.join moveCheck144)).join (moveCheck146.join (moveCheck148.join moveCheck150))).join ((moveCheck152.join (moveCheck154.join moveCheck156)).join (moveCheck158.join (moveCheck160.join moveCheck162)))))

end ThreeProblems.FCNineCover.Double
