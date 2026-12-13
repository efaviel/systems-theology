import FCNineCover.UpperKeys

namespace ThreeProblems.FCNineCover.Upper.Pilot

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

private theorem rows : Agree ((page 0).take 4) := facts_of_check (by decide +kernel)

theorem row0 : Done ((page 0).drop 0 |>.take 1) :=
  done_of_check (ws:=[(0,[])]) (by decide +kernel)

theorem row1 : Done ((page 0).drop 1 |>.take 1) :=
  done_of_check (ws:=[(0,[])]) (by decide +kernel)

theorem row2 : Done ((page 0).drop 2 |>.take 1) :=
  done_of_check (ws:=[(0,[])]) (by decide +kernel)

theorem row3 : Done ((page 0).drop 3 |>.take 1) :=
  done_of_check (ws:=[(0,[])]) (by decide +kernel)

end ThreeProblems.FCNineCover.Upper.Pilot
