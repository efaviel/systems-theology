import FCNineCover.OrbitData

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private theorem markCheck0 : NumRange (fun i => markOK i = true) 0 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck2 : NumRange (fun i => markOK i = true) 2 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck4 : NumRange (fun i => markOK i = true) 4 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck6 : NumRange (fun i => markOK i = true) 6 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck8 : NumRange (fun i => markOK i = true) 8 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck10 : NumRange (fun i => markOK i = true) 10 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck12 : NumRange (fun i => markOK i = true) 12 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck14 : NumRange (fun i => markOK i = true) 14 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck16 : NumRange (fun i => markOK i = true) 16 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck18 : NumRange (fun i => markOK i = true) 18 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck20 : NumRange (fun i => markOK i = true) 20 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck22 : NumRange (fun i => markOK i = true) 22 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck24 : NumRange (fun i => markOK i = true) 24 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck26 : NumRange (fun i => markOK i = true) 26 1 :=
  range_of_check (by decide +kernel)

theorem markPart0 : NumRange (fun i => markOK i=true) 0 27 :=
  (((markCheck0.join (markCheck2.join markCheck4)).join ((markCheck6.join markCheck8).join (markCheck10.join markCheck12))).join ((markCheck14.join (markCheck16.join markCheck18)).join ((markCheck20.join markCheck22).join (markCheck24.join markCheck26))))

private theorem moveCheck0 : NumRange (fun i => transportsOK i = true) 0 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck2 : NumRange (fun i => transportsOK i = true) 2 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck4 : NumRange (fun i => transportsOK i = true) 4 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck6 : NumRange (fun i => transportsOK i = true) 6 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck8 : NumRange (fun i => transportsOK i = true) 8 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck10 : NumRange (fun i => transportsOK i = true) 10 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck12 : NumRange (fun i => transportsOK i = true) 12 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck14 : NumRange (fun i => transportsOK i = true) 14 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck16 : NumRange (fun i => transportsOK i = true) 16 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck18 : NumRange (fun i => transportsOK i = true) 18 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck20 : NumRange (fun i => transportsOK i = true) 20 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck22 : NumRange (fun i => transportsOK i = true) 22 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck24 : NumRange (fun i => transportsOK i = true) 24 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck26 : NumRange (fun i => transportsOK i = true) 26 1 :=
  range_of_check (by decide +kernel)

theorem movePart0 : NumRange (fun i => transportsOK i=true) 0 27 :=
  (((moveCheck0.join (moveCheck2.join moveCheck4)).join ((moveCheck6.join moveCheck8).join (moveCheck10.join moveCheck12))).join ((moveCheck14.join (moveCheck16.join moveCheck18)).join ((moveCheck20.join moveCheck22).join (moveCheck24.join moveCheck26))))

end ThreeProblems.FCNineCover.Double
