import FCNineCover.OrbitData

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private theorem markCheck333 : NumRange (fun i => markOK i = true) 333 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck335 : NumRange (fun i => markOK i = true) 335 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck337 : NumRange (fun i => markOK i = true) 337 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck339 : NumRange (fun i => markOK i = true) 339 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck341 : NumRange (fun i => markOK i = true) 341 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck343 : NumRange (fun i => markOK i = true) 343 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck345 : NumRange (fun i => markOK i = true) 345 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck347 : NumRange (fun i => markOK i = true) 347 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck349 : NumRange (fun i => markOK i = true) 349 1 :=
  range_of_check (by decide +kernel)

theorem markPart12 : NumRange (fun i => markOK i=true) 333 17 :=
  (((markCheck333.join markCheck335).join (markCheck337.join markCheck339)).join ((markCheck341.join markCheck343).join (markCheck345.join (markCheck347.join markCheck349))))

private theorem moveCheck333 : NumRange (fun i => transportsOK i = true) 333 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck335 : NumRange (fun i => transportsOK i = true) 335 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck337 : NumRange (fun i => transportsOK i = true) 337 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck339 : NumRange (fun i => transportsOK i = true) 339 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck341 : NumRange (fun i => transportsOK i = true) 341 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck343 : NumRange (fun i => transportsOK i = true) 343 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck345 : NumRange (fun i => transportsOK i = true) 345 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck347 : NumRange (fun i => transportsOK i = true) 347 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck349 : NumRange (fun i => transportsOK i = true) 349 1 :=
  range_of_check (by decide +kernel)

theorem movePart12 : NumRange (fun i => transportsOK i=true) 333 17 :=
  (((moveCheck333.join moveCheck335).join (moveCheck337.join moveCheck339)).join ((moveCheck341.join moveCheck343).join (moveCheck345.join (moveCheck347.join moveCheck349))))

end ThreeProblems.FCNineCover.Double
