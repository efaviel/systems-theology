import FCNineCover.OrbitData
import FCNineCover.OrbitPart2

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private theorem markCheck265 : NumRange (fun i => markOK i = true) 265 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck267 : NumRange (fun i => markOK i = true) 267 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck269 : NumRange (fun i => markOK i = true) 269 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck271 : NumRange (fun i => markOK i = true) 271 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck273 : NumRange (fun i => markOK i = true) 273 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck275 : NumRange (fun i => markOK i = true) 275 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck277 : NumRange (fun i => markOK i = true) 277 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck279 : NumRange (fun i => markOK i = true) 279 1 :=
  range_of_check (by decide +kernel)

theorem markPart9 : NumRange (fun i => markOK i=true) 265 15 :=
  (((markCheck265.join markCheck267).join (markCheck269.join markCheck271)).join ((markCheck273.join markCheck275).join (markCheck277.join markCheck279)))

private theorem moveCheck265 : NumRange (fun i => transportsOK i = true) 265 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck267 : NumRange (fun i => transportsOK i = true) 267 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck269 : NumRange (fun i => transportsOK i = true) 269 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck271 : NumRange (fun i => transportsOK i = true) 271 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck273 : NumRange (fun i => transportsOK i = true) 273 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck275 : NumRange (fun i => transportsOK i = true) 275 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck277 : NumRange (fun i => transportsOK i = true) 277 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck279 : NumRange (fun i => transportsOK i = true) 279 1 :=
  range_of_check (by decide +kernel)

theorem movePart9 : NumRange (fun i => transportsOK i=true) 265 15 :=
  (((moveCheck265.join moveCheck267).join (moveCheck269.join moveCheck271)).join ((moveCheck273.join moveCheck275).join (moveCheck277.join moveCheck279)))

end ThreeProblems.FCNineCover.Double

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private theorem markCheck280 : NumRange (fun i => markOK i = true) 280 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck282 : NumRange (fun i => markOK i = true) 282 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck284 : NumRange (fun i => markOK i = true) 284 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck286 : NumRange (fun i => markOK i = true) 286 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck288 : NumRange (fun i => markOK i = true) 288 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck290 : NumRange (fun i => markOK i = true) 290 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck292 : NumRange (fun i => markOK i = true) 292 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck294 : NumRange (fun i => markOK i = true) 294 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck296 : NumRange (fun i => markOK i = true) 296 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck298 : NumRange (fun i => markOK i = true) 298 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck300 : NumRange (fun i => markOK i = true) 300 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck302 : NumRange (fun i => markOK i = true) 302 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck304 : NumRange (fun i => markOK i = true) 304 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck306 : NumRange (fun i => markOK i = true) 306 2 :=
  range_of_check (by decide +kernel)

theorem markPart10 : NumRange (fun i => markOK i=true) 280 28 :=
  (((markCheck280.join (markCheck282.join markCheck284)).join ((markCheck286.join markCheck288).join (markCheck290.join markCheck292))).join ((markCheck294.join (markCheck296.join markCheck298)).join ((markCheck300.join markCheck302).join (markCheck304.join markCheck306))))

private theorem moveCheck280 : NumRange (fun i => transportsOK i = true) 280 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck282 : NumRange (fun i => transportsOK i = true) 282 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck284 : NumRange (fun i => transportsOK i = true) 284 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck286 : NumRange (fun i => transportsOK i = true) 286 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck288 : NumRange (fun i => transportsOK i = true) 288 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck290 : NumRange (fun i => transportsOK i = true) 290 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck292 : NumRange (fun i => transportsOK i = true) 292 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck294 : NumRange (fun i => transportsOK i = true) 294 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck296 : NumRange (fun i => transportsOK i = true) 296 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck298 : NumRange (fun i => transportsOK i = true) 298 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck300 : NumRange (fun i => transportsOK i = true) 300 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck302 : NumRange (fun i => transportsOK i = true) 302 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck304 : NumRange (fun i => transportsOK i = true) 304 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck306 : NumRange (fun i => transportsOK i = true) 306 2 :=
  range_of_check (by decide +kernel)

theorem movePart10 : NumRange (fun i => transportsOK i=true) 280 28 :=
  (((moveCheck280.join (moveCheck282.join moveCheck284)).join ((moveCheck286.join moveCheck288).join (moveCheck290.join moveCheck292))).join ((moveCheck294.join (moveCheck296.join moveCheck298)).join ((moveCheck300.join moveCheck302).join (moveCheck304.join moveCheck306))))

end ThreeProblems.FCNineCover.Double

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private theorem markCheck308 : NumRange (fun i => markOK i = true) 308 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck310 : NumRange (fun i => markOK i = true) 310 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck312 : NumRange (fun i => markOK i = true) 312 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck314 : NumRange (fun i => markOK i = true) 314 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck316 : NumRange (fun i => markOK i = true) 316 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck318 : NumRange (fun i => markOK i = true) 318 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck320 : NumRange (fun i => markOK i = true) 320 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck322 : NumRange (fun i => markOK i = true) 322 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck324 : NumRange (fun i => markOK i = true) 324 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck326 : NumRange (fun i => markOK i = true) 326 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck328 : NumRange (fun i => markOK i = true) 328 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck330 : NumRange (fun i => markOK i = true) 330 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck332 : NumRange (fun i => markOK i = true) 332 1 :=
  range_of_check (by decide +kernel)

theorem markPart11 : NumRange (fun i => markOK i=true) 308 25 :=
  (((markCheck308.join (markCheck310.join markCheck312)).join (markCheck314.join (markCheck316.join markCheck318))).join ((markCheck320.join (markCheck322.join markCheck324)).join ((markCheck326.join markCheck328).join (markCheck330.join markCheck332))))

private theorem moveCheck308 : NumRange (fun i => transportsOK i = true) 308 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck310 : NumRange (fun i => transportsOK i = true) 310 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck312 : NumRange (fun i => transportsOK i = true) 312 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck314 : NumRange (fun i => transportsOK i = true) 314 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck316 : NumRange (fun i => transportsOK i = true) 316 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck318 : NumRange (fun i => transportsOK i = true) 318 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck320 : NumRange (fun i => transportsOK i = true) 320 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck322 : NumRange (fun i => transportsOK i = true) 322 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck324 : NumRange (fun i => transportsOK i = true) 324 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck326 : NumRange (fun i => transportsOK i = true) 326 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck328 : NumRange (fun i => transportsOK i = true) 328 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck330 : NumRange (fun i => transportsOK i = true) 330 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck332 : NumRange (fun i => transportsOK i = true) 332 1 :=
  range_of_check (by decide +kernel)

theorem movePart11 : NumRange (fun i => transportsOK i=true) 308 25 :=
  (((moveCheck308.join (moveCheck310.join moveCheck312)).join (moveCheck314.join (moveCheck316.join moveCheck318))).join ((moveCheck320.join (moveCheck322.join moveCheck324)).join ((moveCheck326.join moveCheck328).join (moveCheck330.join moveCheck332))))

end ThreeProblems.FCNineCover.Double
