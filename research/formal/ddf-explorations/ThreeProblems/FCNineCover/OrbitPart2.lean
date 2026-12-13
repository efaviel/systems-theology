import FCNineCover.OrbitData
import FCNineCover.OrbitPart1

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private theorem markCheck164 : NumRange (fun i => markOK i = true) 164 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck166 : NumRange (fun i => markOK i = true) 166 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck168 : NumRange (fun i => markOK i = true) 168 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck170 : NumRange (fun i => markOK i = true) 170 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck172 : NumRange (fun i => markOK i = true) 172 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck174 : NumRange (fun i => markOK i = true) 174 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck176 : NumRange (fun i => markOK i = true) 176 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck178 : NumRange (fun i => markOK i = true) 178 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck180 : NumRange (fun i => markOK i = true) 180 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck182 : NumRange (fun i => markOK i = true) 182 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck184 : NumRange (fun i => markOK i = true) 184 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck186 : NumRange (fun i => markOK i = true) 186 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck188 : NumRange (fun i => markOK i = true) 188 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck190 : NumRange (fun i => markOK i = true) 190 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck192 : NumRange (fun i => markOK i = true) 192 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck194 : NumRange (fun i => markOK i = true) 194 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck196 : NumRange (fun i => markOK i = true) 196 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck198 : NumRange (fun i => markOK i = true) 198 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck200 : NumRange (fun i => markOK i = true) 200 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck202 : NumRange (fun i => markOK i = true) 202 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck204 : NumRange (fun i => markOK i = true) 204 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck206 : NumRange (fun i => markOK i = true) 206 1 :=
  range_of_check (by decide +kernel)

theorem markPart5 : NumRange (fun i => markOK i=true) 164 43 :=
  ((((markCheck164.join markCheck166).join (markCheck168.join (markCheck170.join markCheck172))).join ((markCheck174.join (markCheck176.join markCheck178)).join (markCheck180.join (markCheck182.join markCheck184)))).join (((markCheck186.join markCheck188).join (markCheck190.join (markCheck192.join markCheck194))).join ((markCheck196.join (markCheck198.join markCheck200)).join (markCheck202.join (markCheck204.join markCheck206)))))

private theorem moveCheck164 : NumRange (fun i => transportsOK i = true) 164 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck166 : NumRange (fun i => transportsOK i = true) 166 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck168 : NumRange (fun i => transportsOK i = true) 168 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck170 : NumRange (fun i => transportsOK i = true) 170 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck172 : NumRange (fun i => transportsOK i = true) 172 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck174 : NumRange (fun i => transportsOK i = true) 174 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck176 : NumRange (fun i => transportsOK i = true) 176 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck178 : NumRange (fun i => transportsOK i = true) 178 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck180 : NumRange (fun i => transportsOK i = true) 180 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck182 : NumRange (fun i => transportsOK i = true) 182 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck184 : NumRange (fun i => transportsOK i = true) 184 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck186 : NumRange (fun i => transportsOK i = true) 186 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck188 : NumRange (fun i => transportsOK i = true) 188 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck190 : NumRange (fun i => transportsOK i = true) 190 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck192 : NumRange (fun i => transportsOK i = true) 192 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck194 : NumRange (fun i => transportsOK i = true) 194 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck196 : NumRange (fun i => transportsOK i = true) 196 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck198 : NumRange (fun i => transportsOK i = true) 198 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck200 : NumRange (fun i => transportsOK i = true) 200 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck202 : NumRange (fun i => transportsOK i = true) 202 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck204 : NumRange (fun i => transportsOK i = true) 204 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck206 : NumRange (fun i => transportsOK i = true) 206 1 :=
  range_of_check (by decide +kernel)

theorem movePart5 : NumRange (fun i => transportsOK i=true) 164 43 :=
  ((((moveCheck164.join moveCheck166).join (moveCheck168.join (moveCheck170.join moveCheck172))).join ((moveCheck174.join (moveCheck176.join moveCheck178)).join (moveCheck180.join (moveCheck182.join moveCheck184)))).join (((moveCheck186.join moveCheck188).join (moveCheck190.join (moveCheck192.join moveCheck194))).join ((moveCheck196.join (moveCheck198.join moveCheck200)).join (moveCheck202.join (moveCheck204.join moveCheck206)))))

end ThreeProblems.FCNineCover.Double

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private theorem markCheck207 : NumRange (fun i => markOK i = true) 207 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck209 : NumRange (fun i => markOK i = true) 209 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck211 : NumRange (fun i => markOK i = true) 211 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck213 : NumRange (fun i => markOK i = true) 213 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck215 : NumRange (fun i => markOK i = true) 215 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck217 : NumRange (fun i => markOK i = true) 217 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck219 : NumRange (fun i => markOK i = true) 219 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck221 : NumRange (fun i => markOK i = true) 221 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck223 : NumRange (fun i => markOK i = true) 223 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck225 : NumRange (fun i => markOK i = true) 225 1 :=
  range_of_check (by decide +kernel)

theorem markPart6 : NumRange (fun i => markOK i=true) 207 19 :=
  (((markCheck207.join markCheck209).join (markCheck211.join (markCheck213.join markCheck215))).join ((markCheck217.join markCheck219).join (markCheck221.join (markCheck223.join markCheck225))))

private theorem moveCheck207 : NumRange (fun i => transportsOK i = true) 207 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck209 : NumRange (fun i => transportsOK i = true) 209 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck211 : NumRange (fun i => transportsOK i = true) 211 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck213 : NumRange (fun i => transportsOK i = true) 213 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck215 : NumRange (fun i => transportsOK i = true) 215 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck217 : NumRange (fun i => transportsOK i = true) 217 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck219 : NumRange (fun i => transportsOK i = true) 219 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck221 : NumRange (fun i => transportsOK i = true) 221 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck223 : NumRange (fun i => transportsOK i = true) 223 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck225 : NumRange (fun i => transportsOK i = true) 225 1 :=
  range_of_check (by decide +kernel)

theorem movePart6 : NumRange (fun i => transportsOK i=true) 207 19 :=
  (((moveCheck207.join moveCheck209).join (moveCheck211.join (moveCheck213.join moveCheck215))).join ((moveCheck217.join moveCheck219).join (moveCheck221.join (moveCheck223.join moveCheck225))))

end ThreeProblems.FCNineCover.Double

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private theorem markCheck226 : NumRange (fun i => markOK i = true) 226 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck228 : NumRange (fun i => markOK i = true) 228 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck230 : NumRange (fun i => markOK i = true) 230 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck232 : NumRange (fun i => markOK i = true) 232 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck234 : NumRange (fun i => markOK i = true) 234 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck236 : NumRange (fun i => markOK i = true) 236 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck238 : NumRange (fun i => markOK i = true) 238 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck240 : NumRange (fun i => markOK i = true) 240 1 :=
  range_of_check (by decide +kernel)

theorem markPart7 : NumRange (fun i => markOK i=true) 226 15 :=
  (((markCheck226.join markCheck228).join (markCheck230.join markCheck232)).join ((markCheck234.join markCheck236).join (markCheck238.join markCheck240)))

private theorem moveCheck226 : NumRange (fun i => transportsOK i = true) 226 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck228 : NumRange (fun i => transportsOK i = true) 228 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck230 : NumRange (fun i => transportsOK i = true) 230 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck232 : NumRange (fun i => transportsOK i = true) 232 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck234 : NumRange (fun i => transportsOK i = true) 234 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck236 : NumRange (fun i => transportsOK i = true) 236 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck238 : NumRange (fun i => transportsOK i = true) 238 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck240 : NumRange (fun i => transportsOK i = true) 240 1 :=
  range_of_check (by decide +kernel)

theorem movePart7 : NumRange (fun i => transportsOK i=true) 226 15 :=
  (((moveCheck226.join moveCheck228).join (moveCheck230.join moveCheck232)).join ((moveCheck234.join moveCheck236).join (moveCheck238.join moveCheck240)))

end ThreeProblems.FCNineCover.Double

namespace ThreeProblems.FCNineCover.Double

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private theorem markCheck241 : NumRange (fun i => markOK i = true) 241 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck243 : NumRange (fun i => markOK i = true) 243 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck245 : NumRange (fun i => markOK i = true) 245 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck247 : NumRange (fun i => markOK i = true) 247 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck249 : NumRange (fun i => markOK i = true) 249 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck251 : NumRange (fun i => markOK i = true) 251 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck253 : NumRange (fun i => markOK i = true) 253 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck255 : NumRange (fun i => markOK i = true) 255 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck257 : NumRange (fun i => markOK i = true) 257 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck259 : NumRange (fun i => markOK i = true) 259 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck261 : NumRange (fun i => markOK i = true) 261 2 :=
  range_of_check (by decide +kernel)
private theorem markCheck263 : NumRange (fun i => markOK i = true) 263 2 :=
  range_of_check (by decide +kernel)

theorem markPart8 : NumRange (fun i => markOK i=true) 241 24 :=
  (((markCheck241.join (markCheck243.join markCheck245)).join (markCheck247.join (markCheck249.join markCheck251))).join ((markCheck253.join (markCheck255.join markCheck257)).join (markCheck259.join (markCheck261.join markCheck263))))

private theorem moveCheck241 : NumRange (fun i => transportsOK i = true) 241 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck243 : NumRange (fun i => transportsOK i = true) 243 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck245 : NumRange (fun i => transportsOK i = true) 245 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck247 : NumRange (fun i => transportsOK i = true) 247 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck249 : NumRange (fun i => transportsOK i = true) 249 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck251 : NumRange (fun i => transportsOK i = true) 251 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck253 : NumRange (fun i => transportsOK i = true) 253 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck255 : NumRange (fun i => transportsOK i = true) 255 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck257 : NumRange (fun i => transportsOK i = true) 257 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck259 : NumRange (fun i => transportsOK i = true) 259 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck261 : NumRange (fun i => transportsOK i = true) 261 2 :=
  range_of_check (by decide +kernel)
private theorem moveCheck263 : NumRange (fun i => transportsOK i = true) 263 2 :=
  range_of_check (by decide +kernel)

theorem movePart8 : NumRange (fun i => transportsOK i=true) 241 24 :=
  (((moveCheck241.join (moveCheck243.join moveCheck245)).join (moveCheck247.join (moveCheck249.join moveCheck251))).join ((moveCheck253.join (moveCheck255.join moveCheck257)).join (moveCheck259.join (moveCheck261.join moveCheck263))))

end ThreeProblems.FCNineCover.Double
