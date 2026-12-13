import Explorations.Q01.Study
import Explorations.Q02.Study
import Explorations.Q03.Study
import Explorations.Q04.Study
import Explorations.Q05.Study
import Explorations.Q06.Study
import Explorations.Q07.Study
import Explorations.Q08.Study
import Explorations.Q09.Study
import Explorations.Q10.Study
import Explorations.Q11.Study
import Explorations.Q12.Study
import Explorations.Q13.Study
import Explorations.Q14.Study
import Explorations.Q15.Study
import Explorations.Q16.Study
import Explorations.Q17.Study
import Explorations.Q18.Study
import Explorations.Q19.Study
import Explorations.Q20.Study
import Lean.Util.CollectAxioms

/-!
# Combined dependency check for the independent studies

Use Verify.ps1 to build temporary study objects with DDF as the source root.
The module prefix Explorations keeps the precompiled DDF package unshadowed.
The declaration namespaces in the source files are unaffected. This harness
is intentionally outside DDF and is never a dependency of any study.
-/

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut nModules := 0
  let mut total := 0
  let mut totalThms := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    unless mod.getRoot == `Explorations do continue
    nModules := nModules + 1
    let mut nThms := 0
    for imp in md.imports do
      if imp.module.getRoot == `Explorations then
        throwError "{mod} depends on another study {imp.module}"
    for n in md.constNames do
      let some info := env.checked.get.find? n | throwError "Missing declaration {n}"
      if info matches .axiomInfo _ then throwError "New axiom {n}"
      if info matches .thmInfo _ then nThms := nThms + 1
      for ax in ← collectAxioms n do
        unless allowed.contains ax do throwError "{mod} has {n} relying on {ax}"
    if nThms == 0 then throwError "No theorem declarations in {mod}"
    total := total + md.constNames.size
    totalThms := totalThms + nThms
    logInfo m!"{mod} checked {md.constNames.size} declarations, including {nThms} theorems"
  unless nModules == 20 do throwError "Unexpected study count {nModules}"
  logInfo m!"PASS {nModules} studies, {total} declarations, {totalThms} theorem declarations including generated helpers. Only standard axioms."
