import DDF.Kernel.Hinge3EmpiricalAndMDLCalibration
import Lean.Util.CollectAxioms

/-!
# Compatibility check for the three single-author likelihood calls

This isolated check exercises the newer calibration signatures while
preserving the earlier input types and binder order. It belongs outside
the study tree. It never imports or edits LogicEngine. The definition
below is the same rational-valued projection as in that caller.
-/

namespace DDF.Explorations.CalibrationCheck

open DDF.Kernel.Hinge3EmpiricalAndMDLCalibration

def singleAuthorJointLR (c : Rat) (ws : List Rat) : Rat := empiricalJointLR c ws

theorem singleAuthorJointLR_monotone_support {c w : Rat} {ws : List Rat}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hw : 1 ≤ w) (hws : ∀ x ∈ ws, 1 ≤ x) :
    singleAuthorJointLR c ws ≤ singleAuthorJointLR c (w :: ws) :=
  empiricalJointLR_monotone_support hc0 hc1 hw
    (fun x hx => lt_of_lt_of_le zero_lt_one (hws x hx))

theorem singleAuthorJointLR_strictMono_support {c w : Rat} {ws : List Rat}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hw : 1 < w) (_hne : ws ≠ []) (hws : ∀ x ∈ ws, 1 ≤ x) :
    singleAuthorJointLR c ws < singleAuthorJointLR c (w :: ws) :=
  empiricalJointLR_strictMono_support hc0 hc1 hw
    (fun x hx => lt_of_lt_of_le zero_lt_one (hws x hx))

theorem singleAuthorJointLR_replicate (c : Rat) {w : Rat} {n : Nat} (hw : 1 < w) (hn : 0 < n) :
    singleAuthorJointLR c (List.replicate n w) = w * ((1 - c) * w + c) ^ (n - 1) :=
  empiricalJointLR_replicate (c := c) hw hn

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (n, _) in (← Lean.getEnv).constants.map₂.toList do
    for ax in ← Lean.collectAxioms n do
      unless allowed.contains ax do throwError "{n} relies on {ax}"

end DDF.Explorations.CalibrationCheck
