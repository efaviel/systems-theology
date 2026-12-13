import DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement
import DDF.UnifiedReality.QuantumAndRelativity.QuantumPersonalRecords
import DDF.Physics.QuantumStatesAndObservables
import Lean.Util.CollectAxioms

/-!
# Symmetry, support, and selection of a single outcome

A deterministic selector is an additional map. Its covariance is an
explicit hypothesis about that map, stronger than covariance of the
Born law. The existence result uses classical choice and gives neither
computability nor measurable dependence on a continuous context.
The example checks the symmetry of the input and every branch amplitude,
not just a tie between numerical probabilities.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection

open DDF.Physics.QuantumCore
open DDF.Physics.QuantumDecoherenceAndMeasurement (qubitState)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumPersonalRecords
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement
open Matrix Finset
open scoped Matrix

noncomputable section

section Actions

variable (G : Type*) [Group G] {C O : Type*} [MulAction G C] [MulAction G O]

/-- A fully general obstruction and converse. An outcome can be selected
equivariantly exactly when each context has an allowed outcome fixed by
*all* of its symmetries. Orbit representatives are mathematical choices. -/
theorem selector_iff (allowed : C → O → Prop)
    (transport : ∀ (g : G) c o, allowed c o → allowed (g • c) (g • o)) :
    (∃ pick : C → O, (∀ c, allowed c (pick c)) ∧
      ∀ (g : G) c, pick (g • c) = g • pick c) ↔
    ∀ c, ∃ o, allowed c o ∧ ∀ g : G, g • c = c → g • o = o := by
  constructor
  · rintro ⟨pick, ok, eq⟩ c
    exact ⟨pick c, ok c, fun g hg => (eq g c).symm.trans (congrArg pick hg)⟩
  · intro h
    choose base hb using h
    let q : C → Quotient (MulAction.orbitRel G C) := Quotient.mk _
    let rep := fun c => (q c).out
    have same (g : G) (c : C) : rep (g • c) = rep c := by
      apply congrArg Quotient.out
      exact Quotient.sound (show MulAction.orbitRel G C (g • c) c from ⟨g, rfl⟩)
    have moves (c : C) : ∃ g : G, g • rep c = c := by
      have e : q c = q (rep c) := (Quotient.out_eq (q c)).symm
      exact MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact e))
    choose t ht using moves
    refine ⟨fun c => t c • base (rep c), fun c => ?_, fun g c => ?_⟩
    · simpa only [ht] using transport (t c) _ _ (hb (rep c)).1
    · have stab : ((t (g • c))⁻¹ * (g * t c)) • rep c = rep c := by
        rw [mul_smul, mul_smul, ht, inv_smul_eq_iff, ← same g c, ht]
      have fixed := (hb (rep c)).2 _ stab
      rw [mul_smul, mul_smul, inv_smul_eq_iff] at fixed
      dsimp only
      rw [same g c]
      exact fixed.symm

end Actions

section Instruments

variable {S W : Type*} [Fintype S] [DecidableEq S] [Fintype W]

/-- Physical equivalence of two experiments in the same dimension. This
allows a unitary coordinate change and a consistent relabeling of outputs. -/
def Related (ρ σ : Density S) (D M : Device S S W) (e : Equiv.Perm W) : Prop :=
  ∃ U : Operator S, IsUnitary U ∧ σ.matrix = evolve U ρ.matrix ∧
    ∀ w, M.K (e w) = evolve U (D.K w)

theorem related_prob {ρ σ : Density S} {D M : Device S S W} {e : Equiv.Perm W}
    (h : Related ρ σ D M e) (w : W) : M.prob σ (e w) = D.prob ρ w := by
  obtain ⟨U, hu, hs, hk⟩ := h
  have u : Uᴴ * U = 1 := hu
  have cancel (X Y : Operator S) : evolve U X * evolve U Y = evolve U (X * Y) := by
    simp only [evolve, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, u, Matrix.one_mul]
  have adj (X : Operator S) : (evolve U X)ᴴ = evolve U Xᴴ := by
    simp [evolve, Matrix.mul_assoc]
  rw [Device.prob, Device.prob, Device.effect, Device.effect, hk, adj, cancel,
    Density.expect, Density.expect, hs, cancel]
  simpa only [pow_one] using congrArg Complex.re
    (trace_power_evolve hu (ρ.matrix * ((D.K w)ᴴ * D.K w)) 1)

/-- Application of the criterion to any family of instruments equipped
with explicitly specified physical changes of description. -/
theorem physical_selector_iff (G : Type*) [Group G] {C : Type*}
    [MulAction G C] [MulAction G W] (ρ : C → Density S) (D : C → Device S S W)
    (h : ∀ (g : G) c, Related (ρ c) (ρ (g • c)) (D c) (D (g • c)) (MulAction.toPerm g)) :
    (∃ pick : C → W, (∀ c, 0 < (D c).prob (ρ c) (pick c)) ∧
      ∀ (g : G) c, pick (g • c) = g • pick c) ↔
    ∀ c, ∃ w, 0 < (D c).prob (ρ c) w ∧ ∀ g : G, g • c = c → g • w = w := by
  apply selector_iff G (fun c w => 0 < (D c).prob (ρ c) w)
  intro g c w pos
  exact lt_of_lt_of_eq pos (related_prob (h g c) w).symm

/-- Covariance at the single-outcome level is a modeling choice. In
particular, allowing additional run data changes the domain of pick. -/
def NaturalChoice (pick : Density S → Device S S W → W) : Prop :=
  ∀ ρ σ D M e, Related ρ σ D M e → pick σ M = e (pick ρ D)

theorem fixed_point_needed {ρ : Density S} {D : Device S S W} {e : Equiv.Perm W}
    (h : Related ρ ρ D D e) {pick : Density S → Device S S W → W}
    (natural : NaturalChoice pick) : e (pick ρ D) = pick ρ D :=
  (natural ρ ρ D D e h).symm

end Instruments

section Qubit

def Z := DDF.Physics.QuantumStatesAndObservables.coordinateMeasurement Bool

def flip : Equiv.Perm Bool where
  toFun b := !b
  invFun b := !b
  left_inv b := Bool.not_not b
  right_inv b := Bool.not_not b

theorem flip_unitary : IsUnitary (flip.permMatrix ℂ) := by
  rw [IsUnitary, conjTranspose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

theorem flip_entry (X : Operator Bool) (i j : Bool) :
    evolve (flip.permMatrix ℂ) X i j = X (!i) (!j) := by
  unfold evolve
  rw [conjTranspose_permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

theorem balanced_symmetry :
    Related (qubitState false) (qubitState false) (Device.measure Z) (Device.measure Z) flip := by
  refine ⟨flip.permMatrix ℂ, flip_unitary, ?_, fun w => ?_⟩
  · ext i j
    rw [flip_entry, plus_entry, plus_entry]
  · ext i j
    rw [flip_entry]
    cases i <;> cases j <;> cases w <;>
      simp [Device.measure, Z, DDF.Physics.QuantumStatesAndObservables.coordinateMeasurement,
        flip]

/-- This device permits both results even under full calibration. -/
theorem balanced_probability (b : Bool) :
    (Device.measure Z).prob (qubitState false) b = 1/2 := by
  change (qubitState false).expect ((Z.proj b)ᴴ * Z.proj b) = _
  rw [(Z.hermitian b).eq, Z.idempotent]
  simp [Density.expect, Z, DDF.Physics.QuantumStatesAndObservables.coordinateMeasurement,
    trace_mul_single, plus_entry]

/-- An invariant probability law need not admit an invariant individual
outcome. This obstruction is to a selector of the stated type only. -/
theorem no_natural_choice :
    ¬ ∃ pick : Density Bool → Device Bool Bool Bool → Bool, NaturalChoice pick := by
  rintro ⟨pick, h⟩
  have fixed := fixed_point_needed balanced_symmetry h
  generalize pick (qubitState false) (Device.measure Z) = b at fixed
  cases b <;> contradiction

end Qubit


end

end DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
