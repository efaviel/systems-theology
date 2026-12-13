import DDF.Meta.KernelHygieneAndVacuityAudit
import Physlib.Relativity.MinkowskiMatrix
import Physlib.Relativity.SpeedOfLight
import Physlib.Relativity.Causality.Basic
import DDF.Physics.SpacetimeCausalityAndRelativity
import DDF.Foundations.CausalGraphsAndProvenance

/-!
# Minkowski coordinates, causal order and provenance

Physlib takes the temporal square with a positive sign. DDF takes it with a
negative sign. Splitting a Lorentz vector into its temporal and Euclidean
spatial parts identifies the two bilinear forms up to this overall sign.
The time orientation is the same in both conventions.

The closed cone includes its vertex. Removing the vertex gives the edges
of a causal history with a real clock. On a finite sample, counting earlier
events supplies a natural number rank for the same edges.
-/

namespace DDF.Groundings.PhyslibRelativityCausalityBridge

open DDF.Physics.SpacetimeCausalityAndRelativity
open DDF.Foundations.CausalGraphsAndProvenance
open Lorentz.Vector
open Relation

noncomputable section

variable {d : ℕ}

/-- Spatial coordinates carry the Euclidean norm used in the light travel bound. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Split off the temporal component and reassemble the components in Physlib index order. -/
def coordinates (d : ℕ) : Lorentz.Vector d ≃ₗ[ℝ] Minkowski (Space d) where
  toFun p := (p.timeComponent, p.spatialPart)
  invFun u := ⟨Sum.elim (fun _ => u.1) (fun i => u.2 i)⟩
  left_inv p := by
    apply ext_of_apply
    rintro (t | i)
    · fin_cases t
      rfl
    · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The full bilinear form changes sign, including on mixed arguments. -/
theorem eta_coordinates (p q : Lorentz.Vector d) :
    eta (coordinates d p) (coordinates d q) = -minkowskiProduct p q := by
  rw [minkowskiProduct_eq_timeComponent_spatialPart, eta]
  change -p.timeComponent * q.timeComponent + inner ℝ p.spatialPart q.spatialPart = _
  ring

/-- DDF's metric is the negative of contraction with Physlib's diagonal matrix. -/
theorem eta_coordinates_matrix (p q : Lorentz.Vector d) :
    eta (coordinates d p) (coordinates d q) = -(∑ μ, minkowskiMatrix μ μ * p μ * q μ) := by
  rw [eta_coordinates, minkowskiProduct_toCoord_minkowskiMatrix]

/-- The conversion acts on displacements between arbitrary base points. -/
theorem interval_coordinates (p q : Lorentz.Vector d) :
    interval (coordinates d p) (coordinates d q) = -minkowskiProduct (q - p) (q - p) := by
  rw [interval, ← map_sub, eta_coordinates]

/-- All three signs of the squared interval, including the zero vector. -/
theorem character_coordinates (p : Lorentz.Vector d) :
    (causalCharacter p = .timeLike ↔ Timelike (coordinates d p)) ∧
    (causalCharacter p = .lightLike ↔ Null (coordinates d p)) ∧
    (causalCharacter p = .spaceLike ↔ Spacelike (coordinates d p)) := by
  rw [spaceLike_iff_norm_sq_neg, Timelike, Null, Spacelike, eta_coordinates]
  by_cases hz : minkowskiProduct p p = 0
  · simp [causalCharacter, hz]
  · by_cases hp : 0 < minkowskiProduct p p <;> simp [causalCharacter, hz, hp]

/-! ## Oriented cones and the order on occurrences -/

/-- The open future cone is the strict spatial travel bound. -/
theorem interior_iff_dist_lt (p q : Lorentz.Vector d) :
    q ∈ interiorFutureLightCone p ↔
      dist p.spatialPart q.spatialPart < q.timeComponent - p.timeComponent := by
  change (causalCharacter (q - p) = .timeLike ∧ 0 < q.timeComponent - p.timeComponent) ↔ _
  rw [(character_coordinates _).1, Timelike, eta_self, dist_comm, dist_eq_norm_sub]
  change (‖q.spatialPart - p.spatialPart‖ ^ 2 - (q.timeComponent - p.timeComponent) ^ 2 < 0 ∧
    0 < q.timeComponent - p.timeComponent) ↔ _
  constructor
  · rintro ⟨hs, ht⟩
    exact (sq_lt_sq₀ (norm_nonneg _) ht.le).mp (sub_neg.mp hs)
  · intro h
    have ht := lt_of_le_of_lt (norm_nonneg _) h
    exact ⟨sub_neg.mpr ((sq_lt_sq₀ (norm_nonneg _) ht.le).mpr h), ht⟩

/-- The future null sheet saturates the spatial bound, also at its vertex. -/
theorem boundary_iff_dist_eq (p q : Lorentz.Vector d) :
    q ∈ futureLightConeBoundary p ↔
      dist p.spatialPart q.spatialPart = q.timeComponent - p.timeComponent := by
  change (causalCharacter (q - p) = .lightLike ∧ 0 ≤ q.timeComponent - p.timeComponent) ↔ _
  rw [(character_coordinates _).2.1, Null, eta_self, dist_comm, dist_eq_norm_sub]
  change (‖q.spatialPart - p.spatialPart‖ ^ 2 - (q.timeComponent - p.timeComponent) ^ 2 = 0 ∧
    0 ≤ q.timeComponent - p.timeComponent) ↔ _
  constructor
  · rintro ⟨hs, ht⟩
    exact (sq_eq_sq₀ (norm_nonneg _) ht).mp (sub_eq_zero.mp hs)
  · intro h
    rw [← h]
    exact ⟨sub_self _, norm_nonneg _⟩

/-- Physlib's two future pieces assemble into the closed DDF cone. -/
theorem follows_iff_causalLE (p q : Lorentz.Vector d) :
    causallyFollows p q ↔ CausalLE (coordinates d p) (coordinates d q) := by
  rw [causallyFollows, interior_iff_dist_lt, boundary_iff_dist_eq, ← le_iff_lt_or_eq]
  rfl

/-- Removing the diagonal retains both timelike and nonzero lightlike steps. -/
theorem strictFollows_iff_causalFuture (p q : Lorentz.Vector d) :
    (causallyFollows p q ∧ p ≠ q) ↔ CausalFuture (coordinates d p) (coordinates d q) := by
  rw [follows_iff_causalLE, causalLE_iff_eq_or_future, (coordinates d).injective.eq_iff]
  constructor
  · rintro ⟨h, ne⟩
    exact h.resolve_left ne
  · intro h
    exact ⟨Or.inr h, fun eq => causalFuture_irrefl _ (eq ▸ h)⟩

/-- The geometric relation on vectors is the partial order of the corresponding occurrences. -/
theorem follows_iff_occurrence_le (p q : Lorentz.Vector d) :
    causallyFollows p q ↔
      (⟨coordinates d p⟩ : (causalHistory (Space d)).Occurrence) ≤ ⟨coordinates d q⟩ :=
  (follows_iff_causalLE p q).trans (occurrence_le_iff _ _).symm

/-- Both tips and all intervening events are carried between the two closed diamonds. -/
theorem image_causalDiamond (p q : Lorentz.Vector d) :
    coordinates d '' Lorentz.Vector.causalDiamond p q =
      DDF.Physics.SpacetimeCausalityAndRelativity.causalDiamond (coordinates d p) (coordinates d q) := by
  ext u
  obtain ⟨r, rfl⟩ := (coordinates d).surjective u
  have hr := and_congr (follows_iff_causalLE p r) (follows_iff_causalLE r q)
  constructor
  · rintro ⟨z, hz, heq⟩
    obtain rfl := (coordinates d).injective heq
    exact hr.mp hz
  · exact fun hz => ⟨r, hr.mpr hz, rfl⟩

/-! ## Lorentz transformations -/

/-- Every official Lorentz group element preserves the DDF interval. -/
theorem interval_lorentz (Λ : LorentzGroup d) (p q : Lorentz.Vector d) :
    interval (coordinates d (Λ • p)) (coordinates d (Λ • q)) =
      interval (coordinates d p) (coordinates d q) := by
  rw [interval_coordinates, interval_coordinates, ← Lorentz.Vector.smul_sub, minkowskiProduct_invariant]

/-- The future test can be applied entirely to the displacement vector. -/
theorem follows_iff_displacement (p q : Lorentz.Vector d) :
    causallyFollows p q ↔ ‖(q - p).spatialPart‖ ≤ (q - p).timeComponent := by
  rw [follows_iff_causalLE, CausalLE]
  change dist p.spatialPart q.spatialPart ≤ _ ↔ _
  rw [dist_comm, dist_eq_norm_sub]
  rfl

private theorem transformed_axis_time (Λ : LorentzGroup d) :
    (Λ • basis (d := d) (Sum.inl 0)).timeComponent = Λ.1 (Sum.inl 0) (Sum.inl 0) := by
  simp [timeComponent, smul_eq_sum]

private theorem inverse_time_entry (Λ : LorentzGroup d) :
    Λ⁻¹.1 (Sum.inl 0) (Sum.inl 0) = Λ.1 (Sum.inl 0) (Sum.inl 0) := by
  simp [LorentzGroup.inv_eq_dual, minkowskiMatrix.dual_apply]

/-- The time axis is a future unit timelike vector after a time-orientation preserving action. -/
private theorem transformed_axis_bound (Λ : LorentzGroup d)
    (ht : 0 ≤ Λ.1 (Sum.inl 0) (Sum.inl 0)) :
    ‖(Λ • basis (d := d) (Sum.inl 0)).spatialPart‖ ≤
      (Λ • basis (d := d) (Sum.inl 0)).timeComponent := by
  apply (sq_le_sq₀ (norm_nonneg _) ((transformed_axis_time Λ).symm ▸ ht)).mp
  have h := minkowskiProduct_invariant (basis (Sum.inl 0)) (basis (Sum.inl 0)) Λ
  rw [minkowskiProduct_self_eq_sq_sub] at h
  simp only [minkowskiProduct_basis_left, minkowskiMatrix.inl_0_inl_0, one_mul,
    basis_apply, ite_true] at h
  linarith only [h]

private theorem follows_of_time_entry (Λ : LorentzGroup d)
    (ht : 0 ≤ Λ.1 (Sum.inl 0) (Sum.inl 0)) (p q : Lorentz.Vector d) :
    causallyFollows p q → causallyFollows (Λ • p) (Λ • q) := by
  rw [follows_iff_displacement, follows_iff_displacement, ← Lorentz.Vector.smul_sub]
  generalize q - p = u
  intro hu
  let axis : Lorentz.Vector d := basis (Sum.inl 0)
  have ha : ‖(Λ⁻¹ • axis).spatialPart‖ ≤ (Λ⁻¹ • axis).timeComponent :=
    transformed_axis_bound Λ⁻¹ ((inverse_time_entry Λ).symm ▸ ht)
  have hu₀ := (norm_nonneg _).trans hu
  have pairing : 0 ≤ minkowskiProduct (Λ⁻¹ • axis) u := by
    rw [minkowskiProduct_eq_timeComponent_spatialPart, sub_nonneg]
    exact (real_inner_le_norm _ _).trans (mul_le_mul ha hu (norm_nonneg _) ((norm_nonneg _).trans ha))
  have htime : 0 ≤ (Λ • u).timeComponent := by
    have hi := minkowskiProduct_invariant (Λ⁻¹ • axis) u Λ
    rw [smul_inv_smul] at hi
    simpa [← hi, axis, timeComponent] using pairing
  apply (sq_le_sq₀ (norm_nonneg _) htime).mp
  have hsq := (sq_le_sq₀ (norm_nonneg _) hu₀).mpr hu
  have hi := minkowskiProduct_invariant u u Λ
  simp only [minkowskiProduct_self_eq_sq_sub] at hi
  linarith

/-- An official Lorentz matrix acts by an automorphism of the closed causal order
exactly when its temporal diagonal entry is nonnegative. -/
theorem preserves_follows_iff_time_entry (Λ : LorentzGroup d) :
    (∀ p q : Lorentz.Vector d, causallyFollows (Λ • p) (Λ • q) ↔ causallyFollows p q) ↔
      0 ≤ Λ.1 (Sum.inl 0) (Sum.inl 0) := by
  constructor
  · intro preserves
    let axis : Lorentz.Vector d := basis (Sum.inl 0)
    have ha : causallyFollows 0 axis := by
      rw [follows_iff_displacement, sub_zero]
      change ‖spatialCLM d (basis (Sum.inl 0))‖ ≤ timeComponent (basis (Sum.inl 0))
      simp
    have moved := (follows_iff_displacement ..).mp ((preserves 0 axis).mpr ha)
    rw [Lorentz.Vector.smul_zero, sub_zero] at moved
    exact (transformed_axis_time Λ) ▸ ((norm_nonneg _).trans moved)
  · intro ht p q
    refine ⟨fun h => ?_, follows_of_time_entry Λ ht p q⟩
    have back := follows_of_time_entry Λ⁻¹ ((inverse_time_entry Λ).symm ▸ ht) _ _ h
    simpa using back

/-- Express the DDF boost along a spatial axis as a linear map on Physlib vectors. -/
def boostMap (n : Space d) (v : ℝ) : Lorentz.Vector d →ₗ[ℝ] Lorentz.Vector d :=
  (coordinates d).symm.toLinearMap ∘ₗ boost n v ∘ₗ (coordinates d).toLinearMap

/-- A unit axis and subluminal speed certify membership in the official matrix group. -/
def boostElement {n : Space d} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) : LorentzGroup d := by
  refine ⟨LinearMap.toMatrix basis basis (boostMap n v),
    (isLorentz_iff_toMatrix_mem_lorentzGroup _).mp ?_⟩
  intro p q
  apply neg_injective
  rw [← eta_coordinates, ← eta_coordinates]
  simpa only [boostMap, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    using eta_boost hn hv (coordinates d p) (coordinates d q)

/-- The matrix action of the resulting group element computes the original DDF boost. -/
theorem boostElement_action {n : Space d} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1)
    (p : Lorentz.Vector d) :
    coordinates d (boostElement hn hv • p) = boost n v (coordinates d p) := by
  have h : boostElement hn hv • p = boostMap n v p := by
    rw [smul_eq_mulVec]
    apply ext_of_apply
    exact fun i => congrFun (map_apply_eq_basis_mulVec (boostMap n v) p).symm i
  rw [h]
  exact (coordinates d).apply_symm_apply _

/-- Subluminal boosts preserve and reflect the Physlib future, including the vertex. -/
theorem follows_boost_iff {n : Space d} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1)
    (p q : Lorentz.Vector d) :
    causallyFollows (boostElement hn hv • p) (boostElement hn hv • q) ↔ causallyFollows p q := by
  rw [follows_iff_causalLE, follows_iff_causalLE, boostElement_action, boostElement_action,
    causalLE_iff_eq_or_future, causalLE_iff_eq_or_future, causalFuture_boost_iff hn hv]
  have inv : Function.LeftInverse (boost n (-v)) (boost n v) := boost_inverse hn hv
  exact or_congr inv.injective.eq_iff Iff.rfl

/-! ## Clocks in physical units -/

/-- Insert elapsed time in length units via the chosen speed of light. -/
def clockEvent (c : SpeedOfLight) (t : ℝ) (x : Space d) : Lorentz.Vector d :=
  (coordinates d).symm (c.val * t, x)

/-- The signed interval in time and distance coordinates before setting light speed to one. -/
theorem interval_clockEvent (c : SpeedOfLight) (t s : ℝ) (x y : Space d) :
    minkowskiProduct (clockEvent c s y - clockEvent c t x) (clockEvent c s y - clockEvent c t x) =
      (c.val * (s - t)) ^ 2 - ‖y - x‖ ^ 2 := by
  have h := interval_coordinates (clockEvent c t x) (clockEvent c s y)
  simp only [clockEvent, LinearEquiv.apply_symm_apply, interval, eta_self,
    Prod.fst_sub, Prod.snd_sub] at h
  unfold clockEvent
  linear_combination h

/-- The exact light travel bound in any system with positive light speed. -/
theorem follows_clockEvent_iff (c : SpeedOfLight) (t s : ℝ) (x y : Space d) :
    causallyFollows (clockEvent c t x) (clockEvent c s y) ↔ dist x y / c.val ≤ s - t := by
  rw [follows_iff_causalLE, clockEvent, clockEvent, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, CausalLE, div_le_iff₀ c.pos]
  simp only
  rw [← mul_sub, mul_comm]

/-- In SI units the allowed distance is exactly the elapsed seconds times the defining speed. -/
theorem follows_SI_iff (t s : ℝ) (x y : Space d) :
    causallyFollows (clockEvent (speedOfLight LTMCTUnitChoices.SI) t x)
      (clockEvent (speedOfLight LTMCTUnitChoices.SI) s y) ↔ dist x y ≤ 299792458 * (s - t) := by
  rw [follows_clockEvent_iff, div_le_iff₀ (SpeedOfLight.val_pos _), speedOfLight_in_SI]
  change (dist x y ≤ (s - t) * 299792458) ↔ _
  rw [mul_comm]

/-! ## Causal paths and finite provenance graphs -/

/-- A directed edge is a causal influence between distinct events. -/
def StrictStep (p q : Lorentz.Vector d) : Prop := causallyFollows p q ∧ p ≠ q

/-- Transitivity gives a single physical step with the endpoints of any positive path. -/
theorem strictPath_iff (p q : Lorentz.Vector d) :
    TransGen StrictStep p q ↔ CausalFuture (coordinates d p) (coordinates d q) := by
  constructor
  · intro path
    induction path with
    | single h => exact (strictFollows_iff_causalFuture ..).mp h
    | tail _ h ih => exact causalFuture_trans ih ((strictFollows_iff_causalFuture ..).mp h)
  · intro h
    exact .single ((strictFollows_iff_causalFuture ..).mpr h)

/-- Coordinate time supplies the clock for DDF's positive-path rank theorem on the continuum. -/
theorem time_lt_of_strictPath {p q : Lorentz.Vector d} (h : TransGen StrictStep p q) :
    p.timeComponent < q.timeComponent :=
  rank_lt_of_transGen timeComponent (fun a b hab => ((strictFollows_iff_causalFuture a b).mp hab).1) h

theorem no_closed_strictPath (p : Lorentz.Vector d) : ¬ TransGen StrictStep p p :=
  fun h => lt_irrefl _ (time_lt_of_strictPath h)

/-- Each finite set of events inherits every strict causal edge between its members.
The rank counts sampled events at strictly earlier times, including spacelike ones. -/
def sampleDAG (s : Finset (Lorentz.Vector d)) : RankedDAG {p // p ∈ s} where
  edges p q := StrictStep p.1 q.1
  rank p := (s.filter fun r => r.timeComponent < p.1.timeComponent).card
  rank_lt p q h := by
    have ht := ((strictFollows_iff_causalFuture ..).mp h).1
    change p.1.timeComponent < q.1.timeComponent at ht
    apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset (Finset.monotone_filter_right s
      (fun _ _ hr => lt_trans hr ht))).mpr
    exact ⟨p.1, Finset.mem_filter.mpr ⟨p.2, ht⟩, by simp⟩

/-- Finite sampling preserves the exact cone restricted to its vertices. -/
theorem sample_reach_iff (s : Finset (Lorentz.Vector d)) (p q : {r // r ∈ s}) :
    (sampleDAG s).Reach p q ↔ causallyFollows p.1 q.1 := by
  constructor
  · intro path
    rw [follows_iff_causalLE]
    induction path with
    | refl => simp [CausalLE]
    | tail _ h ih => exact ih.trans ((follows_iff_causalLE ..).mp h.1)
  · intro h
    by_cases eq : p = q
    · subst q
      exact .refl
    · exact .single ⟨h, fun same => eq (Subtype.ext same)⟩

/-- Exactly the events in the future cone can receive a record by causal copying. -/
theorem sample_delivery_iff (s : Finset (Lorentz.Vector d)) [DecidableEq {p // p ∈ s}]
    {Record : Type*} (store : {p // p ∈ s} → Record) (p q : {r // r ∈ s}) :
    (∃ final, DataLineage.Propagation (sampleDAG s) p store q final) ↔ causallyFollows p.1 q.1 :=
  (DataLineage.propagation_iff_reachable _ _ _ _).trans (sample_reach_iff s p q)

/-- Every changed record along one delivery lies in the causal diamond of its endpoints. -/
theorem changed_mem_diamond (s : Finset (Lorentz.Vector d)) [DecidableEq {p // p ∈ s}]
    {Record : Type*} {initial final : {p // p ∈ s} → Record} {p q : {r // r ∈ s}}
    (delivery : DataLineage.Propagation (sampleDAG s) p initial q final) (r : {a // a ∈ s})
    (changed : final r ≠ initial r) : r.1 ∈ Lorentz.Vector.causalDiamond p.1 q.1 := by
  constructor
  · exact (sample_reach_iff s p r).mp (by
      by_contra outside
      exact changed (delivery.agrees_outside r outside))
  · exact (sample_reach_iff s r q).mp (by
      by_contra outside
      exact changed (delivery.agrees_unless_reaches_last r outside))

end

#ddf_audit_axioms

end DDF.Groundings.PhyslibRelativityCausalityBridge
