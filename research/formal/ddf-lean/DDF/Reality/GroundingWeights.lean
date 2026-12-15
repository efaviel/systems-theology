import DDF.Reality.GroundingIncidence
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# What finite probability records recover at infinite degree

With a summable weight on the intermediate causes, the mass of every
complete response profile is determined by all finite positive intersections.
The event type need not be countable. Equal profiles contribute their combined
weight. For distinct profiles with strictly positive real weights, even the
underlying incidence order is determined.
-/

set_option autoImplicit false
namespace DDF.Reality.GroundingIncidence.Weighted

open Finset Filter
open scoped Classical Topology
noncomputable section

variable {I V W A : Type} [NormedAddCommGroup A] [CompleteSpace A]

def mass (w : V → A) (D : V → Prop) : A := ∑' v, if D v then w v else 0

def accepts (p : V → I → Prop) (U B : Finset I) (x : V) :=
  (∀ i ∈ U, p x i) ∧ ∀ i ∈ B, ¬p x i

def sample (p : V → I → Prop) (w : V → A) (U : Finset I) :=
  mass w fun x => ∀ i ∈ U, p x i

private theorem restricted (w : V → A) (hw : Summable (fun x => ‖w x‖)) (D : V → Prop) :
    Summable (fun x => if D x then w x else 0) := by
  apply hw.of_norm_bounded
  intro x
  split <;> simp

private theorem partition (p : V → I → Prop) (w : V → A)
    (hw : Summable (fun x => ‖w x‖)) (U B : Finset I) (i : I) :
    mass w (accepts p (insert i U) B) + mass w (accepts p U (insert i B)) =
      mass w (accepts p U B) := by
  unfold mass
  rw [← (restricted w hw _).tsum_add (restricted w hw _)]
  apply tsum_congr
  intro x
  by_cases e : p x i
  · have eq : accepts p (insert i U) B x = accepts p U B x := by simp [accepts,e]
    have no : ¬accepts p U (insert i B) x := fun h => h.2 i (mem_insert_self _ _) e
    simp only [ite_eq_right no, add_zero]
    by_cases hx : accepts p U B x
    · exact (ite_eq_left (eq.symm ▸ hx)).trans (ite_eq_left hx).symm
    · have hy : ¬ accepts p (insert i U) B x := eq.symm ▸ hx
      exact (ite_eq_right hy).trans (ite_eq_right hx).symm
  · have eq : accepts p U (insert i B) x = accepts p U B x := by simp [accepts,e]
    have no : ¬accepts p (insert i U) B x := fun h => e (h.1 i (mem_insert_self _ _))
    simp only [ite_eq_right no, zero_add]
    by_cases hx : accepts p U B x
    · exact (ite_eq_left (eq.symm ▸ hx)).trans (ite_eq_left hx).symm
    · have hy : ¬ accepts p U (insert i B) x := eq.symm ▸ hx
      exact (ite_eq_right hy).trans (ite_eq_right hx).symm

theorem mixed (p : V → I → Prop) (q : W → I → Prop) (w : V → A) (z : W → A)
    (hw : Summable (fun x => ‖w x‖)) (hz : Summable (fun x => ‖z x‖))
    (h : ∀ U, sample p w U = sample q z U) (B : Finset I) :
    ∀ U, mass w (accepts p U B) = mass z (accepts q U B) := by
  induction B using Finset.induction_on with
  | empty =>
    intro U
    have base {D : Type} (r : D → I → Prop) :
        accepts r U ∅ = (fun x => ∀ i ∈ U, r x i) := by
      ext x
      simp [accepts]
    rw [base, base]
    exact h U
  | @insert i B _ ih =>
    intro U
    have e := partition p w hw U B i
    rw [ih, ih] at e
    exact add_left_cancel (e.trans (partition q z hz U B i).symm)

private def agrees (p : V → I → Prop) (a : I → Prop) (T : Finset I) (x : V) :=
  ∀ i ∈ T, p x i ↔ a i

private theorem limit (p : V → I → Prop) (w : V → A)
    (hw : Summable (fun x => ‖w x‖)) (a : I → Prop) :
    Tendsto (fun T => mass w (agrees p a T)) atTop (𝓝 (mass w fun v => p v = a)) := by
  apply tendsto_tsum_of_dominated_convergence (f := fun T v =>
    if agrees p a T v then w v else 0) (g := fun v =>
    if p v = a then w v else 0) hw
  · intro v
    by_cases e : p v = a
    · simp [agrees,e]
    · obtain ⟨i,hi⟩ : ∃ i, ¬(p v i ↔ a i) := by
        by_contra! hh
        exact e (funext fun i => propext (hh i))
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ({i} : Finset I)] with T hT
      have he : ¬agrees p a T v := fun he => hi (he i (hT (mem_singleton_self i)))
      simp [e,he]
  · exact Eventually.of_forall fun _ _ => by split <;> simp

private theorem test (p : V → I → Prop) (a : I → Prop) (T : Finset I) :
    agrees p a T = accepts p (T.filter a) (T.filter fun i => ¬a i) := by
  ext x
  simp only [agrees, accepts, mem_filter]
  grind

/-- Passage from all finite panels to the exact mass of a possibly
infinite response word, by dominated convergence over finite subsets. -/
theorem full_mass (p : V → I → Prop) (q : W → I → Prop) (w : V → A) (z : W → A)
    (hw : Summable (fun x => ‖w x‖)) (hz : Summable (fun x => ‖z x‖))
    (h : ∀ U, sample p w U = sample q z U) (a : I → Prop) :
    (mass w fun v => p v = a) = mass z fun v => q v = a := by
  have ht : (fun T => mass w (agrees p a T)) = fun T => mass z (agrees q a T) := by
    funext T
    rw [test, test]
    exact mixed p q w z hw hz h _ _
  have e := limit p w hw a
  rw [ht] at e
  exact tendsto_nhds_unique e (limit q z hz a)

private theorem active (p : V → I → Prop) (w : V → ℝ) (hw : Summable (fun x => ‖w x‖))
    (pw : ∀ x, 0 < w x) (a : I → Prop) :
    a ∈ Set.range p ↔ 0 < mass w (fun v => p v = a) := by
  constructor
  · rintro ⟨x,rfl⟩
    have h := restricted w hw (fun v => p v = p x)
    have le := h.le_tsum x (fun i _ => by split; exact (pw i).le; exact le_rfl)
    exact lt_of_lt_of_le (by simpa using pw x) le
  · intro h
    by_contra ne
    have h0 : ∀ v, p v ≠ a := fun v e => ne ⟨v,e⟩
    simp [mass, h0] at h

theorem weighted_reconstruction (G : Incidence V I) (H : Incidence W I)
    (w : V → ℝ) (z : W → ℝ) (hw : Summable (fun x => ‖w x‖))
    (hz : Summable (fun x => ‖z x‖)) (pw : ∀ x, 0 < w x) (pz : ∀ x, 0 < z x)
    (dg : Function.Injective G.onEdge) (dh : Function.Injective H.onEdge)
    (h : ∀ U, sample G.onEdge w U = sample H.onEdge z U) :
    SameOrder G H := by
  have e : Set.range G.onEdge = Set.range H.onEdge := by
    ext a
    rw [active _ _ hw pw, active _ _ hz pz, full_mass _ _ _ _ hw hz h]
  let f := (Equiv.ofInjective G.onEdge dg).trans (Set.equivOfEq e)
  let g := Equiv.ofInjective H.onEdge dh
  apply (recovery G H).mpr
  refine ⟨f.trans g.symm, Equiv.refl I, ?_⟩
  intro x j
  have eq : H.onEdge (g.symm (f x)) = G.onEdge x :=
    congrArg Subtype.val (g.apply_symm_apply (f x))
  change G.onEdge x j ↔ H.onEdge (g.symm (f x)) j
  rw [eq]

end
end DDF.Reality.GroundingIncidence.Weighted
