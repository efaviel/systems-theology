import DDF.Kernel.TextLogic.Validation
import DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery
import DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor
import DDF.FrontierDiscovery.CurriculumOrderingAndPrematureAutonomy
import DDF.Theology.NewCreationResurrectionAndContinuity

/-! A joint finding retains both the textual conditions and the entire type
of the mathematical result. In particular a mathematical result alone
cannot discharge any interpretive switch. -/
namespace DDF.Kernel.TextLogicBridge
open TextLogic.Overlay
open DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery
open DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor
open DDF.FrontierDiscovery.CurriculumOrderingAndPrematureAutonomy
open Filter Topology Set

def TextHolds (c : Certified) (g : Bits) := Entails c.p.model.sem g ()

def Joint (c : Certified) (P : Prop) (g : Bits) :=
  (∃ w, Fits c.p.model.sem g w) ∧ ∀ w, Fits c.p.model.sem g w → c.p.model.sem.holds () w ∧ P

/-- The exact mathematical result may be carried through all and only the
textual supports. A deletion witness still refutes the joint claim. -/
def Coupled (c : Certified) (P : Prop) :=
  (∀ g, Joint c P g ↔ checkEntails c.p.model g () = true) ∧
  (∀ g w, findCounterexample c.p.model g () = some w →
    Fits c.p.model.sem g w ∧ ¬ Joint c P g)

theorem transport (c : Certified) {P : Prop} (h : P) : Coupled c P := by
  constructor
  · intro g
    rw [checkEntails_iff]
    exact ⟨fun v => ⟨v.1, fun w hw => (v.2 w hw).1⟩,
      fun v => ⟨v.1, fun w hw => ⟨v.2 w hw,h⟩⟩⟩
  · intro g w e
    obtain ⟨hw,hf⟩ := findCounterexample_sound _ _ _ e
    exact ⟨hw,fun j => hf (j.2 w hw).1⟩

theorem garden_raw : TextHolds garden_boundary [] ∧ TextHolds garden_tasks [] ∧
    TextHolds recognition [] ∧ TextHolds adam_christ [] := by
  unfold TextHolds
  simp only [← checkEntails_iff]
  decide

theorem stable_of_certificate (c : Certified) (h : c.invariant = true) :
    ProfileInvariant c.p c.gs :=
  (profileInvariant_iff ..).mp (c.stable.trans h)

theorem paul_independent :
    ProfileInvariant adam_christ.p adam_christ.gs ∧
    ∀ switches : List String,
      TextHolds adam_christ ((Experiment.mk adam_christ.tags adam_christ.p).project switches) := by
  refine ⟨stable_of_certificate _ rfl, fun _ => ?_⟩
  exact garden_raw.2.2.2

/-- Project directly out of the checked answer, including the falsifying
world for every deletion. -/
def Frontier (c : Certified) (supports hits : List Bits) (ds : List Removal) : Prop :=
  ((solve c.p c.gs).map fun r => (r.1,r.2.1,r.2.2.2.1)) = some (supports,hits,ds)

theorem question_frontier :
    serpent_question.tags = ["W1","W2","S1","S2","S0"] ∧
    Frontier serpent_question [[3],[0,1,2]] [[2,3],[1,3],[0,3]]
      [([3],3,some []),([0,1,2],0,some [1,2]),([0,1,2],1,some [0,2]),([0,1,2],2,some [0,1])] := by
  refine ⟨rfl,?_⟩
  unfold Frontier
  rw [serpent_question.checked]
  rfl

theorem restoration_frontier :
    TextHolds two_openings [] ∧ TextHolds shared_phrase [] ∧
    Frontier lexical_link [[0]] [[0]] [([0],0,some [])] ∧
    Frontier emmaus_echo [[0,1]] [[1],[0]] [([0,1],0,some [1]),([0,1],1,some [0])] ∧
    restoration.tags = ["E","A","B"] ∧
    Frontier restoration [[0,1,2]] [[2],[1],[0]]
      [([0,1,2],0,some [1,2]),([0,1,2],1,some [0,2]),([0,1,2],2,some [0,1])] := by
  unfold Frontier TextHolds
  rw [lexical_link.checked, emmaus_echo.checked, restoration.checked]
  simp only [← checkEntails_iff]
  exact ⟨by decide,by decide,rfl,rfl,rfl,rfl⟩

theorem wilderness_frontier :
    wilderness_typology.tags = ["T"] ∧ Frontier wilderness_typology [[0]] [[0]] [([0],0,some [])] ∧
    [citation_D8,citation_D13,citation_D16,citation_P11,citation_P12].all (fun c =>
      decide (c.tags ≠ ["T"]) && checkEntails c.p.model [0] ()) = true := by
  refine ⟨rfl,?_,by decide⟩
  unfold Frontier
  rw [wilderness_typology.checked]
  rfl

/-- K.HIS.046. The status of the ink is invariant under a choice of
completion. A compatible but uncertain decision needs competing completions. -/
theorem witness_boundary (w : TextLogic.WitnessSpan) (hw : w.isExtant = true)
    {α : Type*} (C : Set α) (P : α → Prop) (hne : C.Nonempty) :
    w.requiresReconstruction = false ∧
    ((∃ c ∈ C, P c) ∧ ¬ (∀ c ∈ C, P c) ↔ (∃ c ∈ C, P c) ∧ ∃ c ∈ C, ¬ P c) :=
  ⟨TextLogic.extant_not_reconstructed w hw, (incomplete_witness_certain_vs_compatible C P hne).2⟩

/-- K.HNG.049. Even adjoining eventual recovery to the Pauline textual
control does not force a uniform lower bound on all recovery hazards. -/
theorem paul_no_uniform_rate :
    ∃ q : ℕ → ℝ, TextHolds adam_christ [] ∧ (∀ k, q k ∈ Icc (0 : ℝ) 1) ∧
      Tendsto (survival q) atTop (𝓝 0) ∧ ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ k, δ ≤ 1 - q k :=
  ⟨telescoping,garden_raw.2.2.2,almost_sure_recovery_without_uniform_hazard⟩

/-- K.FIN.020. Gain is an explicit mathematical hypothesis. The restorative
interpretation remains independently defeasible. -/
theorem renewal_iff (s : DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery.Agent)
    (x gain : ℝ) (hg : gain ∈ Ioc (0 : ℝ) 1) (g : Bits) :
    Joint restoration ((∀ n, SameBearer (renew s x gain n) s) ∧
      Tendsto (fun n => (renew s x gain n).x) atTop (𝓝 x)) g ↔
      checkEntails restoration.p.model g () = true :=
  (transport restoration (same_bearer_renewal_converges s x hg)).1 g

theorem formation_and_order :
    Coupled garden_boundary (type_of% capability_alignment_separation_family) ∧
    Coupled divided_vocation (type_of% canonical_corrupt_basin_and_recovery_witness) ∧
    Coupled garden_tasks (type_of% (@constant_cue_phase_classification.{0})) ∧
    Coupled divided_vocation (type_of% (@canonical_zero_cue_without_shock_enters_corrupt_basin.{0})) ∧
    Coupled serpent_question (type_of% (@threshold_limit_need_not_be_fixed_point.{0})) ∧
    Coupled garden_tasks (type_of% unique_curriculum_extremizers) ∧
    Coupled garden_tasks (type_of% curriculum_l1_order_classification) ∧
    Coupled restoration (type_of% (@plasticity_decay_trap)) :=
  ⟨transport _ capability_alignment_separation_family,
   transport _ canonical_corrupt_basin_and_recovery_witness,
   transport _ (@constant_cue_phase_classification.{0}),
   transport _ (@canonical_zero_cue_without_shock_enters_corrupt_basin.{0}),
   transport _ (@threshold_limit_need_not_be_fixed_point.{0}),
   transport _ unique_curriculum_extremizers,transport _ curriculum_l1_order_classification,
   transport _ (@plasticity_decay_trap)⟩

theorem continuity_and_observation :
    Coupled restoration (type_of% DDF.Theology.NewCreationResurrectionAndContinuity.Witness.restored_victim_and_fresh_copy) ∧
    Coupled recognition (type_of% selective_observation_sharp_identified_interval) ∧
    Coupled recognition (type_of% minimax_absolute_error_eq_half_missing_mass) :=
  ⟨transport _ DDF.Theology.NewCreationResurrectionAndContinuity.Witness.restored_victim_and_fresh_copy,
   transport _ selective_observation_sharp_identified_interval,
   transport _ minimax_absolute_error_eq_half_missing_mass⟩

/-- K.MAT.105. Both the interpretive premise and the linear feasibility
condition are necessary and jointly sufficient for this conditional model. -/
theorem repair_iff {V W U : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]
    (A : V →ₗ[ℝ] W) (B : V →ₗ[ℝ] U) (w : V) (b : U) (g : Bits) :
    Joint restoration (∃ Δ, A (w + Δ) = A w ∧ B (w + Δ) = b) g ↔
      TextHolds restoration g ∧ b - B w ∈ Submodule.map B (LinearMap.ker A) := by
  rw [preserving_repair_exists_iff_mem_image_kernel]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h.1
    exact ⟨⟨h.1, fun y hy => (h.2 y hy).1⟩,(h.2 x hx).2⟩
  · rintro ⟨t,m⟩
    exact ⟨t.1,fun y hy => ⟨t.2 y hy,m⟩⟩

end DDF.Kernel.TextLogicBridge
