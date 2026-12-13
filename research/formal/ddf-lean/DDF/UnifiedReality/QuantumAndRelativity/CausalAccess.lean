/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.UnifiedReality.QuantumAndRelativity.ThreePlusOneRelativityAndHorizons
import Lean.Util.CollectAxioms

/-!
# Recipient Access, Signal Speed, and the Boundary of Frame Locality

Events are in flat spacetime with `c = 1`. Selection of a recipient, transmission
of a new bit, and the observable waiting time are separate operations. The
counterexample near a null event uses unrestricted histories of point events.
It specifies no device realizing a limit operation or supernatural mechanism.

## For Mathematical & Formal-Methods Researchers
In flat 3+1D Minkowski spacetime (`c = 1`), this module separates three distinct
operational predicates: recipient addressing (`addressed`, `selective_access`),
causal bit relay (`relay_bound`, `possible_relay_iff`, `gated_local`,
`universal_gate_test`), and finite-positive observable waiting times
(`FinitePositive`, `dependence_iff_influences`, `positive_locality_iff`,
`FitsDelay`, `fitsDelay_iff`, `lightlike_rigidity`, `unspecified_distance`).
Key exact results: (1) causal relay between separated events obeys sharp
light-cone bounds (`possible_relay_iff`), and `lightlike_rigidity` characterizes
the null boundary; (2) under `FinitePositive` histories, influence dependence
coincides cleanly with causal locality (`positive_locality_iff`), whereas
dropping finiteness near a null limit produces an explicit boundary
counterexample (`disputed_witness`) demonstrating the exact sharpness of the
frame-locality hypothesis.

## For Systems Theologians & Biblical Scholars
Within **systems theology**, this module
clarifies how finite relativistic signal speed (`c = 1`) interacts with
providential addressing, petition, and observable waiting times. Creaturely
communication and physical causal relays strictly honor Minkowski light-cone
geometry, yet selecting a concrete recipient, transmitting a new physical bit,
and observing a waiting delay are distinct structural concepts that should never
be muddled in discussions of prayer or providence. Showing precisely where
frame locality holds and where idealized point-event limits break down keeps
theological claims disciplined by exact relativistic geometry.

### Scriptural Resonances
> Note: Scriptural references below identify structural and theological resonances
> with the formal invariants proved in this module; Lean verifies mathematical
> consequences of explicit axioms and does not derive biblical exegesis from ZFC.

- **Ecclesiastes 3:15** (*"That which is, already has been; that which is to be,
  already has been"*): Resonates with the global spacetime viewpoint over
  complete histories contrasted against finite light-cone waiting delays
  (`FitsDelay`, `bounded_delay_iff`).
- **Isaiah 55:8-9** (*"For my thoughts are not your thoughts, neither are your
  ways my ways"*): Resonates with the sharp formal distinction between finite
  local relay bounds (`relay_bound`, `c = 1`) and global recipient addressing
  across complete spacetime histories.
- **Psalm 139:1-12** (*"Where shall I go from your Spirit? Or where shall I flee
  from your presence?"*): Resonates with the contrast between bounded light-cone
  access for local finite observers (`possible_relay_iff`) and non-local
  providential awareness across the whole spacetime manifold.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.CausalAccess

open DDF.UnifiedReality.QuantumAndRelativity.ThreePlusOneRelativityAndHorizons
open DDF.Physics.SpacetimeCausalityAndRelativity

noncomputable section

section Signals
variable {I : Type*}

/-- A local event can be made accessible to a specified set of recipients. -/
def addressed (eligible : I → Prop) (i : I) : Plan31 :=
  fun H e => eligible i ∧ petitionPlan31 CausalFuture31 H e

/-- Arbitrary recipient selection is compatible with the same causal cone.
'Influences' means sensitivity to a change of just one petition. -/
theorem selective_access (eligible : I → Prop) (i : I) :
    Covariant31 (addressed eligible i) ∧
    (∀ f, SequentialIn31 f (addressed eligible i)) ∧
    ∀ p e, Influences31 (addressed eligible i) p e ↔ eligible i ∧ CausalFuture31 p e := by
  obtain ⟨cov,seq,edge⟩ := light_cone_3d_exact
  refine ⟨fun f H e => and_congr_right fun _ => cov f H e,
    fun f H K e same => and_congr_right fun _ => seq f H K e same, ?_⟩
  intro p e
  constructor
  · rintro ⟨H,K,agree,⟨yes,hit⟩,miss⟩
    exact ⟨yes, (edge p e).mp ⟨H,K,agree,hit,fun h => miss ⟨yes,h⟩⟩⟩
  · rintro ⟨yes,inside⟩
    obtain ⟨H,K,agree,hit,miss⟩ := (edge p e).mpr inside
    exact ⟨H,K,agree,⟨yes,hit⟩,fun h => miss h.2⟩

/-- A finite chain of localized relays, each sequential in every inertial
frame, cannot convey a counterfactual influence outside the source's cone.
There is no bound here on a process without spacetime endpoints. -/
theorem relay_bound (P : I → Plan31) (seq : ∀ i f, SequentialIn31 f (P i))
    {p e : Event31}
    (path : Relation.TransGen (fun a b => ∃ i, Influences31 (P i) a b) p e) :
    p.1 < e.1 ∧ ‖e.2 - p.2‖ ≤ e.1 - p.1 := by
  have step : ∀ a b, (∃ i, Influences31 (P i) a b) → CausalFuture31 a b := by
    rintro a b ⟨i,H,K,agree,yes,no⟩
    apply (earlier_in_every_3d_frame_iff_causal a b).mp
    intro f
    by_contra h
    exact no ((seq i f H K b (fun q hq => agree q (fun hw => h (hw ▸ hq)))).mp yes)
  apply (causalFuture31_iff p e).mp
  induction path with
  | single h => exact step _ _ h
  | tail _ h ih => exact DDF.Physics.SpacetimeCausalityAndRelativity.causalFuture_trans ih (step _ _ h)


/-- The necessary bound is sharp in this class of *possible* relays. -/
theorem possible_relay_iff (p e : Event31) :
    (∃ P : Plan31, (∀ f, SequentialIn31 f P) ∧ Influences31 P p e) ↔
      CausalFuture31 p e := by
  constructor
  · rintro ⟨P, seq, hit⟩
    exact (causalFuture31_iff p e).mpr
      (relay_bound (fun _ : Unit => P) (fun _ => seq) (.single ⟨(), hit⟩))
  · intro h
    exact ⟨_, light_cone_3d_exact.2.1, (light_cone_3d_exact.2.2 p e).mpr h⟩

/-- A time-dependent opening of access must itself be checked for locality. -/
theorem gated_local {P gate : Plan31}
    (hp : DependsOn31 CausalFuture31 P) (hg : DependsOn31 CausalFuture31 gate) :
    DependsOn31 CausalFuture31 (fun H e => P H e ∧ gate H e) :=
  fun H K e h => and_congr (hp H K e h) (hg H K e h)

/-- A permanent beacon exposes any nonlocal dependence of the gate itself. -/
theorem universal_gate_test (gate : Plan31) :
    (∀ P : Plan31, DependsOn31 CausalFuture31 P →
      DependsOn31 CausalFuture31 (fun H e => P H e ∧ gate H e)) ↔
    DependsOn31 CausalFuture31 gate := by
  constructor
  · intro h
    simpa using h (fun _ _ => True) (fun _ _ _ _ => Iff.rfl)
  · exact fun hg _ hp => gated_local hp hg

end Signals

/-- It suffices to be able to certify a *positive* answer using finitely
many coordinates. Negative answers can require an infinite search. -/
def FinitePositive (P : Plan31) : Prop :=
  ∀ H e, P H e → ∃ s : Finset Event31,
    ∀ K, (∀ p ∈ s, p ∈ H ↔ p ∈ K) → P K e

theorem finite_positive_of_finite {P : Plan31} (h : FinitelyObserved31 P) :
    FinitePositive P := by
  intro H e yes
  obtain ⟨s, cert⟩ := h H e
  exact ⟨s, fun K a => (cert K a).mp yes⟩

theorem petition_finite_positive (r : Event31 → Event31 → Prop) :
    FinitePositive (petitionPlan31 r) := by
  classical
  rintro H e ⟨p, hp, hpe⟩
  exact ⟨{p}, fun K a => ⟨p, (a p (by simp)).mp hp, hpe⟩⟩

/-- Every disagreement about an answer has a single influential coordinate
among the disputed inputs. The witness context may be a hybrid history. -/
theorem disputed_witness {P : Plan31} (fin : FinitePositive P)
    {H K : Set Event31} {e : Event31} (yes : P H e) (no : ¬ P K e) :
    ∃ p, ¬ (p ∈ H ↔ p ∈ K) ∧ Influences31 P p e := by
  classical
  by_contra bad
  let mix (s : Finset Event31) : Set Event31 := {q | if q ∈ s then q ∈ H else q ∈ K}
  have none (s : Finset Event31) : ¬ P (mix s) e := by
    induction s using Finset.induction_on with
    | empty => simpa [mix] using no
    | @insert p s _ ih =>
      intro hit
      have same : ∀ q, q ≠ p → (q ∈ mix (insert p s) ↔ q ∈ mix s) := by
        intro q ne
        simp [mix, ne]
      by_cases eq : p ∈ H ↔ p ∈ K
      · have equal : mix (insert p s) = mix s := by
          ext q
          by_cases hq : q = p
          · subst q
            simp [mix, eq]
          · exact same q hq
        exact ih (equal ▸ hit)
      · exact bad ⟨p, eq, _, _, same, hit, ih⟩
  obtain ⟨s, cert⟩ := fin H e yes
  exact none s (cert _ (fun p hp => by simp [mix, hp]))

/-- One-sided certificates suffice even for an arbitrary causal relation. -/
theorem dependence_iff_influences {P : Plan31} (fin : FinitePositive P)
    (r : Event31 → Event31 → Prop) :
    DependsOn31 r P ↔ ∀ p e, Influences31 P p e → r p e := by
  constructor
  · rintro localRule p e ⟨H, K, agree, hit, miss⟩
    by_contra outside
    exact miss ((localRule H K e (fun q h => agree q (fun eq => outside (eq ▸ h)))).mp hit)
  · intro bound
    have oneWay : ∀ H K e, (∀ p, r p e → (p ∈ H ↔ p ∈ K)) → P H e → P K e := by
      intro H K e agree yes
      by_contra no
      obtain ⟨p, diff, hit⟩ := disputed_witness fin yes no
      exact diff (agree p (bound p e hit))
    exact fun H K e agree =>
      ⟨oneWay H K e agree, oneWay K H e (fun p h => (agree p h).symm)⟩

theorem positive_locality_iff {P : Plan31} (fin : FinitePositive P) :
    (∀ f, SequentialIn31 f P) ↔ DependsOn31 CausalFuture31 P := by
  rw [dependence_iff_influences fin]
  constructor
  · exact fun seq p e hit => (possible_relay_iff p e).mp ⟨P, seq, hit⟩
  · intro h f
    exact (dependence_iff_influences fin _).mpr fun p e hit =>
      (earlier_in_every_3d_frame_iff_causal p e).mpr (h p e hit) f

/-! ## An infinite-history stress test -/

/-- A limit point on the past null boundary counts even if there is no
event there. An actual event is also a member of its history's closure. -/
def limitReply : Plan31 := fun H e => ∃ p ∈ closure H, CausalFuture31 p e

theorem limitReply_closed {H : Set Event31} (closed : IsClosed H) (e : Event31) :
    limitReply H e ↔ petitionPlan31 CausalFuture31 H e := by
  simp only [limitReply, closed.closure_eq, petitionPlan31]

theorem limitReply_sequential (f : Frame31) : SequentialIn31 f limitReply := by
  intro H K e agree
  let U := {p : Event31 | Earlier31 f p e}
  have op : IsOpen U :=
    isOpen_lt (continuous_fst.comp (coordinates31 f).continuous_of_finiteDimensional)
      continuous_const
  have equal : U ∩ H = U ∩ K := by
    ext q
    exact and_congr_right (fun h => agree q h)
  have cut (A : Set Event31) : limitReply A e ↔ limitReply (U ∩ A) e := by
    constructor
    · rintro ⟨p, hp, he⟩
      exact ⟨p, op.inter_closure ⟨(earlier_in_every_3d_frame_iff_causal p e).mpr he f, hp⟩, he⟩
    · rintro ⟨p, hp, he⟩
      exact ⟨p, closure_mono Set.inter_subset_right hp, he⟩
  rw [cut H, cut K, equal]

theorem limitReply_covariant : Covariant31 limitReply := by
  intro f H e
  let rev := boost f.val.1 (-f.val.2)
  have back : ∀ p, rev (coordinates31 f p) = p := boost_inverse f.property.1 f.property.2
  constructor
  · rintro ⟨p, hp, future⟩
    have sub : rev '' (coordinates31 f '' H) ⊆ H := by
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact (back q).symm ▸ hq
    have mem := image_closure_subset_closure_image rev.continuous_of_finiteDimensional
      (Set.mem_image_of_mem rev hp)
    refine ⟨rev p, closure_mono sub mem, ?_⟩
    have edge : CausalFuture31 (rev p) (rev (coordinates31 f e)) :=
      boost_preserves_future f.property.1 (v := -f.val.2) (by simpa using f.property.2) future
    rwa [back] at edge
  · rintro ⟨p, hp, future⟩
    exact ⟨coordinates31 f p, image_closure_subset_closure_image
      (coordinates31 f).continuous_of_finiteDimensional (Set.mem_image_of_mem _ hp),
      boost_preserves_future f.property.1 f.property.2 future⟩

/-- Fix distance one. Source times strictly after -1 and before 0 are
spacelike to the origin and converge to an absent null source. -/
def approaching : Set Event31 :=
  (fun t : ℝ => (t, rest31.val.1)) '' Set.Ioo (-1) 0

theorem approaching_spacelike (p : Event31) (hp : p ∈ approaching) :
    Spacelike p := by
  obtain ⟨t, ⟨lo, hi⟩, rfl⟩ := hp
  rw [Spacelike, eta_self]
  change 0 < ‖rest31.val.1‖ ^ 2 - t ^ 2
  rw [rest31.property.1]
  nlinarith

theorem limitReply_failure : ¬ DependsOn31 CausalFuture31 limitReply := by
  have edge : CausalFuture31 (-1, rest31.val.1) 0 := by
    rw [causalFuture31_iff]
    simp [rest31.property.1]
  have hit : limitReply approaching 0 := by
    have h : (-1 : ℝ) ∈ closure (Set.Ioo (-1 : ℝ) 0) := by
      rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0)]
      norm_num
    exact ⟨_, image_closure_subset_closure_image
      (show Continuous (fun t : ℝ => (t, rest31.val.1)) by fun_prop)
      (Set.mem_image_of_mem _ h), edge⟩
  intro loc
  have impossible : limitReply ∅ 0 := by
    apply (loc approaching ∅ 0 ?_).mp hit
    rintro p ep
    simp only [Set.notMem_empty, iff_false]
    rintro ⟨t, ⟨lo, _⟩, rfl⟩
    have := ((causalFuture31_iff _ _).mp ep).2
    simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, norm_neg, rest31.property.1] at this
    linarith
  simp [limitReply] at impossible

/-- The ordinary rule and the limit rule have exactly the same single-event
influence relation and agree on every finite input history. -/
theorem finite_tests_blind :
    (∀ H : Set Event31, H.Finite → ∀ e, limitReply H e ↔ petitionPlan31 CausalFuture31 H e) ∧
    (∀ p e, Influences31 limitReply p e ↔ Influences31 (petitionPlan31 CausalFuture31) p e) ∧
    limitReply ≠ petitionPlan31 CausalFuture31 := by
  refine ⟨fun _ h => limitReply_closed h.isClosed, ?_, ?_⟩
  · intro p e
    rw [light_cone_3d_exact.2.2]
    constructor
    · exact fun hit => (possible_relay_iff p e).mp ⟨_, limitReply_sequential, hit⟩
    · intro edge
      refine ⟨{p}, ∅, fun q h => by simp [h], ⟨p, subset_closure (by simp), edge⟩, ?_⟩
      simp [limitReply]
  · intro eq
    apply limitReply_failure
    rw [eq]
    exact (positive_locality_iff (petition_finite_positive _)).mp light_cone_3d_exact.2.1

/-- Even all singleton interventions miss this failure of setwise locality.
Closed histories eliminate this particular pathology. -/
theorem limit_boundary :
    Covariant31 limitReply ∧ (∀ f, SequentialIn31 f limitReply) ∧
    (∀ p e, Influences31 limitReply p e → CausalFuture31 p e) ∧
    ¬ DependsOn31 CausalFuture31 limitReply ∧ ¬ FinitePositive limitReply :=
  ⟨limitReply_covariant, limitReply_sequential,
    fun p e h => (possible_relay_iff p e).mp ⟨_, limitReply_sequential, h⟩,
    limitReply_failure, fun h => limitReply_failure ((positive_locality_iff h).mp limitReply_sequential)⟩

/-! ## What elapsed time can identify -/

/-- A single clock reading in a fixed frame, with nonnegative spatial
separation and nonnegative waiting time. -/
def FitsDelay (d elapsed speed : ℝ) : Prop :=
  0 ≤ d ∧ 0 < speed ∧ ∃ wait : ℝ, 0 ≤ wait ∧ elapsed = d / speed + wait

theorem fitsDelay_iff {d elapsed v : ℝ} (hv : 0 < v) :
    FitsDelay d elapsed v ↔ 0 ≤ d ∧ d ≤ elapsed * v := by
  rw [← div_le_iff₀ hv]
  constructor
  · rintro ⟨hd, _, w, hw, he⟩
    exact ⟨hd, by linarith⟩
  · rintro ⟨hd, h⟩
    exact ⟨hd, hv, elapsed - d/v, sub_nonneg.mpr h, by ring⟩

theorem bounded_delay_iff {d elapsed : ℝ} (ht : 0 < elapsed) :
    (∃ v, v ≤ 1 ∧ FitsDelay d elapsed v) ↔ 0 ≤ d ∧ d ≤ elapsed := by
  constructor
  · rintro ⟨v, cap, h⟩
    have hf := (fitsDelay_iff h.2.1).mp h
    exact ⟨hf.1, hf.2.trans (by nlinarith)⟩
  · rintro ⟨hd, h⟩
    exact ⟨1, le_rfl, (fitsDelay_iff one_pos).mpr ⟨hd, by simpa using h⟩⟩

/-- Every solution of the delay model has nonnegative distance and nonnegative
elapsed time; negative separations such as `(-1, -1, 1)` are excluded. -/
theorem fitsDelay_nonneg {d elapsed v : ℝ} (h : FitsDelay d elapsed v) :
    0 ≤ d ∧ 0 ≤ elapsed := by
  rcases h with ⟨hd, hv, w, hw, rfl⟩
  exact ⟨hd, add_nonneg (div_nonneg hd hv.le) hw⟩

/-- At a known nonzero separation, a lightlike total time and the speed cap
force both luminal travel and zero waiting. -/
theorem lightlike_rigidity {d v wait : ℝ} (hd : 0 < d) (hv : 0 < v)
    (cap : v ≤ 1) (hw : 0 ≤ wait) (observed : d = d / v + wait) :
    v = 1 ∧ wait = 0 := by
  have h := ((fitsDelay_iff hv).mp (show FitsDelay d d v from ⟨hd.le, hv, wait, hw, observed⟩)).2
  have eq : v = 1 := by nlinarith
  rw [eq, div_one] at observed
  exact ⟨eq, by linarith⟩

/-- With no separation supplied, *every* positive speed fits a positive
delay, even with strictly positive travel time and waiting time. -/
theorem unspecified_distance {elapsed v : ℝ} (ht : 0 < elapsed) (hv : 0 < v) :
    ∃ d w : ℝ, 0 < d ∧ 0 < w ∧ elapsed = d / v + w := by
  refine ⟨elapsed / 2 * v, elapsed / 2, by positivity, by positivity, ?_⟩
  rw [mul_div_cancel_right₀ _ hv.ne']
  ring

end

end DDF.UnifiedReality.QuantumAndRelativity.CausalAccess

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
