/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.UnifiedReality.QuantumAndRelativity.QuantumPersonalRecords
import DDF.UnifiedReality.QuantumAndRelativity.SingletSideInformation
import DDF.Reality.TimeCausationAndPersistence
import Lean.Util.CollectAxioms

/-!
# Personal Continuity, Shared Histories, and the Limits of Selection

This entry point separates three questions. Which bearer continues?
Which personal reports fit one lawful history? Can a personal record
improve predictions of a spin experiment? The common terms are explicit
assumptions, not identifications of theological agents with matrices.

* `DDF.UnifiedReality.QuantumAndRelativity.CausalAccess`: transport, recipient eligibility, and infinite histories.
* `DDF.UnifiedReality.QuantumAndRelativity.QuantumPersonalRecords`: identity labels, distributed records, and reversal.
* `DDF.UnifiedReality.QuantumAndRelativity.SingletSideInformation`: conditional predictions and pure-source rigidity.
* This file: spacetime settings, intersubjective agreement, and the combined tests.

## For Mathematical & Formal-Methods Researchers
This capstone unites three quantum-relativistic no-go and characterization
theorems (`personal_actuality_master`): (1) under spacelike-separated spin
settings (`settings_geometry`, `settings_local`), `no_separate_local_selection`
proves that personal side-records cannot bypass pure-source singlet rigidity to
supply a local hidden-variable selection of spin outcomes; (2) on personal
continuity across transformation, `unique_actual_if_person_continues`,
`support_cannot_supply_identity`, and `one_life_does_not_decide_reversal` prove
that pure statistical support cannot supply personal identity and that single-life
actual continuity leaves quantum reversal protocols structurally independent; and
(3) `binary_coverage_iff` and `personal_history_iff` give exact necessary and
sufficient criteria for when a collection of personal reports fits inside one
shared lawful history. Verified cross-layer transfers (`personalTransfers`)
certify each bridge cleanly under standard Lean axioms.

## For Systems Theologians & Biblical Scholars
Within **systems theology**, this module
protects personal identity and shared public history against two opposite
distortions. Against reductive materialism or statistical functionalism,
`support_cannot_supply_identity` shows that bare probability support or pattern
resemblance cannot manufacture personal continuity of a concrete bearer. Against
speculative "quantum mysticism", `no_separate_local_selection` shows that
personal records do not secretly cheat Bell/singlet statistics or permit private
local worlds detached from one shared lawful history (`personal_history_iff`).

### Scriptural Resonances
> Note: Scriptural references below identify structural and theological resonances
> with the formal invariants proved in this module; Lean verifies mathematical
> consequences of explicit axioms and does not derive biblical exegesis from ZFC.

- **Ecclesiastes 3:15** (*"God seeks what has been driven away"*): Resonates with
  `unique_actual_if_person_continues` and `support_cannot_supply_identity`, where
  the actual continuity of a concrete person is never reducible to anonymous
  statistical support.
- **Malachi 3:16** (*"those who feared the LORD spoke with one another... a book
  of remembrance"*): Resonates with `personal_history_iff`, characterizing exact
  intersubjective coherence of personal testimonies within one shared history.
- **1 Corinthians 15:35-44** (*"to each kind of seed its own body"*): Resonates
  with the formal separation between personal bearer continuity and raw physical
  support across state transitions.
- **Psalm 139:1-12** (*"You know when I sit down and when I rise up"*): Resonates
  with one shared lawful actuality in which concrete personal lives cohere under
  transparent truth without fragmented private realities.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.PersonalActuality

noncomputable section

open DDF.UnifiedReality.QuantumAndRelativity.ThreePlusOneRelativityAndHorizons
open DDF.UnifiedReality.QuantumAndRelativity.QuantumPersonalRecords
open DDF.UnifiedReality.QuantumAndRelativity.CausalAccess
open DDF.UnifiedReality.QuantumAndRelativity.SingletSideInformation
open DDF.UnifiedReality.CrossLayerSpine.OntologyToPhysics
open DDF.Reality.TypedBridgeConstitution

section TwoObservers
open DDF.Physics.SpacetimeCausalityAndRelativity (causalFuture_space)
open MeasureTheory

/-- The settings are chosen at the detector locations at t = 1/2.
The detectors are read at t = 1, two distance units apart, with c = 1. -/
def settingA : Event31 := (1/2,singletExperiment.left.2)
def settingB : Event31 := (1/2,singletExperiment.right.2)

theorem settings_geometry :
    CausalFuture31 settingA singletExperiment.left ∧
    CausalFuture31 settingB singletExperiment.right ∧
    ¬ CausalFuture31 settingA singletExperiment.right ∧
    ¬ CausalFuture31 settingB singletExperiment.left := by
  norm_num [CausalFuture31, settingA, settingB, singletExperiment, causalFuture_space]

/-- A setting bit is encoded by presence or absence of the designated event.
The response rules may also use arbitrary background data in their shared key. -/
def settings (x y : Bool) : Set Event31 :=
  {q | (q = settingA ∧ x = true) ∨ (q = settingB ∧ y = true)}

def value (P : Plan31) (e : Event31) (x y : Bool) : ℝ := by
  classical
  exact if P (settings x y) e then 1 else -1

theorem value_bound (P : Plan31) (e : Event31) (x y : Bool) :
    |value P e x y| ≤ 1 := by
  unfold value
  split <;> norm_num

theorem outside_irrelevant (P : Plan31) (seq : ∀ f, SequentialIn31 f P)
    {p e : Event31} (outside : ¬ CausalFuture31 p e) (H K : Set Event31)
    (same : ∀ q, q ≠ p → (q ∈ H ↔ q ∈ K)) : (P H e ↔ P K e) := by
  have h : ¬ ∀ f, Earlier31 f p e := fun a => outside ((earlier_in_every_3d_frame_iff_causal ..).mp a)
  obtain ⟨f,hf⟩ := not_forall.mp h
  exact seq f H K e (fun q hq => same q (fun he => hf (he ▸ hq)))

theorem settings_local (A B : Plan31) (sa : ∀ f, SequentialIn31 f A)
    (sb : ∀ f, SequentialIn31 f B) (x y : Bool) :
    value A singletExperiment.left x y = value A singletExperiment.left x false ∧
    value B singletExperiment.right x y = value B singletExperiment.right false y := by
  have ha := outside_irrelevant A sa settings_geometry.2.2.2 (settings x y) (settings x false)
    (by intro q h; simp [settings,h])
  have hb := outside_irrelevant B sb settings_geometry.2.2.1 (settings x y) (settings false y)
    (by intro q h; simp [settings,h])
  classical
  let score : Prop → ℝ := fun p => if p then 1 else -1
  exact ⟨congrArg score (propext ha),congrArg score (propext hb)⟩

/-- Even arbitrary correlated personal parameters, including continuous ones,
cannot reproduce DDF's singlet correlations through separate deterministic
response rules sequential in all frames under a setting-independent prior.
This does not exclude a single shared outcome or imply faster-than-light signaling. -/
theorem no_separate_local_selection {Λ : Type*} [MeasurableSpace Λ]
    (μ : Measure Λ) [IsProbabilityMeasure μ] (A B : Λ → Plan31)
    (sa : ∀ k f, SequentialIn31 f (A k)) (sb : ∀ k f, SequentialIn31 f (B k))
    (ha : ∀ x y, Measurable fun k => value (A k) singletExperiment.left x y)
    (hb : ∀ x y, Measurable fun k => value (B k) singletExperiment.right x y) :
    ¬ ∀ x y, singletExperiment.table x y =
      ∫ k, value (A k) singletExperiment.left x y * value (B k) singletExperiment.right x y ∂μ := by
  intro fit
  apply hidden_variable_countermodel μ
    (fun x k => value (A k) singletExperiment.left x false)
    (fun y k => value (B k) singletExperiment.right false y)
    (fun x => ha x false) (fun y => hb false y)
    (fun _ _ => value_bound ..) (fun _ _ => value_bound ..)
  intro x y
  rw [fit x y]
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    obtain ⟨l,r⟩ := settings_local (A k) (B k) (sa k) (sb k) x y
    simp only [l,r]

end TwoObservers

section Bearer
open DDF.Reality.TimeCausationAndPersistence
variable {S : Type*} (I : Setoid S) (start : S) (later : Bool → S)

/-- The bridge assumption is explicit. Each jointly actual outcome must
continue the original bearer. Existence is separate from uniqueness. -/
theorem unique_actual_if_person_continues
    (distinct : ¬ I.r (later false) (later true)) (actual : Bool → Prop)
    (existsOne : ∃ b, actual b) (continues : ∀ b, actual b → I.r start (later b)) :
    ∃! b, actual b := by
  have no := separated_successors_cannot_both_persist I (p := start) distinct
  obtain ⟨b,hb⟩ := existsOne
  refine ⟨b,hb,?_⟩
  intro a ha
  cases a <;> cases b
  · rfl
  · exact (no ⟨continues false ha,continues true hb⟩).elim
  · exact (no ⟨continues false hb,continues true ha⟩).elim
  · rfl

/-- Treating every nonzero probability as an actual continuation of the
same bearer fails even for a dephased ensemble. An extra rule is needed to
relate possible records, actual events, and the subject of experience. -/
theorem support_cannot_supply_identity
    (distinct : ¬ I.r (later false) (later true))
    (J : DDF.Physics.QuantumDecoherenceAndMeasurement.Operator (Bool × Bool))
    (which : J = coherent ∨ J = dephased) :
    ¬ (∀ b : Bool, J (b,b) (b,b) ≠ 0 → I.r start (later b)) := by
  have h (b : Bool) : J (b,b) (b,b) ≠ 0 := by
    have eq : J (b,b) (b,b) = 1/2 := by
      rcases which with rfl | rfl
      · simp [same_records.1]
      · rw [← same_records.2.1]; simp [same_records.1]
    rw [eq]
    norm_num
  intro carry
  exact separated_successors_cannot_both_persist I (p := start) distinct
    ⟨carry false (h false),carry true (h true)⟩

/-- A constant identity and one lived record do not decide what happens
in a *different* experiment that inverts the measurement. Feeding the
entire ordinary probability table to the decoder still does not help. -/
theorem one_life_does_not_decide_reversal
    (distinct : ¬ I.r (later false) (later true)) (actual : Bool → Prop)
    (existsOne : ∃ b, actual b) (continues : ∀ b, actual b → I.r start (later b)) :
    ∃! b, actual b ∧
      (∀ outcome, coherent (outcome,outcome) (outcome,outcome) ≠ 0 ∧
        dephased (outcome,outcome) (outcome,outcome) ≠ 0) ∧
      ¬ ∃ test : S → Bool → (Bool × Bool → ℂ) → ℂ,
        ∀ J, J = coherent ∨ J = dephased →
          test start b (fun pair => J pair pair) = plusReturn J := by
  obtain ⟨b, hit, unique⟩ :=
    unique_actual_if_person_continues I start later distinct actual existsOne continues
  refine ⟨b, ⟨hit, ?_, ?_⟩, fun a ha => unique a ha.1⟩
  · intro a
    rw [← same_records.2.1, same_records.1]
    norm_num
  · rintro ⟨test, correct⟩
    have one := correct coherent (.inl rfl)
    have half := correct dephased (.inr rfl)
    rw [reversal_distinguishes.1, funext same_records.2.1] at one
    rw [reversal_distinguishes.2, one] at half
    norm_num at half

/-- Both choices of the continued bearer can instantiate the preceding
theorem. The selected bit is supplied in the model, never derived from
the common 50/50 table. -/
theorem both_bearer_assignments (b : Bool) :
    ∃ I : Setoid (Option Bool), ¬ I.r (some false) (some true) ∧
      ∀ a, I.r none (some a) ↔ a = b := by
  let I := Setoid.ker (fun x : Option Bool => x.getD b)
  exact ⟨I, Bool.false_ne_true, fun _ => eq_comm⟩

end Bearer

section TaggedSettings

/-- Earlier inputs to the two-knob experiment in a given inertial frame.
The values are unnormalized probabilities of seeing a particular tag
together with a particular local outcome. -/
def PriorOnly (e : Event31) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ frame x y x' y',
    (Earlier31 frame settingA e → x = x') →
    (Earlier31 frame settingB e → y = y') → f x y = f x' y'

def rows (q : Table) (a : Bool) (x y : ℝ) := q x y a true + q x y a false
def cols (q : Table) (b : Bool) (x y : ℝ) := q x y false b + q x y true b

/-- Two-sided accessibility is required. Aggregating over the tag before
applying the locality condition would give a weaker assumption. -/
structure SharedRecord (q : Table) : Prop where
  pos : ∀ x y a b, 0 ≤ q x y a b
  left : ∀ a, PriorOnly singletExperiment.left (rows q a)
  right : ∀ b, PriorOnly singletExperiment.right (cols q b)

namespace SharedRecord
variable {q : Table} (h : SharedRecord q)
include h

theorem row_local (a : Bool) (x y y' : ℝ) : rows q a x y = rows q a x y' := by
  obtain ⟨f, no⟩ := not_forall.mp
    (mt (earlier_in_every_3d_frame_iff_causal _ _).mp settings_geometry.2.2.2)
  exact h.left a f _ _ _ _ (fun _ => rfl) (fun edge => (no edge).elim)

theorem col_local (b : Bool) (x y x' : ℝ) : cols q b x y = cols q b x' y := by
  obtain ⟨f, no⟩ := not_forall.mp
    (mt (earlier_in_every_3d_frame_iff_causal _ _).mp settings_geometry.2.2.1)
  exact h.right b f _ _ _ _ (fun edge => (no edge).elim) (fun _ => rfl)

/-- Setting independence of the tag mass follows from the two spacetime
constraints on the tagged records. No independence of the two bits is used. -/
theorem stable_mass (x y : ℝ) :
    rows q true x y + rows q false x y = rows q true 0 0 + rows q false 0 0 := by
  rw [h.row_local true x y 0, h.row_local false x y 0]
  have a := h.col_local true x 0 0
  have b := h.col_local false x 0 0
  unfold cols at a b
  unfold rows
  linarith

def slice (h : SharedRecord q) : Slice where
  q := q
  left x := rows q true x 0
  right y := cols q false 0 y
  mass := rows q true 0 0 + rows q false 0 0
  pos := h.pos
  row x y := h.row_local true x y 0
  col x y := h.col_local false x y 0
  total x y := by
    rw [← h.stable_mass x y]
    unfold rows
    ring

/-- A tag available for comparison on both wings cannot favor either
outcome in the ideal planar singlet family. This conclusion allows any
joint law dominated cellwise by the common Born distribution. -/
theorem no_personal_bias (cap : Dominated q 0) (x y : ℝ) :
    rows q true x y = rows q false x y ∧ cols q false x y = cols q true x y := by
  have a := (h.slice.fair cap x).1
  have b := (h.slice.fair cap y).2
  change rows q true x 0 = (rows q true 0 0 + rows q false 0 0) / 2 at a
  change cols q false 0 y = (rows q true 0 0 + rows q false 0 0) / 2 at b
  rw [← h.row_local true x y 0, ← h.stable_mass x y] at a
  rw [← h.col_local false x y 0, ← h.stable_mass x y] at b
  simp only [cols, rows] at a b ⊢
  constructor <;> linarith

end SharedRecord

/-- Conversely the time constraints on these local marginals are
satisfied by every slice, including the joint-only countermodel. -/
theorem shared_of_slice (s : Slice) : SharedRecord s.q := by
  have l (x y : ℝ) (a : Bool) :
      rows s.q a x y = if a then s.left x else s.mass - s.left x := by
    cases a <;> simp only [rows, Bool.false_eq_true, ↓reduceIte] <;>
      linarith [s.row x y, s.total x y]
  have r (x y : ℝ) (b : Bool) :
      cols s.q b x y = if b then s.mass - s.right y else s.right y := by
    cases b <;> simp only [cols, Bool.false_eq_true, ↓reduceIte] <;>
      linarith [s.col x y, s.total x y]
  refine ⟨s.pos, ?_, ?_⟩
  · intro a f x y x' y' hx _
    rw [l, l, hx ((earlier_in_every_3d_frame_iff_causal _ _).mpr settings_geometry.1 f)]
  · intro b f x y x' y' _ hy
    rw [r, r, hy ((earlier_in_every_3d_frame_iff_causal _ _).mpr settings_geometry.2.1 f)]

end TaggedSettings


section Disclosure

/-- Observation at a site requires both presence and access. An
independent witness may have a different access policy. -/
def seen (presence gate : Plan31) : Plan31 := fun H e => presence H e ∧ gate H e

/-- Two latent accounts agree at every history and site, even when
both are cone-local. A calibrated open channel can distinguish them at
any site where the original recipient has no observation. -/
theorem appearance_ambiguity (P : Plan31) (loc : DependsOn31 CausalFuture31 P)
    {H : Set Event31} {e : Event31} (missing : ¬ P H e) :
    let always : Plan31 := fun _ _ => True
    seen P always = seen always P ∧
    DependsOn31 CausalFuture31 (seen P always) ∧
    DependsOn31 CausalFuture31 (seen always P) ∧
    ¬ seen P always H e ∧ seen always always H e := by
  have fixed : DependsOn31 CausalFuture31 (fun _ _ => True) := fun _ _ _ _ => Iff.rfl
  exact ⟨funext fun _ => funext fun _ => propext and_comm,
    gated_local loc fixed, gated_local fixed loc, fun h => missing h.1, trivial, trivial⟩

/-- At the same site an event can affect both people through one
channel but only one of them through another, with a common causal cone. -/
theorem selective_and_shared {p e : Event31} (h : CausalFuture31 p e) :
    let privateView := addressed (fun i : Bool => i = true)
    let shared := addressed (fun _ : Bool => True)
    (∀ i f, SequentialIn31 f (privateView i) ∧ SequentialIn31 f (shared i)) ∧
    Influences31 (privateView true) p e ∧ ¬ Influences31 (privateView false) p e ∧
    ∀ i, Influences31 (shared i) p e := by
  dsimp only
  exact ⟨fun i f => ⟨(selective_access _ i).2.1 f, (selective_access _ i).2.1 f⟩,
    ((selective_access _ _).2.2 p e).mpr ⟨rfl, h⟩,
    fun hit => Bool.false_ne_true (((selective_access _ _).2.2 p e).mp hit).1,
    fun i => ((selective_access _ i).2.2 p e).mpr ⟨trivial, h⟩⟩

end Disclosure

section JointHistories

variable {I E V L : Type*}

/-- Values outside a person's field of access have no evidential role. -/
def Fits (see : I → E → Prop) (report : I → E → V) (w : E → V) : Prop :=
  ∀ i p, see i p → w p = report i p

def Compatible (see : I → E → Prop) (report : I → E → V) : Prop :=
  ∀ i j p, see i p → see j p → report i p = report j p

theorem overlaps_iff [Nonempty V] (see : I → E → Prop) (report : I → E → V) :
    Compatible see report ↔ ∃ w, Fits see report w := by
  classical
  constructor
  · intro ok
    let w := fun p => if h : ∃ i, see i p then report h.choose p else Classical.arbitrary V
    refine ⟨w, fun i p seen => ?_⟩
    have h : ∃ j, see j p := ⟨i, seen⟩
    simp only [w, dite_eq_left h]
    exact ok _ i p h.choose_spec seen
  · rintro ⟨w, hw⟩ i j p hi hj
    exact (hw i p hi).symm.trans (hw j p hj)

/-- If each law's entire scope fits in some individual's access and
every individual's view admits a lawful completion, pairwise agreement
is sufficient. No one person needs to see the whole world. -/
theorem lawful_gluing [Nonempty V] (see : I → E → Prop) (report : I → E → V)
    (scope : L → E → Prop) (law : L → (E → V) → Prop)
    (reads : ∀ l u v, (∀ p, scope l p → u p = v p) → law l u → law l v)
    (covered : ∀ l, ∃ i, ∀ p, scope l p → see i p)
    (credible : ∀ i, ∃ u, (∀ l, law l u) ∧ ∀ p, see i p → u p = report i p)
    (ok : Compatible see report) :
    ∃ w, Fits see report w ∧ ∀ l, law l w := by
  obtain ⟨w, hw⟩ := (overlaps_iff see report).mp ok
  refine ⟨w, hw, fun l => ?_⟩
  obtain ⟨i, covers⟩ := covered l
  obtain ⟨u, valid, fits⟩ := credible i
  exact reads l u w (fun p hp => (fits p (covers p hp)).trans (hw i p (covers p hp)).symm)
    (valid l)

/-- The law "some bit is false" defeats every coalition missing a
coordinate. All proper coalitions can realize their unanimous positive
reports in a lawful world, while the entire collection cannot. -/
theorem missing_law_scope (team : Set I) :
    (∃ w : I → Bool, (∃ i, w i = false) ∧ ∀ i ∈ team, w i = true) ↔
    ∃ i, i ∉ team := by
  classical
  constructor
  · rintro ⟨w, ⟨i, missing⟩, all⟩
    exact ⟨i, fun hi => Bool.false_ne_true (missing.symm.trans (all i hi))⟩
  · rintro ⟨i, hi⟩
    exact ⟨fun j => decide (j ∈ team), ⟨i, by simp [hi]⟩, fun j hj => by simp [hj]⟩

/-- For every realizable profile, uniqueness is equivalent to separation
of *admissible* histories. Laws can resolve physically unobserved facts. -/
theorem unique_history_iff (see : I → E → Prop) (law : (E → V) → Prop) :
    (∀ report : I → E → V, (∃ w, law w ∧ Fits see report w) →
        ∃! w, law w ∧ Fits see report w) ↔
    ∀ u v, law u → law v → (∀ i p, see i p → u p = v p) → u = v := by
  constructor
  · intro unique u v hu hv same
    let report := fun (_ : I) => u
    have fit : Fits see report u := fun _ _ _ => rfl
    exact (unique report ⟨u, hu, fit⟩).unique ⟨hu, fit⟩
      ⟨hv, fun i p h => (same i p h).symm⟩
  · rintro sep report ⟨u, hu, hit⟩
    refine ⟨u, ⟨hu, hit⟩, ?_⟩
    rintro v ⟨hv, ok⟩
    exact sep v u hv hu (fun i p h => (ok i p h).trans (hit i p h).symm)

/-- Without laws, unique shared history for arbitrary binary facts requires
coverage. This tests *all* observers together, including selective access. -/
theorem binary_coverage_iff (see : I → E → Prop) :
    (∀ report : I → E → Bool, Compatible see report → ∃! w, Fits see report w) ↔
    ∀ p, ∃ i, see i p := by
  classical
  constructor
  · intro unique p
    by_contra none
    have hu := unique (fun _ _ => false) (fun _ _ _ _ _ => rfl)
    have alt : Fits see (fun _ _ => false) (fun q => decide (q = p)) := by
      intro i q h
      have ne : q ≠ p := fun eq => none ⟨i, eq ▸ h⟩
      simp [ne]
    have eq := hu.unique alt (show Fits see (fun _ _ => false) (fun _ => false) from
      fun _ _ _ => rfl)
    simpa using congrFun eq p
  · intro cover report ok
    obtain ⟨w, h⟩ := (overlaps_iff see report).mp ok
    refine ⟨w, h, fun u g => ?_⟩
    funext p
    obtain ⟨i, hi⟩ := cover p
    exact (g i p hi).trans (h i p hi).symm

/-- Specialize the criterion to physical events with addressed access,
without turning all physically reachable facts into disclosed ones. -/
theorem personal_history_iff (site : E → Event31) (now : I → Event31)
    (eligible : E → I → Prop) :
    let see := fun i p => Influences31 (addressed (eligible p) i) (site p) (now i)
    (∀ report : I → E → Bool, Compatible see report → ∃! w, Fits see report w) ↔
    ∀ p, ∃ i, eligible p i ∧ CausalFuture31 (site p) (now i) := by
  dsimp only
  rw [binary_coverage_iff]
  exact forall_congr' fun p => exists_congr fun i => (selective_access _ _).2.2 _ _

end JointHistories

/-- Each transfer names a genuine proof dependency checked again by the
One-Reality atlas. The regime states what an application must supply. -/
def personalTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.PERSON.BOUNDARY"
      sourceNode := .r2_causalRole
      targetNode := .r9_ultimateTelos
      sourceLawName := (``positive_locality_iff).toString
      targetConsequenceName := (``limit_boundary).toString
      kind := .forbids
      eliminates := ["Inferring full cone dependence from all-frame sequencing alone"]
      pricesOrShapes := "A positive answer with a finite certificate suffices to restore the implication."
      leavesOpen := "Realizability of an infinite accumulation test."
      regime := "Point-event histories in flat 3+1 spacetime." }
  , { bridgeId := "XFER.PERSON.HISTORY"
      sourceNode := .r2_causalRole
      targetNode := .r7_consciousWelfare
      sourceLawName := (``selective_access).toString
      targetConsequenceName := (``personal_history_iff).toString
      kind := .shapes
      eliminates := ["A unique unrestricted history despite a coordinate hidden from every observer"]
      pricesOrShapes := "Every independent binary fact needs a recipient with access and causal reach."
      leavesOpen := "Constraints connecting unobserved facts to reported ones."
      regime := "Compatible addressed reports without further laws." }
  , { bridgeId := "XFER.PERSON.REVERSAL"
      sourceNode := .r2_causalRole
      targetNode := .r3_selectedEffect
      sourceLawName := (``possible_relay_iff).toString
      targetConsequenceName := (``recovery_cone_iff).toString
      kind := .prices
      eliminates := ["Perfect reversal with a distinguishing basis register beyond control"]
      pricesOrShapes := "All distinguishing copies must come under coherent control."
      leavesOpen := "Other encodings and other reversal protocols."
      regime := "Finite reversible basis copies with ideal transport and control." }
  , { bridgeId := "XFER.PERSON.PREDICTION"
      sourceNode := .r2_causalRole
      targetNode := .r7_consciousWelfare
      sourceLawName := (``Slice.fair).toString
      targetConsequenceName := (``SharedRecord.no_personal_bias).toString
      kind := .forbids
      eliminates := ["A predictive tag obeying both extended marginal locality tests"]
      pricesOrShapes := "Spacetime constraints on both tagged wings fix the mass and the two local biases."
      leavesOpen := "One-sided information and later postselection."
      regime := "Full planar singlet statistics with both outcome and tag available for each marginal." }
  , { bridgeId := "XFER.PERSON.SOURCE"
      sourceNode := .r1_disposition
      targetNode := .r2_causalRole
      sourceLawName := (``pure_substate).toString
      targetConsequenceName := (``joint_tag_separation).toString
      kind := .shapes
      eliminates := ["Realizing every no-signaling refinement by sorting a pure quantum preparation"]
      pricesOrShapes := "A positive substate of the same pure source is proportional to the whole."
      leavesOpen := "Alternative preparations, readouts and physical mechanisms."
      regime := "Positive subensembles and fixed spin measurements on the DDF singlet." }
  , { bridgeId := "XFER.PERSON.BEARER"
      sourceNode := .r7_consciousWelfare
      targetNode := .r2_causalRole
      sourceLawName := (``unique_actual_if_person_continues).toString
      targetConsequenceName := (``one_life_does_not_decide_reversal).toString
      kind := .leavesOpen
      eliminates := ["Inferring reversal statistics from a unique continuing bearer and ordinary outcomes"]
      pricesOrShapes := "Two preparations agree on these records and disagree in the reversal experiment."
      leavesOpen := "The mechanism of experienced selection and any new collapse dynamics."
      regime := "Two distinct successor bearers, survival and continuity of each actual successor." } ]

theorem transfers_verified :
    (personalTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    personalTransfers.length = 6 ∧
    ∀ k : TransferKind, (personalTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, rfl, ?_⟩
  intro k
  cases k <;> decide

/-- Regression surface for the decision boundaries. The polymorphic
results above apply to general populations, histories and record types. -/
structure PersonalActualityResults : Prop where
  localCriterion : type_of% (@positive_locality_iff)
  boundary : type_of% (@limit_boundary)
  blindTests : type_of% (@finite_tests_blind)
  gate : type_of% (@universal_gate_test)
  delay : type_of% (@unspecified_distance)
  saturated : type_of% (@lightlike_rigidity)
  sharedResponse : type_of% (@selective_and_shared)
  disclosure : type_of% (@appearance_ambiguity)
  survival : type_of% (@unique_actual_if_person_continues.{0})
  alternativeIdentities : type_of% (@both_bearer_assignments)
  ambiguity : type_of% (@one_life_does_not_decide_reversal.{0})
  lawfulAgreement : type_of% (@lawful_gluing.{0,0,0,0})
  uncoveredLaw : type_of% (@missing_law_scope.{0})
  reports : type_of% (@personal_history_iff.{0,0})
  histories : type_of% (@unique_history_iff.{0,0,0})
  physicalReversal : type_of% (@reversal_distinguishes)
  hiddenInformation : type_of% (@distributed_record)
  partialIdentification : type_of% (@collapse_interval)
  visibility : type_of% (@observed_return)
  reading : type_of% (@read_without_recovery_iff.{0})
  timeBound : type_of% (@two_sites_deadline)
  gapWitness : type_of% (@near_detector_gap)
  geometry : type_of% (@settings_geometry)
  selection : type_of% (@no_separate_local_selection.{0})
  sideInfo : type_of% (@SharedRecord.no_personal_bias)
  finiteNoise : type_of% (@Slice.finite_bias)
  sharedWitness : type_of% (@shared_of_slice)
  failedLocality : type_of% (@postselection_boundary)
  jointWitness : type_of% (@joint_only)
  pureSource : type_of% (@source_independence)
  separation : type_of% (@joint_tag_separation)
  physicalWitness : type_of% (@physical_witness)
  audit : type_of% (@transfers_verified)

theorem personal_actuality_master : PersonalActualityResults :=
  ⟨@positive_locality_iff, limit_boundary, finite_tests_blind, universal_gate_test,
    @unspecified_distance, @lightlike_rigidity, @selective_and_shared, appearance_ambiguity,
    @unique_actual_if_person_continues, both_bearer_assignments, @one_life_does_not_decide_reversal,
    @lawful_gluing, @missing_law_scope, @personal_history_iff, @unique_history_iff,
    reversal_distinguishes, distributed_record, @collapse_interval, observed_return,
    @read_without_recovery_iff, two_sites_deadline, near_detector_gap, settings_geometry,
    @no_separate_local_selection, @SharedRecord.no_personal_bias, Slice.finite_bias,
    shared_of_slice, postselection_boundary, joint_only, @source_independence,
    joint_tag_separation, physical_witness, transfers_verified⟩
end

end DDF.UnifiedReality.QuantumAndRelativity.PersonalActuality

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
