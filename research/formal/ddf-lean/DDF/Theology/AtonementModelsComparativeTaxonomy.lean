import DDF.CorruptionAndFormation.RedemptionHealingAndConsummation
import DDF.Reality.JusticeRedressAndFinality

/-!
# Four dimensions of atonement

Each dimension asks a different question about one wrong. Which hostile routes still
operate? Has the offender freely taken up a correction and changed? What remains due
on the adjudicated charge? Have the parties freely resumed safe communion and has
the injured person received effective redress?

The classical names below identify single-focus readings. The restriction to one
dimension is a hypothesis about what an intervention changes. The four countermodels
compare evidence one coordinate at a time. The integrated outcome also has a
single incident state that supplies its evidence.
-/

namespace DDF.Theology.AtonementModelsComparativeTaxonomy

open DDF.CorruptionAndFormation.RedemptionHealingAndConsummation
open DDF.Reality.JusticeRedressAndFinality

inductive Wound
  | bondage | alienation | guilt | covenantFracture
  deriving DecidableEq, Repr

instance : Fintype Wound where
  elems := {.bondage, .alienation, .guilt, .covenantFracture}
  complete w := by cases w <;> decide

variable {P E G A : Type}

/-- A case fixes the public wrong, the offender's original burden of distortion,
the assessed liability and the identity of a surety distinct from the offender.
The charge and the victim's deprivation have separate units of account. -/
structure Case (P E G A : Type) where
  crisis : Crisis P E G A
  openingBurden : NNReal
  surety : P
  thirdParty : surety ≠ crisis.loss.wrong.offender
  charge : ℕ
  assessed : 0 < charge
  openingHistory : List (ResponseEpoch P E) := []

/-- The settlement supplies aggregate credits by payer and an aggregate remission.
The liability test counts the designated surety's credit, with surplus allowed. -/
structure Settlement (P : Type) where
  posted : P → ℕ
  remitted : ℕ

/-- Covenant repair has evidence from the encounter and from the victim's recovery. -/
structure Communion (c : Crisis P E G A) where
  encounter : RelationalResponse c.loss.wrong
  care : Care P E G A

variable (k : Case P E G A)

def Case.openingFormation : Formation P E := ⟨k.openingHistory, k.openingBurden⟩

/-- Replay new epochs in chronological order from the case's actual opening ledger. -/
def RecordedFromOpening (f : Formation P E) : Prop :=
  ∃ epochs : List (ResponseEpoch P E),
    epochs.foldl (fun prior e => prior.record k.crisis e) k.openingFormation = f

abbrev Evidence : Wound → Type
  | .bondage => Finset ℕ
  | .alienation => Formation P E
  | .guilt => Settlement P
  | .covenantFracture => Communion k.crisis

abbrev Record := (w : Wound) → Evidence k w

/-- The incident supplies every observation. The adjudicated settlement has its own ledger. -/
def recordOfState (s : State k.crisis) (settlement : Settlement P) : Record k
  | .bondage => s.contact.routes
  | .alienation => s.formation
  | .guilt => settlement
  | .covenantFracture => ⟨s.response, s.care⟩

def RealizableRecord (r : Record k) : Prop :=
  ∃ s : State k.crisis, recordOfState k s (r .guilt) = r

def Communion.HasEffectiveDelivery {c : Crisis P E G A} (v : Communion c) : Prop :=
  ∃ r ∈ v.care.deliveries, EffectiveRedress c.verdict c.loss r

def Communion.Recovered {c : Crisis P E G A} (v : Communion c) : Prop :=
  c.baseline c.loss.wrong.victim ≤ v.care.reading c.loss.wrong.victim

/-- Hostile bondage is measured by operative channels of domination. Moral healing
requires an answer accepted at its ledger date and a strict decrease from the
opening burden through recorded responses.
Discharge preserves the verdict. Reunion requires both safe communion and repair
of this victim's loss, including recovery to the pre-injury baseline. -/
def RepairedAt : (w : Wound) → Evidence k w → Prop
  | .bondage, routes => Disjoint routes k.crisis.hazardous
  | .alienation, f =>
      (∃ e rest, f.history = e :: rest ∧ e.Accepted k.crisis rest.length) ∧
      f.burden < k.openingBurden ∧ RecordedFromOpening k f
  | .guilt, s => TruthfulCondemnation k.crisis.verdict k.crisis.loss.wrong ∧
      k.charge ≤ s.posted k.surety + s.remitted
  | .covenantFracture, c => SafeReconciliation c.encounter ∧
      c.HasEffectiveDelivery ∧ c.Recovered

/-- Each diagnosis has observable grounds. A refusal and an undiminished burden,
for instance, document alienation. Silence in an incomplete case file need not do so. -/
def WoundedAt : (w : Wound) → Evidence k w → Prop
  | .bondage, routes => ∃ r ∈ routes, r ∈ k.crisis.hazardous
  | .alienation, f =>
      (∃ a, f.lastAnswer = some a ∧ ¬ a.Valid k.crisis) ∧ k.openingBurden ≤ f.burden
  | .guilt, s => TruthfulCondemnation k.crisis.verdict k.crisis.loss.wrong ∧
      s.posted k.surety + s.remitted < k.charge
  | .covenantFracture, c => k.crisis.loss.wrong ∉ c.encounter.evidence.consent ∧
      c.care.reading k.crisis.loss.wrong.victim < k.crisis.baseline k.crisis.loss.wrong.victim

variable {k}

abbrev Addresses (s : Record k) (w : Wound) := RepairedAt k w (s w)
abbrev Documents (s : Record k) (w : Wound) := WoundedAt k w (s w)
def Complete (s : Record k) : Prop := ∀ w, Addresses s w

/-- A signature from a different slot cannot certify repair, whatever burden is reported. -/
theorem wrong_date_excludes_alienation_repair {f : Formation P E} {e rest a}
    (history : f.history = e :: rest) (submitted : e.submission = some a)
    (mistimed : a.date ≠ rest.length) : ¬ RepairedAt k .alienation f := by
  rintro ⟨⟨head, tail, ledger, b, hb, dated, _⟩, _⟩
  obtain ⟨rfl, rfl⟩ := List.cons.inj (history.symm.trans ledger)
  cases Option.some.inj (submitted.symm.trans hb)
  exact mistimed dated

theorem wound_excludes_repair (w : Wound) (e : Evidence k w) :
    WoundedAt k w e → ¬ RepairedAt k w e := by
  cases w with
  | bondage =>
      rintro ⟨r, active, hostile⟩ free
      exact Finset.disjoint_left.mp free active hostile
  | alienation => exact fun hurt healed => (not_lt_of_ge hurt.2) healed.2.1
  | guilt => exact fun owing settled => (not_lt_of_ge settled.2) owing.2
  | covenantFracture => exact fun hurt healed => (not_lt_of_ge healed.2.2) hurt.2

/-- The two endpoint hypotheses of the course theorems impose concrete feasibility
conditions on a case. -/
theorem endpoints_require_feasible_case {injury repair : Record k}
    (hurt : ∀ w, Documents injury w) (healed : Complete repair) :
    k.crisis.hazardous.Nonempty ∧ 0 < k.openingBurden ∧
      TruthfulCondemnation k.crisis.verdict k.crisis.loss.wrong := by
  obtain ⟨route, _, hazardous⟩ := hurt .bondage
  exact ⟨⟨route, hazardous⟩, lt_of_le_of_lt zero_le (healed .alienation).2.1,
    (healed .guilt).1⟩

/-- A safe encounter in a joint record supplies conduct evidence on its formation axis. -/
theorem realizable_reunion_requires_witnessed_change {r : Record k}
    (joint : RealizableRecord k r) (safe : SafeReconciliation (r .covenantFracture).encounter) :
    (r .alienation).WitnessedChange k.crisis := by
  obtain ⟨s, hs⟩ := joint
  rw [← hs] at safe ⊢
  exact reconciliation_requires_witnessed_change s safe

/-! ## The scope of an intervention -/

/-- Confinement is a frame condition on the underlying evidence for every input.
It can be checked independently of any verdict about the success of the intervention. -/
def ConfinedTo (f : Record k → Record k) (scope : Finset Wound) : Prop :=
  ∀ s w, w ∉ scope → f s w = s w

/-- Every dimension outside the scope retains its diagnosis. The cardinality counts
distinct types of injury even when one type has several supporting observations. -/
theorem residual_wounds {f : Record k → Record k} {scope : Finset Wound}
    (frame : ConfinedTo f scope) {s : Record k} (hurt : ∀ w, Documents s w) :
    (Finset.univ \ scope).card = 4 - scope.card ∧
      ∀ w ∈ Finset.univ \ scope, Documents (f s) w ∧ ¬ Addresses (f s) w := by
  constructor
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ scope)]
    rfl
  · intro w hw
    have same := frame s w (Finset.mem_sdiff.mp hw).2
    have wound : Documents (f s) w := by
      unfold Documents
      rw [same]
      exact hurt w
    exact ⟨wound, wound_excludes_repair w _ wound⟩

/-- Even an intervention of arbitrary internal complexity leaves three diagnosed
wounds if it can change evidence on only one axis of a fourfold injury. -/
theorem single_dimension_incompleteness (focus : Wound) {f : Record k → Record k}
    (frame : ConfinedTo f {focus}) {s : Record k} (hurt : ∀ w, Documents s w) :
    (Finset.univ \ {focus}).card = 3 ∧
      (∀ w ∈ Finset.univ \ {focus}, Documents (f s) w ∧ ¬ Addresses (f s) w) ∧
      ¬ Complete (f s) := by
  obtain ⟨count, survives⟩ := residual_wounds frame hurt
  have three : (Finset.univ \ {focus}).card = 3 := by simpa using count
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (Finset.univ \ {focus}).card by omega)
  exact ⟨three, survives, fun all => (survives w hw).2 (all w)⟩

/-! ## Courses of repair -/

/-- Deliver the evidence for one remedy. The repaired record supplies the particular
acts, terms and deliveries available in this case. -/
def intervene (remedies s : Record k) (focus : Wound) : Record k :=
  fun w => if w = focus then remedies w else s w

def course (remedies s : Record k) (plan : List Wound) : Record k :=
  plan.foldl (intervene remedies) s

/-- The reading after any finite course depends only on whether the dimension was
treated. This also covers repeated steps and plans with a different order. -/
theorem course_reading (remedies s : Record k) (plan : List Wound) (w : Wound) :
    course remedies s plan w = if w ∈ plan then remedies w else s w := by
  induction plan generalizing s with
  | nil => simp [course]
  | cons a rest ih =>
      change course remedies (intervene remedies s a) rest w = _
      rw [ih]
      by_cases used : w ∈ rest <;> simp [used, intervene, or_comm]

theorem course_confined (remedies : Record k) (plan : List Wound) :
    ConfinedTo (fun s => course remedies s plan) plan.toFinset := by
  intro s w hw
  have skipped : w ∉ plan := by simpa using hw
  simp [course_reading, skipped]

/-- Both directions hold: every included remedy succeeds, and every omitted
dimension still has evidence of the original wound. -/
theorem exact_course_profile {remedies s : Record k}
    (sound : Complete remedies) (hurt : ∀ w, Documents s w) (plan : List Wound) (w : Wound) :
    (Addresses (course remedies s plan) w ↔ w ∈ plan) ∧
    (Documents (course remedies s plan) w ↔ w ∉ plan) := by
  unfold Addresses Documents
  rw [course_reading]
  by_cases hw : w ∈ plan
  · have noWound : ¬ WoundedAt k w (remedies w) :=
      fun h => wound_excludes_repair w (remedies w) h (sound w)
    simp [hw, sound w, noWound]
  · have noRepair := wound_excludes_repair w (s w) (hurt w)
    simp [hw, hurt w, noRepair]

/-- Completeness is equivalent to covering the full set of wounds. Counting
occurrences alone would allow a repeated intervention to hide an omission. -/
theorem complete_course_iff {remedies s : Record k}
    (sound : Complete remedies) (hurt : ∀ w, Documents s w) (plan : List Wound) :
    Complete (course remedies s plan) ↔ plan.toFinset = Finset.univ := by
  constructor
  · intro all
    apply Finset.eq_univ_of_forall
    intro w
    exact List.mem_toFinset.mpr ((exact_course_profile sound hurt plan w).1.mp (all w))
  · intro covers w
    apply (exact_course_profile sound hurt plan w).1.mpr
    apply List.mem_toFinset.mp
    rw [covers]
    exact Finset.mem_univ w

theorem complete_course_length {remedies s : Record k} (sound : Complete remedies)
    (hurt : ∀ w, Documents s w) {plan : List Wound} (success : Complete (course remedies s plan)) :
    4 ≤ plan.length := by
  have covers := (complete_course_iff sound hurt plan).mp success
  calc
    4 = (Finset.univ : Finset Wound).card := by decide
    _ = plan.toFinset.card := congrArg Finset.card covers.symm
    _ ≤ plan.length := List.toFinset_card_le _

/-! ## A common incident and its witnesses -/

namespace Incident

open Participant

noncomputable section

/-- The steward can stand surety for an assessment of seven. The original
deprivation was three units, with the victim's reading falling from five to two. -/
def dossier : Case Participant Unit Unit Unit where
  crisis := Example.incident
  openingBurden := Example.initial.formation.burden
  surety := steward
  thirdParty := by decide
  charge := 7
  assessed := by decide
  openingHistory := Example.initial.formation.history

def injured : Record dossier := recordOfState dossier Example.initial ⟨fun _ => 0, 0⟩

theorem initial_wounds (w : Wound) : Documents injured w := by
  cases w with
  | bondage => exact ⟨0, by decide, by decide⟩
  | alienation =>
      exact ⟨⟨Example.answer false, rfl, fun h => Bool.noConfusion
        ((Example.signature_valid_iff false).mp h)⟩, le_rfl⟩
  | guilt => exact ⟨rfl, by decide⟩
  | covenantFracture =>
      constructor
      · exact fun h => Bool.noConfusion h.2
      · change (if Participant.victim = Participant.victim then (2 : ℝ) else 5) < 5
        norm_num

/-- The same assessor observes two opportunities on each date. -/
private def observedEpoch (date : ℕ) (breaches : Fin 3) : ResponseEpoch Participant Unit :=
  ⟨some (Example.datedAnswer date true), [⟨Example.incident.loss.wrong, assessor, 2, breaches⟩]⟩

private theorem observed_accepted (date : ℕ) (breaches : Fin 3) :
    (observedEpoch date breaches).Accepted Example.incident date :=
  ⟨_, rfl, rfl, (Example.dated_signature_valid_iff date true).2 rfl⟩

/-- After the opening refusal, the first signed epoch has one breach and the
follow-up has none. Both signatures enter the ledger at their own dates. -/
private def observedFormation : Formation Participant Unit :=
  (Example.initial.formation.record Example.incident (observedEpoch 1 1)).record
    Example.incident (observedEpoch 2 0)

private theorem conduct_witnessed : observedFormation.WitnessedChange Example.incident :=
  ⟨1, 1, 2, le_rfl, by decide, observedEpoch 1 1, observedEpoch 1 1, observedEpoch 2 0,
    rfl, rfl, rfl, observed_accepted 1 1, _, List.mem_cons_self .., _, List.mem_cons_self ..,
    rfl, rfl, by decide, rfl, rfl, by decide⟩

/-- The parties resume a safe meeting on the remaining routes. The care visit
and the review of office use the incident's own operations. -/
def restoredState : State Example.incident :=
  { Example.intervention.step Example.initial .healing with
    contact := { Example.initial.contact.protect Example.incident.hazardous with
      access := true, meeting := true, consent := true, affection := true, safeMeeting := true }
    formation := observedFormation
    seeksVengeance := false
    institution := Institution.renew Example.incident Example.board }

def reunion : RelationalResponse Example.incident.loss.wrong := restoredState.response

def remedies : Record dossier :=
  recordOfState dossier restoredState ⟨fun p => if p = steward then 7 else 0, 0⟩

theorem remedies_succeed : Complete remedies := by
  intro w
  cases w with
  | bondage => exact (protection_cuts_exactly_hazardous_routes ..).1.1
  | alienation =>
      refine ⟨⟨_, _, rfl, observed_accepted 2 0⟩, ?_,
        ⟨[observedEpoch 1 1, observedEpoch 2 0], rfl⟩⟩
      change observedFormation.burden < (8 : NNReal)
      norm_num [observedFormation, Formation.record, Example.initial, observed_accepted]
  | guilt => exact ⟨rfl, by decide⟩
  | covenantFracture =>
      refine ⟨⟨rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, conduct_witnessed⟩,
        ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ?_⟩
      apply (healed_iff_delivery_and_baseline (Example.intervention.step Example.initial .healing)).mp
      apply (healing_at_visit_iff Example.intervention Example.initial rfl (Finset.notMem_empty _)
        Example.shipment_repairs_this_loss).mpr
      refine ⟨⟨trivial, by decide⟩, ?_⟩
      change (5 : ℝ) ≤ 2 + (min 3 (Example.shipment.credit Example.claim) : ℕ)
      norm_num [Example.shipment]

/-- A focus succeeds, while the three specified wounds remain documented and
unaddressed in the very same record. -/
structure Countermodel (s : Record dossier) (focus : Wound) (remaining : Finset Wound) : Prop where
  focused : Addresses s focus
  exhaustive : remaining = Finset.univ \ {focus}
  three : remaining.card = 3
  unresolved : ∀ w ∈ remaining, Documents s w ∧ ¬ Addresses s w

private theorem one_remedy (focus : Wound) (remaining : Finset Wound)
    (names : remaining = Finset.univ \ {focus}) :
    Countermodel (course remedies injured [focus]) focus remaining := by
  have frame : ConfinedTo (fun s => course remedies s [focus]) {focus} := by
    simpa using course_confined remedies [focus]
  obtain ⟨count, survives, _⟩ := single_dimension_incompleteness focus frame initial_wounds
  exact ⟨(exact_course_profile remedies_succeed initial_wounds [focus] focus).1.mpr (by simp),
    names, names ▸ count, names ▸ survives⟩

theorem christus_victor_countermodel :
    Countermodel (course remedies injured [.bondage]) .bondage
      {.alienation, .guilt, .covenantFracture} :=
  one_remedy _ _ (by decide)

theorem healing_exemplar_countermodel :
    Countermodel (course remedies injured [.alienation]) .alienation
      {.bondage, .guilt, .covenantFracture} :=
  one_remedy _ _ (by decide)

theorem substitutionary_satisfaction_countermodel :
    Countermodel (course remedies injured [.guilt]) .guilt
      {.bondage, .alienation, .covenantFracture} :=
  one_remedy _ _ (by decide)

theorem restorative_reconciliation_countermodel :
    Countermodel (course remedies injured [.covenantFracture]) .covenantFracture
      {.bondage, .alienation, .guilt} :=
  one_remedy _ _ (by decide)

/-- The covenant-only overwrite illustrates the boundary of the counting model:
its encounter needs observations that the untouched opening ledger lacks. -/
theorem covenant_only_course_not_realizable :
    ¬ RealizableRecord dossier (course remedies injured [.covenantFracture]) := by
  intro joint
  have seen := realizable_reunion_requires_witnessed_change joint
    restorative_reconciliation_countermodel.focused.1
  change Example.initial.formation.WitnessedChange Example.incident at seen
  apply no_change_without_observations Example.incident Example.initial.formation _ seen
  intro e he
  change e ∈ [⟨some (Example.answer false), []⟩] at he
  obtain rfl := List.mem_singleton.mp he
  rfl

/-- Full pardon and third-party satisfaction can both settle the same assessment
with different ledger entries. In each case the victim's claim still needs repair. -/
theorem pardon_and_satisfaction :
    ∃ p : Record dossier, Addresses p .guilt ∧
      (p .guilt).posted steward = 0 ∧ (p .guilt).remitted = dossier.charge ∧
      (remedies .guilt).posted steward = dossier.charge ∧ (remedies .guilt).remitted = 0 ∧
      Documents p .covenantFracture ∧
      Documents (course remedies injured [.guilt]) .covenantFracture := by
  let pardon : Record dossier
    | .guilt => ⟨fun _ => 0, dossier.charge⟩
    | w => injured w
  exact ⟨pardon, ⟨rfl, by decide⟩, rfl, rfl, rfl, rfl, initial_wounds .covenantFracture,
    substitutionary_satisfaction_countermodel.unresolved .covenantFracture (by decide) |>.1⟩

/-- At the recovered reading, one witness lacks effective delivery. The second has
effective delivery and the same encounter evidence with consent alone removed. -/
theorem covenant_repair_needs_both :
    ∃ a b : Communion dossier.crisis,
      SafeReconciliation a.encounter ∧ a.Recovered ∧ ¬ a.HasEffectiveDelivery ∧
      ¬ RepairedAt dossier .covenantFracture a ∧
      b.encounter = { a.encounter with evidence := { a.encounter.evidence with consent := ∅ } } ∧
      dossier.crisis.loss.wrong ∉ b.encounter.evidence.consent ∧
      b.Recovered ∧ b.HasEffectiveDelivery ∧
      ¬ RepairedAt dossier .covenantFracture b := by
  let a : Communion dossier.crisis :=
    ⟨reunion, { Example.initial.care with reading := restoredState.care.reading }⟩
  let b : Communion dossier.crisis :=
    ⟨{ reunion with evidence := { reunion.evidence with consent := ∅ } }, restoredState.care⟩
  have healed := remedies_succeed .covenantFracture
  have missing : ¬ a.HasEffectiveDelivery := fun ⟨_, hr, _⟩ => List.not_mem_nil hr
  have refused : dossier.crisis.loss.wrong ∉ b.encounter.evidence.consent := Set.notMem_empty _
  exact ⟨a, b, healed.1, healed.2.2, missing, fun h => missing h.2.1, rfl,
    refused, healed.2.2, healed.2.1, fun h => refused h.1.2.2.1⟩

def synthesis : List Wound := [.bondage, .alienation, .guilt, .covenantFracture]

/-- All four wounds are documented together before intervention and repaired
together afterward, each time in one incident state. The length bound counts
single-coordinate replacements in the specified plan language. -/
theorem integrated_synthesis_minimal :
    (∀ w, Documents injured w) ∧ Complete (course remedies injured synthesis) ∧
      synthesis.length = 4 ∧
      (∀ plan, Complete (course remedies injured plan) → synthesis.length ≤ plan.length) ∧
      RealizableRecord dossier injured ∧ RealizableRecord dossier (course remedies injured synthesis) := by
  have full : course remedies injured synthesis = remedies := by
    funext w
    have included : w ∈ synthesis := by cases w <;> decide
    simp [course_reading, included]
  rw [full]
  exact ⟨initial_wounds, remedies_succeed, rfl,
    fun _ h => complete_course_length remedies_succeed initial_wounds h,
    ⟨Example.initial, rfl⟩, ⟨restoredState, rfl⟩⟩

end

end Incident
end DDF.Theology.AtonementModelsComparativeTaxonomy
