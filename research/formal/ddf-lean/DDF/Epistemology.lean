/-!
# Epistemology and inferential status

Structural warrant records what a law requires across admissible models.
Directional preference additionally requires comparative evidence.
-/

namespace DDF.Epistemology

/-- Confessional adequacy against canonical and apostolic sources. -/
inductive ConfessionalAdequacy where
  | adequate
  | disputed
  | inadequate
  deriving DecidableEq, Repr

/-- Comparative public explanatory fit against shared evidence and strong rivals. -/
inductive PublicExplanatoryFit where
  | superiorFit
  | competitive
  | underdetermined
  | contradicted
  deriving DecidableEq, Repr

/-- Practical embodied fruit when an interpretation is enacted in life. -/
inductive EmbodiedFruit where
  | faithful
  | mixed
  | corrupt
  | untested
  deriving DecidableEq, Repr

/-- Logical and evidential relation between premises and conclusion. -/
inductive InferentialStatus where
  | entailed
  | excluded
  | abductivelyPreferred
  | compatible
  | underdetermined
  | inTension
  | contradicted
  deriving DecidableEq, Repr

/-- Origin of a claim's warrant. -/
inductive WarrantOrigin where
  | sourceEstablished
  | ddfInference
  | authorialJudgment
  | unknown
  deriving DecidableEq, Repr

/-- Eight inquiry profiles for classifying claims. -/
inductive InquiryProfile where
  | D -- Doctrine
  | C -- Canonical interpretation
  | M -- Method
  | E -- Empirical and historical evidence
  | H -- Human care and protection
  | S -- Institutions
  | A -- Public applications
  | X -- Disputed boundaries
  deriving DecidableEq, Repr

/-- Full three-axis assessment record for any claim or account. -/
structure Assessment where
  confessional : ConfessionalAdequacy
  publicFit : PublicExplanatoryFit
  fruit : EmbodiedFruit
  deriving DecidableEq, Repr

/-- A claim passes all three tests only when none of the three axes fails. -/
def Assessment.passesAllThree (a : Assessment) : Prop :=
  a.confessional = .adequate ∧
  (a.publicFit = .superiorFit ∨ a.publicFit = .competitive) ∧
  a.fruit = .faithful

/--
  Strength on embodied fruit cannot offset confessional inadequacy or public
  contradiction, and confessional adequacy cannot exempt a claim from public
  contradiction or corrupt fruit.
-/
theorem fruit_cannot_offset_confessional_failure (a : Assessment)
    (hConf : a.confessional = .inadequate) :
    ¬ a.passesAllThree := by
  intro ⟨h1, _, _⟩
  rw [hConf] at h1
  cases h1

theorem confessional_adequacy_cannot_exempt_public_contradiction (a : Assessment)
    (hPub : a.publicFit = .contradicted) :
    ¬ a.passesAllThree := by
  intro ⟨_, h2, _⟩
  rw [hPub] at h2
  rcases h2 with h | h <;> cases h

theorem confessional_and_public_strength_cannot_exempt_corrupt_fruit (a : Assessment)
    (hFruit : a.fruit = .corrupt) :
    ¬ a.passesAllThree := by
  intro ⟨_, _, h3⟩
  rw [hFruit] at h3
  cases h3

/-- Witness showing all three axes are independent: an account can have
    faithful fruit while being confessionally inadequate or publicly contradicted. -/
theorem assessments_are_independent_witness :
    ∃ a b c : Assessment,
      a.fruit = .faithful ∧ a.confessional = .inadequate ∧ ¬ a.passesAllThree ∧
      b.confessional = .adequate ∧ b.publicFit = .contradicted ∧ ¬ b.passesAllThree ∧
      c.passesAllThree := by
  refine ⟨
    { confessional := .inadequate, publicFit := .competitive, fruit := .faithful },
    { confessional := .adequate, publicFit := .contradicted, fruit := .faithful },
    { confessional := .adequate, publicFit := .superiorFit, fruit := .faithful },
    rfl, rfl, ?_, rfl, rfl, ?_, ?_⟩
  · exact fruit_cannot_offset_confessional_failure _ rfl
  · exact confessional_adequacy_cannot_exempt_public_contradiction _ rfl
  · exact ⟨rfl, Or.inl rfl, rfl⟩

/--
  A bridge between fields must specify what feature transfers, by what rule,
  at what scale, with negative controls, and with explicit failure conditions.
-/
structure CrossFieldBridge where
  featureSpecified : Bool
  transferRuleSpecified : Bool
  scaleSpecified : Bool
  negativeControlsPresent : Bool
  failureConditionStated : Bool
  disappearsWhenTyped : Bool
  absorbsCounterevidenceOnlyViaAdHocCorruption : Bool
  countsEveryOutcomeAsConfirmation : Bool
  /-- Records whether the bridge itself distinguishes the surviving accounts. -/
  discriminatesNoRival : Bool
  deriving DecidableEq, Repr

/-- A bridge earns structural warrant only if all five requirements hold and
    the three structural failure conditions are absent. -/
def CrossFieldBridge.earnsWarrant (b : CrossFieldBridge) : Prop :=
  b.featureSpecified = true ∧
  b.transferRuleSpecified = true ∧
  b.scaleSpecified = true ∧
  b.negativeControlsPresent = true ∧
  b.failureConditionStated = true ∧
  b.disappearsWhenTyped = false ∧
  b.absorbsCounterevidenceOnlyViaAdHocCorruption = false ∧
  b.countsEveryOutcomeAsConfirmation = false

/-- Map a bridge to its structural gate status.
    Structural adequacy alone establishes at most `.compatible`, never
    `.abductivelyPreferred`; use `statusUnder` below whenever directional
    comparative evidence against rivals is evaluated. -/
def CrossFieldBridge.status (b : CrossFieldBridge) : InferentialStatus :=
  if b.disappearsWhenTyped then .contradicted
  else if b.absorbsCounterevidenceOnlyViaAdHocCorruption then .inTension
  else if b.countsEveryOutcomeAsConfirmation then .underdetermined
  else if b.featureSpecified && b.transferRuleSpecified && b.scaleSpecified &&
          b.negativeControlsPresent && b.failureConditionStated then .compatible
  else .underdetermined

theorem bridge_structural_status_never_preferred (b : CrossFieldBridge) :
    b.status ≠ .abductivelyPreferred := by
  unfold CrossFieldBridge.status
  repeat (split <;> try decide)

/-- Direction of comparative evidence between the proposed bridge and its best rival. -/
inductive ComparativeDirection where
  | favorsProposed
  | favorsRival
  | neutral
  deriving DecidableEq, Repr

/-- Directional inferential status combining the structural checks
    with an independently supplied comparative evidence direction. A structurally sound bridge can earn
    `.abductivelyPreferred` only when comparative evidence actually favors the proposed
    account over its rival; neutral evidence yields `.underdetermined`, and evidence
    favoring the rival yields `.inTension`. -/
def CrossFieldBridge.statusUnder (b : CrossFieldBridge)
    (dir : ComparativeDirection) : InferentialStatus :=
  if b.disappearsWhenTyped then .contradicted
  else if b.absorbsCounterevidenceOnlyViaAdHocCorruption then .inTension
  else if b.countsEveryOutcomeAsConfirmation then .underdetermined
  else if b.featureSpecified && b.transferRuleSpecified && b.scaleSpecified &&
          b.negativeControlsPresent && b.failureConditionStated then
    match dir with
    | .favorsProposed => .abductivelyPreferred
    | .neutral => .underdetermined
    | .favorsRival => .inTension
  else .underdetermined

theorem bridge_directional_preference_iff (b : CrossFieldBridge)
    (dir : ComparativeDirection) :
    b.statusUnder dir = .abductivelyPreferred ↔
      b.earnsWarrant ∧ dir = .favorsProposed := by
  rcases b with ⟨f1, f2, f3, f4, f5, d, a, c, r⟩
  unfold CrossFieldBridge.statusUnder CrossFieldBridge.earnsWarrant
  cases d <;> cases a <;> cases c <;> cases dir <;> simp
  all_goals (cases f1 <;> cases f2 <;> cases f3 <;> cases f4 <;> cases f5 <;> simp)

theorem bridge_without_comparative_favor_never_preferred (b : CrossFieldBridge)
    (dir : ComparativeDirection) (hNotFav : dir ≠ .favorsProposed) :
    b.statusUnder dir ≠ .abductivelyPreferred := by
  intro hPref
  exact hNotFav ((bridge_directional_preference_iff b dir).mp hPref).2

/-- A structural defect blocks warrant even if the proposed comparison is favorable. -/
theorem bridge_failure_forbids_warrant (b : CrossFieldBridge)
    (hFail : b.disappearsWhenTyped = true ∨
             b.absorbsCounterevidenceOnlyViaAdHocCorruption = true ∨
             b.countsEveryOutcomeAsConfirmation = true) :
    ¬ b.earnsWarrant ∧
    (b.status = .contradicted ∨ b.status = .inTension ∨ b.status = .underdetermined) := by
  rcases hFail with h | h | h <;>
    simp [CrossFieldBridge.earnsWarrant, CrossFieldBridge.status, h] <;>
    repeat (split <;> simp_all)

/-- Agreement among surviving models preserves structural warrant. -/
theorem shared_law_preserves_structural_warrant (b : CrossFieldBridge) :
    ({ b with discriminatesNoRival := true }).earnsWarrant ↔ b.earnsWarrant := Iff.rfl

/-- A shared conservation or capacity law can exclude mechanisms while leaving
the surviving accounts tied on this observation. -/
theorem shared_law_compatible_under_neutral_comparison (b : CrossFieldBridge)
    (sound : b.earnsWarrant) :
    ({ b with discriminatesNoRival := true }).status = .compatible ∧
      ({ b with discriminatesNoRival := true }).statusUnder .neutral = .underdetermined := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, hd, ha, hc⟩ := sound
  simp [CrossFieldBridge.status, CrossFieldBridge.statusUnder, h₁, h₂, h₃, h₄, h₅, hd, ha, hc]

/-- A valid implication can have false premises and a false conclusion. -/
theorem validity_does_not_entail_soundness :
    ∃ (Premises Conclusion : Prop),
      (Premises → Conclusion) ∧ ¬ Premises ∧ ¬ Conclusion := by
  exact ⟨False, False, id, id, id⟩

theorem sound_deduction_requires_both_validity_and_true_premises
    (Premises Conclusion : Prop)
    (hValid : Premises → Conclusion)
    (hPrem : Premises) : Conclusion :=
  hValid hPrem

end DDF.Epistemology
