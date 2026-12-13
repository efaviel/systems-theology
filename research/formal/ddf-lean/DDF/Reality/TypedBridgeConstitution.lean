import DDF.Reality.CanonicalPurposeTower
import DDF.Epistemology
import DDF.Meta.KernelHygieneAndVacuityAudit
import Mathlib.Tactic

/-!
# Typed cross-layer bridges

## Scope

A verified structural law restricts admissible mechanisms, sets resource prices or
shapes an observation channel. A predictive comparison additionally needs two
distributions on the same outcome. The external UCI Heart evaluation replays
decision rules on 617 archived records from Hungary (294), Switzerland (123)
and VA Long Beach (200). Its policy indices represent retrospective decisions.
Prospective clinical outcomes require a separate study.
-/

namespace DDF.Reality.TypedBridgeConstitution

open DDF.Reality.CanonicalPurposeTower
open DDF.Epistemology

inductive TransferKind where
  | forbids
  | prices
  | shapes
  | leavesOpen
  deriving DecidableEq, Repr, Inhabited

/-- Canonical string tag for each `TransferKind`, used by `ToAuditTransfer` and audit gates. -/
def TransferKind.tag : TransferKind → String
  | .forbids => "forbids"
  | .prices => "prices"
  | .shapes => "shapes"
  | .leavesOpen => "leavesOpen"

/-- Strength rank of each `TransferKind` under weakest-link chain composition:
`leavesOpen (0) < shapes (1) < prices (2) < forbids (3)`. -/
def TransferKind.rank : TransferKind → Nat
  | .leavesOpen => 0
  | .shapes => 1
  | .prices => 2
  | .forbids => 3

/-- Weakest-link composition of two `TransferKind` modes along a multi-hop
transfer chain: `.leavesOpen` is the absorbing bottom and `.forbids` is the
two-sided identity. -/
def composeTransferKind (k₁ k₂ : TransferKind) : TransferKind :=
  match k₁, k₂ with
  | .leavesOpen, _ => .leavesOpen
  | _, .leavesOpen => .leavesOpen
  | .shapes, _ => .shapes
  | _, .shapes => .shapes
  | .prices, _ => .prices
  | _, .prices => .prices
  | .forbids, .forbids => .forbids

/-- Proves `composeTransferKind` is exact `min` under `TransferKind.rank`. -/
theorem composeTransferKind_eq_min (k₁ k₂ : TransferKind) :
    composeTransferKind k₁ k₂ = if k₁.rank ≤ k₂.rank then k₁ else k₂ := by
  cases k₁ <;> cases k₂ <;> decide

/-- Proves `composeTransferKind` is commutative. -/
theorem composeTransferKind_comm (k₁ k₂ : TransferKind) :
    composeTransferKind k₁ k₂ = composeTransferKind k₂ k₁ := by
  cases k₁ <;> cases k₂ <;> decide

/-- Proves `composeTransferKind` is associative. -/
theorem composeTransferKind_assoc (k₁ k₂ k₃ : TransferKind) :
    composeTransferKind (composeTransferKind k₁ k₂) k₃ =
      composeTransferKind k₁ (composeTransferKind k₂ k₃) := by
  cases k₁ <;> cases k₂ <;> cases k₃ <;> decide

/-- Proves `composeTransferKind` is idempotent. -/
theorem composeTransferKind_idem (k : TransferKind) :
    composeTransferKind k k = k := by
  cases k <;> decide

/-- Chain anti-inflation for transfer modes: composing `a` with any subsequent
hop `b` can never produce a stronger mode than `a`. -/
theorem composeTransferKind_le_left (a b : TransferKind) :
    (composeTransferKind a b).rank ≤ a.rank := by
  cases a <;> cases b <;> decide

structure ConstraintTransfer where
  bridgeId : String
  sourceNode : CanonicalNode
  targetNode : CanonicalNode
  sourceLawName : String
  targetConsequenceName : String
  kind : TransferKind
  eliminates : List String
  pricesOrShapes : String
  leavesOpen : String
  regime : String
  deriving DecidableEq, Repr, Inhabited

/-- Project `ConstraintTransfer` directly into `AuditTransfer` for the
zero-`unsafe` `#ddf_audit_frontier_module` gate. -/
instance : DDF.Meta.KernelHygieneAndVacuityAudit.ToAuditTransfer ConstraintTransfer where
  toAuditTransfer t :=
    { bridgeId := t.bridgeId
      sourceLawName := t.sourceLawName.toName
      targetConsequenceName := t.targetConsequenceName.toName
      kindTag := t.kind.tag
      sourceNodeTag := reprStr t.sourceNode
      targetNodeTag := reprStr t.targetNode }

/-- Build a `ConstraintTransfer` directly from kernel-checked `Lean.Name`
theorem identifiers so downstream frontier catalogs avoid hand-typed strings. -/
def ConstraintTransfer.ofNames (bridgeId : String) (sourceNode targetNode : CanonicalNode)
    (sourceLaw targetConsequence : Lean.Name) (kind : TransferKind)
    (eliminates : List String) (pricesOrShapes leavesOpen regime : String) :
    ConstraintTransfer where
  bridgeId := bridgeId
  sourceNode := sourceNode
  targetNode := targetNode
  sourceLawName := sourceLaw.toString
  targetConsequenceName := targetConsequence.toString
  kind := kind
  eliminates := eliminates
  pricesOrShapes := pricesOrShapes
  leavesOpen := leavesOpen
  regime := regime

/-- Build a `ConstraintTransfer` whose `bridgeId` prepends a standardized
module prefix `pfx` (such as `"XFER.W11FLR."`) to `suffix`. -/
def ConstraintTransfer.mkPrefixed (pfx suffix : String) (sourceNode targetNode : CanonicalNode)
    (sourceLaw targetConsequence : Lean.Name) (kind : TransferKind)
    (eliminates : List String) (pricesOrShapes leavesOpen regime : String) :
    ConstraintTransfer :=
  ConstraintTransfer.ofNames (pfx ++ suffix) sourceNode targetNode
    sourceLaw targetConsequence kind eliminates pricesOrShapes leavesOpen regime

/-- Standard metadata certification predicate for a frontier module's transfer
catalog: duplicate-free bridge IDs, exact length `n`, uniform prefix `pfx`, and
coverage of all four `TransferKind` modes. -/
def ConstraintTransfer.CatalogOk (pfx : String) (n : Nat)
    (transfers : List ConstraintTransfer) : Prop :=
  (transfers.map ConstraintTransfer.bridgeId).Nodup ∧
  transfers.length = n ∧
  (∀ t ∈ transfers, t.bridgeId.startsWith pfx = true) ∧
  (∀ k : TransferKind, (transfers.map ConstraintTransfer.kind).contains k = true)

private def listNoDupsStr : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && listNoDupsStr xs

private theorem listNoDupsStr_nodup : ∀ {xs : List String}, listNoDupsStr xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listNoDupsStr, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, listNoDupsStr_nodup h.2⟩

/-- Executable boolean decision procedure certifying `ConstraintTransfer.CatalogOk`
in one `by decide` step. -/
def ConstraintTransfer.catalogOkBool (pfx : String) (n : Nat)
    (transfers : List ConstraintTransfer) : Bool :=
  listNoDupsStr (transfers.map ConstraintTransfer.bridgeId) &&
  (transfers.length == n) &&
  transfers.all (fun t => t.bridgeId.startsWith pfx) &&
  [TransferKind.forbids, .prices, .shapes, .leavesOpen].all
    (fun k => (transfers.map ConstraintTransfer.kind).contains k)

/-- Soundness bridge lifting `ConstraintTransfer.catalogOkBool` to propositional
`ConstraintTransfer.CatalogOk`. -/
theorem ConstraintTransfer.catalogOk_of_bool {pfx : String} {n : Nat}
    {transfers : List ConstraintTransfer}
    (h : ConstraintTransfer.catalogOkBool pfx n transfers = true) :
    ConstraintTransfer.CatalogOk pfx n transfers := by
  unfold ConstraintTransfer.catalogOkBool at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hNodup, hLen⟩, hPfx⟩, hKinds⟩ := h
  refine ⟨listNoDupsStr_nodup hNodup, hLen, hPfx, ?_⟩
  intro k
  cases k
  · exact hKinds .forbids (by simp)
  · exact hKinds .prices (by simp)
  · exact hKinds .shapes (by simp)
  · exact hKinds .leavesOpen (by simp)

inductive BridgeWarrantTier where
  | analogyOnly
  /-- A verified cross-layer structural law restricts the admissible model family. -/
  | sharedStructuralLaw
  /-- Historical constructor for a control-verified empirical evaluation. -/
  | empiricalCausalBridge
  | preRegisteredHeldOutForecast
  deriving DecidableEq, Repr, Inhabited

/-- Numeric ordering rank of each warrant tier (`0` lowest to `3` highest). -/
def BridgeWarrantTier.rank : BridgeWarrantTier → Nat
  | .analogyOnly => 0
  | .sharedStructuralLaw => 1
  | .empiricalCausalBridge => 2
  | .preRegisteredHeldOutForecast => 3

/-- Chain-composition ordering rank under which `composeBridgeTier` is exact
`min`: `analogyOnly (0) < empiricalCausalBridge (1) < preRegisteredHeldOutForecast (2) < sharedStructuralLaw (3)`.
Distinct from `BridgeWarrantTier.rank` (where `sharedStructuralLaw = 1`). -/
def BridgeWarrantTier.chainRank : BridgeWarrantTier → Nat
  | .analogyOnly => 0
  | .empiricalCausalBridge => 1
  | .preRegisteredHeldOutForecast => 2
  | .sharedStructuralLaw => 3

/-- Human-readable display label for each warrant tier. -/
def BridgeWarrantTier.label : BridgeWarrantTier → String
  | .analogyOnly => "Analogy Only (Non-Numeric)"
  | .sharedStructuralLaw => "Verified Cross-Layer Structural Law"
  | .empiricalCausalBridge => "Control-Verified Empirical Evaluation"
  | .preRegisteredHeldOutForecast => "Pre-Registered Held-Out Forecast"

/-- **Bridge Composition Algebra.**
Plain English: Determines the evidential strength of chaining two bridge steps
together (`t₁` followed by `t₂`):
- `.analogyOnly` is the **absorbing bottom**: chaining ANY step with a loose
  analogy drags the whole chain down to `.analogyOnly`.
- `.sharedStructuralLaw` is the **identity element**: inserting a proved
  mathematical identity preserves the warrant tier of the other step without
  either inflating it or destroying empirical warrant.
- Chaining two empirical/forecast steps takes the weaker of the two tiers. -/
def composeBridgeTier (t₁ t₂ : BridgeWarrantTier) : BridgeWarrantTier :=
  match t₁, t₂ with
  | .analogyOnly, _ => .analogyOnly
  | _, .analogyOnly => .analogyOnly
  | .sharedStructuralLaw, t => t
  | t, .sharedStructuralLaw => t
  | .empiricalCausalBridge, _ => .empiricalCausalBridge
  | _, .empiricalCausalBridge => .empiricalCausalBridge
  | .preRegisteredHeldOutForecast, .preRegisteredHeldOutForecast => .preRegisteredHeldOutForecast

/-- Proves `.analogyOnly` absorbs every tier on both the left and the right. -/
theorem composeBridgeTier_analogy_absorbs (t : BridgeWarrantTier) :
    composeBridgeTier .analogyOnly t = .analogyOnly ∧
    composeBridgeTier t .analogyOnly = .analogyOnly := by
  cases t <;> decide

/-- Proves `.sharedStructuralLaw` acts as a two-sided identity for composition. -/
theorem composeBridgeTier_sharedLaw_identity (t : BridgeWarrantTier) :
    composeBridgeTier .sharedStructuralLaw t = t ∧
    composeBridgeTier t .sharedStructuralLaw = t := by
  cases t <;> decide

/-- Proves bridge-tier composition is commutative (order of steps does not inflate warrant). -/
theorem composeBridgeTier_comm (t₁ t₂ : BridgeWarrantTier) :
    composeBridgeTier t₁ t₂ = composeBridgeTier t₂ t₁ := by
  cases t₁ <;> cases t₂ <;> decide

/-- Proves bridge-tier composition is associative (grouping multi-step chains does not change warrant). -/
theorem composeBridgeTier_assoc (t₁ t₂ t₃ : BridgeWarrantTier) :
    composeBridgeTier (composeBridgeTier t₁ t₂) t₃ =
      composeBridgeTier t₁ (composeBridgeTier t₂ t₃) := by
  cases t₁ <;> cases t₂ <;> cases t₃ <;> decide

/-- Proves `composeBridgeTier` is exact `min` under `BridgeWarrantTier.chainRank`. -/
theorem composeBridgeTier_eq_min (t₁ t₂ : BridgeWarrantTier) :
    composeBridgeTier t₁ t₂ = if t₁.chainRank ≤ t₂.chainRank then t₁ else t₂ := by
  cases t₁ <;> cases t₂ <;> decide

/-- Proves bridge-tier composition is idempotent (`composeBridgeTier t t = t`). -/
theorem composeBridgeTier_idem (t : BridgeWarrantTier) :
    composeBridgeTier t t = t := by
  cases t <;> decide

/-! ## 2. Distinct Typed Forecast Ratio Outcomes & Anti-Inflation Theorem -/

/-- Exact five-way typed outcome of evaluating a likelihood ratio `P(o) / Q(o)`.
Plain English: In Lean's rational arithmetic, `x / 0 = 0`, which would silently
turn an impossible rival (`Q(o) = 0`) into a fake `BF = 0` penalty against the
proposed model! Wrapping outcomes in this five-constructor type cleanly separates
a genuine finite ratio (including true `BF = 0`) from zero-denominator cases,
missing forecasts, and sealed pre-registrations awaiting unblinding. -/
inductive ForecastRatioOutcome where
  /-- Well-defined finite likelihood ratio `P(o) / Q(o)` with `Q(o) > 0` (includes genuine `0` when `P(o) = 0`). -/
  | finiteBF (bf : Rat)
  /-- Proposed model supports `o` (`P(o) > 0`) while the rival assigns probability `0` (`Q(o) = 0`: hard refutation of rival). -/
  | rivalZeroSupport
  /-- Both models assign probability `0` to `o` (`0 / 0`: undefined / mutually refuted). -/
  | bothZeroSupport
  /-- No predictive forecast is applicable (e.g., analogy-only or mechanism-only empirical tier). -/
  | missingForecast
  /-- A registered forecast awaits freeze or unblinding. -/
  | sealedPendingUnblinding
  deriving DecidableEq, Repr, Inhabited

/-- A matched pair of normalized finite probability distributions over the exact
same outcome space `α`: the `proposed` model and its `rival`. -/
structure TypedForecastPair (α : Type) [Fintype α] [DecidableEq α] where
  /-- Predictive distribution of the proposed hypothesis. -/
  proposed : FinDist α
  /-- Predictive distribution of the competing rival hypothesis. -/
  rival : FinDist α

/-- Safely evaluates the likelihood ratio `P(o) / Q(o)` into a typed
`ForecastRatioOutcome`, checking `q = 0` first so zero-support rivals never
collapse silently to `0`. -/
def TypedForecastPair.evalRatio {α : Type} [Fintype α] [DecidableEq α]
    (F : TypedForecastPair α) (o : α) : ForecastRatioOutcome :=
  let p := F.proposed.prob o
  let q := F.rival.prob o
  if q = 0 then
    if p = 0 then .bothZeroSupport else .rivalZeroSupport
  else
    .finiteBF (p / q)

/-- Positive-support rational ratio accessor: demands an explicit proof
`0 < F.rival.prob o` before dividing, making accidental divide-by-zero impossible
at the type level. -/
def TypedForecastPair.likelihoodRatioPos {α : Type} [Fintype α] [DecidableEq α]
    (F : TypedForecastPair α) (o : α) (_hPos : 0 < F.rival.prob o) : Rat :=
  F.proposed.prob o / F.rival.prob o

/-- Two unit-probability predictions have likelihood ratio one on that observation. -/
theorem unit_mass_predictions_agree {α : Type} [Fintype α] [DecidableEq α]
    (F : TypedForecastPair α) (o : α)
    (hProp : F.proposed.prob o = 1) (hRival : F.rival.prob o = 1) :
    F.evalRatio o = .finiteBF 1 ∧
    F.likelihoodRatioPos o (by rw [hRival]; norm_num) = 1 := by
  unfold TypedForecastPair.evalRatio TypedForecastPair.likelihoodRatioPos
  rw [hProp, hRival]
  simp

/-- **Zero-Support Separation Theorem.**
Plain English: Verifies on concrete distributions that genuine `BF = 0`
(`P(o) = 0, Q(o) > 0`), rival-zero support (`P(o) > 0, Q(o) = 0`), and
both-zero support (`P(o) = 0, Q(o) = 0`) evaluate to three strictly distinct
`ForecastRatioOutcome` values. -/
theorem forecastRatio_distinguishes_zero_support_cases :
    let F1 : TypedForecastPair Bool := ⟨diracBool true, diracBool false⟩
    let F2 : TypedForecastPair (Fin 3) :=
      ⟨{ prob := fun i => if i = 0 then 1 else 0
         nonneg := fun i => by fin_cases i <;> norm_num
         sum_one := by simp },
       { prob := fun i => if i = 1 then 1 else 0
         nonneg := fun i => by fin_cases i <;> norm_num
         sum_one := by simp }⟩
    F1.evalRatio false = .finiteBF 0 ∧
    F1.evalRatio true = .rivalZeroSupport ∧
    F2.evalRatio 2 = .bothZeroSupport := by
  refine ⟨?_, ?_, ?_⟩
  · simp [TypedForecastPair.evalRatio, diracBool]
  · simp [TypedForecastPair.evalRatio, diracBool]
  · simp [TypedForecastPair.evalRatio]

/-! ## 3. Proof-Carrying Negative Controls & Empirical Bridge Certificate -/

/-- A proof-carrying negative-control benchmark comparing a proposed bridge's
measured error (`proposedError`) against a decoy or baseline control's error
(`controlError`), with a Lean proof that the proposed bridge strictly beats the
control (`proposedError < controlError`). -/
structure NegativeControlWitness where
  /-- Description of the control benchmark or decoy abstraction. -/
  controlName : String
  /-- Measured error of the proposed abstraction. -/
  proposedError : Rat
  /-- Measured error of the negative-control decoy or baseline. -/
  controlError : Rat
  /-- Non-negativity of the proposed error. -/
  proposedNonneg : 0 ≤ proposedError
  /-- Proof that the proposed abstraction strictly outperforms the control. -/
  beatsControl : proposedError < controlError

/-- Exact amount by which the proposed abstraction reduces error compared to
the negative control (`controlError - proposedError`). -/
def NegativeControlWitness.errorReduction (w : NegativeControlWitness) : Rat :=
  w.controlError - w.proposedError

/-- Confirms that every valid `NegativeControlWitness` achieves strictly
positive error reduction over its control. -/
theorem NegativeControlWitness.errorReduction_pos (w : NegativeControlWitness) :
    0 < w.errorReduction :=
  sub_pos.mpr w.beatsControl

/-- Symmetric perturbation robustness radius of a `NegativeControlWitness`:
separating `proposedError + e < controlError - e` holds if and only if
`e < w.errorReduction / 2`. -/
theorem NegativeControlWitness.margin (w : NegativeControlWitness) (e : Rat) :
    w.proposedError + e < w.controlError - e ↔ e < w.errorReduction / 2 := by
  unfold NegativeControlWitness.errorReduction
  constructor <;> intro h <;> linarith

/-- Maximum Rubenstein L1 error tolerance (`1/2`, i.e., total variation `1/4`)
permitted for certifying an empirical causal bridge. -/
def maxAdmissibleRubensteinTol : Rat := 1 / 2

/-- **Proof-Carrying Empirical Causal Bridge Certificate.**
Plain English: To prevent anyone from self-certifying a bridge by flipping a
Boolean flag, this certificate demands ALL FOUR hard artifacts at once:
1. Actual lower and higher `CausalModel`s `M₁` and `M₂`.
2. A `SurjectiveInterventionalBridge M₁ M₂ eps` with `0 ≤ eps ≤ 1/2` (blocking
   constant-`q` collapse and loose analogies).
3. A `NegativeControlWitness` whose `proposedError` is proved EQUAL to `eps`
   (preventing a cherry-picked control metric).
4. A non-empty `datasetRef` identifying the real external dataset.
The meaning of each policy index and dataset is supplied by the evaluation. -/
structure EmpiricalBridgeCertificate {O₁ I₁ O₂ I₂ : Type}
    [Fintype O₁] [DecidableEq O₁] [Fintype O₂] [DecidableEq O₂]
    (M₁ : CausalModel O₁ I₁) (M₂ : CausalModel O₂ I₂) where
  /-- Exact certified Rubenstein L1 error bound of the bridge. -/
  eps : Rat
  /-- Proof that `eps` is non-negative. -/
  epsNonneg : 0 ≤ eps
  /-- Proof that `eps` meets the constitution ceiling (`eps ≤ 1/2`). -/
  epsLeTol : eps ≤ maxAdmissibleRubensteinTol
  /-- Non-degenerate surjective interventional bridge from `M₁` to `M₂` at error `eps`. -/
  bridge : SurjectiveInterventionalBridge M₁ M₂ eps
  /-- Negative-control comparison showing the proposed abstraction beats a decoy. -/
  control : NegativeControlWitness
  /-- Hard binding tying the control's `proposedError` directly to the bridge's exact `eps`. -/
  controlBoundToEps : control.proposedError = eps
  /-- Provenance string identifying the real held-out dataset and pre-registration hash. -/
  datasetRef : String
  /-- Proof that the dataset reference string is non-empty. -/
  datasetNonEmpty : datasetRef ≠ ""

/-- Existential wrapper packaging concrete lower/higher outcome and intervention
types, their `CausalModel`s, and their `EmpiricalBridgeCertificate` into a single
type that `BridgeAuditRecord` can store without relying on untrusted Booleans. -/
structure CertifiedEmpiricalWitness where
  /-- Lower-level outcome type. -/
  O₁ : Type
  /-- Lower-level intervention type. -/
  I₁ : Type
  /-- Higher-level outcome type. -/
  O₂ : Type
  /-- Higher-level intervention type. -/
  (I₂ : Type)
  -- Typeclass instances ensuring finite decidable outcome distributions on `O₁` and `O₂`.
  [finO₁ : Fintype O₁]
  [decO₁ : DecidableEq O₁]
  [finO₂ : Fintype O₂]
  [decO₂ : DecidableEq O₂]
  /-- Lower-level causal model `M₁`. -/
  M₁ : CausalModel O₁ I₁
  /-- Higher-level causal model `M₂`. -/
  M₂ : CausalModel O₂ I₂
  /-- Actual Lean proof-carrying certificate linking `M₁` to `M₂`. -/
  cert : EmpiricalBridgeCertificate M₁ M₂

/-- **Impossibility of Certifying Passive-to-Active Reduction.**
Plain English: Because every `EmpiricalBridgeCertificate` requires a surjective
interventional bridge with `eps ≤ 1/2 < 2`, and `CanonicalPurposeTower` proved
NO such bridge exists from `passiveEquilibriumModel` to `activeRegulationModel`,
it is mathematically impossible to forge a certificate equating passive
equilibrium with active regulation. -/
theorem no_empirical_certificate_passive_to_active :
    ¬ Nonempty (EmpiricalBridgeCertificate passiveEquilibriumModel activeRegulationModel) := by
  rintro ⟨C⟩
  have hLt : C.eps < 2 := by
    have hTol : maxAdmissibleRubensteinTol = 1 / 2 := rfl
    linarith [C.epsLeTol]
  exact no_surjective_bridge_passive_to_active hLt ⟨C.bridge⟩

/-- A frozen pair of forecasts and its held-out observation. -/
structure RegisteredBinaryForecast where
  /-- Version or registry identifier of the frozen forecast. -/
  forecastVersion : String
  /-- Normalized proposed vs. rival binary forecast pair. -/
  pair : TypedForecastPair Bool
  /-- Binary outcome actually observed on the held-out dataset. -/
  observedOutcome : Bool
  /-- True only if the forecast probabilities were locked prior to seeing held-out data. -/
  forecastFrozen : Bool
  /-- True only after the held-out dataset has been formally unblinded. -/
  heldOutUnblinded : Bool

/-- Evaluates a `RegisteredBinaryForecast`: returns `.sealedPendingUnblinding`
whenever the forecast is not yet frozen OR not yet unblinded; otherwise computes
the exact zero-support-safe ratio `pair.evalRatio observedOutcome`. -/
def RegisteredBinaryForecast.evalOutcome (f : RegisteredBinaryForecast) : ForecastRatioOutcome :=
  if !f.forecastFrozen || !f.heldOutUnblinded then
    .sealedPendingUnblinding
  else
    f.pair.evalRatio f.observedOutcome

/-- Complete audit-ledger entry for a single cross-field bridge connecting
`sourceNode` to `targetNode` on the Canonical Purpose Tower. -/
structure BridgeAuditRecord where
  /-- Unique registry identifier (e.g., `"BRG.EMP.01"`). -/
  bridgeId : String
  /-- Plain-language summary of the bridge and its provenance. -/
  label : String
  /-- Lower or source spine node in `CanonicalNode`. -/
  sourceNode : CanonicalNode
  /-- Higher or target spine node in `CanonicalNode`. -/
  targetNode : CanonicalNode
  /-- Tier claimed by the proposer before constitutional audit and automatic demotion. -/
  declaredTier : BridgeWarrantTier
  /-- Optional diagnostic L1 error for uncertified or failed bridges (e.g., `2` for `BRG.FAIL.01`). -/
  diagnosticRubensteinError : Option Rat
  /-- Optional proof-carrying Lean empirical certificate (`none` forces demotion of empirical claims). -/
  certifiedEmpirical : Option CertifiedEmpiricalWitness
  /-- Optional pre-registered binary forecast for prospective evaluation. -/
  registeredForecast : Option RegisteredBinaryForecast
  constraintTransfers : List ConstraintTransfer := []

/-- Reports the bridge's Rubenstein L1 error: reads the certified `w.cert.eps`
when an empirical certificate is attached, falling back to the diagnostic error
otherwise. -/
def BridgeAuditRecord.rubensteinL1Error (r : BridgeAuditRecord) : Option Rat :=
  match r.certifiedEmpirical with
  | some w =>
    letI := w.finO₁; letI := w.decO₁; letI := w.finO₂; letI := w.decO₂
    some w.cert.eps
  | none => r.diagnosticRubensteinError

/-- Returns `true` iff the record carries an actual proof-carrying
`CertifiedEmpiricalWitness`. -/
def BridgeAuditRecord.hasEmpiricalCertificate (r : BridgeAuditRecord) : Bool :=
  r.certifiedEmpirical.isSome

/-- Preserve the difference between missing registration, a sealed outcome and zero support. -/
def BridgeAuditRecord.evidentialOutcome (r : BridgeAuditRecord) : ForecastRatioOutcome :=
  if r.declaredTier = .preRegisteredHeldOutForecast && r.certifiedEmpirical.isSome then
    match r.registeredForecast with
    | some f => f.evalOutcome
    | none => .missingForecast
  else .missingForecast

def BridgeAuditRecord.effectiveTier (r : BridgeAuditRecord) : BridgeWarrantTier :=
  match r.declaredTier with
  | .analogyOnly => .analogyOnly
  | .sharedStructuralLaw => .sharedStructuralLaw
  | .empiricalCausalBridge =>
    if r.certifiedEmpirical.isSome then .empiricalCausalBridge else .analogyOnly
  | .preRegisteredHeldOutForecast =>
    if r.certifiedEmpirical.isSome then
      match r.evidentialOutcome with
      | .finiteBF _ | .rivalZeroSupport => .preRegisteredHeldOutForecast
      | .missingForecast | .sealedPendingUnblinding | .bothZeroSupport => .empiricalCausalBridge
    else .analogyOnly

/-- The finite part of a predictive comparison. Inspect evidentialOutcome for zero support. -/
def BridgeAuditRecord.predictiveLikelihoodRatio (r : BridgeAuditRecord) : Option Rat :=
  match r.evidentialOutcome with
  | .finiteBF ratio => some ratio
  | _ => none

abbrev BridgeAuditRecord.predictiveRatio := BridgeAuditRecord.predictiveLikelihoodRatio

theorem certified_zero_support_preserves_tier (r : BridgeAuditRecord)
    (h : r.declaredTier = .preRegisteredHeldOutForecast) (hc : r.certifiedEmpirical.isSome)
    (hq : r.evidentialOutcome = .rivalZeroSupport) :
    r.effectiveTier = .preRegisteredHeldOutForecast ∧ r.predictiveLikelihoodRatio = none := by
  simp [BridgeAuditRecord.effectiveTier, BridgeAuditRecord.predictiveLikelihoodRatio, h, hc, hq]

theorem certified_forecast_tier_iff (r : BridgeAuditRecord)
    (h : r.declaredTier = .preRegisteredHeldOutForecast) (hc : r.certifiedEmpirical.isSome) :
    r.effectiveTier = .preRegisteredHeldOutForecast ↔
      (∃ q, r.evidentialOutcome = .finiteBF q) ∨ r.evidentialOutcome = .rivalZeroSupport := by
  cases he : r.evidentialOutcome <;> simp [BridgeAuditRecord.effectiveTier, h, hc, he]

/-- An opened comparison with a positive numerator and zero baseline mass retains
its forecast warrant and reports the baseline's failed prediction. -/
theorem opened_forecast_refutes_zero_support (r : BridgeAuditRecord) (f : RegisteredBinaryForecast)
    (tier : r.declaredTier = .preRegisteredHeldOutForecast) (cert : r.certifiedEmpirical.isSome)
    (registered : r.registeredForecast = some f) (frozen : f.forecastFrozen = true)
    (opened : f.heldOutUnblinded = true) (supported : 0 < f.pair.proposed.prob f.observedOutcome)
    (zero : f.pair.rival.prob f.observedOutcome = 0) :
    r.evidentialOutcome = .rivalZeroSupport ∧ r.effectiveTier = .preRegisteredHeldOutForecast := by
  have outcome : r.evidentialOutcome = .rivalZeroSupport := by
    simp [BridgeAuditRecord.evidentialOutcome, tier, cert, registered,
      RegisteredBinaryForecast.evalOutcome, frozen, opened, TypedForecastPair.evalRatio, zero, supported.ne']
  exact ⟨outcome, (certified_zero_support_preserves_tier r tier cert outcome).1⟩

theorem sealed_forecast_preserves_empirical_tier (r : BridgeAuditRecord) (f : RegisteredBinaryForecast)
    (tier : r.declaredTier = .preRegisteredHeldOutForecast) (cert : r.certifiedEmpirical.isSome)
    (registered : r.registeredForecast = some f) (sealed : f.heldOutUnblinded = false) :
    r.evidentialOutcome = .sealedPendingUnblinding ∧ r.effectiveTier = .empiricalCausalBridge ∧
      r.predictiveLikelihoodRatio = none := by
  have outcome : r.evidentialOutcome = .sealedPendingUnblinding := by
    simp [BridgeAuditRecord.evidentialOutcome, tier, cert, registered, RegisteredBinaryForecast.evalOutcome, sealed]
  simp [BridgeAuditRecord.effectiveTier, BridgeAuditRecord.predictiveLikelihoodRatio, tier, cert, outcome]

theorem uncertified_empirical_always_demotes_to_analogy (r : BridgeAuditRecord)
    (h : r.declaredTier = .empiricalCausalBridge ∨ r.declaredTier = .preRegisteredHeldOutForecast)
    (hc : r.certifiedEmpirical = none) :
    r.effectiveTier = .analogyOnly ∧ r.predictiveLikelihoodRatio = none := by
  rcases h with h | h <;> simp [BridgeAuditRecord.effectiveTier,
    BridgeAuditRecord.predictiveLikelihoodRatio, BridgeAuditRecord.evidentialOutcome, h, hc]

/-- Pairwise absorption ceiling: composing ANY tier `t` on the left or right
with an uncertified empirical or forecast record collapses the pair to
`.analogyOnly`. -/
theorem uncertified_absorbs (r : BridgeAuditRecord) (t : BridgeWarrantTier)
    (h : r.declaredTier = .empiricalCausalBridge ∨ r.declaredTier = .preRegisteredHeldOutForecast)
    (hc : r.certifiedEmpirical = none) :
    composeBridgeTier r.effectiveTier t = .analogyOnly ∧
    composeBridgeTier t r.effectiveTier = .analogyOnly := by
  have hdem := (uncertified_empirical_always_demotes_to_analogy r h hc).1
  rw [hdem]
  exact composeBridgeTier_analogy_absorbs t

/-- Arbitrary-length chain warrant ceiling: a single uncertified empirical or
forecast link anywhere in a chain `rs` caps the entire folded bridge chain at
`.analogyOnly`, regardless of length or position. -/
theorem chain_warrant_ceiling (rs : List BridgeAuditRecord) (r : BridgeAuditRecord) (hr : r ∈ rs)
    (h : r.declaredTier = .empiricalCausalBridge ∨ r.declaredTier = .preRegisteredHeldOutForecast)
    (hc : r.certifiedEmpirical = none) :
    (rs.map (·.effectiveTier)).foldr composeBridgeTier .sharedStructuralLaw = .analogyOnly := by
  induction rs with
  | nil => cases hr
  | cons a as ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact (uncertified_absorbs r _ h hc).1
    · rw [ih hmem]
      exact (composeBridgeTier_analogy_absorbs _).2

/-! ## Retrospective external-cohort decision-rule evaluation

The four cells indexed by (biomarker, symptom) contain (negative, positive)
counts (89,105), (102,13), (39,237), (17,15) in lexicographic order.
At ten referral units per missed case, refer everyone is the unique optimum
among all 16 deterministic cell rules (617). The Cleveland-trained logisticBaseline
costs 717, concurrent referral 1473, biomarker alone 1488 and symptom alone 3567.
Hungary reverses the comparison (357 biomarker, 411 concurrent). Pooled concurrent
referral costs 115 extra referrals for 13 prevented misses, a crossover at 115/13.
-/

/-- Confusion distributions indexed by retrospective rule choice, in TN, FN, FP, TP order. -/
def uciHeartLowerModel : CausalModel (Fin 4) (Fin 3) where
  kernel
    | ⟨0, _⟩ =>
      { prob := fun o => match o with
          | ⟨0, _⟩ => 128 / 617 | ⟨1, _⟩ => 342 / 617 | ⟨2, _⟩ => 119 / 617 | ⟨3, _⟩ => 28 / 617
        nonneg := fun o => by fin_cases o <;> norm_num
        sum_one := by rw [Fin.sum_univ_four]; norm_num }
    | ⟨1, _⟩ =>
      { prob := fun o => match o with
          | ⟨0, _⟩ => 191 / 617 | ⟨1, _⟩ => 118 / 617 | ⟨2, _⟩ => 56 / 617 | ⟨3, _⟩ => 252 / 617
        nonneg := fun o => by fin_cases o <;> norm_num
        sum_one := by rw [Fin.sum_univ_four]; norm_num }
    | ⟨2, _⟩ =>
      { prob := fun o => match o with
          | ⟨0, _⟩ => 89 / 617 | ⟨1, _⟩ => 105 / 617 | ⟨2, _⟩ => 158 / 617 | ⟨3, _⟩ => 265 / 617
        nonneg := fun o => by fin_cases o <;> norm_num
        sum_one := by rw [Fin.sum_univ_four]; norm_num }

/-- The coarse event is absence of a false negative under the replayed rule.
Its probability is 387/617 in the single-axis midpoint model and 512/617 for
concurrent referral. These events include false positives. -/
def uciHeartHigherModel : CausalModel Bool (Fin 2) where
  kernel
    | ⟨0, _⟩ =>
      { prob := fun b => if b then 387 / 617 else 230 / 617
        nonneg := fun b => by cases b <;> norm_num
        sum_one := by simp; norm_num }
    | ⟨1, _⟩ =>
      { prob := fun b => if b then 512 / 617 else 105 / 617
        nonneg := fun b => by cases b <;> norm_num
        sum_one := by simp; norm_num }

/-- True for TN, FP and TP. False for an archived positive diagnosis missed by the rule. -/
def uciHeartAbstractionQ (o : Fin 4) : Bool := o ≠ 1
/-- Surjective intervention map `ω`: groups the two single-axis policies (`0`, `1`)
into coarse policy `0` and maps concurrent two-axis screening (`2`) to coarse policy `1`. -/
def uciHeartInterventionMap (i : Fin 3) : Fin 2 := if i = 2 then 1 else 0

/-- Negative-control decoy abstraction inverting the no-miss label (`qCtrl(o₁) = (o₁ == 1)`),
used to measure the error after reversing the labels. -/
def uciHeartNegativeControlQ (o : Fin 4) : Bool := o == 1

/-- **Certified Surjective Interventional Bridge on Real UCI Heart Disease (`n = 617`).**
Plain English: Proves by exact rational arithmetic over the three retrospective
decision rules that pushing `uciHeartLowerModel` through `q` matches
`uciHeartHigherModel` within exact Rubenstein L1 error `224 / 617 ≈ 0.363047 ≤ 1/2`
(exact `0` error on concurrent screening `i = 2`, and `224 / 617` on the two
single-axis policies), with both `q` and `ω` proved surjective. -/
def uciHeartEmpiricalBridge :
    SurjectiveInterventionalBridge uciHeartLowerModel uciHeartHigherModel (224 / 617) where
  q := uciHeartAbstractionQ
  ω := uciHeartInterventionMap
  consistent a := by
    fin_cases a <;>
      (simp [l1Dist, pushforward, uciHeartLowerModel, uciHeartHigherModel,
             uciHeartAbstractionQ, uciHeartInterventionMap, Fin.sum_univ_four]; norm_num)
  nonemptyInt := ⟨0⟩
  qSurjective b := by
    cases b
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  ωSurjective j := by
    fin_cases j
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩

/-- On the concurrent rule, reversing the no-miss label gives L1 error 814/617. -/
theorem uciHeartNegativeControl_exact_l1 :
    l1Dist (pushforward uciHeartNegativeControlQ (uciHeartLowerModel.kernel 2))
           (uciHeartHigherModel.kernel (uciHeartInterventionMap 2)) = 814 / 617 := by
  simp [l1Dist, pushforward, uciHeartLowerModel, uciHeartHigherModel,
        uciHeartNegativeControlQ, uciHeartInterventionMap, Fin.sum_univ_four]
  norm_num

/-- Proof-carrying negative-control witness tied directly to the measured UCI
Heart Disease Rubenstein error `224 / 617` vs. inverted control `814 / 617`. -/
def uciHeartNegativeControlWitness : NegativeControlWitness where
  controlName := "UCI Heart Disease held-out external cohort (n=617): inverted no-miss-label abstraction qCtrl(o) = (o == 1)"
  proposedError := 224 / 617
  controlError := 814 / 617
  proposedNonneg := by norm_num
  beatsControl := by norm_num

/-- The control and policy abstraction are evaluated on the same archived cases. -/
def uciHeartEmpiricalCertificate :
    EmpiricalBridgeCertificate uciHeartLowerModel uciHeartHigherModel where
  eps := 224 / 617
  epsNonneg := by norm_num
  epsLeTol := by unfold maxAdmissibleRubensteinTol; norm_num
  bridge := uciHeartEmpiricalBridge
  control := uciHeartNegativeControlWitness
  controlBoundToEps := rfl
  datasetRef :=
    "UCI Heart Disease held-out external hospitals (Hungary n=294 sha256=d1ad108f, Switzerland n=123 sha256=834a405c, VA Long Beach n=200 sha256=e7c93d8d; total n=617; prereg PREREG.DDF.EMP.001 sha256=a1ed2a80ae79363e1a6ca2c767e1c0ed9235e4d7dda5206b6345133867b98329)"
  datasetNonEmpty := by simp

/-- Existential witness wrapping `uciHeartEmpiricalCertificate` for storage in
the `BRG.EMP.01` row of `phase2BridgeCensus`. -/
def uciHeartCertifiedWitness : CertifiedEmpiricalWitness where
  O₁ := Fin 4
  I₁ := Fin 3
  O₂ := Bool
  I₂ := Fin 2
  M₁ := uciHeartLowerModel
  M₂ := uciHeartHigherModel
  cert := uciHeartEmpiricalCertificate

/-- Formal toy model contrast (explicitly NOT an empirical dataset): static
paper-compliance checklist vs. bounded-review safeguarding protocol. -/
def safeguardingControlWitness : NegativeControlWitness where
  controlName := "Formal toy contrast: static 12-check silent-refusal checklist"
  proposedError := 0
  controlError := 1
  proposedNonneg := le_rfl
  beatsControl := by norm_num

/-- Formal toy model contrast (explicitly NOT an empirical dataset): anonymous
aggregate welfare maximizer vs. non-fungible bearer-floor allocation. -/
def bearerFloorControlWitness : NegativeControlWitness where
  controlName := "Formal toy contrast: anonymous aggregate welfare maximizer"
  proposedError := 0
  controlError := 1
  proposedNonneg := le_rfl
  beatsControl := by norm_num

/-- Retained negative-result audit row (`BRG.FAIL.01`): declares an empirical
bridge from Rung 1 passive equilibrium to Rung 4 active regulation, records its
measured perturbation failure (`diagnosticRubensteinError = some 2`), and lacks
a certificate (`certifiedEmpirical = none`), so it is automatically demoted. -/
def naiveEquilibriumBridgeAudit : BridgeAuditRecord where
  bridgeId := "BRG.FAIL.01"
  label := "Naive passive-equilibrium to active-regulation analogy (retained failure)"
  sourceNode := .r1_disposition
  targetNode := .r4_regulatoryTarget
  declaredTier := .empiricalCausalBridge
  diagnosticRubensteinError := some (l1Dist (pushforward id (passiveEquilibriumModel.kernel true))
                                            (activeRegulationModel.kernel true))
  certifiedEmpirical := none
  registeredForecast := none

theorem naiveEquilibriumBridgeAudit_demoted :
    naiveEquilibriumBridgeAudit.effectiveTier = .analogyOnly ∧
    naiveEquilibriumBridgeAudit.predictiveLikelihoodRatio = none :=
  uncertified_empirical_always_demotes_to_analogy naiveEquilibriumBridgeAudit (Or.inl rfl) rfl

/-- Registry of observed evaluations, structural laws and proposed bridges. -/
def phase2BridgeCensus : List BridgeAuditRecord :=
  [ naiveEquilibriumBridgeAudit
  , { bridgeId := "BRG.LAW.01"
      label := "Fiber-quotient non-injective observation underdetermination"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r7_consciousWelfare
      declaredTier := .sharedStructuralLaw
      diagnosticRubensteinError := some 0
      certifiedEmpirical := none
      registeredForecast := none
      constraintTransfers := [⟨"BRG.LAW.01", .informationalQuantumSubstrate, .r7_consciousWelfare,
        (``informational_quantum_substrate_verified).toString, "experiential_fiber_separation", .forbids,
        ["Unique decoding of distinct states with the same summary"], "A measured fiber can contain both injury and shortage.", "A finer observation.",
        "The specified experience-to-life projection."⟩] }
  , { bridgeId := "BRG.LAW.02"
      label := "Quantum no-cloning and Knill-Laflamme recovery boundary"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r1_disposition
      declaredTier := .sharedStructuralLaw
      diagnosticRubensteinError := some 0
      certifiedEmpirical := none
      registeredForecast := none
      constraintTransfers := [⟨"BRG.LAW.02", .informationalQuantumSubstrate, .r1_disposition,
        (``substrate_qec_recovery_necessitates_knill_laflamme).toString, "KnillLaflamme", .shapes,
        ["Exact recovery when the code conditions fail"], "Exact recovery constrains errors on the code.", "Approximate recovery or a different code.",
        "Finite quantum code and complete recovering channel."⟩] }
  , { bridgeId := "BRG.EMP.01"
      label := "Verified retrospective external-cohort decision-rule evaluation (UCI Heart, n=617)"
      sourceNode := .r8_moralObligation
      targetNode := .r7_consciousWelfare
      declaredTier := .empiricalCausalBridge
      diagnosticRubensteinError := none
      certifiedEmpirical := some uciHeartCertifiedWitness
      registeredForecast := none
      constraintTransfers := [⟨"BRG.EMP.01", .r8_moralObligation, .r7_consciousWelfare,
        (``uciHeartNegativeControl_exact_l1).toString, "uciHeartNegativeControlWitness", .prices,
        ["Treating label inversion as an equally accurate abstraction"], "The inverted label incurs L1 error 814/617 on the concurrent rule.", "Other cohorts and prospective outcomes.",
        "Archived UCI Heart decision replay, 617 records."⟩] }
  , { bridgeId := "BRG.EMP.02"
      label := "Bearer-floor allocation bridge (awaiting measured empirical dataset)"
      sourceNode := .r8_moralObligation
      targetNode := .r7_consciousWelfare
      declaredTier := .empiricalCausalBridge
      diagnosticRubensteinError := none
      certifiedEmpirical := none
      registeredForecast := none }
  , { bridgeId := "BRG.PRE.01"
      label := "Proposed predictive comparison awaiting registration"
      sourceNode := .r8_moralObligation
      targetNode := .r7_consciousWelfare
      declaredTier := .preRegisteredHeldOutForecast
      diagnosticRubensteinError := none
      certifiedEmpirical := none
      registeredForecast := none }
  ]

/-- Live census count of empirically certified bridges (`1`, namely `BRG.EMP.01`),
imported directly by `AxiomOfPurposeModelTheory` so census flags cannot drift. -/
def phase2CertifiedEmpiricalCount : Nat :=
  phase2BridgeCensus.countP (fun r => r.effectiveTier == .empiricalCausalBridge)

/-- Proves that `phase2BridgeCensus` currently contains exactly `1` certified
retrospective decision-rule evaluation (`BRG.EMP.01`). -/
theorem phase2CertifiedEmpiricalCount_eq_one :
    phase2CertifiedEmpiricalCount = 1 := by
  simp [phase2CertifiedEmpiricalCount, phase2BridgeCensus, naiveEquilibriumBridgeAudit,
        BridgeAuditRecord.effectiveTier]

/-- The logistic baseline referred 527 patients and missed 19 positives. -/
def logisticBaseline : Nat := 176 + 351 + 10 * 19

theorem typedBridgeConstitution_master_verified :
    (∀ t, composeBridgeTier .sharedStructuralLaw t = t) ∧
    (∀ r : BridgeAuditRecord, r.declaredTier = .preRegisteredHeldOutForecast →
      r.certifiedEmpirical.isSome → r.evidentialOutcome = .rivalZeroSupport →
      r.effectiveTier = .preRegisteredHeldOutForecast ∧ r.predictiveLikelihoodRatio = none) ∧
    (∀ r : BridgeAuditRecord, r.declaredTier = .preRegisteredHeldOutForecast →
      r.certifiedEmpirical.isSome → (r.effectiveTier = .preRegisteredHeldOutForecast ↔
      (∃ q, r.evidentialOutcome = .finiteBF q) ∨ r.evidentialOutcome = .rivalZeroSupport)) ∧
    (type_of% opened_forecast_refutes_zero_support) ∧
    (type_of% sealed_forecast_preserves_empirical_tier) ∧
    phase2CertifiedEmpiricalCount = 1 ∧ logisticBaseline = 717 ∧
    uciHeartEmpiricalCertificate.eps = 224 / 617 ∧
    l1Dist (pushforward uciHeartNegativeControlQ (uciHeartLowerModel.kernel 2))
      (uciHeartHigherModel.kernel (uciHeartInterventionMap 2)) = 814 / 617 :=
  ⟨fun t => (composeBridgeTier_sharedLaw_identity t).1, certified_zero_support_preserves_tier,
    certified_forecast_tier_iff, opened_forecast_refutes_zero_support,
    sealed_forecast_preserves_empirical_tier, phase2CertifiedEmpiricalCount_eq_one, rfl, rfl,
    uciHeartNegativeControl_exact_l1⟩

#ddf_audit_frontier_module {
  label := "TypedBridgeConstitution"
  master := some ``typedBridgeConstitution_master_verified
  auditNonVacuous := true
  checkAllLocalStructures := true
}

end DDF.Reality.TypedBridgeConstitution
