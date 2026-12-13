import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Data.Set.Lattice.Disjoint
import DDF.Kernel.PhilologySchema
import DDF.Sources.Premises
import DDF.Sources.PremisesExtended
import DDF.Sources.Empirical
import DDF.Sources.EmpiricalExtended
import DDF.Sources.EmpiricalPublishedTables
import DDF.Sources.EmpiricalHingeCalibrationTables
import DDF.Sources.EmpiricalMultiStudyPools

/-!
# Original-Language Philological Lattice and Galois Restriction

Formalizes the mathematical and operational role of **Stage 1 original-language
philological review** as an exact order-theoretic **Galois connection** and
monotone interior (dual-closure) operator over reading sets and admissible
worldview profiles.

## Why a Galois Connection and Interior Lattice?

When philologists audit a pool of candidate textual readings `S`, pruning out
grammatically impossible readings (`admissibleRestrict O S`) must satisfy three
strict fairness guarantees:
- **Order-preserving & idempotent (`admissibleRestrict_interior`)**: pruning
  never invents readings (`admissibleRestrict O S ⊆ S`), respects subset order,
  and stabilizes in a single pass.
- **Preserves genuine interpretive ambiguity (`admissibleRestrict_preserves_admissible_and_constrained`)**:
  pruning removes ONLY `linguisticallyRuledOut` readings and never suppresses
  either `linguisticallyAdmissible` or `linguisticallyConstrained` rivals.
- **Antitone tightening (`tightening_antitone_on_profiles`)**: adding new
  philological exclusions (`TighterOracle O₁ O₂`) monotonically shrinks the
  feasible set of worldview profiles without discarding any profile supported
  by surviving open readings.

The companion upper adjoint (`admissibleExpand O T`) adjoins all ruled-out
readings to a target set `T`, yielding the exact Galois adjunction
`admissibleRestrict O S ⊆ T ↔ S ⊆ admissibleExpand O T`
(`philology_galois_connection`).

## Exact Flip Partition and Executable Gate

1. `flip_partition_exact`: every conclusion's candidate reading flips `F` split
   cleanly into disjoint `liveFlips` and `closedFlips`, and no closed flip can
   ever appear inside a philologically admissible profile.
2. Executable dossier bridge (`dossierOracle`, `partitionFlipsByPhilology`,
   `partitionFlipsByPhilology_sound`): connects the abstract lattice theorems
   directly to concrete `List PhilologicalDossier` registries with fail-closed
   `.unreviewed` semantics for absent IDs.
3. Full textual certification gate (`isRegisteredNonTextPremiseOrEmpirical` +
   `profileTextReadingsReviewedAndAdmissible`): enforces that EVERY textual or
   historical reading activated in a profile has been explicitly audited in the
   Stage 1 philology dossiers AND escaped exclusion, exempting only registered
   non-textual formal modeling premises (`DDF.Sources.premiseReadings`,
   `premiseExtendedReadings`, and the two built-in single-disclosure Hinge 4
   premises) and registered empirical datasets (`empiricalReadings`,
   `empiricalExtendedReadings`, `empiricalPublishedReadings`,
   `empiricalHingeCalibrationReadings`, `empiricalMultiStudyReadings`).
   Blanket prefix exemption is forbidden: unregistered IDs such as
   `"R.PREM.NOT_A_REAL_SETTING"` or `"R.EMP.W16.FIXTURE"` fail closed.
4. Clean three-bucket classification (`PhilologyThreeBucketPartition`,
   `classifyReadingsThreeBuckets`, `classifyReadingsThreeBuckets_sound`):
   partitions reading IDs into pairwise disjoint `admissible`, `ruledOut`, and
   `unreviewed` buckets so unreviewed IDs never leak into `admissible`/`live`.
-/

namespace DDF.Kernel.PhilologyLattice

open DDF.Kernel

/-! ## Abstract Order-Theoretic Lattice and Galois Adjunction -/

/-- Abstract Stage 1 oracle mapping each candidate reading in `R` to its
original-language `PhilologicalStatus`. -/
abbrev PhilologyOracle (R : Type*) := R → PhilologicalStatus

/-- A reading escapes Stage 1 exclusion (and stays open for live Stage 2
profiles) iff original-language analysis does not classify it as
`linguisticallyRuledOut`. Both `linguisticallyAdmissible` and
`linguisticallyConstrained` readings satisfy `AdmissibleReading`. -/
def AdmissibleReading {R : Type*} (O : PhilologyOracle R) (r : R) : Prop :=
  O r ≠ .linguisticallyRuledOut

/-- Lower adjoint (monotone interior operator): restrict a candidate reading
set `S` by removing every reading marked `linguisticallyRuledOut` by `O`. -/
def admissibleRestrict {R : Type*} (O : PhilologyOracle R) (S : Set R) : Set R :=
  S ∩ {r | AdmissibleReading O r}

/-- Upper adjoint (monotone closure operator): expand a target reading set `T`
by adjoining every reading marked `linguisticallyRuledOut` by `O`. -/
def admissibleExpand {R : Type*} (O : PhilologyOracle R) (T : Set R) : Set R :=
  T ∪ {r | O r = .linguisticallyRuledOut}

/-- Heyting / Boolean-algebra adjunction on `Set α`: intersecting with a fixed
admissible set `A` is left adjoint to adjoining its complement `Aᶜ`. -/
theorem inter_union_compl_gc {α : Type*} (A : Set α) :
    GaloisConnection (· ∩ A) (· ∪ Aᶜ) := by
  intro S T
  constructor
  · intro h x hx
    by_cases hA : x ∈ A
    · exact Or.inl (h ⟨hx, hA⟩)
    · exact Or.inr hA
  · intro h x ⟨hxS, hxA⟩
    rcases h hxS with hxT | hxNotA
    · exact hxT
    · exact (hxNotA hxA).elim

/-- Fundamental Galois connection between Stage 1 philological pruning
(`admissibleRestrict O`) and unrestricted reading sets (`admissibleExpand O`):
`admissibleRestrict O S ⊆ T ↔ S ⊆ admissibleExpand O T`. -/
theorem philology_galois_connection {R : Type*} (O : PhilologyOracle R) :
    GaloisConnection (admissibleRestrict O) (admissibleExpand O) := by
  have hEq : admissibleExpand O = (· ∪ {r | AdmissibleReading O r}ᶜ) := by
    funext T
    ext r
    simp [admissibleExpand, AdmissibleReading]
  rw [hEq]
  exact inter_union_compl_gc {r | AdmissibleReading O r}

/-- Philological pruning forms a well-behaved interior operator on `Set R`:
it is monotone, deflationary (never introduces unrequested readings), and
idempotent (re-pruning changes nothing). -/
theorem admissibleRestrict_interior {R : Type*} (O : PhilologyOracle R) :
    Monotone (admissibleRestrict O) ∧
    (∀ S : Set R, admissibleRestrict O S ⊆ S) ∧
    (∀ S : Set R, admissibleRestrict O (admissibleRestrict O S) = admissibleRestrict O S) := by
  refine ⟨(philology_galois_connection O).monotone_l, ?_, ?_⟩
  · intro S x hx
    exact hx.1
  · intro S
    ext x
    simp [admissibleRestrict]

/-- Shared helper: any reading classified as `linguisticallyAdmissible` or
`linguisticallyConstrained` satisfies `AdmissibleReading`. -/
private theorem admissible_of_open {R : Type*} {O : PhilologyOracle R} {r : R}
    (hopen : O r = .linguisticallyAdmissible ∨ O r = .linguisticallyConstrained) :
    AdmissibleReading O r := by
  intro hro
  rcases hopen with ha | hc
  · rw [ha] at hro; cases hro
  · rw [hc] at hro; cases hro

/-- Anti-suppression guarantee: original-language pruning never discards any
reading classified as `linguisticallyAdmissible` or `linguisticallyConstrained`.
Contested scholarly readings remain alive into Stage 2. -/
theorem admissibleRestrict_preserves_admissible_and_constrained {R : Type*}
    (O : PhilologyOracle R) (S : Set R) (r : R) (hr : r ∈ S)
    (hopen : O r = .linguisticallyAdmissible ∨ O r = .linguisticallyConstrained) :
    r ∈ admissibleRestrict O S :=
  ⟨hr, admissible_of_open hopen⟩

/-- Pointwise tightening preorder on philology oracles: `O₂` is at least as
strict as `O₁` whenever every reading ruled out by `O₁` is also ruled out by `O₂`. -/
def TighterOracle {R : Type*} (O₁ O₂ : PhilologyOracle R) : Prop :=
  ∀ r, O₁ r = .linguisticallyRuledOut → O₂ r = .linguisticallyRuledOut

/-- A worldview reading profile (set of active readings `P`) is philologically
admissible under `O` iff every active reading in `P` avoids exclusion. -/
def ProfileAdmissible {R : Type*} (O : PhilologyOracle R) (P : Set R) : Prop :=
  ∀ r ∈ P, AdmissibleReading O r

/-- Tightening philological exclusions (`TighterOracle O₁ O₂`) monotonically
shrinks the set of feasible profiles (antitonicity), while guaranteeing that
every profile whose readings are all admissible or constrained survives intact. -/
theorem tightening_antitone_on_profiles {R : Type*} {O₁ O₂ : PhilologyOracle R}
    (ht : TighterOracle O₁ O₂) :
    (∀ P, ProfileAdmissible O₂ P → ProfileAdmissible O₁ P) ∧
    (∀ P, (∀ r ∈ P, O₂ r = .linguisticallyAdmissible ∨ O₂ r = .linguisticallyConstrained) →
      ProfileAdmissible O₂ P) :=
  ⟨fun _ hP r hr hro1 => hP r hr (ht r hro1),
   fun _ hP r hr => admissible_of_open (hP r hr)⟩

/-- Candidate conclusion flips that survive Stage 1 philology and remain open in Stage 2. -/
def liveFlips {R : Type*} (O : PhilologyOracle R) (F : Set R) : Set R :=
  admissibleRestrict O F

/-- Candidate conclusion flips closed by Stage 1 original-language philology. -/
def closedFlips {R : Type*} (O : PhilologyOracle R) (F : Set R) : Set R :=
  F ∩ {r | O r = .linguisticallyRuledOut}

/-- Exact disjoint partition of any conclusion's candidate flips `F` into
`liveFlips` and `closedFlips`, proving that no philologically closed flip can
ever appear inside any philologically admissible profile `P`. -/
theorem flip_partition_exact {R : Type*} (O : PhilologyOracle R) (F : Set R) :
    Disjoint (liveFlips O F) (closedFlips O F) ∧
    liveFlips O F ∪ closedFlips O F = F ∧
    (∀ P : Set R, ProfileAdmissible O P → Disjoint P (closedFlips O F)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro r hlive hclosed
    exact hlive.2 hclosed.2
  · ext r
    constructor
    · rintro (hlive | hclosed)
      · exact hlive.1
      · exact hclosed.1
    · intro hr
      by_cases hro : O r = .linguisticallyRuledOut
      · exact Or.inr ⟨hr, hro⟩
      · exact Or.inl ⟨hr, hro⟩
  · intro P hP
    rw [Set.disjoint_left]
    intro r hrP hclosed
    exact hP r hrP hclosed.2

/-! ## Executable Bridge to `List PhilologicalDossier` -/

/-- Collect every registered `readingId` carrying exact `PhilologicalStatus`
`st` across a list of Stage 1 philology dossiers. -/
abbrev readingIdsWithStatus (st : PhilologicalStatus)
    (dossiers : List PhilologicalDossier) : List String :=
  dossiers.flatMap fun d =>
    d.readingVerdicts.filterMap fun v =>
      if v.status == st then v.readingId? else none

/-- Collect every registered `readingId` explicitly classified as
`linguisticallyRuledOut` across a list of Stage 1 philology dossiers. -/
def ruledOutReadingIds (dossiers : List PhilologicalDossier) : List String :=
  dossiers.flatMap fun d =>
    d.readingVerdicts.filterMap fun v =>
      if v.status == .linguisticallyRuledOut then v.readingId? else none

/-- Collect every registered `readingId` explicitly classified as
`linguisticallyConstrained` across a list of Stage 1 philology dossiers. -/
def constrainedReadingIds (dossiers : List PhilologicalDossier) : List String :=
  readingIdsWithStatus .linguisticallyConstrained dossiers

/-- Collect every registered `readingId` explicitly classified as
`linguisticallyAdmissible` across a list of Stage 1 philology dossiers. -/
def admissibleReadingIds (dossiers : List PhilologicalDossier) : List String :=
  readingIdsWithStatus .linguisticallyAdmissible dossiers

/-- Single-pass collection of every `readingId` explicitly reviewed with any
non-unreviewed verdict (`linguisticallyRuledOut`, `linguisticallyConstrained`,
or `linguisticallyAdmissible`) across `dossiers`. -/
def reviewedReadingIds (dossiers : List PhilologicalDossier) : List String :=
  dossiers.flatMap fun d =>
    d.readingVerdicts.filterMap fun v =>
      match v.status with
      | .linguisticallyRuledOut | .linguisticallyConstrained | .linguisticallyAdmissible => v.readingId?
      | .unreviewed => none

/-- Precomputed-table oracle equivalent by `rfl` to `dossierOracle dossiers`,
avoiding repeated `flatMap` traversals across `dossiers` inside per-reading loops. -/
def dossierOracleWithTables (roIds conIds admIds : List String) (rid : String) : PhilologicalStatus :=
  if roIds.contains rid then .linguisticallyRuledOut
  else if conIds.contains rid then .linguisticallyConstrained
  else if admIds.contains rid then .linguisticallyAdmissible
  else .unreviewed

/-- Executable boolean test returning `true` iff `rid` is marked
`linguisticallyRuledOut` in at least one supplied dossier. -/
def isRuledOutReading (dossiers : List PhilologicalDossier) (rid : String) : Bool :=
  (ruledOutReadingIds dossiers).contains rid

/-- Executable boolean test returning `true` iff `rid` appears with any
explicit verdict (`linguisticallyRuledOut`, `linguisticallyConstrained`, or
`linguisticallyAdmissible`) in the supplied philology dossiers. -/
def isReviewedReading (dossiers : List PhilologicalDossier) (rid : String) : Bool :=
  isRuledOutReading dossiers rid ||
  (constrainedReadingIds dossiers).contains rid ||
  (admissibleReadingIds dossiers).contains rid

/-- Concrete `PhilologyOracle String` induced by a compiled list of Stage 1
dossiers. Evaluates most-restrictive-first (`ruledOut` > `constrained` >
`admissible`) and fails closed to `.unreviewed` for any reading ID absent from
the dossiers, rather than silently assuming admissibility. -/
def dossierOracle (dossiers : List PhilologicalDossier) (rid : String) : PhilologicalStatus :=
  dossierOracleWithTables (ruledOutReadingIds dossiers) (constrainedReadingIds dossiers)
    (admissibleReadingIds dossiers) rid

/-- Executable partition of a conclusion's `flipsUnderReadings` list into
`(liveFlips, philologicallyClosedFlips)` for rendered audit reports. -/
def partitionFlipsByPhilology (dossiers : List PhilologicalDossier)
    (flips : List String) : List String × List String :=
  flips.partition fun rid => !isRuledOutReading dossiers rid

/-- Baseline executable admissibility check rejecting any active reading
explicitly marked `linguisticallyRuledOut` in `dossiers`. -/
def profileReadingsAdmissible (dossiers : List PhilologicalDossier)
    (activeReadings : List String) : Bool :=
  let roIds := ruledOutReadingIds dossiers
  activeReadings.all fun rid => !roIds.contains rid

/-- Built-in executable Hinge 4 single-disclosure formal premise IDs handled
directly by `DDF.Kernel.LogicEngine` alongside the registered `DDF.Sources`
formal-premise and empirical catalogs. -/
def builtinExecutablePremiseIds : List String :=
  [ "R.PREM.H4.SINGLE_DISCLOSURE_TWO_OUTCOME"
  , "R.PREM.H4.SINGLE_DISCLOSURE_THREE_OUTCOME"
  ]

/-- Fast raw UTF-8 byte equality helper for O(1) prefix bucketing inside
kernel-verified `decide +kernel` proofs (avoiding `String.startsWith` kernel
overhead). -/
private abbrev byteEq (b : UInt8) (n : Nat) : Bool := Nat.beq b.toNat n

/-- O(1) UTF-8 byte classifier mapping non-text formal premise and empirical
reading ID prefixes to their unique registry bucket (`1..7`), or `0` for all
other (textual, historical, or malformed) identifiers:
- `1`: `R.PREM.` (`82, 46, 80, 82, 69, 77, 46`)
- `2`: `R.PREMX.` (`82, 46, 80, 82, 69, 77, 88, 46`)
- `3`: `R.EMP.` (`82, 46, 69, 77, 80, 46`)
- `4`: `R.EMPX.` (`82, 46, 69, 77, 80, 88, 46`)
- `5`: `R.EMPP.` (`82, 46, 69, 77, 80, 80, 46`)
- `6`: `R.EMPH.` (`82, 46, 69, 77, 80, 72, 46`)
- `7`: `R.EMPM.` (`82, 46, 69, 77, 80, 77, 46`). -/
private def nonTextRegistryBucket (rid : String) : Nat :=
  match rid.toByteArray.data.toList with
  | c0 :: c1 :: c2 :: c3 :: rest =>
    if byteEq c0 82 && byteEq c1 46 then
      if byteEq c2 80 && byteEq c3 82 then
        match rest with
        | e :: m :: d :: f :: _ =>
          if byteEq e 69 && byteEq m 77 && byteEq d 46 then 1
          else if byteEq e 69 && byteEq m 77 && byteEq d 88 && byteEq f 46 then 2
          else 0
        | e :: m :: d :: _ =>
          if byteEq e 69 && byteEq m 77 && byteEq d 46 then 1 else 0
        | _ => 0
      else if byteEq c2 69 && byteEq c3 77 then
        match rest with
        | p :: d :: e :: _ =>
          if byteEq p 80 && byteEq d 46 then 3
          else if byteEq p 80 && byteEq d 88 && byteEq e 46 then 4
          else if byteEq p 80 && byteEq d 80 && byteEq e 46 then 5
          else if byteEq p 80 && byteEq d 72 && byteEq e 46 then 6
          else if byteEq p 80 && byteEq d 77 && byteEq e 46 then 7
          else 0
        | p :: d :: _ =>
          if byteEq p 80 && byteEq d 46 then 3 else 0
        | _ => 0
      else 0
    else 0
  | _ => 0

/-- True iff `rid` carries one of the seven non-textual formal premise or
empirical dataset namespace prefixes (`R.PREM.`, `R.PREMX.`, `R.EMP.`, `R.EMPX.`,
`R.EMPP.`, `R.EMPH.`, `R.EMPM.`). Identifiers in these namespaces MUST pass
strict registry membership (`isRegisteredNonTextPremiseOrEmpirical`) and cannot
be smuggled into `.admissible` via a caller-supplied custom dossier. -/
def isNonTextRegistryNamespace (rid : String) : Bool :=
  nonTextRegistryBucket rid != 0

private def registeredPremiseIds : List String :=
  builtinExecutablePremiseIds ++ DDF.Sources.premiseReadings.map DDF.Sources.ReadingOption.readingId

private def registeredPremiseExtIds : List String :=
  DDF.Sources.premiseExtendedReadings.map DDF.Sources.ReadingOption.readingId

private def registeredEmpiricalIds : List String :=
  DDF.Sources.empiricalReadings.map DDF.Sources.ReadingOption.readingId

private def registeredEmpiricalExtIds : List String :=
  DDF.Sources.empiricalExtendedReadings.map DDF.Sources.ReadingOption.readingId

private def registeredEmpiricalPubIds : List String :=
  DDF.Sources.empiricalPublishedReadings.map DDF.Sources.ReadingOption.readingId

private def registeredEmpiricalHingeIds : List String :=
  DDF.Sources.empiricalHingeCalibrationReadings.map DDF.Sources.ReadingOption.readingId

private def registeredEmpiricalMultiIds : List String :=
  DDF.Sources.empiricalMultiStudyReadings.map DDF.Sources.ReadingOption.readingId

/-- Strict registry-membership check for non-textual formal modeling premises
(`R.PREM.*`, `R.PREMX.*`) and all five registered empirical scientific dataset
families (`R.EMP.*`, `R.EMPX.*`, `R.EMPP.*`, `R.EMPH.*`, `R.EMPM.*`).
Unlike a blanket prefix bypass, any unregistered ID (such as
`"R.PREM.NOT_A_REAL_SETTING"`, `"R.PREM.W16.FIXTURE"`, or `"R.EMP.W16.FIXTURE"`)
returns `false` and fails the Stage 1 review gate. Dispatches in O(1) over raw
UTF-8 bytes so textual IDs reject instantaneously in kernel reduction. -/
def isRegisteredNonTextPremiseOrEmpirical (rid : String) : Bool :=
  match nonTextRegistryBucket rid with
  | 1 => registeredPremiseIds.contains rid
  | 2 => registeredPremiseExtIds.contains rid
  | 3 => registeredEmpiricalIds.contains rid
  | 4 => registeredEmpiricalExtIds.contains rid
  | 5 => registeredEmpiricalPubIds.contains rid
  | 6 => registeredEmpiricalHingeIds.contains rid
  | 7 => registeredEmpiricalMultiIds.contains rid
  | _ => false

/-- Strict non-text exemption predicate enforcing exact membership in the
registered premise and empirical reading registries (zero blanket prefix bypass). -/
def isNonTextPremiseOrEmpirical (rid : String) : Bool :=
  isRegisteredNonTextPremiseOrEmpirical rid

/-- Parametric Stage 1 profile certification gate parameterized by an exemption
predicate `exempt`: rejects ANY reading explicitly marked `linguisticallyRuledOut`
in `dossiers` FIRST (even if `exempt` would otherwise match), rejects ANY
unregistered non-text premise/empirical namespace ID (`R.PREM.*`, `R.EMP.*`, etc.)
even if smuggled into a caller-supplied dossier, and requires every remaining
non-exempt active reading ID to be explicitly reviewed in `dossiers` and
classified as either `linguisticallyAdmissible` or `linguisticallyConstrained`. -/
abbrev profileReadingsReviewedWithExempt (exempt : String → Bool)
    (dossiers : List PhilologicalDossier) (activeReadings : List String) : Bool :=
  let roIds := ruledOutReadingIds dossiers
  let conIds := constrainedReadingIds dossiers
  let admIds := admissibleReadingIds dossiers
  activeReadings.all fun rid =>
    if roIds.contains rid then false
    else if isNonTextRegistryNamespace rid && !isNonTextPremiseOrEmpirical rid then false
    else if exempt rid then true
    else
      match dossierOracleWithTables roIds conIds admIds rid with
      | .linguisticallyAdmissible | .linguisticallyConstrained => true
      | .linguisticallyRuledOut | .unreviewed => false

/-- Strict executable certification check requiring EVERY active reading ID
(without prefix exemptions) to pass strict non-text registry membership (when
in a `R.PREM.*` / `R.EMP.*` namespace) and to have been explicitly reviewed in
`dossiers` as `linguisticallyAdmissible` or `linguisticallyConstrained`. -/
def profileReadingsReviewedAndAdmissible (dossiers : List PhilologicalDossier)
    (activeReadings : List String) : Bool :=
  profileReadingsReviewedWithExempt (fun _ => false) dossiers activeReadings

/-- Three-bucket Stage 1 philology classification separating:
- `admissible`: readings explicitly reviewed as `linguisticallyAdmissible` or
  `linguisticallyConstrained`, plus registered non-text premise/empirical IDs
  that are not ruled out;
- `ruledOut`: readings explicitly classified as `linguisticallyRuledOut`;
- `unreviewed`: textual/historical readings absent from `dossiers` and any
  unregistered `R.PREM.*` / `R.EMP.*` identifiers. -/
structure PhilologyThreeBucketPartition where
  admissible : List String
  ruledOut : List String
  unreviewed : List String
  deriving DecidableEq, Repr, Inhabited

/-- Internal three-way Stage 1 bucket tag (`ruledOut`, `admissible`, `unreviewed`). -/
private inductive ReadingBucket where
  | ruledOut
  | admissible
  | unreviewed
  deriving DecidableEq

/-- Precomputed-table bucket tag equivalent by `rfl` to `readingBucketTag dossiers`,
avoiding repeated `flatMap` traversals across `dossiers` inside `classifyReadingsThreeBuckets`.
Enforces two strict caller-dossier invariants:
1. Any reading explicitly marked `linguisticallyRuledOut` in `dossiers` lands in
   `.ruledOut` FIRST (even for registered `R.PREM.*` / `R.EMP.*` IDs).
2. Any reading in a non-text premise/empirical namespace (`isNonTextRegistryNamespace`)
   MUST be registered (`isNonTextPremiseOrEmpirical`) to land in `.admissible`;
   unregistered fake IDs (e.g. `"R.PREM.NOT_A_REAL_SETTING"`) land strictly in
   `.unreviewed` even if a caller-supplied custom dossier marks them admissible. -/
private def readingBucketTagWithTables (roIds conIds admIds : List String) (rid : String) : ReadingBucket :=
  if roIds.contains rid then .ruledOut
  else if isNonTextRegistryNamespace rid then
    if isNonTextPremiseOrEmpirical rid then .admissible else .unreviewed
  else
    match dossierOracleWithTables roIds conIds admIds rid with
    | .linguisticallyAdmissible | .linguisticallyConstrained => .admissible
    | .linguisticallyRuledOut => .ruledOut
    | .unreviewed => .unreviewed

/-- Classify a single reading ID into one of three disjoint Stage 1 buckets:
`ruledOut`, `admissible` (reviewed non-ruled-out text or registered non-text
premise/empirical), or `unreviewed` (unreviewed text or unregistered non-text ID). -/
private def readingBucketTag (dossiers : List PhilologicalDossier) (rid : String) : ReadingBucket :=
  readingBucketTagWithTables (ruledOutReadingIds dossiers) (constrainedReadingIds dossiers)
    (admissibleReadingIds dossiers) rid

/-- Clean three-bucket classification (`admissible`, `ruledOut`, `unreviewed`)
so neither `evaluateProfile` nor `EnvAuditor` ever lumps unreviewed IDs (such as
`"R.GA.NONEXISTENT"`) or unregistered premise/empirical IDs into `admissible`. -/
def classifyReadingsThreeBuckets (dossiers : List PhilologicalDossier)
    (rids : List String) : PhilologyThreeBucketPartition :=
  let roIds := ruledOutReadingIds dossiers
  let conIds := constrainedReadingIds dossiers
  let admIds := admissibleReadingIds dossiers
  { admissible := rids.filter fun rid => readingBucketTagWithTables roIds conIds admIds rid == .admissible
    ruledOut := rids.filter fun rid => readingBucketTagWithTables roIds conIds admIds rid == .ruledOut
    unreviewed := rids.filter fun rid => readingBucketTagWithTables roIds conIds admIds rid == .unreviewed }

/-- Three-bucket flip partition helper for Stage 1 conclusion audit rendering. -/
abbrev partitionFlipsThreeBuckets (dossiers : List PhilologicalDossier)
    (flips : List String) : PhilologyThreeBucketPartition :=
  classifyReadingsThreeBuckets dossiers flips

/-- Production Stage 1 certification gate enforced by `LogicEngine`,
`evaluateProfile`, and `PhilologicalTightening`: requires EVERY active reading
to classify strictly into `.admissible` under `readingBucketTagWithTables`.
Thus:
1. Any reading explicitly marked `linguisticallyRuledOut` in `dossiers` fails
   closed (including registered `R.PREM.*` / `R.EMP.*` IDs).
2. Any non-text premise/empirical namespace ID (`R.PREM.*`, `R.EMP.*`, etc.)
   MUST be registered (`isRegisteredNonTextPremiseOrEmpirical`), preventing a
   caller-supplied custom dossier from smuggling fake IDs like
   `"R.PREM.NOT_A_REAL_SETTING"` into `.admissible`.
3. Every textual or historical reading must be explicitly reviewed in `dossiers`
   as `linguisticallyAdmissible` or `linguisticallyConstrained`. -/
def profileTextReadingsReviewedAndAdmissible (dossiers : List PhilologicalDossier)
    (activeReadings : List String) : Bool :=
  let roIds := ruledOutReadingIds dossiers
  let conIds := constrainedReadingIds dossiers
  let admIds := admissibleReadingIds dossiers
  activeReadings.all fun rid =>
    readingBucketTagWithTables roIds conIds admIds rid == .admissible

/-! ## Executable-to-Lattice Soundness Theorems -/

/-- Exact equivalence between the induced `dossierOracle` returning
`.linguisticallyRuledOut` and the executable `isRuledOutReading` boolean check. -/
theorem dossierOracle_ruledOut_iff (dossiers : List PhilologicalDossier) (rid : String) :
    dossierOracle dossiers rid = .linguisticallyRuledOut ↔
      isRuledOutReading dossiers rid = true := by
  unfold dossierOracle dossierOracleWithTables isRuledOutReading
  cases h1 : (ruledOutReadingIds dossiers).contains rid with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
    split
    · decide
    · split <;> decide

/-- Fail-closed guarantee: any reading ID absent from all supplied dossiers
evaluates strictly to `.unreviewed` rather than silently defaulting to
`.linguisticallyAdmissible`. -/
theorem dossierOracle_unreviewed_of_absent (dossiers : List PhilologicalDossier) (rid : String)
    (hUnrev : isReviewedReading dossiers rid = false) :
    dossierOracle dossiers rid = .unreviewed := by
  unfold isReviewedReading isRuledOutReading at hUnrev
  simp only [Bool.or_eq_false_iff] at hUnrev
  unfold dossierOracle dossierOracleWithTables
  rw [hUnrev.1.1, hUnrev.1.2, hUnrev.2]
  rfl

/-- Base case of fail-closed review: an empty dossier list assigns `.unreviewed`
to every reading ID. -/
theorem dossierOracle_nil_eq_unreviewed (rid : String) :
    dossierOracle [] rid = .unreviewed := rfl

/-- Soundness theorem tying the executable `partitionFlipsByPhilology` function
directly to the abstract lattice definitions (`AdmissibleReading`,
`dossierOracle`, and `profileReadingsAdmissible`): `live` holds exactly the
non-ruled-out flips, `closed` holds exactly the ruled-out flips, and no
admissible profile `P` can contain any element of `closed`. -/
theorem partitionFlipsByPhilology_sound (dossiers : List PhilologicalDossier)
    (flips : List String) :
    let (live, closed) := partitionFlipsByPhilology dossiers flips
    (∀ r, r ∈ live ↔ r ∈ flips ∧ AdmissibleReading (dossierOracle dossiers) r) ∧
    (∀ r, r ∈ closed ↔ r ∈ flips ∧ dossierOracle dossiers r = .linguisticallyRuledOut) ∧
    (∀ P : List String, profileReadingsAdmissible dossiers P = true →
      ∀ r ∈ closed, r ∉ P) := by
  dsimp only [partitionFlipsByPhilology]
  rw [List.partition_eq_filter_filter]
  refine ⟨?_, ?_, ?_⟩
  · intro r
    simp [AdmissibleReading, dossierOracle_ruledOut_iff]
  · intro r
    simp [dossierOracle_ruledOut_iff]
  · intro P hP r hrClosed hrP
    have h1 : isRuledOutReading dossiers r = true := by
      simp at hrClosed
      exact hrClosed.2
    unfold isRuledOutReading at h1
    have h2 := List.all_eq_true.mp hP r hrP
    rw [h1] at h2
    exact nomatch h2

/-- Adding further Stage 1 philology dossiers can only tighten exclusions:
every reading ruled out by `ds` remains ruled out by `ds ++ ds'`. -/
theorem dossierOracle_append_tighter (ds ds' : List PhilologicalDossier) :
    TighterOracle (dossierOracle ds) (dossierOracle (ds ++ ds')) := by
  intro r hr
  rw [dossierOracle_ruledOut_iff] at hr ⊢
  unfold isRuledOutReading ruledOutReadingIds at hr ⊢
  rw [List.flatMap_append]
  exact List.contains_iff_mem.mpr (List.mem_append_left _ (List.contains_iff_mem.mp hr))

/-- Antitonicity of executable profile admissibility under dossier accumulation:
any profile admissible under `ds ++ ds'` is already admissible under `ds`. -/
theorem profileReadingsAdmissible_of_append (ds ds' : List PhilologicalDossier)
    (P : List String)
    (h : profileReadingsAdmissible (ds ++ ds') P = true) :
    profileReadingsAdmissible ds P = true := by
  unfold profileReadingsAdmissible at h ⊢
  refine List.all_eq_true.mpr fun r hr => ?_
  have hBoth := List.all_eq_true.mp h r hr
  simp only [Bool.not_eq_true'] at hBoth ⊢
  cases hds : (ruledOutReadingIds ds).contains r with
  | false => rfl
  | true =>
    have hRo := dossierOracle_append_tighter ds ds' r ((dossierOracle_ruledOut_iff ds r).mpr hds)
    have hTrue : (ruledOutReadingIds (ds ++ ds')).contains r = true :=
      (dossierOracle_ruledOut_iff (ds ++ ds') r).mp hRo
    rw [hTrue] at hBoth
    exact nomatch hBoth

/-- Exact soundness and disjointness of `classifyReadingsThreeBuckets`:
every reading in `rids` lands in exactly one of `admissible`, `ruledOut`, or
`unreviewed`; no `ruledOut` reading can land in `admissible`; and no `unreviewed`
or non-exempt `ruledOut` reading can pass `profileTextReadingsReviewedAndAdmissible`. -/
theorem classifyReadingsThreeBuckets_sound (dossiers : List PhilologicalDossier)
    (rids : List String) :
    let part := classifyReadingsThreeBuckets dossiers rids
    (∀ r ∈ rids, r ∈ part.admissible ∨ r ∈ part.ruledOut ∨ r ∈ part.unreviewed) ∧
    (∀ r, ¬(r ∈ part.admissible ∧ r ∈ part.ruledOut)) ∧
    (∀ r, ¬(r ∈ part.admissible ∧ r ∈ part.unreviewed)) ∧
    (∀ r, ¬(r ∈ part.ruledOut ∧ r ∈ part.unreviewed)) ∧
    (∀ P : List String, profileTextReadingsReviewedAndAdmissible dossiers P = true →
      ∀ r ∈ part.unreviewed, r ∉ P) := by
  dsimp only [classifyReadingsThreeBuckets]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    cases ht : readingBucketTagWithTables (ruledOutReadingIds dossiers) (constrainedReadingIds dossiers)
        (admissibleReadingIds dossiers) r with
    | ruledOut => exact Or.inr (Or.inl (List.mem_filter.mpr ⟨hr, by simp [ht]⟩))
    | admissible => exact Or.inl (List.mem_filter.mpr ⟨hr, by simp [ht]⟩)
    | unreviewed => exact Or.inr (Or.inr (List.mem_filter.mpr ⟨hr, by simp [ht]⟩))
  · intro r ⟨ha, hro⟩
    have h1 := (List.mem_filter.mp ha).2
    have h2 := (List.mem_filter.mp hro).2
    simp only [beq_iff_eq] at h1 h2
    rw [h1] at h2; cases h2
  · intro r ⟨ha, hu⟩
    have h1 := (List.mem_filter.mp ha).2
    have h2 := (List.mem_filter.mp hu).2
    simp only [beq_iff_eq] at h1 h2
    rw [h1] at h2; cases h2
  · intro r ⟨hro, hu⟩
    have h1 := (List.mem_filter.mp hro).2
    have h2 := (List.mem_filter.mp hu).2
    simp only [beq_iff_eq] at h1 h2
    rw [h1] at h2; cases h2
  · intro P hP r hrU hrP
    have htag : readingBucketTagWithTables (ruledOutReadingIds dossiers) (constrainedReadingIds dossiers)
        (admissibleReadingIds dossiers) r = .unreviewed :=
      beq_iff_eq.mp (List.mem_filter.mp hrU).2
    have hAdm : readingBucketTagWithTables (ruledOutReadingIds dossiers) (constrainedReadingIds dossiers)
        (admissibleReadingIds dossiers) r = .admissible :=
      beq_iff_eq.mp (List.all_eq_true.mp hP r hrP)
    rw [htag] at hAdm
    exact nomatch hAdm

/-- Regression check: closes both caller-supplied custom-dossier loopholes:
1. A custom dossier marking an unregistered premise ID (`"R.PREM.NOT_A_REAL_SETTING"`)
   as `linguisticallyAdmissible` STILL lands in `.unreviewed` and fails
   `profileTextReadingsReviewedAndAdmissible`.
2. A custom dossier marking a registered premise ID (`"R.PREM.H1.PERSONAL_OWNER"`)
   as `linguisticallyRuledOut` lands in `.ruledOut` and fails
   `profileTextReadingsReviewedAndAdmissible`. -/
theorem custom_dossier_cannot_bypass_nontext_registry_or_override_ruledOut :
    let customDossier : PhilologicalDossier :=
      { (default : PhilologicalDossier) with
        dossierId := "PHIL.TEST.CUSTOM"
        readingVerdicts :=
          [ { readingId? := some "R.PREM.NOT_A_REAL_SETTING"
              readingLabel := "Unregistered fake premise"
              status := .linguisticallyAdmissible
              grammaticalReason := "Adversarial custom-dossier injection test" }
          , { readingId? := some "R.PREM.H1.PERSONAL_OWNER"
              readingLabel := "Explicitly ruled-out registered premise"
              status := .linguisticallyRuledOut
              grammaticalReason := "Adversarial ruled-out override test" } ] }
    let part := classifyReadingsThreeBuckets [customDossier]
      ["R.PREM.NOT_A_REAL_SETTING", "R.PREM.H1.PERSONAL_OWNER"]
    part.admissible = [] ∧
    part.unreviewed = ["R.PREM.NOT_A_REAL_SETTING"] ∧
    part.ruledOut = ["R.PREM.H1.PERSONAL_OWNER"] ∧
    profileTextReadingsReviewedAndAdmissible [customDossier] ["R.PREM.NOT_A_REAL_SETTING"] = false ∧
    profileTextReadingsReviewedAndAdmissible [customDossier] ["R.PREM.H1.PERSONAL_OWNER"] = false ∧
    profileReadingsReviewedAndAdmissible [customDossier] ["R.PREM.NOT_A_REAL_SETTING"] = false ∧
    profileReadingsReviewedAndAdmissible [customDossier] ["R.PREM.H1.PERSONAL_OWNER"] = false := by
  decide +kernel

/-- Regression check: unregistered `R.PREM.*` / `R.EMP.*` strings, bare prefixes,
and nonexistent textual IDs are rejected by `isNonTextPremiseOrEmpirical` and
classified strictly into `.unreviewed` rather than `.admissible`. -/
theorem isNonTextPremiseOrEmpirical_rejects_unregistered :
    isNonTextPremiseOrEmpirical "R.PREM.NOT_A_REAL_SETTING" = false ∧
    isNonTextPremiseOrEmpirical "R.PREM.W16.FIXTURE" = false ∧
    isNonTextPremiseOrEmpirical "R.EMP.W16.FIXTURE" = false ∧
    isNonTextPremiseOrEmpirical "R.PREM." = false ∧
    isNonTextPremiseOrEmpirical "R.GA.NONEXISTENT" = false ∧
    (classifyReadingsThreeBuckets []
      ["R.GA.NONEXISTENT", "R.PREM.NOT_A_REAL_SETTING", "R.PREM.W16.FIXTURE", "R.EMP.W16.FIXTURE"]).admissible = [] ∧
    (classifyReadingsThreeBuckets []
      ["R.GA.NONEXISTENT", "R.PREM.NOT_A_REAL_SETTING", "R.PREM.W16.FIXTURE", "R.EMP.W16.FIXTURE"]).unreviewed =
      ["R.GA.NONEXISTENT", "R.PREM.NOT_A_REAL_SETTING", "R.PREM.W16.FIXTURE", "R.EMP.W16.FIXTURE"] := by
  decide +kernel

set_option maxRecDepth 65536 in
/-- Certifies that `isNonTextPremiseOrEmpirical` admits every registered formal
premise reading and every registered empirical dataset reading across all seven
non-text registries plus the two built-in single-disclosure Hinge 4 premises. -/
theorem isNonTextPremiseOrEmpirical_covers_all_registered_nontext :
    (DDF.Sources.premiseReadings.map DDF.Sources.ReadingOption.readingId).all isNonTextPremiseOrEmpirical = true ∧
    builtinExecutablePremiseIds.all isNonTextPremiseOrEmpirical = true ∧
    (DDF.Sources.premiseExtendedReadings.map DDF.Sources.ReadingOption.readingId).all isNonTextPremiseOrEmpirical = true ∧
    (DDF.Sources.empiricalReadings.map DDF.Sources.ReadingOption.readingId).all isNonTextPremiseOrEmpirical = true ∧
    (DDF.Sources.empiricalExtendedReadings.map DDF.Sources.ReadingOption.readingId).all isNonTextPremiseOrEmpirical = true ∧
    (DDF.Sources.empiricalPublishedReadings.map DDF.Sources.ReadingOption.readingId).all isNonTextPremiseOrEmpirical = true ∧
    (DDF.Sources.empiricalHingeCalibrationReadings.map DDF.Sources.ReadingOption.readingId).all isNonTextPremiseOrEmpirical = true ∧
    (DDF.Sources.empiricalMultiStudyReadings.map DDF.Sources.ReadingOption.readingId).all isNonTextPremiseOrEmpirical = true := by
  repeat' apply And.intro
  all_goals decide +kernel

end DDF.Kernel.PhilologyLattice
