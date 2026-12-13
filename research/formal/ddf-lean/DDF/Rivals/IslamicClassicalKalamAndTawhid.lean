import DDF.Foundations.ModalAndOntology
import DDF.Reality.GroundAndContingency
import DDF.Reality.WorldviewComparisonEngine
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Temporal origination, tawhid, and prophetic vindication

Times order occurrences inside the cosmos. Worlds index alternatives to the act of
creation. A cause of the temporal boundary need not occupy another instant of time.
The inference to an agent uses a further premise about an impersonal sufficient cause.

The comparison at the end concerns the identity of the bearer of an agreed sign.
It separates the sign, the scope of a commission, and the cost of identifying a
historical speaker with the Creator. All forecasts are inputs to the comparison.
-/

namespace DDF.Rivals.IslamicClassicalKalamAndTawhid

open DDF.Foundations.ModalAndOntology
open DDF.Reality.GroundAndContingency
open DDF.Reality.WorldviewComparisonEngine
open scoped BigOperators

noncomputable section

variable {W E A : Type*}

/-! ## The first instant and its cause -/

/-- A finite, exhaustive past up to one occupied instant suffices. The future
can have infinitely many instants and need not be bounded. -/
theorem first_instant_of_finite_past {history : Set ℝ} {now : ℝ} (present : now ∈ history)
    (past : Finset ℝ) (exactPast : ∀ t, t ∈ past ↔ t ∈ history ∧ t ≤ now) :
    ∃ t, IsLeast history t := by
  have here := (exactPast now).2 ⟨present, le_rfl⟩
  let first := past.min' ⟨now, here⟩
  have firstMem : first ∈ past := past.min'_mem _
  refine ⟨first, ((exactPast first).1 firstMem).1, ?_⟩
  intro t ht
  rcases le_total t now with h | h
  · exact past.min'_le _ ((exactPast t).2 ⟨ht, h⟩)
  · exact (past.min'_le _ here).trans h

/-- A history of bounded duration can approach its lower bound forever. -/
theorem bounded_duration_without_first :
    (Set.Ioc (0 : ℝ) 1).Nonempty ∧ BddBelow (Set.Ioc (0 : ℝ) 1) ∧
      ¬ ∃ t, IsLeast (Set.Ioc (0 : ℝ) 1) t := by
  refine ⟨⟨1, by norm_num⟩, ⟨0, fun _ h => h.1.le⟩, ?_⟩
  rintro ⟨t, ht, least⟩
  have half : t / 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  linarith [least half, ht.1]

structure Cosmos (W E : Type*) where
  ground : GroundingFrame W E
  totality : E
  history : Set ℝ
  temporal : Set E
  personal : Set E
  originates : E → ℝ → Prop
  properConstituent : E → E → Prop

/-- These are substantive causal premises. In particular the last premise states
the modal uniformity of an impersonal sufficient origin across worlds containing it. -/
structure OriginLaws (C : Cosmos W E) : Prop where
  adequate : GroundingAdequacy C.ground
  cause : ∀ t, IsLeast C.history t → ∃ g, C.originates g t
  sustains : ∀ {g t}, C.originates g t → C.ground.sustains g C.totality
  prior : ∀ {g t}, C.originates g t → g ∈ C.temporal → ∃ s ∈ C.history, s < t
  dependentTemporal : ∀ {p g t}, C.originates g t → C.ground.sustains p g → g ∈ C.temporal
  constituentSupports : ∀ {p g}, C.properConstituent p g → C.ground.sustains p g
  impersonalSuffices : ∀ {g t}, C.originates g t → g ∉ C.personal →
    ∀ w, C.ground.existsAt w g → C.ground.existsAt w C.totality

/-- A personal, atemporal origin that necessarily exists, has no sustaining prior,
and has no proper constituent. Its causal relation to the cosmos is explicit. -/
def CreatorAt (C : Cosmos W E) (t : ℝ) (g : E) : Prop :=
  C.originates g t ∧ C.ground.sustains g C.totality ∧ g ∉ C.temporal ∧
  SelfExistentGround C.ground g ∧ g ∈ C.personal ∧ ∀ p, ¬ C.properConstituent p g

theorem kalam_of_origination {C : Cosmos W E} (L : OriginLaws C) {t : ℝ}
    (first : IsLeast C.history t) (contingent : Contingent C.ground C.totality) :
    ∃ g, CreatorAt C t g := by
  obtain ⟨g, origin⟩ := L.cause t first
  have outside : g ∉ C.temporal := by
    intro temporal
    obtain ⟨s, member, earlier⟩ := L.prior origin temporal
    exact (first.2 member).not_gt earlier
  have root : ∀ p, ¬ C.ground.sustains p g := fun _ edge => outside (L.dependentTemporal origin edge)
  have edge := L.sustains origin
  have necessary := necessary_of_ungrounded C.ground L.adequate
    (L.adequate.supports edge _ contingent.1) root
  refine ⟨g, origin, edge, outside, ⟨necessary, root⟩, ?_, fun p part => root p (L.constituentSupports part)⟩
  by_contra impersonal
  obtain ⟨v, absent⟩ := contingent.2
  exact absent (L.impersonalSuffices origin impersonal v (necessary v))

/-- Infallible wills govern one common outcome. The independence test asks whether
two distinct sovereigns could issue opposed effective decrees in the same world. -/
structure Decrees (W E : Type*) where
  sovereign : Set E
  wills : E → W → Bool
  outcome : W → Bool

def Effective (D : Decrees W E) : Prop :=
  ∀ p ∈ D.sovereign, ∀ w, D.wills p w = D.outcome w

def IndependentWills (D : Decrees W E) : Prop :=
  ∀ a ∈ D.sovereign, ∀ b ∈ D.sovereign, a ≠ b →
    ∃ w, D.wills a w = true ∧ D.wills b w = false

theorem unique_sovereign {D : Decrees W E} (effective : Effective D)
    (independent : IndependentWills D) {g : E} (king : g ∈ D.sovereign) :
    D.sovereign = {g} := by
  ext p
  constructor
  · intro hp
    change p = g
    by_contra ne
    obtain ⟨w, yes, no⟩ := independent p hp g king ne
    have agree := (effective p hp w).trans (effective g king w).symm
    simp [yes, no] at agree
  · rintro rfl
    exact king

/-- Two agents can have invariably concordant wills. Efficacy alone leaves their
number undetermined, even when the common outcome varies across worlds. -/
theorem concordant_decrees_countermodel :
    ∃ D : Decrees Bool Bool, Effective D ∧ D.sovereign = Set.univ ∧
      Function.Surjective D.outcome ∧ ¬ IndependentWills D := by
  refine ⟨⟨Set.univ, fun _ w => w, id⟩, fun _ _ _ => rfl, rfl, fun w => ⟨w, rfl⟩, ?_⟩
  intro independent
  obtain ⟨w, yes, no⟩ := independent true trivial false trivial (by decide)
  exact Bool.noConfusion (yes.symm.trans no)

/-- Tawhid here asserts one sovereign personal subject and excludes proper
divine constituents. A diversity of predicates or acts costs no extra subjects. -/
def Tawhid (C : Cosmos W E) (D : Decrees W E) (t : ℝ) (g : E) : Prop :=
  CreatorAt C t g ∧ D.sovereign = {g}

/-- The same subject wills creation here and refrains at a world without the cosmos. -/
def FreelyCreates (C : Cosmos W E) (D : Decrees W E) (agency : CreativeAgency W Unit) (g : E) : Prop :=
  D.wills g C.ground.actual = true ∧
    C.ground.actual ∈ agency.frame.dia {w | D.wills g w = false ∧ ¬ C.ground.existsAt w C.totality}

/-- There is an accessible alternative with no cosmos. At the actual world this
both yields the contingency premise and provides a specific failure of collapse. -/
theorem finite_past_free_creation_tawhid {C : Cosmos W E} (L : OriginLaws C)
    (D : Decrees W E) (effective : Effective D) (independent : IndependentWills D)
    (rules : ∀ {g t}, C.originates g t → g ∈ D.sovereign)
    {now : ℝ} (present : now ∈ C.history) (past : Finset ℝ)
    (exhaustive : ∀ t, t ∈ past ↔ t ∈ C.history ∧ t ≤ now)
    (agency : CreativeAgency W Unit) (fits : Option Unit → Prop)
    (free : CreativeFreedom agency C.ground.actual fits) (refrain : fits none)
    (created : ∀ w, C.ground.existsAt w C.totality ↔ agency.outcome w = some ())
    (enacts : ∀ w, D.outcome w = (agency.outcome w).isSome)
    (actual : C.ground.existsAt C.ground.actual C.totality) :
    (∃ t, IsLeast C.history t ∧ ∃! g, Tawhid C D t g ∧ FreelyCreates C D agency g) ∧
      ¬ (∀ P : Set W, C.ground.actual ∈ P → C.ground.actual ∈ agency.frame.box P) := by
  obtain ⟨v, access, choice⟩ := free.realizable none refrain
  have emptyWorld : agency.outcome v = none := (free.effective v access).trans choice
  have absent : ¬ C.ground.existsAt v C.totality := by
    intro h
    have someGift := (created v).1 h
    rw [emptyWorld] at someGift
    cases someGift
  obtain ⟨t, first⟩ := first_instant_of_finite_past present past exhaustive
  obtain ⟨g, origin⟩ := kalam_of_origination L first ⟨actual, v, absent⟩
  have king := rules origin.1
  have only := unique_sovereign effective independent king
  have freely : FreelyCreates C D agency g := by
    refine ⟨?_, v, access, ?_, absent⟩
    · rw [effective g king, enacts, (created _).1 actual]
      rfl
    · rw [effective g king, enacts, emptyWorld]
      rfl
  refine ⟨⟨t, first, g, ⟨⟨origin, only⟩, freely⟩, ?_⟩, ?_⟩
  · intro p hp
    have member := rules hp.1.1.1
    rwa [only] at member
  · intro collapse
    exact absent (collapse (existenceSet C.ground C.totality) actual v access)

/-! ## A realized cosmology -/

inductive Being | creator | cosmos | envoy
  deriving DecidableEq

open Being

/-- Both alternatives have the same Creator. Only the created world contains
the envoy and the cosmos. The envoy is a constituent of the created whole. -/
def exampleCosmos : Cosmos Bool Being where
  ground := {
    actual := true
    existsAt := fun w e => e = creator ∨ w = true
    sustains := fun p e => (p = creator ∧ e ≠ creator) ∨ (p = envoy ∧ e = cosmos) }
  totality := cosmos
  history := Set.Ici 0
  temporal := {e | e ≠ creator}
  personal := {e | e ≠ cosmos}
  originates := fun e t => e = creator ∧ t = 0
  properConstituent := fun p e => p = envoy ∧ e = cosmos

theorem exampleOriginLaws : OriginLaws exampleCosmos where
  adequate := {
    explains := by
      rintro e ⟨_, w, absent⟩
      exact ⟨creator, Or.inl ⟨rfl, fun eq => absent (Or.inl eq)⟩⟩
    supports := by
      rintro p e (⟨rfl, he⟩ | ⟨rfl, rfl⟩) w (h | h)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · cases h
      · exact Or.inr h }
  cause := by
    intro t first
    change IsLeast (Set.Ici (0 : ℝ)) t at first
    exact ⟨creator, rfl, le_antisymm (first.2 (show (0 : ℝ) ≤ 0 from le_rfl)) first.1⟩
  sustains := fun origin => Or.inl ⟨origin.1, by decide⟩
  prior := fun origin temporal => False.elim (temporal origin.1)
  dependentTemporal := by
    rintro p g t ⟨rfl, _⟩ (⟨_, ne⟩ | ⟨_, eq⟩)
    · exact (ne rfl).elim
    · cases eq
  constituentSupports := fun part => Or.inr part
  impersonalSuffices := by
    rintro g t ⟨rfl, _⟩ impersonal
    exact (impersonal (by decide : creator ≠ cosmos)).elim

def exampleAgency : CreativeAgency Bool Unit where
  frame := KripkeFrame.universal Bool
  perfect := Set.univ
  wills := fun w => if w then some () else none
  outcome := fun w => if w then some () else none

def exampleDecrees : Decrees Bool Being :=
  ⟨{creator}, fun _ w => w, id⟩

theorem realized_free_tawhid :
    (∃ t, IsLeast exampleCosmos.history t ∧ ∃! g,
      Tawhid exampleCosmos exampleDecrees t g ∧ FreelyCreates exampleCosmos exampleDecrees exampleAgency g) ∧
      ¬ (∀ P : Set Bool, true ∈ P → true ∈ exampleAgency.frame.box P) := by
  apply finite_past_free_creation_tawhid exampleOriginLaws exampleDecrees
    (fun _ _ _ => rfl) (fun _ ha _ hb ne => (ne (ha.trans hb.symm)).elim)
    (fun origin => origin.1) (now := 0) (show (0 : ℝ) ≤ 0 from le_rfl) {0} _
    exampleAgency (fun _ => True) _ trivial _ (fun w => by cases w <;> rfl) (Or.inr rfl)
  · intro t
    simp [exampleCosmos, le_antisymm_iff, and_comm]
  · refine ⟨fun _ _ _ => trivial, ?_, fun _ _ => rfl⟩
    rintro (_ | ⟨⟩) _
    · exact ⟨false, trivial, rfl⟩
    · exact ⟨true, trivial, rfl⟩
  · intro w
    cases w <;> simp [exampleCosmos, exampleAgency]

/-! ## Accountability and final judgment

The Ash'arite reading takes the divine prohibition as authoritative and distinguishes
the occurrence of an act from its acquisition by a responsible human. The Mu'tazilite
reading assesses the agent's own deed by an independently specified standard of wrong.
These are two accounts of the ground of obligation. Both use public, agent-indexed
records, so an observer's approval cannot change the verdict on a fixed record.
-/

inductive School | asharite | mutazilite

structure MoralStandards (A : Type*) where
  prohibited : Finset A
  intrinsicallyWrong : Finset A

def MoralStandards.wrongs (N : MoralStandards A) : School → Finset A
  | .asharite => N.prohibited
  | .mutazilite => N.intrinsicallyWrong

/-- Each token is one deed. Attribution records responsible acquisition or authorship
under the interpretation being tested. Repeated deeds have separate tokens. -/
def liability [DecidableEq A] (wrong occurred attributable : Finset A) : Finset A :=
  (occurred ∩ attributable) ∩ wrong

/-- Universal divine production of the occurring acts is compatible with a
difference in human liability. A record of which deeds were brought about
does not by itself record which deeds the human acquired. -/
theorem human_acquisition_under_sovereignty [DecidableEq A] (N : MoralStandards A)
    {token : A} (forbidden : token ∈ N.prohibited) :
    ∃ decree occurs owned : Bool → Finset A,
      (∀ w, occurs w = decree w ∧ owned w ⊆ occurs w) ∧
      liability (N.wrongs .asharite) (occurs false) (owned false) = ∅ ∧
      liability (N.wrongs .asharite) (occurs true) (owned true) = {token} ∧
      ¬ ∃ assess : Set.range decree → Finset A, ∀ w,
        assess (Set.rangeFactorization decree w) =
          liability (N.wrongs .asharite) (occurs w) (owned w) := by
  let decree : Bool → Finset A := fun _ => {token}
  let owned : Bool → Finset A := fun w => if w then {token} else ∅
  let due := fun w => liability (N.wrongs .asharite) (decree w) (owned w)
  have excused : due false = ∅ := by simp [due, liability, owned]
  have charged : due true = {token} := by
    simp [due, liability, decree, owned, MoralStandards.wrongs, forbidden]
  refine ⟨decree, decree, owned, ?_, excused, charged, ?_⟩
  · intro w
    cases w <;> simp [owned, decree]
  · apply no_readout_of_collision (observe := decree) (target := due) (x := false) (y := true) rfl
    simp [excused, charged]

/-- Equality of all numerical assessments already recovers equality of the two
standards. A single attributable deed witnesses any normative disagreement. -/
theorem agreement_on_all_liabilities_iff [DecidableEq A] (N : MoralStandards A) :
    (∀ acts owned, (liability (N.wrongs .asharite) acts owned).card =
      (liability (N.wrongs .mutazilite) acts owned).card) ↔
      N.prohibited = N.intrinsicallyWrong := by
  constructor
  · intro h
    ext a
    have test := h {a} {a}
    by_cases p : a ∈ N.prohibited <;> by_cases q : a ∈ N.intrinsicallyWrong <;>
      simp_all [MoralStandards.wrongs, liability]
  · intro agree acts owned
    simp [MoralStandards.wrongs, agree]

/-- The offender's sentence partitions the deeds due. The scalar restitution
check compares amounts and leaves the identity of the recipient unspecified. -/
def FinalJustice [DecidableEq A] (due pardoned punished : Finset A) (owed restored : ℕ) : Prop :=
  Disjoint pardoned punished ∧ pardoned ∪ punished = due ∧ restored = owed

/-- For a debt owed to the named injured claimant, the restitution amount is
read from that claimant's entry in the ledger of actual receipts. -/
def ClaimantBoundFinalJustice {Person : Type*} [DecidableEq A] (due pardoned punished : Finset A)
    (claimant : Person) (owed : ℕ) (received : Person → ℕ) : Prop :=
  FinalJustice due pardoned punished owed (received claimant)

theorem final_justice_iff [DecidableEq A] (due pardoned punished : Finset A) (owed restored : ℕ) :
    FinalJustice due pardoned punished owed restored ↔
      pardoned ⊆ due ∧ punished = due \ pardoned ∧ restored = owed := by
  constructor
  · rintro ⟨apart, cover, paid⟩
    refine ⟨cover ▸ Finset.subset_union_left, ?_, paid⟩
    rw [← cover]
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_union]
    have exclusive : a ∈ pardoned → a ∉ punished := fun hp => Finset.disjoint_left.mp apart hp
    tauto
  · rintro ⟨within, rfl, paid⟩
    refine ⟨Finset.disjoint_left.mpr (fun _ hp hs => (Finset.mem_sdiff.mp hs).2 hp), ?_, paid⟩
    ext a
    simp only [Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h => h.elim (fun hp => within hp) And.left,
      fun hd => by by_cases hp : a ∈ pardoned <;> simp [hd, hp]⟩

/-- Every possible just sentence under a divine prohibition respects an external
standard exactly when the prohibition includes only independently wrongful deeds.
Testing an unpardoned singleton recovers the constraint on legislation itself. -/
theorem just_sentences_respect_intrinsic_wrongs_iff [DecidableEq A] (N : MoralStandards A) :
    (∀ acts owned pardoned punished, FinalJustice (liability (N.wrongs .asharite) acts owned)
      pardoned punished 0 0 → punished ⊆ N.wrongs .mutazilite) ↔
      N.prohibited ⊆ N.intrinsicallyWrong := by
  constructor
  · intro law token prohibited
    have debt : liability (N.wrongs .asharite) {token} {token} = {token} := by
      simp [liability, MoralStandards.wrongs, prohibited]
    have sentence : FinalJustice (liability (N.wrongs .asharite) {token} {token}) ∅ {token} 0 0 := by
      simp [debt, FinalJustice]
    exact law _ _ _ _ sentence (Finset.mem_singleton_self token)
  · intro constraint acts owned pardoned punished just token charged
    obtain ⟨_, remainder, _⟩ := (final_justice_iff ..).1 just
    rw [remainder] at charged
    exact constraint (Finset.mem_inter.mp (Finset.mem_sdiff.mp charged).1).2

/-- Every authorized pardon determines a unique remaining sentence and scalar
restitution amount, including when every offense is pardoned. -/
theorem unique_final_settlement [DecidableEq A] {due pardoned : Finset A}
    (eligible : pardoned ⊆ due) (owed : ℕ) :
    ∃! verdict : Finset A × ℕ, FinalJustice due pardoned verdict.1 owed verdict.2 := by
  refine ⟨(due \ pardoned, owed), (final_justice_iff ..).2 ⟨eligible, rfl, rfl⟩, ?_⟩
  intro verdict just
  obtain ⟨_, remainder, restored⟩ := (final_justice_iff ..).1 just
  exact Prod.ext remainder restored

/-- Keep the sentence and a single positive payment fixed. Paying the claimant
settles the debt. Redirecting that payment to a stranger preserves the total
disbursed across the two recipients and leaves the claimant unpaid. -/
theorem stranger_redirection_countermodel {Person : Type*} [DecidableEq Person] [DecidableEq A]
    {due pardoned : Finset A} (eligible : pardoned ⊆ due)
    {claimant stranger : Person} (distinct : claimant ≠ stranger) {owed : ℕ} (positive : 0 < owed) :
    let pay := fun recipient p : Person => if p = recipient then owed else 0
    let punished := due \ pardoned
    ClaimantBoundFinalJustice due pardoned punished claimant owed (pay claimant) ∧
      FinalJustice due pardoned punished owed (pay stranger claimant + pay stranger stranger) ∧
      ¬ ClaimantBoundFinalJustice due pardoned punished claimant owed (pay stranger) := by
  dsimp only
  have settled := (final_justice_iff due pardoned (due \ pardoned) owed owed).2 ⟨eligible, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [ClaimantBoundFinalJustice] using settled
  · simpa [distinct] using settled
  · intro misdirected
    have unpaid : 0 = owed := by simpa [distinct] using misdirected.2.2
    exact positive.ne unpaid

/-- Distinct acts can receive distinct final dispositions under both standards.
The third deed occurred but is not imputable to the person being judged. -/
theorem realized_accountability_and_mercy :
    ∃ (N : MoralStandards (Fin 3)) (acts owned : Finset (Fin 3)),
      ∀ school, liability (N.wrongs school) acts owned = {0, 1} ∧
        FinalJustice (liability (N.wrongs school) acts owned) {0} {1} 3 3 ∧
        2 ∈ acts ∧ 2 ∉ liability (N.wrongs school) acts owned := by
  refine ⟨⟨Finset.univ, Finset.univ⟩, Finset.univ, {0, 1}, ?_⟩
  intro school
  cases school <;> unfold FinalJustice <;> decide

/-! ## Authority exercised by a commissioned human -/

/-- The mode of exercise is part of the content. Announcing a pardon and
forgiving in one's own divine right are different claims about authority. -/
inductive AuthorityClaim
  | publicSign | proclaimPardon | mediateCreationByRight | forgiveByRight | indwellAsSource
  deriving DecidableEq

open AuthorityClaim

def reserved : Finset AuthorityClaim := {mediateCreationByRight, forgiveByRight, indwellAsSource}

structure Commission (E : Type*) (g : E) (human : Set E) where
  envoy : E
  isHuman : envoy ∈ human
  distinct : envoy ≠ g
  mandate : Finset AuthorityClaim
  delegated : Disjoint mandate reserved

/-- The seal links the sign to its divine source and its human bearer. The
mandate limits which claims the sign can authenticate on the delegated reading. -/
def VindicatesAsEnvoy (g : E) (human : Set E) (authenticates : E → E → Prop)
    (record : Finset AuthorityClaim) : Prop :=
  publicSign ∈ record ∧ ∃ m : Commission E g human, authenticates g m.envoy ∧ record ⊆ m.mandate

/-- With the sign agreed and an accredited human available, delegation is
logically excluded exactly when an established claim lies outside every mandate.
The reverse direction constructs the least mandate covering the record. -/
theorem commission_excluded_iff_reserved {g : E} {human : Set E} {authenticates : E → E → Prop}
    (accredited : ∃ p ∈ human, p ≠ g ∧ authenticates g p) {record : Finset AuthorityClaim}
    (sign : publicSign ∈ record) :
    ¬ VindicatesAsEnvoy g human authenticates record ↔ ∃ c ∈ record, c ∈ reserved := by
  constructor
  · intro excluded
    by_contra! noneReserved
    obtain ⟨p, hp, distinct, signed⟩ := accredited
    have apart := Finset.disjoint_left.mpr noneReserved
    exact excluded ⟨sign, ⟨p, hp, distinct, record, apart⟩, signed, Finset.Subset.rfl⟩
  · rintro ⟨c, seen, exclusive⟩ ⟨_, m, _, covers⟩
    exact Finset.disjoint_left.mp m.delegated (covers seen) exclusive

theorem realized_prophetic_vindication :
    let authenticates := fun s p : Being => s = creator ∧ p = envoy
    VindicatesAsEnvoy creator {envoy} authenticates {publicSign, proclaimPardon} ∧
      ¬ VindicatesAsEnvoy creator {envoy} authenticates {publicSign, forgiveByRight} := by
  dsimp only
  have authorized : ∃ p ∈ ({envoy} : Set Being), p ≠ creator ∧ (creator = creator ∧ p = envoy) :=
    ⟨envoy, rfl, by decide, rfl, rfl⟩
  refine ⟨⟨by decide, ⟨envoy, rfl, by decide, {publicSign, proclaimPardon}, by decide⟩,
    ⟨rfl, rfl⟩, Finset.Subset.rfl⟩, ?_⟩
  apply (commission_excluded_iff_reserved (authenticates := fun s p => s = creator ∧ p = envoy)
    authorized (by decide)).2
  exact ⟨forgiveByRight, by decide, by decide⟩

/-- In a single interpretation, the necessarily existent origin of the cosmos
authenticates a contingent human. The two inhabited personal roles have distinct bearers. -/
theorem one_creator_vindicates_a_contingent_envoy :
    Tawhid exampleCosmos exampleDecrees 0 creator ∧
      FreelyCreates exampleCosmos exampleDecrees exampleAgency creator ∧
      Contingent exampleCosmos.ground envoy ∧
      VindicatesAsEnvoy creator {envoy} (fun s p => s = creator ∧ p = envoy)
        {publicSign, proclaimPardon} := by
  obtain ⟨⟨t, _, g, ⟨unity, freely⟩, _⟩, _⟩ := realized_free_tawhid
  obtain ⟨hg, ht⟩ : g = creator ∧ t = 0 := unity.1.1
  subst g t
  have absent : ¬ exampleCosmos.ground.existsAt false envoy := by
    change ¬ (envoy = creator ∨ false = true)
    decide
  exact ⟨unity, freely, ⟨Or.inr rfl, false, absent⟩, realized_prophetic_vindication.1⟩

/-! ## Independent evidence and the cost of the identity claim -/

/-- Among nonempty finite populations of sovereign subjects, the tawhid population
attains the absolute lower bound. Equality is possible for another singleton. -/
theorem minimal_personal_unity [DecidableEq E] {C : Cosmos W E} {D : Decrees W E}
    {t g} (unity : Tawhid C D t g) (subjects rival : Finset E)
    (enumerates : (subjects : Set E) = D.sovereign) (inhabited : rival.Nonempty) :
    subjects.card = 1 ∧ subjects.card ≤ rival.card ∧
      (subjects.card = rival.card ↔ ∃ p, rival = {p}) := by
  have singleton : subjects = {g} := by
    apply Finset.coe_injective
    simpa using enumerates.trans unity.2
  rw [singleton, Finset.card_singleton]
  exact ⟨rfl, Finset.card_pos.mpr inhabited, eq_comm.trans Finset.card_eq_one⟩

inductive Reading | commissioned | selfRevelation
  deriving DecidableEq

/-- Both readings posit the personal Creator. The second also identifies the
historical bearer with that Creator. This cost concerns an additional identity
claim and makes no assumption about the number of subjects in an incarnation. -/
inductive Commitment | personalCreator | incarnateIdentity
  deriving DecidableEq

def commitments : Reading → Finset Commitment
  | .commissioned => {.personalCreator}
  | .selfRevelation => {.personalCreator, .incarnateIdentity}

abbrev Prerogative := {c : AuthorityClaim // c ∈ reserved}

structure Hearing where
  tested : Finset Prerogative
  reported : Prerogative → Bool
  signForecast : BinaryForecast
  forecast : Reading → Prerogative → BinaryForecast

/-- The two possible outcomes of each investigation use complementary probabilities.
A negative report can therefore count against an intrinsic-authority hypothesis. -/
def outcomeLikelihood (p : BinaryForecast) : Bool → Likelihood
  | true => ⟨p.yes, p.yes_pos, p.yes_lt_one.le⟩
  | false => ⟨1 - p.yes, sub_pos.mpr p.yes_lt_one, by linarith [p.yes_pos]⟩

/-- This product gives the joint report likelihood under the assumption of
mutual conditional independence given the reading. The account multiplies in
the sign separately under the same assumption. Distinct prerogative keys do
not establish independence. Dependent reports from a single witness require
a joint likelihood. A deterministic copy of one report counts only once. -/
def Hearing.support (H : Hearing) (r : Reading) : ℝ :=
  ∏ p ∈ H.tested, (outcomeLikelihood (H.forecast r p) (H.reported p)).val

theorem support_pos (H : Hearing) (r : Reading) : 0 < H.support r :=
  Finset.prod_pos fun p _ => (outcomeLikelihood (H.forecast r p) (H.reported p)).property.1

/-- The public sign has key `none`. Each independent report has its own key. -/
def Hearing.register (H : Hearing) : EvidenceRegister Unit (Option Prerogative) Bool where
  domain := fun _ => ()
  observed := fun k => k.elim true H.reported
  citations := [none]
  adverse := H.tested.map Function.Embedding.some

structure SimplicityCost where
  factor : ℝ
  premium : 1 < factor

/-- Each additional commitment beyond the shared minimum divides prior weight
by the declared cost factor. The value of that factor is left to the comparison. -/
def Hearing.account (H : Hearing) (cost : SimplicityCost) (r : Reading) :
    WorldviewAccount Commitment Empty H.register where
  ontology := commitments r
  priorWeight := (1 / cost.factor) ^ ((commitments r).card - 1)
  prior_pos := pow_pos (one_div_pos.mpr (zero_lt_one.trans cost.premium)) _
  coverage := {()}
  falsifiers := ∅
  forecast := fun k => outcomeLikelihood (k.elim H.signForecast (H.forecast r))

/-- Marginalizing over both outcomes of each free report recovers total mass one.
The same normalization holds for any finite choice of tested prerogatives. -/
theorem reports_normalized (H : Hearing) (r : Reading) :
    ∑ result : (p : ↥H.tested) → Bool,
      ∏ p : ↥H.tested, (outcomeLikelihood (H.forecast r p) (result p)).val = 1 := by
  rw [← Fintype.prod_sum (fun (p : ↥H.tested) (b : Bool) =>
    (outcomeLikelihood (H.forecast r p) b).val)]
  apply Finset.prod_eq_one
  intro p _
  simp [outcomeLikelihood]

private theorem register_weight (H : Hearing) (cost : SimplicityCost) (r : Reading) :
    posteriorWeight (H.account cost r) =
      (H.account cost r).priorWeight * (H.signForecast.yes * H.support r) := by
  have fresh : none ∉ H.tested.map Function.Embedding.some := by simp
  simp [posteriorWeight, DDF.Foundations.ProbabilityAndBayesianInference.oddsOn,
    EvidenceRegister.sources, Hearing.register, WorldviewAccount.likelihood, Hearing.account,
    Hearing.support, Finset.prod_insert fresh, Finset.prod_map, outcomeLikelihood, Option.elim]

/-- Agreement that the sign occurred still permits different predictions of it.
For a positive panel under both readings, the sign cancels exactly when its
two predictive probabilities coincide. -/
theorem sign_cancels_iff_equal_forecasts (x y : BinaryForecast) {c a : ℝ}
    (hc : 0 < c) (ha : 0 < a) :
    (x.yes * c) / (y.yes * a) = c / a ↔ x.yes = y.yes := by
  rw [div_eq_div_iff (mul_pos y.yes_pos ha).ne' ha.ne']
  constructor
  · intro equality
    apply mul_right_cancel₀ (mul_pos hc ha).ne'
    calc
      x.yes * (c * a) = x.yes * c * a := (mul_assoc ..).symm
      _ = c * (y.yes * a) := equality
      _ = y.yes * (c * a) := by ring
  · intro same
    rw [same]
    ring

/-- An evidential preference is an increase over the prior odds. After the
common positive sign cancels, the multiplier is exactly the independent
likelihood ratio for reports of uniquely divine prerogatives. -/
theorem creator_agent_factor (H : Hearing) (cost : SimplicityCost) :
    bayesFactor (H.account cost .selfRevelation) (H.account cost .commissioned) =
      H.support .selfRevelation / H.support .commissioned := by
  apply mul_left_cancel₀ (div_pos (H.account cost .selfRevelation).prior_pos
    (H.account cost .commissioned).prior_pos).ne'
  rw [← posteriorOdds_factorization, posteriorOdds, register_weight, register_weight,
    mul_div_mul_comm, mul_div_mul_left _ _ H.signForecast.yes_pos.ne']

theorem creator_agent_hinge (H : Hearing) (cost : SimplicityCost) :
    (1 < bayesFactor (H.account cost .selfRevelation) (H.account cost .commissioned) ↔
      H.support .commissioned < H.support .selfRevelation) ∧
    (bayesFactor (H.account cost .selfRevelation) (H.account cost .commissioned) ≠ 1 ↔
      H.support .selfRevelation ≠ H.support .commissioned) := by
  rw [creator_agent_factor]
  exact ⟨one_lt_div (support_pos H .commissioned),
    not_congr (div_eq_one_iff_eq (support_pos H .commissioned).ne')⟩

private theorem identity_posterior_odds (H : Hearing) (cost : SimplicityCost) :
    posteriorOdds (H.account cost .selfRevelation) (H.account cost .commissioned) =
      (H.support .selfRevelation / H.support .commissioned) / cost.factor := by
  rw [posteriorOdds_factorization, creator_agent_factor]
  have two : (commitments .selfRevelation).card = 2 := by decide
  have one : (commitments .commissioned).card = 1 := by decide
  simp [Hearing.account, two, one, div_eq_mul_inv, mul_comm]

/-- The extra identity claim wins the posterior comparison exactly when its
incremental support exceeds the simplicity premium. -/
theorem self_revelation_wins_iff (H : Hearing) (cost : SimplicityCost) :
    Beats (H.account cost .selfRevelation) (H.account cost .commissioned) ↔
      cost.factor < H.support .selfRevelation / H.support .commissioned := by
  rw [beats_iff, ← one_lt_div (posteriorWeight_pos (H.account cost .commissioned))]
  change 1 < posteriorOdds _ _ ↔ _
  rw [identity_posterior_odds, one_lt_div (zero_lt_one.trans cost.premium)]

/-- Delegation can retain the posterior lead even when intrinsic authority has
a positive evidential advantage smaller than the price of the identity claim. -/
theorem commission_wins_iff (H : Hearing) (cost : SimplicityCost) :
    Beats (H.account cost .commissioned) (H.account cost .selfRevelation) ↔
      H.support .selfRevelation / H.support .commissioned < cost.factor := by
  rw [beats_iff, ← div_lt_one (posteriorWeight_pos (H.account cost .commissioned))]
  change posteriorOdds _ _ < 1 ↔ _
  rw [identity_posterior_odds, div_lt_one (zero_lt_one.trans cost.premium)]

/-- Delegation wins on parsimony whenever it fits at least as well, including
an empty panel or a panel in which the independent reports cancel exactly. -/
theorem commissioned_wins_of_fit (H : Hearing) (cost : SimplicityCost)
    (fit : H.support .selfRevelation ≤ H.support .commissioned) :
    Beats (H.account cost .commissioned) (H.account cost .selfRevelation) :=
  (commission_wins_iff H cost).2
    (((div_le_one (support_pos H .commissioned)).2 fit).trans_lt cost.premium)

def mediation : Prerogative := ⟨mediateCreationByRight, by decide⟩
def forgiveness : Prerogative := ⟨forgiveByRight, by decide⟩

/-- A fixed experiment. The forecasts are specified before the outcomes. -/
def exampleHearing (panel : Finset Prerogative) (observed : Prerogative → Bool) : Hearing where
  tested := panel
  reported := observed
  signForecast := ForecastLevel.balanced.forecast
  forecast := fun r _ => match r with
    | .selfRevelation => ForecastLevel.high.forecast
    | .commissioned => ForecastLevel.low.forecast

/-- The same forecasts yield a tie in fit for opposed independent reports and
opposite evidential directions for opposite outcomes of a single test. -/
theorem realized_prerogative_evidence (cost : SimplicityCost) :
    let factor := fun H : Hearing =>
      bayesFactor (H.account cost .selfRevelation) (H.account cost .commissioned)
    factor (exampleHearing ∅ (fun _ => true)) = 1 ∧
    factor (exampleHearing {mediation} (fun _ => true)) = 3 ∧
    factor (exampleHearing {mediation} (fun _ => false)) = 1 / 3 ∧
    factor (exampleHearing {mediation, forgiveness} (fun p => decide (p = mediation))) = 1 := by
  dsimp only
  have distinct : mediation ≠ forgiveness := by decide
  simp only [creator_agent_factor]
  norm_num [exampleHearing, Hearing.support, outcomeLikelihood, ForecastLevel.forecast, distinct,
    Ne.symm distinct]

end

end DDF.Rivals.IslamicClassicalKalamAndTawhid
