import DDF.Rivals.AxiarchicImpersonalism
import DDF.Reality.TimeCausationAndPersistence
import DDF.Reality.JusticeRedressAndFinality
import DDF.Interop.AlgorithmicInformationAndMDL
import DDF.Foundations.ProbabilityAndBayesianInference

/-!
# Hinge 1: Personal Fidelity vs. Axiarchic Selector

## What is this Hinge arguing over?
Suppose an injured person dies before receiving healing or justice, yet a later
restoration occurs and a recorded promise of repair exists in history. Hinge 1
asks who really owns that promise and performs the repair:
1. **Personal fidelity (the ultimate source as pledge-owner):** the ultimate
   ground of reality is a personal speaker who directly addresses the injured
   bearer, binds itself by a promise, and exercises cross-death power to
   restore that very same individual.
2. **Impersonal axiarchic selection (the two impersonal rivals):** the ultimate
   ground is not a speaker at all, only a value-maximizing selection principle
   ("axiarchy") that realizes the highest-value feasible history. This splits
   into two concrete rivals:
   - *Fair-menu axiarchy with a local restorer:* an impersonal value selector
     picks the best history while a powerful local creature originates the
     promise and performs the cross-death restoration.
   - *Agentless axiarchy:* the value selector alone realizes the repaired
     continuation with no acting restorer at all, leaving any local speaker's
     pledge permanently undischarged.

## Why does Lean leave Hinge 1 open instead of faking a proof?
This module proves that no observable physical record, even if it includes a
post-death restoration and a complete transcript of every spoken word, can
uniquely determine whether the ultimate source or a local creature originated
the promise. Both readings generate the exact same trajectory, shipment of
redress, and archive of utterances; only the hidden attribution of voices
changes (`archive_never_identifies_source_pledge`,
`repair_and_archive_do_not_determine_authorship`). Lean therefore refuses to
pretend that raw records alone prove personal authorship.

## Inputs and outputs
**Inputs fed into this Hinge:**
- A preorder `Scale` and value function `V : W → Scale` over a menu of feasible
  histories `feasible : W → Prop`.
- A `Dialogue` recording dated utterances (`pledge`, `accept`, `report`) and
  assigning each voice either to the ultimate source (`none`) or to a local
  bearer (`some b`).
- A `Trajectory` tracking each bearer's condition and redress shipments, plus a
  `ReturnPower` specifying numerical personal identity across death (a
  one-to-one `PartialMatching`) and which voices hold restorative power.
- External `TraceCalibration` rates (`hit`, `falseAlarm`), a `ProvenanceInquiry`
  giving shared-record likelihoods, a `TraceDossier` of forensic test results,
  and description lengths `OriginCode` for both readings.

**Main outputs and proved theorems:**
- Value-based selection can strictly prefer healing over replacement, yet when
  every physically feasible history ends in unhealed death, no physical
  selector can deliver repair (`physical_repair_set_empty`,
  `selected_physical_history_cannot_deliver`).
- A silent, impersonal ultimate source never promises, enters covenant,
  testifies, or owes a debt (`reciprocal_address_hinge`).
- On a fair cross-death menu, axiarchy plus a local restorer reproduces the
  exact same repaired trajectory and speech archive as personal fidelity
  (`fair_menu_axiarchy_vs_personal_fidelity`), whereas pure agentless axiarchy
  delivers receipt without anyone ever discharging the pledge
  (`delivery_without_performance`).
- Distinguishing the two readings quantitatively requires external provenance
  traces and prior description lengths, governed by an exact posterior-odds
  formula and sharpness theorem (`sourceOdds_eq`, `source_leads_iff`,
  `realize_source_odds`).

All mortality conclusions below quantify over a specified physical menu.
-/

namespace DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge

open DDF.Rivals.AxiarchicImpersonalism
open DDF.Reality.TimeCausationAndPersistence
open DDF.Reality.JusticeRedressAndFinality

variable {B E G C R Voice Late W Scale : Type*}

/-! ### The impersonal ordering

Here we check what an impersonal value selector (`AxiarchicPrinciple`) can do
when the value function `V` is allowed to care about full life histories rather
than anonymous snapshots. Even a strictly impersonal selector can rule out
replacing an injured victim with a fresh duplicate, provided healing is
actually on the feasible menu. -/

/-- If both healing and replacement are on the feasible menu and the value
ordering strictly prefers `heal` over `replace`, then the axiarchic selector
cannot pick `replace`, even if other incomparable histories exist on the menu. -/
theorem strict_preference_excludes_replacement [Preorder Scale] {feasible : W → Prop}
    {V : W → Scale} {heal replace : W} (available : feasible heal)
    (prefers : V replace < V heal) : ¬ AxiarchicPrinciple feasible V replace :=
  fun selected => (not_lt_of_ge (selected.2 heal available)) prefers

/-- Even when `V` only inspects anonymous, isomorphism-invariant life histories
(factoring through the quotient `viewSetoid Repair.lives`), there exists a
history-sensitive value function that strictly prefers healing to replacement
and makes `.heal` the unique axiarchic winner on the unconstrained menu. -/
theorem history_sensitive_value_exists :
    ∃ f : Quotient (viewSetoid Repair.lives) → ℕ,
      let V := f ∘ appearance Repair.lives
      V .replace < V .heal ∧ ∀ w, AxiarchicPrinciple (fun _ => True) V w ↔ w = .heal := by
  obtain ⟨f, best⟩ := Repair.recovery_selects_healing
  refine ⟨f, ?_, best⟩
  apply lt_of_not_ge
  intro le
  have opt := (best .heal).2 rfl
  have wrong := (best .replace).1 ⟨trivial, fun w hw => (opt.2 w hw).trans le⟩
  cases wrong

/-! ### Directed undertakings and historical speech

To distinguish a personal pledge-owner from an impersonal selector, we model
directed speech acts (pledges, acceptances, and historical reports) and track
which voice belongs to the ultimate source (`none`) versus a local creature
(`some b`). -/

/-- The three directed speech acts tracked in the historical archive.
Acceptance records the date of the offer it answers; a report records the date
of the event it purports to describe. Authorship can be evaluated independently
of whether the report is true. -/
inductive Utterance (E : Type*) where
  /-- A promise to address or repair a specific `incident`. -/
  | pledge (incident : E)
  /-- A recipient's free acceptance of a pledge issued at date `offered`. -/
  | accept (incident : E) (offered : ℕ)
  /-- Testimony claiming that `incident` occurred at date `occurred`. -/
  | report (incident : E) (occurred : ℕ)
  deriving DecidableEq

/-- A historical dialogue archive between identifiable voices.
Each voice is attributed either to the ultimate source (`none`) or to a
particular local bearer (`some b`). -/
structure Dialogue (Voice B E : Type*) where
  /-- Maps each voice identifier to its owner: `none` for the ultimate source,
  or `some b` for a local creature `b`. -/
  owner : Voice → Option B
  /-- `uttered t speaker listener words` holds when `speaker` addressed
  `listener` with `words` at time `t`. -/
  uttered : ℕ → Voice → Voice → Utterance E → Prop

namespace Dialogue

variable (d : Dialogue Voice B E)

/-- Party `s` genuinely addressed a distinct party `q` with `words` at time `t`
via voices owned by `s` and `q`. -/
def SaidAt (t : ℕ) (s q : Option B) (words : Utterance E) : Prop :=
  s ≠ q ∧ ∃ speaker listener, d.owner speaker = s ∧ d.owner listener = q ∧
    d.uttered t speaker listener words

/-- Party `source` issued a pledge regarding incident `e` to `bearer` at some time. -/
def Promised (e : E) (source : Option B) (bearer : B) : Prop :=
  ∃ t, d.SaidAt t source (some bearer) (.pledge e)

/-- A reciprocal covenant: `source` pledged regarding `e` at time `t`, and
`bearer` freely replied with an acceptance citing time `t` at a strictly later time `u`. -/
def Covenant (e : E) (source : Option B) (bearer : B) : Prop :=
  ∃ t u, t < u ∧ d.SaidAt t source (some bearer) (.pledge e) ∧
    d.SaidAt u (some bearer) source (.accept e t)

/-- Party `source` testified to `bearer` at time `told` about an incident `e`
that occurred at an earlier date `occurred < told`. -/
def Testified (e : E) (source : Option B) (bearer : B) : Prop :=
  ∃ occurred told, occurred < told ∧ d.SaidAt told source (some bearer) (.report e occurred)

/-- Outstanding debt at time `now`: `source` issued a pledge for incident `e`
to `bearer` at some date `issued ≤ now` and has not yet performed it at any date
in `[issued, now]`. Actions prior to the pledge cannot retroactively discharge it. -/
def OwesAt (performed : ℕ → Option B → B → E → Prop) (now : ℕ)
    (e : E) (source : Option B) (bearer : B) : Prop :=
  ∃ issued, issued ≤ now ∧ d.SaidAt issued source (some bearer) (.pledge e) ∧
    ∀ t, issued ≤ t → t ≤ now → ¬ performed t source bearer e

/-- Issuing a pledge immediately creates an unpaid obligation if the action is
not already performed at that exact date. -/
theorem pledge_creates_duty {performed : ℕ → Option B → B → E → Prop}
    {t : ℕ} {s : Option B} {b : B} {e : E} (pledge : d.SaidAt t s (some b) (.pledge e))
    (unperformed : ¬ performed t s b e) : d.OwesAt performed t e s b :=
  ⟨t, le_rfl, pledge, fun _ lo hi => le_antisymm hi lo ▸ unperformed⟩

/-- Every reciprocal covenant entails that a promise was made first. -/
theorem covenant_entails_promise {e : E} {s : Option B} {b : B}
    (h : d.Covenant e s b) : d.Promised e s b := by
  obtain ⟨t, _, _, issued, _⟩ := h
  exact ⟨t, issued⟩

/-- If no voice in the dialogue belongs to `s` (for example, an impersonal
ultimate ground with `s = none`), then `s` never speaks at any time. -/
theorem silent_source {s : Option B} (impersonal : ∀ voice, d.owner voice ≠ s)
    (t : ℕ) (q : Option B) (words : Utterance E) : ¬ d.SaidAt t s q words := by
  rintro ⟨_, v, _, hv, _, _⟩
  exact impersonal v hv

/-- Reciprocal-address hinge: an impersonal party that owns no voice cannot
promise, enter a covenant, testify, or incur a pledge-based debt. This restricts
ultimate authorship only; the same archive can still contain arbitrarily many
local speakers making promises, covenants, and reports. -/
theorem reciprocal_address_hinge {s : Option B} (impersonal : ∀ voice, d.owner voice ≠ s)
    (e : E) (b : B) (performed : ℕ → Option B → B → E → Prop) (now : ℕ) :
    ¬ d.Promised e s b ∧ ¬ d.Covenant e s b ∧ ¬ d.Testified e s b ∧
      ¬ d.OwesAt performed now e s b := by
  have silent := d.silent_source impersonal
  have noPledge : ¬ d.Promised e s b := fun ⟨t, h⟩ => silent t _ _ h
  exact ⟨noPledge, fun h => noPledge (d.covenant_entails_promise h),
    fun ⟨_, t, _, h⟩ => silent t _ _ h, fun ⟨_, _, h, _⟩ => noPledge ⟨_, h⟩⟩

end Dialogue

/-! ### No archive settles ultimate authorship

The next three theorems prove an exact underdetermination barrier for Hinge 1:
keeping every recorded utterance completely unchanged, we can always re-label
voices between the ultimate source (`none`) and a distinct local speaker
(`some c`). Consequently, no test that reads only the utterance archive (plus
any auxiliary observable data `x` independent of voice ownership) can detect
whether the ultimate source made the pledge. -/

/-- Every archive in which the ultimate source pledges to `b` has a reading with
the very same utterances in which a local speaker `c` made that pledge and the
source made none. Only the attribution of voices changes. -/
theorem local_reading_of_source_pledge (d : Dialogue Voice B E) {e : E} {b c : B}
    (other : c ≠ b) (pledged : d.Promised e none b) :
    ∃ d' : Dialogue Voice B E, d'.uttered = d.uttered ∧ d'.Promised e (some c) b ∧
      ¬ d'.Promised e none b := by
  refine ⟨⟨fun v => some ((d.owner v).getD c), d.uttered⟩, rfl, ?_, ?_⟩
  · obtain ⟨t, _, speaker, listener, hs, hl, said⟩ := pledged
    exact ⟨t, by simpa using other, speaker, listener, by simp [hs], by simp [hl], said⟩
  · exact (Dialogue.reciprocal_address_hinge _ (fun _ => Option.some_ne_none _) e b
      (fun _ _ _ _ => False) 0).1

/-- Conversely, every local pledge has a reading with the same utterances in
which the ultimate source made it. -/
theorem source_reading_of_local_pledge (d : Dialogue Voice B E) {e : E} {b c : B}
    (pledged : d.Promised e (some c) b) :
    ∃ d' : Dialogue Voice B E, d'.uttered = d.uttered ∧ d'.Promised e none b := by
  classical
  refine ⟨⟨fun v => if d.owner v = some c then none else d.owner v, d.uttered⟩, rfl, ?_⟩
  obtain ⟨t, distinct, speaker, listener, hs, hl, said⟩ := pledged
  have ne : ¬ (some b = some c) := fun h => distinct h.symm
  exact ⟨t, by simp, speaker, listener, by simp [hs], by simp [hl, ne], said⟩

/-- So for any archive with a source pledge and any second bearer, no test of
the utterances identifies that pledge, whatever else the test reads that does
not depend on the attribution of voices. -/
theorem archive_never_identifies_source_pledge {X : Type*} (d : Dialogue Voice B E) (x : X)
    {e : E} {b c : B} (other : c ≠ b) (pledged : d.Promised e none b) :
    ∃ d' : Dialogue Voice B E, d'.uttered = d.uttered ∧
      ¬ ∃ test : X × (ℕ → Voice → Voice → Utterance E → Prop) → Prop,
        (test (x, d.uttered) ↔ d.Promised e none b) ∧
        (test (x, d'.uttered) ↔ d'.Promised e none b) := by
  obtain ⟨d', same, _, silent⟩ := local_reading_of_source_pledge d other pledged
  refine ⟨d', same, ?_⟩
  rintro ⟨test, source, loc⟩
  rw [same] at loc
  exact silent (loc.1 (source.2 pledged))

/-! ### Feasibility for a fixed historical loss

Now we shift from speech to physical feasibility. If an injured victim dies
unhealed and stays absent forever on every history in a physical menu, then no
value selector restricted to that physical menu can deliver real redress. -/

/-- Shorthand for a concrete redress parcel addressing a specific victim's loss. -/
abbrev Parcel (B E G C R : Type*) := Redress B E G C R

/-- A world trajectory tracking every bearer's physical condition over time and
the schedule of redress parcels delivered. -/
structure Trajectory (B E G C R : Type*) where
  /-- Physical condition (`.injured`, `.painless`, or `.absent`) of bearer `b` at time `t`. -/
  condition : ℕ → B → Repair.Condition
  /-- Verdict and dated shipments of redress parcels along this trajectory. -/
  schedule : DeliverySchedule B E G C R

namespace Trajectory

variable (h : Trajectory B E G C R) (loss : VictimLoss B E G C)

/-- Actual receipt at time `t`: the original victim is alive and painless at
`t`, parcel `r` is delivered at `t`, and `r` meets all five conditions of
`EffectiveRedress` for `loss`. -/
def ReceiptOf (t : ℕ) (r : Parcel B E G C R) : Prop :=
  h.condition t loss.wrong.victim = .painless ∧ r ∈ h.schedule.delivered t ∧
    EffectiveRedress h.schedule.verdict loss r

/-- The trajectory achieves genuine repair for `loss` at some date `t ≥ injury`. -/
def RepairedFrom (injury : ℕ) : Prop := ∃ t ≥ injury, ∃ r, h.ReceiptOf loss t r

/-- Unhealed mortal death: the victim is injured at `injury`, stays injured
throughout `[injury, death)`, and becomes permanently `.absent` from `death`
onward. -/
structure DiesUnhealed (injury death : ℕ) : Prop where
  /-- Victim is in the `.injured` state when the injury occurs. -/
  injured : h.condition injury loss.wrong.victim = .injured
  /-- Death occurs strictly after the injury. -/
  beforeDeath : injury < death
  /-- No healing occurs before death. -/
  unhealed : ∀ t, injury ≤ t → t < death → h.condition t loss.wrong.victim = .injured
  /-- Once death arrives, the victim remains physically absent forever. -/
  terminal : ∀ t, death ≤ t → h.condition t loss.wrong.victim = .absent

/-- Any trajectory on which the victim dies unhealed can never deliver repair
at or after the injury date. -/
theorem DiesUnhealed.no_repair {injury death : ℕ} (m : h.DiesUnhealed loss injury death) :
    ¬ h.RepairedFrom loss injury := by
  rintro ⟨t, afterInjury, r, healed, _⟩
  by_cases early : t < death
  · rw [m.unhealed t afterInjury early] at healed
    contradiction
  · rw [m.terminal t (le_of_not_gt early)] at healed
    contradiction

end Trajectory

/-- If every trajectory in a `physical` menu ends in unhealed death (allowing
each history to have its own finite death date), then the set of physically
feasible histories that repair `loss` is strictly empty. -/
theorem physical_repair_set_empty (path : W → Trajectory B E G C R) (physical : W → Prop)
    (loss : VictimLoss B E G C) (injury : ℕ)
    (mortality : ∀ w, physical w → ∃ death, (path w).DiesUnhealed loss injury death) :
    {w | physical w ∧ (path w).RepairedFrom loss injury} = (∅ : Set W) := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro w ⟨hw, receipt⟩
  obtain ⟨_, m⟩ := mortality w hw
  exact m.no_repair _ _ receipt

/-- Corollary for axiarchic selection: no matter how altruistic the value
function `V` is, a history chosen from a mortality-closed `physical` menu
cannot deliver repair to a victim who dies unhealed. -/
theorem selected_physical_history_cannot_deliver [Preorder Scale]
    {path : W → Trajectory B E G C R} {physical : W → Prop} {loss : VictimLoss B E G C}
    {injury : ℕ} (mortality : ∀ w, physical w → ∃ death, (path w).DiesUnhealed loss injury death)
    {V : W → Scale} {actual : W} (best : AxiarchicPrinciple physical V actual) :
    ¬ (path actual).RepairedFrom loss injury := by
  obtain ⟨_, m⟩ := mortality actual best.1
  exact m.no_repair _ _

/-! ### Extending the history across a gap

To cross the mortality barrier, we introduce an explicit cross-death restoration
capability `ReturnPower`. It models numerical identity across the gap via a
one-to-one `PartialMatching` (ruling out copies, splitting, and fusion) and
tracks which voice has the power to enact the restoration and discharge a pledge. -/

/-- A cross-death return relation and restorative capability.
`returns` identifies which late-stage subject is numerically the same person as
an early bearer; `matching` enforces one-to-one continuity (no splitting or
fusion) while permitting genuinely new subjects; `canRestore` records which
voice holds the power to restore a late subject with a given parcel. -/
structure ReturnPower (Voice B Late E G C R : Type*) where
  /-- Numerical continuity relation linking an early bearer `b` to a late subject `y`. -/
  returns : B → Late → Prop
  /-- One-to-one continuity constraint preventing splitting or fusion across the gap. -/
  matching : PartialMatching returns
  /-- Capability predicate: voice `v` can restore late subject `y` and deliver parcel `r`. -/
  canRestore : Voice → Late → Parcel B E G C R → Prop

namespace ReturnPower

variable (power : ReturnPower Voice B Late E G C R)

/-- Stage identity between early bearer `b` and late subject `y` holds if and
only if `power.returns b y`. -/
theorem same_bearer_iff (b : B) (y : Late) :
    power.matching.stageIdentity.r (.inl b) (.inr y) ↔ power.returns b y := Iff.rfl

/-- Enact a cross-death intervention at date `k`: restore late subject `y` (so
any early bearer numerically identical to `y` becomes `.painless` from `k`
onward) and ship parcel `r` at date `k`, while leaving all earlier history and
the verdict intact. -/
noncomputable def enact (h : Trajectory B E G C R) (k : ℕ) (y : Late)
    (r : Parcel B E G C R) : Trajectory B E G C R := by
  classical
  exact {
    condition := fun t b => if k ≤ t ∧ power.returns b y then .painless else h.condition t b
    schedule := { h.schedule with
      delivered := fun t => if t = k then r :: h.schedule.delivered t else h.schedule.delivered t } }

/-- Enacting a restoration at date `k` does not rewrite the past: every
condition and delivery at dates `t < k` is preserved verbatim. -/
theorem past_preserved (h : Trajectory B E G C R) (k : ℕ) (y : Late) (r : Parcel B E G C R)
    {t : ℕ} (past : t < k) :
    (power.enact h k y r).condition t = h.condition t ∧
    (power.enact h k y r).schedule.delivered t = h.schedule.delivered t := by
  simp [enact, not_le_of_gt past, ne_of_lt past]

/-- When the victim was absent at date `k`, enacting `(y, r)` achieves real
receipt for `loss` if and only if (1) `y` is numerically the same person as the
victim and (2) parcel `r` satisfies effective redress. A replica fails (1). -/
theorem return_receipt_iff (h : Trajectory B E G C R) (loss : VictimLoss B E G C)
    (k : ℕ) (y : Late) (r : Parcel B E G C R) (absent : h.condition k loss.wrong.victim = .absent) :
    (power.enact h k y r).ReceiptOf loss k r ↔
      power.returns loss.wrong.victim y ∧ EffectiveRedress h.schedule.verdict loss r := by
  classical
  by_cases same : power.returns loss.wrong.victim y <;>
    simp [Trajectory.ReceiptOf, enact, same, absent]

/-- Uniqueness of the restored subject: even with independent, fully funded
parcels, two distinct late subjects `x` and `y` cannot both receive genuine
redress for the same victim's loss. -/
theorem unique_return_stage (h : Trajectory B E G C R) (loss : VictimLoss B E G C)
    {k : ℕ} {x y : Late} {r q : Parcel B E G C R} (absent : h.condition k loss.wrong.victim = .absent)
    (first : (power.enact h k x r).ReceiptOf loss k r)
    (second : (power.enact h k y q).ReceiptOf loss k q) : x = y :=
  power.matching.noSplit ((power.return_receipt_iff h loss k x r absent).mp first).1
    ((power.return_receipt_iff h loss k y q absent).mp second).1

/-- Performance ledger predicate: credits a single exercise of restorative power
at date `k` to the owner of voice `v`, for the victim and incident that `r`
effectively repairs. -/
def performance (d : Dialogue Voice B E) (h : Trajectory B E G C R) (loss : VictimLoss B E G C)
    (k : ℕ) (v : Voice) (y : Late) (r : Parcel B E G C R)
    (t : ℕ) (debtor : Option B) (creditor : B) (incident : E) : Prop :=
  t = k ∧ d.owner v = debtor ∧ creditor = loss.wrong.victim ∧ incident = loss.wrong.event ∧
    power.canRestore v y r ∧ (power.enact h k y r).ReceiptOf loss k r

/-- Duty persists until actual receipt: if the owner of `v` pledged at `issued`
and restores at `k`, then the debt remains owed at every date in `[issued, k)`
and is finally discharged at date `k`. -/
theorem duty_until_receipt (d : Dialogue Voice B E) (h : Trajectory B E G C R)
    (loss : VictimLoss B E G C) {issued k : ℕ} {v : Voice} {y : Late} {r : Parcel B E G C R}
    (pledge : d.SaidAt issued (d.owner v) (some loss.wrong.victim) (.pledge loss.wrong.event))
    (able : power.canRestore v y r) (received : (power.enact h k y r).ReceiptOf loss k r) :
    let act := power.performance d h loss k v y r
    (∀ now, issued ≤ now → now < k → d.OwesAt act now loss.wrong.event (d.owner v) loss.wrong.victim) ∧
    ¬ d.OwesAt act k loss.wrong.event (d.owner v) loss.wrong.victim := by
  intro act
  constructor
  · intro now due early
    exact ⟨issued, due, pledge, fun _ _ hi done => (hi.trans_lt early).ne done.1⟩
  · rintro ⟨_, due, _, unpaid⟩
    exact unpaid k due le_rfl ⟨rfl, rfl, rfl, rfl, able, received⟩

/-- What it means for party `s` to keep a pre-death pledge after death at date
`k`: `s` made the pledge before `death`, `k` lies strictly after `death`, and
some voice owned by `s` can enact an intervention yielding genuine receipt. -/
def CanKeepAt (d : Dialogue Voice B E) (s : Option B) (h : Trajectory B E G C R)
    (loss : VictimLoss B E G C) (death k : ℕ) : Prop :=
  (∃ t < death, d.SaidAt t s (some loss.wrong.victim) (.pledge loss.wrong.event)) ∧
  death < k ∧ ∃ v y r, d.owner v = s ∧ power.canRestore v y r ∧
    (power.enact h k y r).ReceiptOf loss k r

/-- Exact delivery criterion on a mortal base: keeping a pre-death pledge at
date `k` decomposes into a pre-death utterance, an eligible acting voice owned
by `s`, numerical continuity with the victim, and an effective redress parcel. -/
theorem can_keep_iff (d : Dialogue Voice B E) (s : Option B) (h : Trajectory B E G C R)
    (loss : VictimLoss B E G C) {injury death k : ℕ} (m : h.DiesUnhealed loss injury death) :
    power.CanKeepAt d s h loss death k ↔
      (∃ t < death, d.SaidAt t s (some loss.wrong.victim) (.pledge loss.wrong.event)) ∧
      death < k ∧ ∃ v y r, d.owner v = s ∧ power.canRestore v y r ∧
        power.returns loss.wrong.victim y ∧ EffectiveRedress h.schedule.verdict loss r := by
  constructor <;> rintro ⟨pledge, later, v, y, r, actor, able, rest⟩
  · exact ⟨pledge, later, v, y, r, actor, able,
      (power.return_receipt_iff h loss k y r (m.terminal k later.le)).mp rest⟩
  · exact ⟨pledge, later, v, y, r, actor, able,
      (power.return_receipt_iff h loss k y r (m.terminal k later.le)).mpr rest⟩

/-- Every kept cross-death restoration lies strictly outside any physical menu
closed under unhealed mortality, even if competing physical histories have
different finite dates of death. -/
theorem kept_return_outside_physical_menu (d : Dialogue Voice B E) (s : Option B)
    (h : Trajectory B E G C R) (loss : VictimLoss B E G C) {injury death k : ℕ}
    (base : h.DiesUnhealed loss injury death) (kept : power.CanKeepAt d s h loss death k)
    (physical : Trajectory B E G C R → Prop)
    (closed : ∀ w, physical w → ∃ n, w.DiesUnhealed loss injury n) :
    ∃ v y r, d.owner v = s ∧ power.canRestore v y r ∧
      (power.enact h k y r).ReceiptOf loss k r ∧ ¬ physical (power.enact h k y r) := by
  obtain ⟨_, later, v, y, r, actor, able, received⟩ := kept
  refine ⟨v, y, r, actor, able, received, ?_⟩
  intro feasible
  obtain ⟨_, m⟩ := closed _ feasible
  exact m.no_repair _ _ ⟨k, (base.beforeDeath.trans later).le, r, received⟩

end ReturnPower

/-! ### Concrete countermodel: a common valuation, a common archive, and two menus

The `Example` namespace builds an explicit, fully checked finite model showing
all three faces of Hinge 1 on the exact same underlying injury and speech archive:
1. Before death, an axiarchic selector picks healing; once death is fixed in the
   past, the physical selector can only pick replacement (`selection_before_and_after_death`).
2. `FairMenu` puts personal fidelity and impersonal-axiarchy-plus-local-restorer
   on an equal cross-death menu and proves they yield identical observed records
   (`fair_menu_axiarchy_vs_personal_fidelity`).
3. `Agentless` strips restorative power from every voice, showing that pure
   axiarchic selection still selects the restored history while leaving the
   local speaker's promise permanently unpaid (`delivery_without_performance`). -/

namespace Example

abbrev History := Trajectory Bool Bool Bool Bool Bool
abbrev Shipment := Parcel Bool Bool Bool Bool Bool

/-- One usable unit credited to the specific deprivation, with the lost option
available again to the recipient. Changing the address can still defeat redress. -/
def parcel (recipient : Bool) : Shipment where
  deliveredTo := recipient
  good := deniedCare.deprivedGood
  quantity := 1
  credit c := if c = ⟨false, deniedCare, false, 0⟩ then 1 else 0
  budget cs := by
    classical
    by_cases hc : ⟨false, deniedCare, false, 0⟩ ∈ cs <;> simp [Finset.sum_ite_eq', hc]
  canUse p _ := p = recipient
  available p := {choice | p = recipient ∧ choice = deniedCare.lostChoice}

def verdict : Verdict Bool Bool := {deniedCare.wrong}

theorem parcel_effective_iff (recipient : Bool) :
    EffectiveRedress verdict deniedCare (parcel recipient) ↔ recipient = false := by
  constructor
  · intro effective
    exact effective .reachesVictim
  · rintro rfl c
    cases c with
    | addressesDeprivation =>
      exact ⟨rfl, ⟨false, deniedCare, false, 0⟩, rfl, rfl, by decide⟩
    | condemnsWrong => exact Set.mem_singleton _
    | reachesVictim | receivable => rfl
    | restoresAgency => exact ⟨rfl, rfl⟩

def recipient : Repair.Outcome → Bool
  | .heal => false
  | .replace => true

/-- The injury is present on days zero and one. On day two either the original
recovers or a painless replacement appears. Both physical lives are finite. -/
def path (w : Repair.Outcome) : History where
  condition t b := if t < 2 then Repair.before b else if t < 5 then Repair.after w b else .absent
  schedule := ⟨verdict, fun t => if t = 2 then [parcel (recipient w)] else []⟩

def value (w : Repair.Outcome) : ℕ :=
  if ((path w).condition 0 false, (path w).condition 2 false) = (.injured, .painless) then 1 else 0

def fixedPast (w : Repair.Outcome) : Prop := (path w).condition 2 false = .absent

/-- Before death is fixed, value selection uniquely prefers `.heal`; once death
is fixed in the past (`fixedPast`), only `.replace` remains physically feasible,
so the very same value function is forced to select `.replace`. -/
theorem selection_before_and_after_death :
    value .replace < value .heal ∧
    (∀ w, AxiarchicPrinciple (fun _ => True) value w ↔ w = .heal) ∧
    (∀ w, AxiarchicPrinciple fixedPast value w ↔ w = .replace) := by
  have strict : value .replace < value .heal := by decide
  refine ⟨strict, ?_, ?_⟩
  · intro w
    constructor
    · intro best
      cases w with
      | heal => rfl
      | replace => exact (strict_preference_excludes_replacement trivial strict best).elim
    · rintro rfl
      exact ⟨trivial, fun w _ => by cases w <;> decide⟩
  · intro w
    have only (v : Repair.Outcome) : fixedPast v ↔ v = .replace := by
      unfold fixedPast
      cases v <;> decide
    exact ⟨fun best => (only w).mp best.1, by
      rintro rfl
      exact ⟨rfl, fun v hv => (only v).mp hv ▸ le_rfl⟩⟩

theorem feasible_early_repair : (path .heal).RepairedFrom deniedCare 0 :=
  ⟨2, by decide, parcel false, rfl, List.mem_cons_self, (parcel_effective_iff false).2 rfl⟩

theorem victim_dies_unhealed : (path .replace).DiesUnhealed deniedCare 0 2 := by
  refine ⟨rfl, by decide, ?_, ?_⟩
  · intro t _ early
    simp only [path, ite_eq_left early]
    rfl
  · intro t later
    simp only [path, ite_eq_right (not_lt_of_ge later)]
    split <;> rfl

theorem physical_menu_has_no_repair :
    {w | fixedPast w ∧ (path w).RepairedFrom deniedCare 0} = (∅ : Set Repair.Outcome) := by
  apply physical_repair_set_empty
  intro w feasible
  cases w with
  | heal => cases feasible
  | replace => exact ⟨2, victim_dies_unhealed⟩

/-- The offer, the hearer's free reply to that offer, and a report of the prior
injury are distinct acts. The archive names voices without settling ultimate authorship. -/
inductive Exchange : ℕ → Bool → Bool → Utterance Bool → Prop where
  | offer : Exchange 0 true false (.pledge false)
  | reply : Exchange 1 false true (.accept false 0)
  | recollect : Exchange 1 true false (.report false 0)

/-- The personal reading attributes voice `true` to the ultimate source (`none`)
and voice `false` to the injured victim (`some false`). -/
def personal : Dialogue Bool Bool Bool := ⟨fun v => if v then none else some false, Exchange⟩

/-- The impersonal reading keeps the exact same utterance archive `Exchange`
but attributes voice `true` to a second local bearer (`some true`), leaving the
ultimate source completely silent. -/
def impersonal : Dialogue Bool Bool Bool := ⟨some, Exchange⟩

private theorem archive_acts (d : Dialogue Bool Bool Bool) (archive : d.uttered = Exchange)
    (hearer : d.owner false = some false) (distinct : d.owner true ≠ some false) :
    d.SaidAt 0 (d.owner true) (some false) (.pledge false) ∧
    d.Covenant false (d.owner true) false ∧ d.Testified false (d.owner true) false := by
  have offer : d.SaidAt 0 (d.owner true) (some false) (.pledge false) :=
    ⟨distinct, true, false, rfl, hearer, archive ▸ Exchange.offer⟩
  exact ⟨offer, ⟨0, 1, by decide, offer, Ne.symm distinct, false, true, hearer, rfl,
    archive ▸ Exchange.reply⟩, ⟨0, 1, by decide, distinct, true, false, rfl, hearer,
    archive ▸ Exchange.recollect⟩⟩

/-- Both dialogues have the exact same utterance archive, yet under `personal`
the ultimate source enters covenant and testifies, whereas under `impersonal`
only a local speaker does so and the ultimate source is completely silent. -/
theorem same_archive_different_authorship :
    personal.uttered = impersonal.uttered ∧
    personal.Covenant false none false ∧ personal.Testified false none false ∧
    impersonal.Covenant false (some true) false ∧ impersonal.Testified false (some true) false ∧
    ¬ impersonal.Promised false none false ∧ ¬ impersonal.Testified false none false := by
  obtain ⟨_, pc, pt⟩ := archive_acts personal rfl rfl (by decide)
  obtain ⟨_, ic, it⟩ := archive_acts impersonal rfl rfl (by decide)
  obtain ⟨np, _, nt, _⟩ := impersonal.reciprocal_address_hinge (s := none)
    (fun _ => Option.some_ne_none _) false false (fun _ _ _ _ => False) 1
  exact ⟨rfl, pc, pt, ic, it, np, nt⟩

/-- Even a test that reads the selected trajectory and every exchange fails to
recover the ultimate promisor across these two interpretations. -/
theorem source_promise_not_determined_by_selected_record :
    ¬ ∃ test : History → (ℕ → Bool → Bool → Utterance Bool → Prop) → Prop,
      ∀ w (d : Dialogue Bool Bool Bool), AxiarchicPrinciple fixedPast value w →
        (test (path w) d.uttered ↔ d.Promised false none false) := by
  rintro ⟨test, correct⟩
  have selected := (selection_before_and_after_death.2.2 .replace).2 rfl
  obtain ⟨archive, covenant, _, _, _, noPledge, _⟩ := same_archive_different_authorship
  have seen := (correct .replace personal selected).2 (personal.covenant_entails_promise covenant)
  rw [archive] at seen
  exact noPledge ((correct .replace impersonal selected).1 seen)

theorem duty_is_owed_to_the_injured_bearer :
    personal.OwesAt (fun _ _ _ _ => False) 0 false none false ∧
    ¬ personal.Promised false none true := by
  refine ⟨personal.pledge_creates_duty (archive_acts personal rfl rfl (by decide)).1 id, ?_⟩
  rintro ⟨_, _, _, hearer, _, address, _⟩
  cases hearer <;> cases address

/-- Two late subjects are available for the same intervention. The first is a
continuation of the victim. The other has no predecessor in the early cohort. -/
inductive Later where | restored | duplicate
  deriving DecidableEq

def power : ReturnPower Bool Bool Later Bool Bool Bool Bool where
  returns b y := b = false ∧ y = .restored
  matching := {
    noSplit := by intro _ _ _ h k; exact h.2.trans k.2.symm
    noFusion := by intro _ _ _ h k; exact h.1.trans k.1.symm }
  canRestore v _ r := v = true ∧ r = parcel false

/-- Concrete witness that the personal source can keep its day-0 pledge on day 4
after the victim's day-2 unhealed death by restoring `.restored` with `parcel false`. -/
theorem faithful_return :
    power.CanKeepAt personal none (path .replace) deniedCare 2 4 := by
  apply (power.can_keep_iff personal none _ deniedCare victim_dies_unhealed).2
  exact ⟨⟨0, by decide, (archive_acts personal rfl rfl (by decide)).1⟩, by decide,
    true, .restored, parcel false, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, (parcel_effective_iff false).2 rfl⟩

/-- Inspect the intervening gap, the retained record, and actual receipt in the
constructed continuation. A funded parcel sent with a replica fails on identity. -/
theorem cross_death_delivery_hinge :
    let base := path .replace
    let h := power.enact base 4 .restored (parcel false)
    (∀ t < 4, h.condition t = base.condition t ∧ h.schedule.delivered t = base.schedule.delivered t) ∧
    (∀ t, 2 ≤ t → t < 4 → h.condition t false = .absent) ∧
    h.ReceiptOf deniedCare 4 (parcel false) ∧
    ¬ (power.enact base 4 .duplicate (parcel false)).ReceiptOf deniedCare 4 (parcel false) ∧
    ¬ (∃ w, fixedPast w ∧ path w = h) := by
  intro base h
  have past {t : ℕ} (ht : t < 4) := power.past_preserved base 4 .restored (parcel false) ht
  have absent := victim_dies_unhealed.terminal 4 (by decide)
  have received : h.ReceiptOf deniedCare 4 (parcel false) :=
    (power.return_receipt_iff base _ _ _ _ absent).2 ⟨⟨rfl, rfl⟩, (parcel_effective_iff false).2 rfl⟩
  refine ⟨fun _ ht => past ht, fun t lo hi => ?_, received, ?_, ?_⟩
  · exact (congrFun (past hi).1 false).trans (victim_dies_unhealed.terminal t lo)
  · intro copy
    have identity := ((power.return_receipt_iff base _ _ _ _ absent).1 copy).1
    cases identity.2
  · rintro ⟨w, hw, eq⟩
    have member : w ∈ {v | fixedPast v ∧ (path v).RepairedFrom deniedCare 0} :=
      ⟨hw, eq ▸ ⟨4, by decide, parcel false, received⟩⟩
    rw [physical_menu_has_no_repair] at member
    exact member

/-- Concrete debt timeline: the personal source still owes the injured bearer on
day 3 (during the post-death absence) and discharges the obligation on day 4
when restoration and receipt occur. -/
theorem pledge_stands_through_death_and_is_discharged :
    let act := power.performance personal (path .replace) deniedCare 4 true .restored (parcel false)
    personal.OwesAt act 3 false none false ∧ ¬ personal.OwesAt act 4 false none false := by
  intro act
  have receipt := cross_death_delivery_hinge.2.2.1
  have debt := power.duty_until_receipt personal (path .replace) deniedCare
    (v := true) (archive_acts personal rfl rfl (by decide)).1 ⟨rfl, rfl⟩ receipt
  exact ⟨debt.1 3 (by decide) (by decide), debt.2⟩

/-- A personal source can speak the very same promise while lacking any action
that crosses death. This changes the power alone and preserves the whole dialogue. -/
theorem promise_without_delivery :
    let mortal := { power with canRestore := fun _ _ _ => False }
    personal.Promised false none false ∧
    ¬ mortal.CanKeepAt personal none (path .replace) deniedCare 2 4 := by
  intro mortal
  exact ⟨personal.covenant_entails_promise same_archive_different_authorship.2.1,
    fun ⟨_, _, _, _, _, _, impossible, _⟩ => impossible⟩

/-! ### Fair-menu axiarchy and personal fidelity

This section formalizes the fair-menu model, which tests the strongest
impersonal rival: impersonal value selection paired with a local restorer that
holds the same cross-death restorative power as the personal source.
What the fair-menu model shows:
- Both late subjects (`.restored` and `.duplicate`) are feasible, and the
  impersonal value selector uniquely chooses `.restored` (`maximizes_iff`).
- Actual receipt turns strictly on numerical identity with the original victim
  (`receipt_iff_same_bearer`).
- The impersonal-plus-local-restorer reading delivers the exact same repaired
  trajectory, parcel receipt, and spoken archive as the personal reading
  (`fair_menu_axiarchy_vs_personal_fidelity`).
- Therefore, even after observing the full cross-death repair and speech
  archive, no predicate of that record can tell whether the ultimate source or
  a local speaker owned the pledge (`repair_and_archive_do_not_determine_authorship`).
  Only an external calibrated provenance trace can separate them
  (`provenance_likelihoods`).

`Agentless` below then tests the pure impersonal case where no local creature
holds restorative power at all. -/

namespace FairMenu

/-- Both late stages are feasible targets of voice `true`'s restorative action.
The acting voice, parcel, return relation, and mortal past are all fixed before
deciding whether voice `true` belongs to the ultimate source or a local bearer. -/
def feasible (y : Later) : Prop := power.canRestore true y (parcel false)

/-- Both `.restored` and `.duplicate` satisfy `feasible`. -/
theorem both_feasible (y : Later) : feasible y := ⟨rfl, rfl⟩

/-- The cross-death continuation obtained by restoring late stage `y` at day 4
and delivering `parcel false` on top of the mortal death trajectory `path .replace`. -/
noncomputable def continuation (y : Later) : History :=
  power.enact (path .replace) 4 y (parcel false)

/-- Because `parcel false` already satisfies effective redress for `deniedCare`,
actual receipt on the fair menu holds if and only if late stage `y` is
numerically identical to the original victim (`deniedCare.wrong.victim`). -/
theorem receipt_iff_same_bearer (y : Later) :
    (continuation y).ReceiptOf deniedCare 4 (parcel false) ↔
      power.matching.stageIdentity.r (.inl deniedCare.wrong.victim) (.inr y) := by
  rw [continuation, power.same_bearer_iff, power.return_receipt_iff _ _ _ _ _
    (victim_dies_unhealed.terminal 4 (by decide))]
  exact and_iff_left ((parcel_effective_iff false).2 rfl)

/-- Value score read by the axiarchic selector: 1 if the original injured
victim is painless on day 4, and 0 otherwise. -/
noncomputable def recoveryValue (y : Later) : ℕ :=
  if (continuation y).condition 4 deniedCare.wrong.victim = .painless then 1 else 0

/-- On the fair menu, the axiarchic value selector uniquely picks `.restored`
and excludes `.duplicate`. -/
theorem maximizes_iff (y : Later) :
    AxiarchicPrinciple feasible recoveryValue y ↔ y = .restored := by
  have strict : recoveryValue .duplicate < recoveryValue .restored := by
    simp [recoveryValue, continuation, ReturnPower.enact, power, deniedCare, path, Repair.after]
  constructor
  · intro best
    cases y with
    | restored => rfl
    | duplicate => exact (strict_preference_excludes_replacement (both_feasible _) strict best).elim
  · rintro rfl
    refine ⟨both_feasible _, fun z _ => ?_⟩
    cases z with
    | restored => exact le_rfl
    | duplicate => exact strict.le

/-- Type alias for the complete dated transcript of utterances between voices. -/
abbrev Archive := ℕ → Bool → Bool → Utterance Bool → Prop

/-- The complete observable record available to an observer: the full
cross-death trajectory (conditions, shipments, and verdict) together with the
complete utterance archive. -/
noncomputable def record (d : Dialogue Bool Bool Bool) (y : Later) : History × Archive :=
  (continuation y, d.uttered)

/-- Party `debtor` both made the day-0 pledge to the victim and performed the
day-4 cross-death restoration for the same victim and incident, under dialogue
attribution `d`. -/
def KeepsPledge (d : Dialogue Bool Bool Bool) (y : Later) (debtor : Option Bool) : Prop :=
  d.SaidAt 0 debtor (some deniedCare.wrong.victim) (.pledge deniedCare.wrong.event) ∧
    power.performance d (path .replace) deniedCare 4 true y (parcel false)
      4 debtor deniedCare.wrong.victim deniedCare.wrong.event

/-- Flagship Hinge 1 fair-menu theorem.
When a local restorer holds cross-death power, impersonal axiarchic selection
uniquely selects `.restored`, achieves genuine receipt, and produces the exact
same observable `record` as personal fidelity. In the impersonal reading the
local speaker (`some true`) keeps the pledge while the ultimate source never
spoke; in the personal reading the ultimate source (`none`) keeps the pledge. -/
theorem fair_menu_axiarchy_vs_personal_fidelity :
    AxiarchicPrinciple feasible recoveryValue .restored ∧
    (continuation .restored).ReceiptOf deniedCare 4 (parcel false) ∧
    record impersonal .restored = record personal .restored ∧
    KeepsPledge impersonal .restored (some true) ∧ KeepsPledge personal .restored none ∧
    ¬ impersonal.Promised false none false := by
  have receipt := (receipt_iff_same_bearer .restored).2 ⟨rfl, rfl⟩
  have kept (d : Dialogue Bool Bool Bool)
      (offer : d.SaidAt 0 (d.owner true) (some false) (.pledge false)) :
      KeepsPledge d .restored (d.owner true) :=
    ⟨offer, rfl, rfl, rfl, rfl, both_feasible _, receipt⟩
  obtain ⟨_, _, _, _, _, noSourcePledge, _⟩ := same_archive_different_authorship
  exact ⟨(maximizes_iff _).2 rfl, receipt, rfl,
    kept impersonal (archive_acts impersonal rfl rfl (by decide)).1,
    kept personal (archive_acts personal rfl rfl (by decide)).1, noSourcePledge⟩

/-- Indistinguishability on the fair menu: even restricted to the two fully
repaired histories, no test reading the complete trajectory and speech archive
can determine whether the ultimate source made the pledge. -/
theorem repair_and_archive_do_not_determine_authorship :
    ¬ ∃ test : History × Archive → Prop,
      (test (record impersonal .restored) ↔ impersonal.Promised false none false) ∧
      (test (record personal .restored) ↔ personal.Promised false none false) := by
  rintro ⟨test, localTest, sourceTest⟩
  obtain ⟨_, _, same, _, kept, silent⟩ := fair_menu_axiarchy_vs_personal_fidelity
  rw [same] at localTest
  exact silent (localTest.mp (sourceTest.mpr ⟨0, kept.1⟩))

/-- Likelihood of a binary forensic provenance trace reporting local origination
of the offer. `hit` is the detection probability when a local speaker made the
offer; `falseAlarm` is the false-positive rate when the ultimate source did.
Both rates are external calibrations conditional on the shared observed record. -/
def traceLikelihood (hit falseAlarm : Set.Icc (0 : ℚ) 1)
    (d : Dialogue Bool Bool Bool) (detected : Bool) : ℚ :=
  let rate := if (d.owner true).isSome then hit.val else falseAlarm.val
  if detected then rate else 1 - rate

/-- A positive local-origin trace favors the local speaker, and a negative trace
favors the ultimate source, if and only if the trace actually discriminates
(`falseAlarm < hit`). -/
theorem provenance_likelihoods (hit falseAlarm : Set.Icc (0 : ℚ) 1) :
    (traceLikelihood hit falseAlarm personal true < traceLikelihood hit falseAlarm impersonal true ↔
      falseAlarm.val < hit.val) ∧
    (traceLikelihood hit falseAlarm impersonal false < traceLikelihood hit falseAlarm personal false ↔
      falseAlarm.val < hit.val) := by
  exact ⟨Iff.rfl, sub_lt_sub_iff_left (1 : ℚ)⟩

end FairMenu

/-! ### Agentless axiarchy: selection with no restorer

What if no local creature holds cross-death restorative power? Here we strip
`canRestore` from every voice while leaving the two continuations on the
axiarchic menu. The impersonal selector still picks the repaired history, but
no agent performs the restoration, so nobody keeps the pledge and the local
speaker's debt stays unpaid forever. -/

namespace Agentless

/-- No voice, local or ultimate, holds the power to restore. The return relation
and the two late stages are unchanged, so the menu of continuations is the same. -/
def noRestorer : ReturnPower Bool Bool Later Bool Bool Bool Bool :=
  { power with canRestore := fun _ _ _ => False }

theorem same_continuations (y : Later) :
    noRestorer.enact (path .replace) 4 y (parcel false) = FairMenu.continuation y := rfl

theorem recovery_strict :
    FairMenu.recoveryValue .duplicate < FairMenu.recoveryValue .restored := by
  by_contra h
  have le := not_lt.mp h
  have best : AxiarchicPrinciple FairMenu.feasible FairMenu.recoveryValue .duplicate :=
    ⟨FairMenu.both_feasible _, fun w _ => by cases w <;> first | exact le | exact le_rfl⟩
  cases (FairMenu.maximizes_iff _).1 best

/-- The menu no longer mentions any acting voice. The selector still picks the
restored continuation and nothing else. -/
theorem selector_alone_maximizes (y : Later) :
    AxiarchicPrinciple (fun _ : Later => True) FairMenu.recoveryValue y ↔ y = .restored := by
  constructor
  · intro best
    cases y with
    | restored => rfl
    | duplicate =>
      exact (strict_preference_excludes_replacement trivial recovery_strict best).elim
  · rintro rfl
    exact ⟨trivial, fun z _ => by cases z <;> first | exact le_rfl | exact recovery_strict.le⟩

/-- Agentless axiarchy. Selection alone realizes the restored continuation, with
the same trajectory, the same receipt and the same archive. No voice performs,
so nobody can keep the pledge and the local speaker's duty is never discharged. -/
theorem delivery_without_performance :
    (∀ y, AxiarchicPrinciple (fun _ : Later => True) FairMenu.recoveryValue y ↔ y = .restored) ∧
    (noRestorer.enact (path .replace) 4 .restored (parcel false)).ReceiptOf deniedCare 4
      (parcel false) ∧
    FairMenu.record impersonal .restored = FairMenu.record personal .restored ∧
    (∀ (d : Dialogue Bool Bool Bool) v y r t debtor creditor incident,
      ¬ noRestorer.performance d (path .replace) deniedCare 4 v y r t debtor creditor incident) ∧
    (∀ (d : Dialogue Bool Bool Bool) s,
      ¬ noRestorer.CanKeepAt d s (path .replace) deniedCare 2 4) ∧
    ∀ now, impersonal.OwesAt
      (noRestorer.performance impersonal (path .replace) deniedCare 4 true .restored
        (parcel false)) now false (some true) false := by
  refine ⟨selector_alone_maximizes, (FairMenu.receipt_iff_same_bearer .restored).2 ⟨rfl, rfl⟩,
    rfl, fun _ _ _ _ _ _ _ _ act => act.2.2.2.2.1,
    fun _ _ ⟨_, _, _, _, _, _, impossible, _⟩ => impossible, fun now => ?_⟩
  exact ⟨0, Nat.zero_le _, (archive_acts impersonal rfl rfl (by decide)).1,
    fun _ _ _ act => act.2.2.2.2.1⟩

end Agentless

end Example

/-! ### Provenance evidence with priors and an exact threshold

Since the shared trajectory and utterance archive do not settle authorship by
themselves, Hinge 1 moves to an explicit Bayesian / minimum-description-length
accounting. Given (1) each reading's likelihood for the shared record, (2) a
finite panel of independently scored provenance traces, and (3) prior coding
lengths (`sourceBits`, `localBits`), the theorems below give the exact
posterior odds and prove sharpness (any positive odds can be realized). -/

noncomputable section Provenance

open DDF.Interop.AlgorithmicInformationAndMDL (codingPrior codingPrior_pos)
open DDF.Foundations.ProbabilityAndBayesianInference (PositiveOdds positive_ratio_realizable
  BayesFactor)

/-- The two competing provenance hypotheses for Hinge 1:
- `source`: the ultimate ground of reality spoke and owns the pledge personally.
- `localSpeaker`: a local creature originated the pledge while the ultimate
  ground stayed silent. -/
inductive PledgeOrigin where
  | source | localSpeaker
  deriving DecidableEq

/-- Calibration parameters for a binary provenance trace testing for local
origination. Both `hit` and `falseAlarm` lie strictly inside `(0, 1)`, so no
single reading is logically impossible under either hypothesis. Both rates are
external inputs, not derived from the archive. -/
structure TraceCalibration where
  /-- Probability the trace reports local origin when a local speaker actually spoke. -/
  hit : ℝ
  /-- Probability the trace falsely reports local origin when the ultimate source spoke. -/
  falseAlarm : ℝ
  /-- Strict positivity of `hit`. -/
  hit_pos : 0 < hit
  /-- Strict sub-certainty of `hit`. -/
  hit_lt_one : hit < 1
  /-- Strict positivity of `falseAlarm`. -/
  falseAlarm_pos : 0 < falseAlarm
  /-- Strict sub-certainty of `falseAlarm`. -/
  falseAlarm_lt_one : falseAlarm < 1

/-- Probability that calibration `c` produces Boolean report `b` (`true` =
reported local origin, `false` = no local origin reported) under origin `o`. -/
def TraceCalibration.reportChance (c : TraceCalibration) : PledgeOrigin → Bool → ℝ
  | .localSpeaker, true => c.hit
  | .localSpeaker, false => 1 - c.hit
  | .source, true => c.falseAlarm
  | .source, false => 1 - c.falseAlarm

/-- Every trace outcome has strictly positive probability under both origins. -/
theorem TraceCalibration.reportChance_pos (c : TraceCalibration) (o : PledgeOrigin) (b : Bool) :
    0 < c.reportChance o b := by
  cases o <;> cases b <;> simp only [reportChance] <;>
    linarith [c.hit_pos, c.hit_lt_one, c.falseAlarm_pos, c.falseAlarm_lt_one]

/-- Likelihood ratio (Bayes factor) that one trace report contributes to the
odds of `.source` over `.localSpeaker`. -/
def TraceCalibration.factor (c : TraceCalibration) (reportedLocal : Bool) : ℝ :=
  c.reportChance .source reportedLocal / c.reportChance .localSpeaker reportedLocal

/-- Direction of update: a positive local-origin report lowers `.source` odds
and a negative report raises `.source` odds iff `falseAlarm < hit`. If
`falseAlarm = hit`, the trace is uninformative (`factor = 1`). -/
theorem TraceCalibration.factor_directions (c : TraceCalibration) :
    (c.factor true < 1 ↔ c.falseAlarm < c.hit) ∧
    (1 < c.factor false ↔ c.falseAlarm < c.hit) ∧
    (c.factor true = 1 ↔ c.falseAlarm = c.hit) := by
  refine ⟨div_lt_one c.hit_pos, ?_, div_eq_one_iff_eq c.hit_pos.ne'⟩
  change 1 < (1 - c.falseAlarm) / (1 - c.hit) ↔ _
  rw [one_lt_div (sub_pos.mpr c.hit_lt_one)]
  constructor <;> intro h <;> linarith

/-- A complete provenance inquiry over an index set `ι` of forensic traces.
`recordChance` gives each reading's probability for the shared observed record.
Scoring the traces as a product assumes conditional independence given origin. -/
structure ProvenanceInquiry (ι : Type*) where
  /-- Probability each origin assigns to the shared observed trajectory and archive. -/
  recordChance : PledgeOrigin → ℝ
  /-- Both origins give the observed record strictly positive probability. -/
  recordChance_pos : ∀ o, 0 < recordChance o
  /-- Calibration `(hit, falseAlarm)` for each available trace `i : ι`. -/
  calibration : ι → TraceCalibration

/-- Observed results of a provenance investigation: which traces were run and
whether each trace reported local origination. -/
structure TraceDossier (ι : Type*) where
  /-- Finite set of trace indices actually collected. -/
  tested : Finset ι
  /-- Boolean result of each trace (`true` = local origin detected). -/
  reportedLocal : ι → Bool

/-- Prior description lengths (in bits) for the two Hinge 1 readings. Neither
is hard-coded to be shorter, so simplicity advantage can favor either side. -/
structure OriginCode where
  /-- Specification length (bits) of the personal-source reading. -/
  sourceBits : ℕ
  /-- Specification length (bits) of the impersonal-plus-local-speaker reading. -/
  localBits : ℕ

/-- Look up the bit length assigned to origin `o`. -/
def OriginCode.bits (K : OriginCode) : PledgeOrigin → ℕ
  | .source => K.sourceBits
  | .localSpeaker => K.localBits

variable {ι : Type*}

/-- Joint likelihood of the shared record and all tested traces under origin `o`. -/
def provenanceLikelihood (I : ProvenanceInquiry ι) (D : TraceDossier ι) (o : PledgeOrigin) : ℝ :=
  I.recordChance o * ∏ i ∈ D.tested, (I.calibration i).reportChance o (D.reportedLocal i)

/-- The joint likelihood is strictly positive under either origin. -/
theorem provenanceLikelihood_pos (I : ProvenanceInquiry ι) (D : TraceDossier ι)
    (o : PledgeOrigin) : 0 < provenanceLikelihood I D o :=
  mul_pos (I.recordChance_pos o)
    (Finset.prod_pos fun i _ => (I.calibration i).reportChance_pos o _)

/-- Bayes factor contributed by the shared record alone (`source / localSpeaker`). -/
def recordFactor (I : ProvenanceInquiry ι) : ℝ :=
  I.recordChance .source / I.recordChance .localSpeaker

/-- Combined Bayes factor contributed by all tested traces (`source / localSpeaker`). -/
def traceFactor (I : ProvenanceInquiry ι) (D : TraceDossier ι) : ℝ :=
  ∏ i ∈ D.tested, (I.calibration i).factor (D.reportedLocal i)

/-- The overall likelihood ratio factorizes cleanly into `recordFactor * traceFactor`. -/
theorem provenance_likelihood_ratio (I : ProvenanceInquiry ι) (D : TraceDossier ι) :
    provenanceLikelihood I D .source / provenanceLikelihood I D .localSpeaker =
      recordFactor I * traceFactor I D := by
  simp only [provenanceLikelihood, recordFactor, traceFactor, TraceCalibration.factor,
    Finset.prod_div_distrib, mul_div_mul_comm]

/-- Unnormalized posterior weight: coding prior `2^(-bits)` times joint likelihood. -/
def provenanceWeight (I : ProvenanceInquiry ι) (K : OriginCode) (D : TraceDossier ι)
    (o : PledgeOrigin) : ℝ :=
  codingPrior (K.bits o) * provenanceLikelihood I D o

/-- Every origin keeps strictly positive posterior weight. -/
theorem provenanceWeight_pos (I : ProvenanceInquiry ι) (K : OriginCode) (D : TraceDossier ι)
    (o : PledgeOrigin) : 0 < provenanceWeight I K D o :=
  mul_pos (codingPrior_pos _) (provenanceLikelihood_pos I D o)

/-- Normalized posterior probability over `{.source, .localSpeaker}`. -/
def provenancePosterior (I : ProvenanceInquiry ι) (K : OriginCode) (D : TraceDossier ι)
    (o : PledgeOrigin) : ℝ :=
  provenanceWeight I K D o /
    (provenanceWeight I K D .source + provenanceWeight I K D .localSpeaker)

/-- The two normalized posteriors sum to 1. -/
theorem provenancePosteriors_sum_one (I : ProvenanceInquiry ι) (K : OriginCode)
    (D : TraceDossier ι) :
    provenancePosterior I K D .source + provenancePosterior I K D .localSpeaker = 1 := by
  unfold provenancePosterior
  rw [← add_div,
    div_self (add_pos (provenanceWeight_pos I K D _) (provenanceWeight_pos I K D _)).ne']

/-- Posterior odds favoring the ultimate source over a local speaker as the
originator of the pledge. Values `> 1` favor `.source`; values `< 1` favor
`.localSpeaker`. -/
def sourceOdds (I : ProvenanceInquiry ι) (K : OriginCode) (D : TraceDossier ι) : ℝ :=
  provenancePosterior I K D .source / provenancePosterior I K D .localSpeaker

/-- Ratio of coding priors: `2^(-sourceBits) / 2^(-localBits) = 2^localBits / 2^sourceBits`. -/
theorem origin_coding_ratio (K : OriginCode) :
    codingPrior (K.bits .source) / codingPrior (K.bits .localSpeaker) =
      (2 : ℝ) ^ K.localBits / (2 : ℝ) ^ K.sourceBits := by
  change (1 / 2 : ℝ) ^ K.sourceBits / (1 / 2 : ℝ) ^ K.localBits = _
  rw [one_div, inv_pow, inv_pow]
  field_simp

/-- Exact Hinge 1 posterior-odds equation: posterior odds equal the shared-record
Bayes factor times the trace Bayes factor times the coding-prior ratio
`2^localBits / 2^sourceBits`. -/
theorem sourceOdds_eq (I : ProvenanceInquiry ι) (K : OriginCode) (D : TraceDossier ι) :
    sourceOdds I K D =
      recordFactor I * traceFactor I D * (2 : ℝ) ^ K.localBits / (2 : ℝ) ^ K.sourceBits := by
  unfold sourceOdds provenancePosterior
  rw [div_div_div_cancel_right₀
    (add_pos (provenanceWeight_pos I K D _) (provenanceWeight_pos I K D _)).ne']
  unfold provenanceWeight
  rw [mul_div_mul_comm, origin_coding_ratio, provenance_likelihood_ratio]
  ring

/-- Exact threshold for the personal source to lead (`sourceOdds > 1`): the
combined evidence must clear the signed bit-length ratio between the two readings. -/
theorem source_leads_iff (I : ProvenanceInquiry ι) (K : OriginCode) (D : TraceDossier ι) :
    1 < sourceOdds I K D ↔
      (2 : ℝ) ^ K.sourceBits < recordFactor I * traceFactor I D * (2 : ℝ) ^ K.localBits := by
  rw [sourceOdds_eq, one_lt_div (by positivity)]

/-- Exact condition for a dead tie (`sourceOdds = 1`). -/
theorem source_tie_iff (I : ProvenanceInquiry ι) (K : OriginCode) (D : TraceDossier ι) :
    sourceOdds I K D = 1 ↔
      recordFactor I * traceFactor I D * (2 : ℝ) ^ K.localBits = (2 : ℝ) ^ K.sourceBits := by
  rw [sourceOdds_eq, div_eq_one_iff_eq (by positivity)]

/-- Exact threshold for the local-speaker reading to lead (`sourceOdds < 1`). -/
theorem local_leads_iff (I : ProvenanceInquiry ι) (K : OriginCode) (D : TraceDossier ι) :
    sourceOdds I K D < 1 ↔
      recordFactor I * traceFactor I D * (2 : ℝ) ^ K.localBits < (2 : ℝ) ^ K.sourceBits := by
  rw [sourceOdds_eq, div_lt_one (by positivity)]

/-- Equal-record-likelihood premise: both readings assign the exact same
probability to the shared trajectory and archive. Having the same observed
record does not by itself force equal likelihoods; this is an explicit input. -/
def SharedRecord (I : ProvenanceInquiry ι) : Prop :=
  I.recordChance .source = I.recordChance .localSpeaker

/-- The shared-record factor is neutral (`= 1`) iff `SharedRecord I` holds. -/
theorem recordFactor_eq_one_iff (I : ProvenanceInquiry ι) :
    recordFactor I = 1 ↔ SharedRecord I :=
  div_eq_one_iff_eq (I.recordChance_pos _).ne'

/-- Under `SharedRecord I`, posterior odds depend solely on the trace factor
and the relative coding lengths. -/
theorem sourceOdds_shared (I : ProvenanceInquiry ι) (K : OriginCode) (D : TraceDossier ι)
    (shared : SharedRecord I) :
    sourceOdds I K D = traceFactor I D * (2 : ℝ) ^ K.localBits / (2 : ℝ) ^ K.sourceBits := by
  rw [sourceOdds_eq, (recordFactor_eq_one_iff I).2 shared, one_mul]

/-- Under `SharedRecord I`, the ultimate source leads iff the trace factor
clears the coding-length gap. -/
theorem shared_source_leads_iff (I : ProvenanceInquiry ι) (K : OriginCode) (D : TraceDossier ι)
    (shared : SharedRecord I) :
    1 < sourceOdds I K D ↔
      (2 : ℝ) ^ K.sourceBits < traceFactor I D * (2 : ℝ) ^ K.localBits := by
  rw [sourceOdds_shared I K D shared, one_lt_div (by positivity)]

/-- Without any provenance traces (`D.tested = ∅`) and with neutral record
likelihoods, the verdict reduces purely to which reading has the shorter
description length. -/
theorem record_alone_leaves_coding_odds (I : ProvenanceInquiry ι) (K : OriginCode)
    (D : TraceDossier ι) (shared : SharedRecord I) (empty : D.tested = ∅) :
    sourceOdds I K D = (2 : ℝ) ^ K.localBits / (2 : ℝ) ^ K.sourceBits ∧
      (1 < sourceOdds I K D ↔ K.sourceBits < K.localBits) ∧
      (sourceOdds I K D < 1 ↔ K.localBits < K.sourceBits) := by
  have neutral : traceFactor I D = 1 := by simp [traceFactor, empty]
  have odds : sourceOdds I K D = (2 : ℝ) ^ K.localBits / (2 : ℝ) ^ K.sourceBits := by
    rw [sourceOdds_shared I K D shared, neutral, one_mul]
  have two : (1 : ℝ) < 2 := by norm_num
  refine ⟨odds, ?_, ?_⟩
  · rw [odds, one_lt_div (by positivity)]
    exact pow_lt_pow_iff_right₀ two
  · rw [odds, div_lt_one (by positivity)]
    exact pow_lt_pow_iff_right₀ two

/-- Sharpness of Hinge 1: for any bit lengths `K` and any strictly positive
target posterior odds, there exists a single calibrated trace with interior
rates `(0, 1)` and a shared record that achieves those exact posterior odds.
Thus the formal structure forces neither side without empirical trace inputs. -/
theorem realize_source_odds (K : OriginCode) (target : PositiveOdds) :
    ∃ I : ProvenanceInquiry Unit, SharedRecord I ∧
      sourceOdds I K ⟨{()}, fun _ => true⟩ = target.val := by
  have hs : 0 < (2 : ℝ) ^ K.sourceBits := by positivity
  have hl : 0 < (2 : ℝ) ^ K.localBits := by positivity
  obtain ⟨p, q, hp, hq, _, ratio⟩ := positive_ratio_realizable
    (⟨target.val * (2 : ℝ) ^ K.sourceBits / (2 : ℝ) ^ K.localBits,
      div_pos (mul_pos target.property hs) hl⟩ : PositiveOdds)
  let c : TraceCalibration := ⟨q.val, p.val, q.property.1, hq, p.property.1, hp⟩
  let I : ProvenanceInquiry Unit := ⟨fun _ => 1, fun _ => one_pos, fun _ => c⟩
  refine ⟨I, rfl, ?_⟩
  rw [sourceOdds_shared I K _ rfl]
  have factor : traceFactor I ⟨{()}, fun _ => true⟩ =
      target.val * (2 : ℝ) ^ K.sourceBits / (2 : ℝ) ^ K.localBits := by
    simpa [traceFactor, TraceCalibration.factor, TraceCalibration.reportChance, I, c,
      BayesFactor] using ratio
  rw [factor]
  field_simp

end Provenance

namespace Example

/-- The origin each reading of the example assigns to the pledging voice. -/
def originOf (d : Dialogue Bool Bool Bool) : PledgeOrigin :=
  if (d.owner true).isSome then .localSpeaker else .source

theorem origin_of_readings :
    originOf personal = .source ∧ originOf impersonal = .localSpeaker := ⟨rfl, rfl⟩

/-- The rational trace likelihood on the fair menu is the report chance of the
calibration with the same two rates. -/
theorem traceLikelihood_eq_reportChance (c : TraceCalibration) (hit falseAlarm : Set.Icc (0 : ℚ) 1)
    (hh : ((hit.val : ℚ) : ℝ) = c.hit) (hf : ((falseAlarm.val : ℚ) : ℝ) = c.falseAlarm)
    (d : Dialogue Bool Bool Bool) (detected : Bool) :
    ((FairMenu.traceLikelihood hit falseAlarm d detected : ℚ) : ℝ) =
      c.reportChance (originOf d) detected := by
  unfold FairMenu.traceLikelihood originOf
  cases (d.owner true).isSome <;> cases detected <;>
    simp [TraceCalibration.reportChance, hh, hf]

end Example

end DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge
