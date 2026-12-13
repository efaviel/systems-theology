import DDF.UnifiedReality.QuantumAndRelativity.CausalAccess
import DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement
import Lean.Util.CollectAxioms

/-!
# Q04. Whose sight ended at Emmaus?

Why did Jesus disappear precisely when the disciples recognized Him (Luke 24:13-35)?
What if one recognized Jesus five minutes before the other? Could His visible
presence end for one while continuing for the other in a room with shared bread
and conversation?

## A reading, with a reason to doubt a stronger version

Cleopas tells Jesus about Jesus. The two already have a name, a history, even
a report that He lives (vv. 18-24). What they lack is the identification of
*this man walking with us* with the Lord they are talking about. They invite
the apparent stranger to stay. Then their guest takes the host's part, blessing,
breaking and giving bread. Once they recognize the giver, they can look back
and identify who was opening the Scriptures all along. That is the very story
they take back to Jerusalem (vv. 27-35). The visible encounter has given them
something they can carry away together. My best reading is that Jesus chose
this moment to end the appearance because the encounter could now become their
witness. They had asked Him to stay. That very hour they themselves set out.
Luke does not give us Jesus' private reason.

In v. 16 it is their eyes that are held. In v. 31 their eyes open, they recognize
Him, then the subject changes to Jesus, who becomes unseen by them. The sequence
and the plural favor one ending to a shared visit. They give no stopwatch reading,
no third observer and no causal connective making recognition the switch. A
powerful check on that idea is John 21:4-7,12-13. One disciple identifies the
Lord to Peter, the group knows who He is, *then Jesus gives them bread*. And
in Luke 24:36-43 the risen Jesus eats in front of the gathering. Withdrawal
from view at one table is poor evidence that the risen body cannot bear being
recognized, or that Jesus had ceased to exist.

## Five minutes

If the purpose includes both travelers recognizing their guest face to face,
I would expect the first to keep seeing Him while the second catches up. The
first might even say who it is. If the first loses sight immediately, the
second can still see the giver, pass the bread and repeat His words. Selective
loss of a direct view would leave indirect evidence. An end to *all* access
would be a much stronger proposal. Conversely, a single early departure can
leave the second recognizing Him from memory or testimony five minutes later.
These are different counterfactuals. Luke reports no such interval.

The first result below makes the question experimentally precise. Assume two
stationary observers, a last common optical emission at a point, direct rays
in flat spacetime, light speed one, and independently possible earlier loss of
each view. Times are in seconds, distances in light-seconds. A surviving crumb
or remembered word has no built-in timestamp for the giver's departure. An
independently authenticated *new* act by Him at the table would set a lower
bound. With uncertain private access even perfect loss times leave an entire
half-line of possible source cutoffs. A gap exceeding the seat separation
forces an earlier interruption on the first path in this model. Shields,
attention and special disclosure could all interrupt a view.

A stronger proposal says both acts of recognition are causally needed to stop
the common emission. DDF's frame-local influence test yields the exact least
permitted worst delay. With a five-minute stagger, the first must wait at
least five minutes plus both light travel times. Even coincident recognitions
cannot cause instantaneous cessation at a distant table and an instantaneous
return of that change to the eyes. At equal distance d, a prearranged ending
can coincide with two simultaneous recognitions. A joint trigger needs at
least 2d more time. Even the *whole* actual pulse history fails to distinguish a
joint trigger from an appointment. Interventions removing one input would.
These are limits on a specified local feedback model. No physical relay,
coordinate times, or mechanism of divine action are asserted by the text.

Finally, each may know who the guest is without either being sure that the
other knows. Surprisingly, a reliable public acknowledgment that both can
identify the guest can then suffice for common knowledge without speaking
His name. The acknowledgment must itself be public and reliable. Luke's
exchange in v. 32 invites that question without settling those premises.
One next test would allow fallible acknowledgments and a missed reply.

Primary texts checked in the SBL Greek New Testament
* https://www.biblegateway.com/passage/?search=Luke+24&version=SBLGNT
* https://www.biblegateway.com/passage/?search=John+21&version=SBLGNT

DDF source anchors SRC.NT.SYN.LUKE.24.13-35 and
R.SYN.LUKE.24.13-35.RECOGNITION connect the road and table in the final report.
The analysis below also uses CausalAccess.possible_relay_iff and the partition
semantics in EpistemicLogicCommonKnowledgeAumannAgreement.
-/

namespace DDF.Explorations.Q04

open DDF.Physics.SpacetimeCausalityAndRelativity
open DDF.UnifiedReality.QuantumAndRelativity.ThreePlusOneRelativityAndHorizons
open DDF.UnifiedReality.QuantumAndRelativity.CausalAccess
open DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement

noncomputable section

/-! ## One emitter, two paths and one already shared record -/

/-- The first missing direct signal at a seat. A cutoff of the supply of
new light and a loss of access at the receiving end have different clocks. -/
def loss (source seat : Space3) (stop gate : ℝ) : ℝ :=
  min (stop + dist seat source) gate

/-- The remaining public record can include both the loaf and conversation.
Only records possible under both explanations are held fixed here. -/
def observed {R : Type*} (source a b : Space3) (stop ga gb : ℝ) (shared : R) :=
  (shared, loss source a stop ga, loss source b stop gb)

/-- A fresh independently timed act at the source contributes the lower bound
`fresh`. Any later stop fits by closing the two direct paths at the reported times. -/
theorem departure_fiber {R : Type*} (source a b : Space3) (shared : R)
    (fresh x y stop : ℝ) :
    (fresh ≤ stop ∧ ∃ ga gb, observed source a b stop ga gb shared = (shared, x, y)) ↔
      max fresh (max (x - dist a source) (y - dist b source)) ≤ stop := by
  simp only [observed, Prod.mk.injEq, true_and, loss, max_le_iff, sub_le_iff_le_add]
  constructor
  · rintro ⟨hf, ga, gb, rfl, rfl⟩
    exact ⟨hf, min_le_left .., min_le_left ..⟩
  · rintro ⟨hf, ha, hb⟩
    exact ⟨hf, x, y, min_eq_right ha, min_eq_right hb⟩

/-- Direct visual loss five minutes apart cannot come solely from the last
wavefront in a room narrower than 300 light-seconds. This works for any gap
and any source location. It also identifies which path must have closed early. -/
theorem early_path_forced {source a b : Space3} {stop ga gb x y : ℝ}
    (ha : loss source a stop ga = x) (hb : loss source b stop gb = y)
    (gap : dist a b < y - x) :
    ga = x ∧ ga < stop + dist a source := by
  have upper : y ≤ stop + dist b source := hb ▸ min_le_left _ _
  have spread := (abs_le.mp (abs_dist_sub_le a b source)).1
  have strict : x < stop + dist a source := by linarith
  unfold loss at ha
  by_cases h : ga ≤ stop + dist a source
  · rw [min_eq_right h] at ha
    exact ⟨ha, ha.symm ▸ strict⟩
  · rw [min_eq_left (le_of_not_ge h)] at ha
    exact (strict.ne ha.symm).elim

/-- One causal source can still reach both via a public channel even if
the direct channel is addressed only to the second recipient. Eligibility
is an additional premise. The theorem concerns possible signal influence. -/
theorem shared_action_split_view {p e₁ e₂ : Event31}
    (ha : CausalFuture31 p e₁) (hb : CausalFuture31 p e₂) :
    let direct := addressed (fun i : Bool => i = true)
    let publicPath := petitionPlan31 CausalFuture31
    Influences31 publicPath p e₁ ∧ Influences31 publicPath p e₂ ∧
    ¬ Influences31 (direct false) p e₁ ∧ Influences31 (direct true) p e₂ ∧
    (∀ i f, SequentialIn31 f (direct i)) := by
  intro direct publicPath
  have spec := selective_access (fun i : Bool => i = true)
  exact ⟨(light_cone_3d_exact.2.2 _ _).mpr ha, (light_cone_3d_exact.2.2 _ _).mpr hb,
    fun h => Bool.noConfusion (((spec false).2.2 _ _).mp h).1,
    ((spec true).2.2 _ _).mpr ⟨rfl, hb⟩, fun i => (spec i).2.1⟩

/-! ## Does either recognition cause the ending? -/

/-- Two independently removable recognition events. Test the full history
and the two deletions, keeping all background conditions fixed. -/
def NeedsBoth (P : Plan31) (a b e : Event31) : Prop :=
  P {a, b} e ∧ ¬ P {a} e ∧ ¬ P {b} e

/-- The measured output in the actual history is one pulse at the source.
Locality is required of the entire rule across histories. -/
def JointPossible (a b e : Event31) : Prop :=
  ∃ P : Plan31, (∀ f, SequentialIn31 f P) ∧ NeedsBoth P a b e ∧
    ∀ z, P {a, b} z ↔ z = e

/-- Both recognition events must be in the causal past of the common cutoff.
Conversely a coincidence test at a fixed event suffices in this class of plans. -/
theorem joint_iff_cones {a b : Event31} (apart : a ≠ b) (e : Event31) :
    JointPossible a b e ↔ CausalFuture31 a e ∧ CausalFuture31 b e := by
  constructor
  · rintro ⟨P, seq, ⟨hit, noA, noB⟩, _⟩
    exact ⟨(possible_relay_iff a e).mp
      ⟨P, seq, {a, b}, {b}, fun q h => by simp [h], hit, noB⟩,
      (possible_relay_iff b e).mp
      ⟨P, seq, {a, b}, {a}, fun q h => by simp [h], hit, noA⟩⟩
  · rintro ⟨ha, hb⟩
    let P : Plan31 := fun H z => z = e ∧ a ∈ H ∧ b ∈ H
    refine ⟨P, ?_, by simp [NeedsBoth, P, apart, Ne.symm apart], by simp [P]⟩
    intro f H K z agree
    by_cases hz : z = e
    · subst z
      exact and_congr Iff.rfl (and_congr
        (agree a ((earlier_in_every_3d_frame_iff_causal a e).mpr ha f))
        (agree b ((earlier_in_every_3d_frame_iff_causal b e).mpr hb f)))
    · simp [P, hz]

/-- Even a perfect record of the pulse at every spacetime point in the
actual run cannot identify whether deleting either recognition matters. -/
theorem no_trigger_readout {a b e : Event31} (possible : JointPossible a b e) :
    ¬ ∃ readout : (Event31 → Prop) → Prop, ∀ P : Plan31, (∀ f, SequentialIn31 f P) →
      (readout (P {a, b}) ↔ NeedsBoth P a b e) := by
  obtain ⟨P, seq, joint, actual⟩ := possible
  let preset : Plan31 := fun _ z => z = e
  have same : P {a, b} = preset {a, b} := funext fun z => propext (actual z)
  rintro ⟨readout, correct⟩
  have h := (correct P seq).mpr joint
  rw [same] at h
  exact ((correct preset (fun _ _ _ _ _ => Iff.rfl)).mp h).2.1 rfl

private theorem reaches_table_iff {p : Event31} {s : Space3} (away : p.2 ≠ s) (t : ℝ) :
    CausalFuture31 p (t, s) ↔ p.1 + dist p.2 s ≤ t := by
  rw [causalFuture31_iff]
  change p.1 < t ∧ ‖s - p.2‖ ≤ t - p.1 ↔ _
  rw [← dist_eq_norm_sub, dist_comm s p.2]
  have pos := dist_pos.mpr away
  constructor
  · rintro ⟨_, h⟩
    linarith
  · intro h
    constructor <;> linarith

/-- Return signals follow the direct light paths. The observers stay in
their seats. Recognizing at the very boundary is allowed. -/
def Within (s : Space3) (stop budget : ℝ) (p : Event31) : Prop :=
  p.1 ≤ stop + dist p.2 s ∧ stop + dist p.2 s ≤ p.1 + budget

/-- For an appointment no inbound signals are needed. The least possible
joint tolerance is just the difference of the two backdated clock readings. -/
theorem appointment_delay_iff (a b : Event31) (s : Space3) (budget : ℝ) :
    (∃ t, Within s t budget a ∧ Within s t budget b) ↔
      |(a.1 - dist a.2 s) - (b.1 - dist b.2 s)| ≤ budget := by
  rw [abs_le]
  constructor
  · rintro ⟨t, ⟨la, ua⟩, ⟨lb, ub⟩⟩
    constructor <;> linarith
  · rintro ⟨lo, hi⟩
    refine ⟨max (a.1 - dist a.2 s) (b.1 - dist b.2 s), ?_⟩
    unfold Within
    rcases le_total (a.1 - dist a.2 s) (b.1 - dist b.2 s) with h | h
    · rw [max_eq_right h]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rw [max_eq_left h]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Latest arrival of the two inputs minus the earliest backdated recognition.
The bound is attained. A source colocated with an input is excluded because
DDF uses a strict causal future and hence omits the cone's vertex. -/
theorem joint_delay_iff {a b : Event31} {s : Space3} (apart : a ≠ b)
    (ha : a.2 ≠ s) (hb : b.2 ≠ s) (budget : ℝ) :
    (∃ t : ℝ, JointPossible a b (t, s) ∧ Within s t budget a ∧ Within s t budget b) ↔
    max (a.1 + dist a.2 s) (b.1 + dist b.2 s) -
      min (a.1 - dist a.2 s) (b.1 - dist b.2 s) ≤ budget := by
  let T := max (a.1 + dist a.2 s) (b.1 + dist b.2 s)
  let U := min (a.1 - dist a.2 s) (b.1 - dist b.2 s)
  have bound (t : ℝ) : JointPossible a b (t, s) ↔ T ≤ t := by
    rw [joint_iff_cones apart, reaches_table_iff ha, reaches_table_iff hb]
    exact max_le_iff.symm
  change _ ↔ T - U ≤ budget
  constructor
  · rintro ⟨t, joint, ⟨_, ua⟩, ⟨_, ub⟩⟩
    have lower := (bound t).mp joint
    have upper : t - budget ≤ U := le_min (by linarith) (by linarith)
    linarith
  · intro h
    have al : a.1 + dist a.2 s ≤ T := le_max_left ..
    have bl : b.1 + dist b.2 s ≤ T := le_max_right ..
    have au : U ≤ a.1 - dist a.2 s := min_le_left ..
    have bu : U ≤ b.1 - dist b.2 s := min_le_right ..
    exact ⟨T, (bound T).mpr le_rfl,
      ⟨by linarith [dist_nonneg (x := a.2) (y := s)], by linarith⟩,
      ⟨by linarith [dist_nonneg (x := b.2) (y := s)], by linarith⟩⟩

/-- The observations most suggestive of a joint trigger can actually exclude
one at fine enough resolution. Hold the witnesses equidistant from the source. -/
theorem simultaneous_test {a b : Event31} {s : Space3} (apart : a ≠ b)
    (away : a.2 ≠ s) (sync : a.1 = b.1) (equidistant : dist a.2 s = dist b.2 s) :
    (∃ t, Within s t 0 a ∧ Within s t 0 b) ∧
    (∀ budget, (∃ t, JointPossible a b (t, s) ∧ Within s t budget a ∧ Within s t budget b) ↔
      2 * dist a.2 s ≤ budget) := by
  have pos := dist_pos.mpr away
  have hb : b.2 ≠ s := dist_pos.mp (equidistant ▸ pos)
  constructor
  · rw [appointment_delay_iff, sync, equidistant, sub_self, abs_zero]
  · intro budget
    rw [joint_delay_iff apart away hb, ← sync, ← equidistant, max_self, min_self]
    constructor <;> intro h <;> linarith

/-- A five-minute stagger. Only the first observer's receipt of the last
ray is needed. A group trigger rules out an immediate loss for that observer. -/
theorem five_minutes {a b : Event31} {s : Space3} {t : ℝ}
    (stagger : b.1 = a.1 + 300) (joint : JointPossible a b (t, s)) :
    300 + dist b.2 s + dist a.2 s ≤ (t + dist a.2 s) - a.1 := by
  have apart : a ≠ b := fun eq => by rw [eq] at stagger; linarith
  have hb := (causalFuture31_iff _ _).mp ((joint_iff_cones apart _).mp joint).2
  change b.1 < t ∧ ‖s - b.2‖ ≤ t - b.1 at hb
  rw [← dist_eq_norm_sub, dist_comm s b.2] at hb
  linarith

/-! ## Identifying the guest, and knowing that the other knows -/

section Recognition
variable {W A B Person : Type*}

/-- The person's identity is fixed in each possible world. A record
identifies the person here if no matching alternative has another guest.
This idealizes evidence. It does not force anyone to voice an attribution. -/
def Identifies (view : W → A) (guest : W → Person) (w : W) : Prop :=
  Knowledge (Setoid.ker view) (fun v => guest v = guest w) w

/-- What the meal must add is separation from every surviving rival.
No premise requires the act of breaking bread to be unique in isolation. -/
theorem road_and_table_iff (road : W → A) (table : W → B)
    (guest : W → Person) (w : W) :
    Identifies (fun v => (road v, table v)) guest w ↔
      ∀ v, road w = road v → guest v ≠ guest w → table w ≠ table v := by
  constructor
  · intro h v hr diff ht
    exact diff (h v (Prod.ext hr ht))
  · intro h v same
    change (road w, table w) = (road v, table v) at same
    exact by_contra fun diff =>
      h v (congrArg Prod.fst same) diff (congrArg Prod.snd same)

/-- An announcement only vouches that both can identify the guest. It
need not encode the name. It must be equally observable in either view.
Every step in either information partition then preserves both facts. -/
theorem public_acknowledgment (left : W → A) (right : W → B) (guest : W → Person)
    (ack : W → Prop) (sound : ∀ v, ack v → Identifies left guest v ∧ Identifies right guest v)
    {w : W} (heard : ack w) :
    CommonKnowledge (Setoid.ker fun v => (left v, ack v))
      (Setoid.ker fun v => (right v, ack v)) (fun v => guest v = guest w) w := by
  let P := Setoid.ker fun v => (left v, ack v)
  let Q := Setoid.ker fun v => (right v, ack v)
  have step {u v : W} (h : ack u ∧ guest u = guest w) (edge : P.r u v ∨ Q.r u v) :
      ack v ∧ guest v = guest w := by
    rcases edge with e | e
    · change (left u, ack u) = (left v, ack v) at e
      exact ⟨(congrArg Prod.snd e).mp h.1,
        ((sound u h.1).1 v (congrArg Prod.fst e)).trans h.2⟩
    · change (right u, ack u) = (right v, ack v) at e
      exact ⟨(congrArg Prod.snd e).mp h.1,
        ((sound u h.1).2 v (congrArg Prod.fst e)).trans h.2⟩
  intro v path
  change Relation.TransGen (fun x y => P.r x y ∨ Q.r x y) w v at path
  suffices ack v ∧ guest v = guest w from this.2
  induction path with
  | single edge => exact step ⟨heard, rfl⟩ edge
  | tail _ edge ih => exact step ih edge

end Recognition

/-! A stress test. Every world has one guest and one public table cue. A
road cue depends on the guest and an independent style bit. Neither cue
alone identifies the guest. Each traveler can lose the earlier cue privately.
This reversible encoding illustrates an assumption about evidence, without
identifying a historical gesture or attributing a code to the meal. -/

structure Visit where
  guest : Bool
  style : Bool
  keepsLeft : Bool
  keepsRight : Bool

def roadCue (v : Visit) : Bool := v.guest ^^ v.style

def archive (keeps : Visit → Bool) (v : Visit) : Bool × Option Bool :=
  (v.style, if keeps v then some (roadCue v) else none)

theorem two_cues_needed (v : Visit) :
    ¬ Identifies roadCue Visit.guest v ∧ ¬ Identifies Visit.style Visit.guest v ∧
    Identifies (fun u => (roadCue u, u.style)) Visit.guest v := by
  constructor
  · intro h
    have eq := h {v with guest := !v.guest, style := !v.style}
      (by change roadCue v = _; cases v with | mk g s l r => cases g <;> cases s <;> rfl)
    simp at eq
  constructor
  · intro h
    have eq := h {v with guest := !v.guest} rfl
    simp at eq
  · intro u same
    change (roadCue v, v.style) = (roadCue u, u.style) at same
    have hs := congrArg Prod.snd same
    have hg := congrArg Prod.fst same
    change v.style = u.style at hs
    change (v.guest ^^ v.style) = (u.guest ^^ u.style) at hg
    rw [hs] at hg
    cases u.style <;> simp_all

theorem keeps_identifies {keeps : Visit → Bool} {v : Visit} (hv : keeps v = true) :
    Identifies (archive keeps) Visit.guest v := by
  intro u same
  change archive keeps v = archive keeps u at same
  by_cases hu : keeps u = true
  · simp only [archive, hv, hu, ite_true, Prod.mk.injEq, Option.some.injEq] at same
    exact (two_cues_needed v).2.2 u (Prod.ext same.2 same.1)
  · simp [archive, hv, hu] at same

/-- Both identify the guest. Yet the first cannot rule out a lost road
memory for the second, who in that alternative cannot rule out another
guest. The same table cue survives all the way down this two-step path. -/
theorem two_know_without_common (g s : Bool) :
    let w := Visit.mk g s true true
    let L := archive Visit.keepsLeft
    let R := archive Visit.keepsRight
    Identifies L Visit.guest w ∧ Identifies R Visit.guest w ∧
    ¬ CommonKnowledge (Setoid.ker L) (Setoid.ker R) (fun v => v.guest = g) w := by
  intro w L R
  refine ⟨keeps_identifies (keeps := Visit.keepsLeft) rfl,
    keeps_identifies (keeps := Visit.keepsRight) rfl, ?_⟩
  intro ck
  have depth := (commonKnowledge_iff_all_depths _ _ _ _).mp ck 2
  let middle := Visit.mk g s true false
  let other := Visit.mk (!g) s true false
  have first : (Setoid.ker L).r w middle := rfl
  have second : (Setoid.ker R).r middle other := rfl
  have impossible : (!g) = g := (depth.1 middle first).2 other second
  simp at impossible

/-- This acknowledgment reports memory availability alone, with no name
or road cue. In the example even the meal plus this message is ambiguous.
Each witness's own retained clue supplies what the message leaves out. -/
def bothRecall (v : Visit) : Prop := v.keepsLeft = true ∧ v.keepsRight = true

theorem unnamed_acknowledgment (g s : Bool) :
    let w := Visit.mk g s true true
    ¬ Identifies (fun v => (v.style, bothRecall v)) Visit.guest w ∧
    CommonKnowledge
      (Setoid.ker fun v => (archive Visit.keepsLeft v, bothRecall v))
      (Setoid.ker fun v => (archive Visit.keepsRight v, bothRecall v))
      (fun v => v.guest = g) w := by
  intro w
  constructor
  · intro h
    have impossible : (!g) = g := h ⟨!g, s, true, true⟩ rfl
    simp at impossible
  · exact public_acknowledgment (archive Visit.keepsLeft) (archive Visit.keepsRight)
      Visit.guest bothRecall
      (fun _ h => ⟨keeps_identifies h.1, keeps_identifies h.2⟩) (w := w) ⟨rfl, rfl⟩

end

end DDF.Explorations.Q04

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
