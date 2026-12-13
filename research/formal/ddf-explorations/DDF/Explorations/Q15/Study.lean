import DDF.UnifiedReality.QuantumAndRelativity.CausalAccess

/-!
# Three mountain visits and one conversation

Could the cleft of the rock (Exodus 33:18-23), the cave at Horeb
(1 Kings 19:8-13), and the mountain of the Transfiguration (Luke 9:28-36)
open onto one real encounter? Could Moses, Elijah and Jesus enter from
earthly times centuries apart, speak together about his coming departure,
and return separately? Could God connect three times without creating a
causal contradiction or allowing anyone to change the history from which
they came?

**My answer.** There is a coherent way to take the suggestion literally
at the level of participation. I would picture one conversation with an
internal order of speaking and listening. Each man has his own approach
and continuation. An earlier visitor may hear a later man's answer there.
What can cross back into his own century is the hard question. A new,
freely variable detail from the later century that survives in an earlier
record can be used against the very exchange that produced it. A common
subject disclosed by God and a freely variable detail have different roles.
If the departure is given independently of the visitors' reactions, all
three can learn and remember it. Their replies can matter in the meeting.
Moses' reply can even travel home with Elijah, and both with Jesus. This
model permits a real common disclosure without making Moses' earlier
conduct a means to revise the event from which the disclosure came.

**Textual constraints.** Moses asks for glory. Exodus 33 promises a
protected, limited view. Exodus 34:2-8 describes the ascent, cloud, passing
and proclamation. It also requires Moses to ascend alone. Elijah travels
to Horeb, covers his face at the cave and hears a question. Neither passage
names the other visitors. Putting two more ordinary climbers on Sinai
would strain the first account. Luke names both men, gives the subject
of their speech as Jesus' exodus still to be accomplished at Jerusalem,
and distinguishes their parting, the cloud's command to listen to the Son,
and the disciples' initial silence. Luke 9:22 already has Jesus anticipating
his death and resurrection. A discussion of a purpose need not be a report
sent by a witness after its fulfillment. The *independence* of that purpose
from every allowed reply is a theological premise to test, not a deduction
from the tense of the verb. Nothing here identifies seeing Jesus' changed
face with an unrestricted sight of the divine face.

The other serious reading needs no return to the two earlier mountains.
Moses dies (Deuteronomy 34:5-7) and Elijah is taken up (2 Kings 2:11).
God could present them to Jesus after those earthly careers. The mountain
echoes could express continuity of revelation. Even a genuine conversation
in Luke does not locate either visitor's point of entry. The texts leave
open whether the older accounts are windows onto this same occasion.

**What the mathematics costs.** If the earlier return can reach the later
entry, putting both travelers' whole routes in one DDF causal history
creates a closed path. Extra coordinates alone do not help. The positive
construction gives each route its own order and identifies a shared
episode. It does not embed the union in one advancing clock. That change
of premise is essential. In ordinary flat spacetime DDF also excludes a
later-to-earlier local signal, even with a choice of relay plan.

The second test concerns information. Hold the common subject and initial
conditions fixed. An encounter maps inputs from the visits to the states
taken home. A forward policy chooses each input using only earlier returned
states. A history solves both equations at once. For *any well-ordered*
list of visits, mere existence for every such policy forces an exact law.
Changing later inputs cannot change earlier returned states. Conversely
that law gives a unique history for each policy, and later policy edits
leave the past fixed. The proof lets a later agent choose between two
continuations on seeing one earlier result. It does not assume uniqueness,
a ban on cycles, limited memory or a particular method of divine action.
Well-foundedness is doing work. On a beginningless chain even a forward
rule that increments a natural number can demand an impossible past.

The word "every" matters. If the later response is constrained, even an
exposed loop can have one solution. Copying can instead leave two possible
histories and negation can leave none. A unique solution for one policy
alone cannot protect the past under interventions. In the model the
record includes any memory or consequence on which later choices can act.
Silence in a report is much weaker than absence of such a record.

**Gap and next test.** Personal continuity along a labeled route, the
common encounter, and a source of the topic independent of the replies
are explicit hypotheses. There is no metric or transport law for that
encounter here. Try tracing one proposed retained detail through an actual
earlier decision to an independently variable later reply. Show which
distinctions the later actor could recover and which alternatives that
actor could select. Restricting the policies to those channels is a sharper
test than appealing to secrecy. Textually, an independent early witness
to a distinctive reply, beyond the shared motifs, would help distinguish
the two readings. These passages supply no such transcript.

Primary texts checked in the USCCB Bible:
* https://bible.usccb.org/bible/exodus/33
* https://bible.usccb.org/bible/exodus/34
* https://bible.usccb.org/bible/1kings/19
* https://bible.usccb.org/bible/luke/9
* https://bible.usccb.org/bible/deuteronomy/34
* https://bible.usccb.org/bible/2kings/2
-/

namespace DDF.Explorations.Q15

open DDF.Reality.TimeCausationAndPersistence
open DDF.UnifiedReality.QuantumAndRelativity.ThreePlusOneRelativityAndHorizons
open DDF.UnifiedReality.QuantumAndRelativity.CausalAccess
open DDF.Physics.SpacetimeCausalityAndRelativity

/-! ## Two obstructions to identifying the event within one causal order -/

/-- Even a partially ordered clock fails if all three paths are causal.
The middle path is the ordinary link between two separated visits. -/
theorem no_single_causal_history {S T : Type*} [Preorder T]
    (H : CausalHistory S T) {earlyReturn lateEntry meeting : S}
    (home : Relation.TransGen H.step meeting earlyReturn)
    (earth : Relation.TransGen H.step earlyReturn lateEntry)
    (approach : Relation.TransGen H.step lateEntry meeting) : False :=
  H.no_return earth (approach.trans home)

/-- A change confined to the later entry cannot change the earlier return
by any finite chain of relays sequential in all inertial frames. -/
theorem no_ordinary_message {A : Type*} (plans : A → Plan31)
    (locality : ∀ a f, SequentialIn31 f (plans a)) {earlyReturn lateEntry : Event31}
    (gap : earlyReturn.1 < lateEntry.1) :
    ¬ Relation.TransGen (fun p q => ∃ a, Influences31 (plans a) p q)
      lateEntry earlyReturn :=
  fun chain => lt_asymm gap (relay_bound plans locality chain).1

/-! ## The alternative gluing

Calendar dates are ordinal labels. A common turn has no assigned Earth date.
The visits share exactly the turns, even with arbitrarily large gaps.
-/

abbrev Visitor := Fin 3

structure Schedule where
  enter : Visitor → ℕ
  leave : Visitor → ℕ
  duration : ∀ i, enter i < leave i
  separated : ∀ i j, i < j → leave i < enter j

def spaced (gap : ℕ) : Schedule where
  enter i := (gap + 2) * i.val
  leave i := (gap + 2) * i.val + 1
  duration _ := Nat.lt_succ_self _
  separated i j h := by
    have bound := Nat.mul_le_mul_left (gap + 2) (show i.val + 1 ≤ j.val from h)
    rw [Nat.mul_add, Nat.mul_one] at bound
    omega

/-- The left summand contains the earthly endpoints. The right summand
contains the shared turns, such as disclosure, replies and parting. -/
def route (s : Schedule) (i : Visitor) : Set (ℕ ⊕ Fin 3) :=
  {p | match p with
    | .inl t => t = s.enter i ∨ t = s.leave i
    | .inr _ => True}

theorem common_turns_only (s : Schedule) {i j : Visitor} (order : i < j) :
    route s i ∩ route s j = Set.range Sum.inr := by
  ext p
  cases p with
  | inl t =>
    have a := s.duration i
    have b := s.separated i j order
    have c := s.duration j
    change ((t = s.enter i ∨ t = s.leave i) ∧ (t = s.enter j ∨ t = s.leave j)) ↔
      ∃ r : Fin 3, Sum.inr r = (Sum.inl t : ℕ ⊕ Fin 3)
    constructor
    · rintro ⟨hi, hj⟩
      omega
    · rintro ⟨_, h⟩
      cases h
  | inr r => exact ⟨fun _ => ⟨r, rfl⟩, fun _ => ⟨trivial, trivial⟩⟩

/-- The personal index is meaningful on the visitor's route. The only
earthly points on that route are the two ordered endpoints. -/
def phase (s : Schedule) (i : Visitor) : ℕ ⊕ Fin 3 → ℕ
  | .inl t => if t = s.enter i then 0 else 4
  | .inr r => r.val + 1

def itinerary (s : Schedule) (i : Visitor) : CausalHistory (ℕ ⊕ Fin 3) ℕ where
  step p q := p ∈ route s i ∧ q ∈ route s i ∧ phase s i p < phase s i q
  date := phase s i
  advances h := h.2.2

/-- The same three turns, in the same order, lie inside each man's own
trip. No cross-visit Earth edge has been inserted into these local orders. -/
theorem personal_order (s : Schedule) (i : Visitor) (t : Fin 3) :
    (itinerary s i).step (.inl (s.enter i)) (.inr t) ∧
    (itinerary s i).step (.inr t) (.inl (s.leave i)) ∧
    ∀ a b : Fin 3, (itinerary s i).step (.inr a) (.inr b) ↔ a < b := by
  refine ⟨⟨Or.inl rfl, trivial, ?_⟩, ⟨trivial, Or.inr rfl, ?_⟩, ?_⟩
  · simp [phase]
  · simp only [phase, ite_eq_right (s.duration i).ne']
    exact Nat.succ_lt_succ t.isLt
  · intro a b
    change (True ∧ True ∧ a.val + 1 < b.val + 1) ↔ a.val < b.val
    simp

/-! ## Consistency under interventions

An encounter F sends all entry data to all returned states. A policy G
sends those states back to entry data via ordinary forward history. A
candidate x is consistent precisely when G (F x) = x. Inputs can encode
whole plans of how to respond to speech inside the meeting.
-/

section History

variable {I X Y : Type*} [LinearOrder I]

def PreservesPast (F : (I → X) → I → Y) : Prop :=
  ∀ (i : I) (x z : I → X), (∀ j, j ≤ i → x j = z j) → F x i = F z i

def Forward (G : (I → Y) → I → X) : Prop :=
  ∀ (i : I) (y z : I → Y), (∀ j, j < i → y j = z j) → G y i = G z i

def Robust (F : (I → X) → I → Y) : Prop :=
  ∀ G : (I → Y) → I → X, Forward G → ∃ x, G (F x) = x

/-- If two futures change an earlier return, choose the other future
whenever that earlier return indicates the first. Up through i both
choices already agree. No well-foundedness is needed for this direction. -/
theorem robust_forces_preservation {F : (I → X) → I → Y} (h : Robust F) :
    PreservesPast F := by
  classical
  intro i a b same
  let G : (I → Y) → I → X := fun y => if y i = F a i then b else a
  have forward : Forward G := by
    intro j y z agree
    rcases le_or_gt j i with before | later
    · unfold G
      split_ifs <;> simp [same j before]
    · simp only [G, agree i later]
  obtain ⟨x, hx⟩ := h G forward
  by_cases seen : F x i = F a i
  · have bx : b = x := by simpa only [G, ite_eq_left seen] using hx
    exact seen.symm.trans (congrArg (fun z => F z i) bx.symm)
  · have ax : a = x := by simpa only [G, ite_eq_right seen] using hx
    exact (seen (congrArg (fun z => F z i) ax.symm)).elim

variable [WellFoundedLT I]

/-- Supply arbitrary values outside the already computed past. Strict
dependence makes those values immaterial, even at a limit visit. -/
theorem forward_unique (R : (I → X) → I → X) (forward : Forward R) (seed : I → X) :
    ∃! x, R x = x := by
  let step (i : I) (past : ∀ j : I, j < i → X) : X :=
    R (fun j => if h : j < i then past j h else seed j) i
  let x : I → X := wellFounded_lt.fix step
  have spec (i : I) : x i = R x i := by
    conv_lhs => rw [show x = wellFounded_lt.fix step from rfl, WellFounded.fix_eq]
    apply forward
    intro j hj
    exact dite_eq_left hj
  refine ⟨x, funext fun i => (spec i).symm, ?_⟩
  intro z hz
  funext i
  have wf : WellFounded (fun j k : I => j < k) := wellFounded_lt
  induction i using wf.induction with
  | h i ih => exact (congrFun hz i).symm.trans ((forward i z x ih).trans (spec i).symm)

theorem unique_history {F : (I → X) → I → Y} (safe : PreservesPast F)
    {G : (I → Y) → I → X} (forward : Forward G) (seed : I → X) :
    ∃! x, G (F x) = x := by
  apply forward_unique (fun x => G (F x)) _ seed
  intro i x z earlier
  exact forward i (F x) (F z) fun j hj =>
    safe j x z fun k hk => earlier k (lt_of_le_of_lt hk hj)

/-- No existence premise about a history. X is inhabited solely so that
the recursion has a padding value outside the past. -/
theorem robust_iff_preservesPast [Nonempty X] (F : (I → X) → I → Y) :
    Robust F ↔ PreservesPast F := by
  refine ⟨robust_forces_preservation, ?_⟩
  intro safe G forward
  obtain ⟨a⟩ := ‹Nonempty X›
  exact (unique_history safe forward (fun _ => a)).exists

/-- Changing any number of policies from cut onward cannot edit either
the earlier inputs or the states returned to those earlier visits. -/
theorem history_before_cut {F : (I → X) → I → Y} (safe : PreservesPast F)
    {G H : (I → Y) → I → X} (forward : Forward G) (cut : I)
    (same : ∀ y i, i < cut → G y i = H y i)
    {x z : I → X} (hx : G (F x) = x) (hz : H (F z) = z) :
    ∀ i, i < cut → x i = z i ∧ F x i = F z i := by
  intro i
  have wf : WellFounded (fun j k : I => j < k) := wellFounded_lt
  induction i using wf.induction with
  | h i ih =>
    intro hi
    have eq : x i = z i := calc
      x i = G (F x) i := (congrFun hx i).symm
      _ = G (F z) i := forward i _ _ fun j hj => (ih j hj (hj.trans hi)).2
      _ = H (F z) i := same _ _ hi
      _ = z i := congrFun hz i
    refine ⟨eq, safe i x z ?_⟩
    intro j hj
    rcases hj.eq_or_lt with rfl | lt
    · exact eq
    · exact (ih j lt (lt.trans hi)).1

end History

/-- A sharp missing premise. With no first visit the identity channel
preserves every prefix. A forward counter still precludes any history. -/
theorem beginningless_counter :
    PreservesPast (id : (ℤ → ℕ) → ℤ → ℕ) ∧ ¬ Robust (id : (ℤ → ℕ) → ℤ → ℕ) := by
  refine ⟨fun i _ _ same => same i le_rfl, ?_⟩
  let G : (ℤ → ℕ) → ℤ → ℕ := fun y i => y (i - 1) + 1
  have forward : Forward G := by
    intro i y z same
    exact congrArg Nat.succ (same (i - 1) (by omega))
  intro robust
  obtain ⟨x, hx⟩ := robust G forward
  have bound (n : ℕ) : ∀ i : ℤ, n ≤ x i := by
    induction n with
    | zero => exact fun _ => Nat.zero_le _
    | succ n ih =>
      intro i
      calc
        n + 1 ≤ x (i - 1) + 1 := Nat.succ_le_succ (ih _)
        _ = x i := congrFun hx i
  exact (Nat.lt_irrefl (x 0)) (bound (x 0 + 1) 0)

/-! ## What can be carried home?

The three operations below have different domains. A person contributes
to the encounter, a return produces a record, and an observer can read
only a projection of that record. Reporting can further compress it.
-/

section Records

variable {I D X : Type*}

structure Exchange (I D X : Type*) where
  subject : D
  words : I → X

abbrev Memory (I D X : Type*) := D × (I → Option X)

open scoped Classical in
noncomputable def record (keep : I → I → Prop) (s : Exchange I D X) (i : I) :
    Memory I D X :=
  (s.subject, fun j => if keep i j then some (s.words j) else none)

/-- The subject is a parameter of this experiment. The speakers' words
are free inputs. Any proposed feedback into the subject must be modeled
by moving it into the inputs. -/
noncomputable def bring (d : D) (keep : I → I → Prop) (x : I → X) :
    I → Memory I D X :=
  record keep ⟨d, x⟩

open scoped Classical in
noncomputable def access (see : I → I → Prop) (r : I → Memory I D X) (i : I) :
    Memory I D X :=
  ((r i).1, fun j => if see i j then (r i).2 j else none)

variable [LinearOrder I]

def chronological (i j : I) : Prop := j ≤ i

theorem protected_record (d : D) :
    PreservesPast (bring (I := I) (X := X) d chronological) := by
  intro i x z same
  refine Prod.ext rfl ?_
  funext j
  by_cases h : j ≤ i
  · simp [bring, record, chronological, h, same j h]
  · simp [bring, record, chronological, h]

/-- A retained word can be tested by changing that speaker alone.
This classifies every retention pattern for unrestricted words. -/
theorem retention_exact [WellFoundedLT I] (X : Type*) [Nontrivial X]
    (d : D) (keep : I → I → Prop) :
    Robust (bring (X := X) d keep) ↔ ∀ i j, keep i j → j ≤ i := by
  rw [robust_iff_preservesPast]
  constructor
  · intro safe i j retained
    by_contra later
    obtain ⟨a, b, diff⟩ := exists_pair_ne X
    let x : I → X := fun _ => a
    let z : I → X := fun k => if k = j then b else a
    have eq := safe i x z (by
      intro k hk
      have ne : k ≠ j := fun e => later (e ▸ hk)
      simp [x, z, ne])
    have e := congrArg (fun r : Memory I D X => r.2 j) eq
    exact diff (by simpa [bring, record, retained, x, z] using e)
  · intro order i x z same
    refine Prod.ext rfl ?_
    funext j
    by_cases h : keep i j
    · simp [bring, record, h, same j (order i j h)]
    · simp [bring, record, h]

/-- Any report whatsoever based on this limited access agrees in the
fully retained and limited models. The full model fails the preceding
test as soon as two visits are strictly separated and X is nontrivial. -/
theorem matching_reports {Report : Type*} (d : D) (x : I → X)
    (tell : (I → Memory I D X) → Report) :
    tell (access chronological (bring d (fun _ _ => True) x)) =
      tell (access chronological (bring d chronological x)) := by
  apply congrArg tell
  funext i
  refine Prod.ext rfl ?_
  funext j
  by_cases h : j ≤ i <;> simp [access, bring, record, chronological, h]

end Records

/-! ## Real responsiveness in the meeting, distinct returned states

0, 1, 2 label Moses, Elijah and Jesus in earthly order. A move is a
disposition to speak about a subject and to answer what was heard.
The bits test sensitivity. They do not encode the content of Scripture.
-/

section Conversation

variable {D : Type*}

structure Voice (D : Type*) where
  first : D → Bool
  reply : D → (Visitor → Bool) → Bool

def opening (d : D) (v : Visitor → Voice D) : Exchange Visitor D Bool :=
  ⟨d, fun i => (v i).first d⟩

def answer (d : D) (v : Visitor → Voice D) (i : Visitor) : Bool :=
  (v i).reply d (opening d v).words

/-- This hypothesis allows everyone to hear and respond in the encounter,
then retains the subject and the chronological part of the first round.
Later-sensitive replies are excluded from all early causal traces. -/
noncomputable def takeHome (d : D) (v : Visitor → Voice D) :
    Visitor → Memory Visitor D Bool :=
  record chronological (opening d v)

theorem takeHome_preserves (d : D) : PreservesPast (takeHome d) := by
  intro i v w same
  apply protected_record d i (opening d v).words (opening d w).words
  intro j hj
  simp [opening, same j hj]

def voices (D : Type*) (late : Bool) (i : Visitor) : Voice D where
  first _ := if i = 2 then late else false
  reply _ heard := (heard 0 ^^ heard 1) ^^ heard 2

/-- Changing just Jesus' opening word changes Moses' own live reply.
The first two returns are unchanged. The third carries the new word. -/
theorem live_reply_and_distinct_returns (d : D) :
    answer d (voices D false) 0 ≠ answer d (voices D true) 0 ∧
    (∀ i : Visitor, i < 2 →
      takeHome d (voices D false) i = takeHome d (voices D true) i) ∧
    takeHome d (voices D false) 2 ≠ takeHome d (voices D true) 2 ∧
    Robust (takeHome d) := by
  have same (i : Visitor) (hi : i < 2) : voices D false i = voices D true i := by
    simp [voices, hi.ne]
  refine ⟨?_, fun i hi => takeHome_preserves d i _ _ fun j hj =>
    same j (lt_of_le_of_lt hj hi), ?_, ?_⟩
  · change false ≠ true
    decide
  · intro eq
    have e := congrArg (fun r : Memory Visitor D Bool => r.2 2) eq
    simp [takeHome, record, chronological, opening, voices] at e
  · intro G forward
    exact (unique_history (takeHome_preserves d) forward (voices D false)).exists

end Conversation

/-! ## Stress test with a fully exposed earlier memory

Let the later input read its own copy carried back by Moses. The forward
rule really does consult an earlier record. The only feedback constraint
left after substitution is the fixed point equation for the chosen reply.
-/

section Feedback

variable {D X : Type*}

noncomputable def exposed (d : D) (x : Visitor → X) : Visitor → Memory Visitor D X :=
  bring d (fun _ _ => True) x

def consult (m e : X) (f : X → X) (r : Visitor → Memory Visitor D X) (i : Visitor) : X :=
  if i = 0 then m else if i = 1 then e else f (((r 0).2 2).getD m)

theorem consult_forward (D : Type*) (m e : X) (f : X → X) :
    Forward (consult (D := D) m e f) := by
  intro i r s same
  by_cases h : i = 0
  · simp [consult, h]
  · have lt : (0 : Visitor) < i := Fin.pos_iff_ne_zero.mpr h
    simp [consult, same 0 lt]

theorem exposed_history_iff (d : D) (m e : X) (f : X → X) (x : Visitor → X) :
    consult m e f (exposed d x) = x ↔ x 0 = m ∧ x 1 = e ∧ f (x 2) = x 2 := by
  constructor
  · intro h
    exact ⟨(congrFun h 0).symm, (congrFun h 1).symm,
      by simpa [consult, exposed, bring, record] using congrFun h 2⟩
  · rintro ⟨a, b, c⟩
    funext i
    fin_cases i <;> simp [consult, exposed, bring, record, a, b, c]

/-- The very same return channel can have two histories or none. -/
theorem copying_or_negating (d : D) :
    (∃ x z : Visitor → Bool, x ≠ z ∧
      consult false false id (exposed d x) = x ∧
      consult false false id (exposed d z) = z) ∧
    ¬ ∃ x : Visitor → Bool, consult false false Bool.not (exposed d x) = x := by
  constructor
  · refine ⟨![false, false, false], ![false, false, true], ?_, ?_, ?_⟩
    · intro eq
      have bad : false = true := congrFun eq 2
      cases bad
    · exact (exposed_history_iff ..).mpr ⟨rfl, rfl, rfl⟩
    · exact (exposed_history_iff ..).mpr ⟨rfl, rfl, rfl⟩
  · rintro ⟨x, h⟩
    have bad := ((exposed_history_iff ..).mp h).2.2
    cases hx : x 2 <;> simp [hx] at bad

/-- The first bit has a source outside the loop. The second copies the
received first bit. Feedback is nonconstant, yet two applications erase
all dependence on the provisional value. -/
def shift (anchor : Bool) (p : Bool × Bool) : Bool × Bool := (anchor, p.1)

theorem anchored_feedback (d : D) (m e : Bool × Bool) (a : Bool) :
    shift a (false, false) ≠ shift a (true, false) ∧
    (∃! x : Visitor → Bool × Bool, consult m e (shift a) (exposed d x) = x) ∧
    ¬ Robust (exposed (X := Bool × Bool) d) := by
  refine ⟨by simp [shift], ?_, ?_⟩
  · refine ⟨![m, e, (a, a)], (exposed_history_iff ..).mpr ⟨rfl, rfl, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨h0, h1, h2⟩ := (exposed_history_iff ..).mp hx
    have hlast : x 2 = (a, a) := calc
      x 2 = shift a (x 2) := h2.symm
      _ = shift a (shift a (x 2)) := congrArg (shift a) h2.symm
      _ = (a, a) := rfl
    funext i
    fin_cases i <;> simp [h0, h1, hlast]
  · intro h
    have reversed := (retention_exact (I := Visitor) (Bool × Bool) d
      (fun _ _ => True)).mp h 0 2 trivial
    exact (by decide : ¬ (2 : Visitor) ≤ 0) reversed

end Feedback

#print axioms no_single_causal_history
#print axioms no_ordinary_message
#print axioms common_turns_only
#print axioms personal_order
#print axioms robust_iff_preservesPast
#print axioms unique_history
#print axioms history_before_cut
#print axioms beginningless_counter
#print axioms retention_exact
#print axioms matching_reports
#print axioms live_reply_and_distinct_returns
#print axioms consult_forward
#print axioms exposed_history_iff
#print axioms copying_or_negating
#print axioms anchored_feedback

end DDF.Explorations.Q15
