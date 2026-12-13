import DDF.Reality.JusticeRedressAndFinality
import DDF.UnifiedReality.QuantumAndRelativity.PersonalActuality
import Lean.Util.CollectAxioms

/-!
# Q08. Who answers at the great white throne?

Revelation 20:11-15. If multiple worlds actually exist, which version of me stands
before God? Imagine a freely consenting and a permanently rejecting continuation
sharing my entire prior life. Which individual owns my original identity? Would
real moral divergence require additional bearers, or could indivisible personal
identity constrain actual histories?

## Reading and answer

When the sea gives up its dead, the ones who stand before the throne are the ones
whose deeds are in question. The books of deeds and the book of life have distinct
roles in the vision. A tally of deeds is no algorithm for identifying a person or
writing that person's name in the book of life. Romans 14:12 likewise makes the
account personal. I would expect to face God for what I actually did. Nothing in
the scene lets a more faithful counterpart consent for me, or makes another's
refusal mine because we both remember my childhood.

Take the harder case literally. Suppose I made one promise yesterday. Today both
successors remember making it. Do both have the right to say before God that the
very same, singly authored act was theirs? If so, both are bound to the promiser.
If each also owns a contrary answer to the very same invitation, a truthful account
of that promiser is impossible. The immediate problem is authorship, even before
asking about two final destinies. Two additional people could remember one act.
They cannot each be its sole agent. A theory with many actual persons owes an
account of that past, perhaps two qualitatively identical pasts, inheritance of
memory without authorship, or a new subject at the fork. The numerical identity
of the earlier person is a further question even when both later lives are known.

My preferred reading keeps undivided authorship and one ultimate relation of
each person to God. Then either the divergent actual subjects are different people
or at most one incompatible continuation is my actual life. If both must continue
me, and I survive in at least one, exactly one of this pair is actual. Neither the
text nor this argument picks the consenting branch. Other differences between
worlds need have no bearing on my identity.

## Test and limits

* DDF's MoralHistory starts in exclusion at assessment. We use its clock to test
  a hypothetical response window, without attributing that chronology or another
  opportunity after death to Revelation. An arbitrary still-open prior history,
  including its earlier acts, can be continued either way. A refusal never
  reversed in one history differs from a refusal fixed across all its admissible
  continuations. In this model the latter occurs precisely at a final deadline.
  Consent alone does not entail communion. For the stronger case we supply later
  admission and use DDF's refusal and reconciliation theorems.
* Actuality is an independent predicate. An issue is a question about a particular
  occasion or outcome. A positive and negative answer conflict only for one and
  the same question about one and the same subject. A book is a relation on
  proposed bearer classes, with no built-in map selecting an original. The exact
  obstruction to finding both bearers and a book is a chain of required identity
  links between opposing answers. Even a chain through silent stages matters.
* The rival account can retain one bearer with entirely branch-indexed questions,
  including final standing. The same bearer can then truthfully give both answers
  with their qualifications. Indexing just the choices still fails when the two
  outcomes demand contrary answers to one ultimate question. Requiring each
  branch's outcome to settle the person's unqualified standing is a theological
  premise. One verdict over a composite life need not satisfy that requirement.
  The model does not equate eventual communion with an entry in the book of
  life or infer anyone's fate.
* In the joint example both remember an earlier refusal and have one last
  opportunity. One freely accepts and enters communion. The other declines and
  ceases. This example chooses cessation. Refusal alone leaves that issue open.
  The very same trajectories test the rival accounts of who stands there.
* DDF's PersonalActuality.unique_actual_if_person_continues starts with separated
  successors. Here separation must be earned from actual answers and the scope
  of judgment. As in QuantumHistorySelection.no_natural_choice, one must specify
  the data preserved by a symmetry. Our symmetry concerns the shared past alone.
  Divergent later lives need not be interchangeable. No identification of moral
  agency with a quantum measurement, branch weight, or collapse rule is used.
* To test a proposed selection principle, supply an independently warranted link
  from the earlier actor to a particular successor. Test whether it survives an
  exchange of later moral outcomes and respects earlier sole authorship. An
  authenticated record of that link would change the information available here.

Primary texts, including the individual judgment in verse 13:
https://www.biblegateway.com/passage/?search=Revelation+20%3A11-15&version=NIV%3BNKJV%3BESV
https://www.biblegateway.com/passage/?search=rom+14%3A12&version=NIV
-/

namespace DDF.Explorations.Q08

open DDF.Reality.JusticeRedressAndFinality
open DDF.Reality.TimeCausationAndPersistence
open DDF.UnifiedReality.QuantumAndRelativity.PersonalActuality

section Futures

/-- The assessment leaves at least one more response epoch. -/
def Room (h : MoralHistory) (n : ℕ) : Prop :=
  ∀ k, h.deadline = some k → n < k

theorem excluded_before {h : MoralHistory} {n t : ℕ}
    (waiting : h.state n = .excluded) (le : t ≤ n) : h.state t = .excluded := by
  by_contra moved
  exact moved ((h.settled t n le moved).symm.trans waiting)

/-- Append one reply and then a stable state to any admissible open past.
The last condition makes this construction safe even after earlier refusals. -/
def appendReply (h : MoralHistory) (n : ℕ) (room : Room h n)
    (reply : PersonalResponse) (finish : PersonalState)
    (safe : finish = .communion → reply = .freelyAcceptsInvitation) : MoralHistory where
  state t := if t ≤ n + 1 then .excluded else finish
  initiallyExcluded := by simp
  settled t u le left := by
    have past : ¬ t ≤ n + 1 := by intro ht; simp [ht] at left
    simp [past, show ¬ u ≤ n + 1 by omega]
  response t := if t ≤ n then h.response t else if t = n + 1 then reply else .unrecorded
  silentAfterCessation t stopped := by
    have late : ¬ t ≤ n + 1 := by intro ht; simp [ht] at stopped
    simp [show ¬ t ≤ n by omega, show t ≠ n + 1 by omega]
  deadline := h.deadline
  windowClosed k hk t ht := by
    have := room k hk
    simp [show ¬ t ≤ n by omega, show t ≠ n + 1 by omega]
  respectsRefusal d u declined _ joined := by
    have late : ¬ u ≤ n + 1 := by intro hu; simp [hu] at joined
    have yes := safe (by simpa [late] using joined)
    have early : d ≤ n := by
      by_contra hd
      by_cases last : d = n + 1 <;> simp [hd, last, yes] at declined
    exact ⟨n + 1, by omega, by omega, by simp [yes]⟩
  initialDebt := h.initialDebt
  infiniteGravity := h.infiniteGravity
  acts t := if t ≤ n then h.acts t else none

theorem keeps_past {h : MoralHistory} {n : ℕ} (waiting : h.state n = .excluded)
    (room : Room h n) (reply finish safe) :
    AgreesThrough (appendReply h n room reply finish safe) h n := by
  refine ⟨rfl, rfl, Iff.rfl, fun t ht => ?_⟩
  simp [appendReply, ht, show t ≤ n + 1 by omega, excluded_before waiting ht]

/-- Neither a nonempty window nor the availability of a second life is implicit.
The past may have arbitrary earlier acts and responses. -/
theorem open_past_forks {h : MoralHistory} {n : ℕ}
    (waiting : h.state n = .excluded) (room : Room h n) :
    ∃ a r, AgreesThrough a h n ∧ AgreesThrough r h n ∧
      a.response (n + 1) = .freelyAcceptsInvitation ∧
      r.response (n + 1) = .freelyDeclines ∧
      EffectivePersuasion a ∧ IrrevocableLibertarianRefusal r := by
  let a := appendReply h n room .freelyAcceptsInvitation .communion (fun _ => rfl)
  let r := appendReply h n room .freelyDeclines .excluded (by simp)
  have yes : a.response (n + 1) = .freelyAcceptsInvitation := by simp [a, appendReply]
  have no : r.response (n + 1) = .freelyDeclines := by simp [r, appendReply]
  refine ⟨a, r, keeps_past waiting room .., keeps_past waiting room .., yes, no,
    ⟨n + 1, by simp [a, appendReply], yes, n + 2, by omega, by simp [a, appendReply]⟩,
    ⟨n + 1, by simp [r, appendReply], no, ?_⟩⟩
  intro u hu
  simp [r, appendReply, show ¬ u ≤ n by omega, show u ≠ n + 1 by omega]

/-- A freely given answer and actual entry are separate facts in this model. -/
theorem consent_without_entry {h : MoralHistory} {n : ℕ}
    (waiting : h.state n = .excluded) (room : Room h n) :
    ∃ k, AgreesThrough k h n ∧ k.response (n + 1) = .freelyAcceptsInvitation ∧
      ¬ EventualReconciliation k := by
  let k := appendReply h n room .freelyAcceptsInvitation .excluded (by simp)
  refine ⟨k, keeps_past waiting room .., by simp [k, appendReply], ?_⟩
  intro joined
  obtain ⟨t, ht⟩ := joined.exists
  simp [k, appendReply] at ht

/-- A sharp boundary for this particular continuation space. No power to seal
the will independently of the deadline was postulated in MoralHistory. -/
theorem irreversible_iff_last_epoch (h : MoralHistory) (d : ℕ) :
    IrreversibleRefusalAt h d ↔ h.state d = .excluded ∧
      h.response d = .freelyDeclines ∧ h.deadline = some d := by
  constructor
  · intro fixed
    refine ⟨fixed.1, fixed.2.1, ?_⟩
    by_contra later
    have room : Room h d := by
      intro k hk
      have ne : k ≠ d := fun e => later (e ▸ hk)
      by_contra past
      have closed := h.windowClosed k hk d (by omega)
      exact PersonalResponse.noConfusion (closed.symm.trans fixed.2.1)
    obtain ⟨a, _, same, _, yes, _⟩ := open_past_forks fixed.1 room
    exact fixed.2.2 a same (d + 1) (by omega) yes
  · rintro ⟨excluded, declined, last⟩
    exact final_window_refusal_irreversible last excluded declined

end Futures

section Accounts

variable {H S Q E : Type*}

/-- A branch can press any number of positive and negative claims. Neither
consistency nor totality is assumed. Only actual branches bind the account. -/
def Truthful (I : Setoid S) (stage : H → S) (actual : H → Prop)
    (claims : H → Q → Bool → Prop) (book : Quotient I → Q → Prop) : Prop :=
  ∀ h, actual h → ∀ q v, claims h q v → (book (Quotient.mk I (stage h)) q ↔ v = true)

theorem book_iff_separation (I : Setoid S) (stage : H → S) (actual : H → Prop)
    (claims : H → Q → Bool → Prop) :
    (∃ book, Truthful I stage actual claims book) ↔
      ∀ h k, actual h → actual k → ∀ q, claims h q true → claims k q false →
        ¬ I.r (stage h) (stage k) := by
  constructor
  · rintro ⟨book, fit⟩ h k ah ak q pos neg eq
    have hit := (fit h ah q true pos).mpr rfl
    rw [show Quotient.mk I (stage h) = Quotient.mk I (stage k) from Quotient.sound eq] at hit
    exact Bool.false_ne_true ((fit k ak q false neg).mp hit)
  · intro sep
    let book : Quotient I → Q → Prop :=
      fun p q => ∃ h, actual h ∧ Quotient.mk I (stage h) = p ∧ claims h q true
    refine ⟨book, ?_⟩
    intro h ah q v hv
    cases v with
    | true => exact iff_of_true ⟨h, ah, rfl, hv⟩ rfl
    | false =>
      refine iff_of_false ?_ Bool.false_ne_true
      rintro ⟨k, ak, eq, hk⟩
      exact sep k h ak ah q hk hv (Quotient.exact eq)

/-- The second kind of link is a substantive nontransfer premise. A token names
one solo deed. Stages claim to be its author, not merely to remember it. -/
def Link (continues : S → S → Prop) (author : S → E → Prop) (s t : S) : Prop :=
  continues s t ∨ ∃ e, author s e ∧ author t e

/-- Construct the finest permitted identity from directed links. Testing only
adjacent records misses conflicts transmitted through intermediate stages. -/
theorem judgment_iff_no_chain_conflict (stage : H → S) (actual : H → Prop)
    (claims : H → Q → Bool → Prop) (continues : S → S → Prop) (author : S → E → Prop) :
    (∃ I : Setoid S, (∀ s t, Link continues author s t → I.r s t) ∧
      ∃ book, Truthful I stage actual claims book) ↔
    ∀ h k, actual h → actual k → ∀ q, claims h q true → claims k q false →
      ¬ Relation.EqvGen (Link continues author) (stage h) (stage k) := by
  constructor
  · rintro ⟨I, edges, fit⟩ h k ah ak q pos neg chain
    apply (book_iff_separation ..).mp fit h k ah ak q pos neg
    suffices ∀ x y, Relation.EqvGen (Link continues author) x y → I.r x y from
      this _ _ chain
    intro x y path
    induction path with
    | rel x y edge => exact edges x y edge
    | refl x => exact I.refl x
    | symm _ _ _ ih => exact I.symm ih
    | trans _ _ _ _ _ a b => exact I.trans a b
  · intro apart
    refine ⟨Relation.EqvGen.setoid (Link continues author), ?_,
      (book_iff_separation ..).mpr apart⟩
    exact fun x y edge => Relation.EqvGen.rel x y edge

end Accounts

section Scope

variable {S H Q : Type*}

inductive Issue
  | invitation (epoch : ℕ)
  | communion

/-- Silence supplies neither answer. Only the second issue uses the entire
trajectory. These are ideal facts for judgment, not a human witness's report. -/
def Evidence (h : MoralHistory) : Issue → Bool → Prop
  | .invitation d, true => h.response d = .freelyAcceptsInvitation
  | .invitation d, false => h.response d = .freelyDeclines
  | .communion, v => EventualReconciliation h ↔ v = true

theorem consistent_evidence (h : MoralHistory) (i : Issue) :
    Evidence h i true → ¬ Evidence h i false := by
  cases i with
  | invitation d => exact fun a r => PersonalResponse.noConfusion (a.symm.trans r)
  | communion => exact fun a r => Bool.false_ne_true (r.mp (a.mpr rfl))

/-- A key specifies which questions across branches are genuinely the same. -/
def Docket (lives : H → MoralHistory) (key : H → Issue → Q)
    (h : H) (q : Q) (v : Bool) : Prop :=
  ∃ i, key h i = q ∧ Evidence (lives h) i v

/-- The reverse implication constructs a book. A local key must keep
different questions within each life apart. -/
theorem pair_criterion (I : Setoid S) (stage : Bool → S) (actual : Bool → Prop)
    (lives : Bool → MoralHistory) (key : Bool → Issue → Q)
    (faithful : ∀ h, Function.Injective (key h))
    (conflict : ∃ q, Docket lives key false q true ∧ Docket lives key true q false) :
    (∃ book, Truthful I stage actual (Docket lives key) book) ↔
      (actual false → actual true → ¬ I.r (stage false) (stage true)) := by
  rw [book_iff_separation]
  have localOK (h q) : Docket lives key h q true → ¬ Docket lives key h q false := by
    rintro ⟨i, hi, pos⟩ ⟨j, hj, neg⟩
    obtain rfl := faithful h (hi.trans hj.symm)
    exact consistent_evidence _ _ pos neg
  constructor
  · obtain ⟨q, pos, neg⟩ := conflict
    exact fun sep a b => sep false true a b q pos neg
  · intro sep h k ah ak q pos neg eq
    cases h <;> cases k
    · exact localOK _ _ pos neg
    · exact sep ah ak eq
    · exact sep ak ah (I.symm eq)
    · exact localOK _ _ pos neg

/-- This test needs no premise about salvation. The bridge is the numerical
identity of the addressed opportunity, stronger than matching clock readings. -/
theorem same_invitation_criterion (I : Setoid S) (stage : Bool → S) (actual : Bool → Prop)
    (lives : Bool → MoralHistory) (key : Bool → Issue → Q)
    (faithful : ∀ h, Function.Injective (key h)) (d : ℕ)
    (same : key false (.invitation d) = key true (.invitation d))
    (yes : (lives false).response d = .freelyAcceptsInvitation)
    (no : (lives true).response d = .freelyDeclines) :
    (∃ book, Truthful I stage actual (Docket lives key) book) ↔
      (actual false → actual true → ¬ I.r (stage false) (stage true)) :=
  pair_criterion I stage actual lives key faithful
    ⟨_, ⟨.invitation d, same, yes⟩, ⟨.invitation d, rfl, no⟩⟩

/-- Branch-local occasions and one ultimate question per person. -/
def splitInvitations (b : Bool) (i : Issue) : Option Bool × Issue :=
  (match i with | .invitation _ => some b | .communion => none, i)

theorem one_end_criterion (I : Setoid S) (stage : Bool → S) (actual : Bool → Prop)
    (lives : Bool → MoralHistory) (yes : EffectivePersuasion (lives false))
    (no : IrrevocableLibertarianRefusal (lives true)) :
    (∃ book, Truthful I stage actual (Docket lives splitInvitations) book) ↔
      (actual false → actual true → ¬ I.r (stage false) (stage true)) := by
  apply pair_criterion I stage actual lives splitInvitations
    (fun _ _ _ e => congrArg Prod.snd e)
  refine ⟨(none, .communion), ⟨.communion, rfl, ?_⟩, ⟨.communion, rfl, ?_⟩⟩
  · exact iff_of_true (effective_persuasion_reconciles yes) rfl
  · exact iff_of_false (free_refusal_precludes_reconciliation no) Bool.false_ne_true

/-- The rival retains every claim by indexing *both* kinds of questions.
This works even for the indiscrete setoid, with every history actual. -/
theorem fully_indexed_fits (I : Setoid S) (stage : H → S) (actual : H → Prop)
    (lives : H → MoralHistory) :
    ∃ book, Truthful I stage actual (Docket lives (fun h i => (h, i))) book := by
  apply (book_iff_separation ..).mpr
  rintro h k _ _ _ ⟨i, rfl, pos⟩ ⟨j, eq, neg⟩ _
  cases eq
  exact consistent_evidence _ _ pos neg

/-- Actuality is an input. Given survival and continuity for every actual
candidate, a book exists exactly when one of this incompatible pair is actual. -/
theorem undivided_survival_iff (I : Setoid S) (start : S) (stage : Bool → S)
    (actual : Bool → Prop) (survives : ∃ b, actual b)
    (continues : ∀ b, actual b → I.r start (stage b))
    (lives : Bool → MoralHistory) (yes : EffectivePersuasion (lives false))
    (no : IrrevocableLibertarianRefusal (lives true)) :
    (∃ book, Truthful I stage actual (Docket lives splitInvitations) book) ↔
      ∃! b, actual b := by
  rw [one_end_criterion I stage actual lives yes no]
  constructor
  · intro sep
    obtain ⟨b, hb⟩ := survives
    refine ⟨b, hb, ?_⟩
    intro c hc
    cases c <;> cases b
    · rfl
    · exact (sep hc hb (I.trans (I.symm (continues false hc)) (continues true hb))).elim
    · exact (sep hb hc (I.trans (I.symm (continues false hb)) (continues true hc))).elim
    · rfl
  · exact fun one a b _ => Bool.false_ne_true (one.unique a b)

/-- In the two-person solution the single pre-fork promise cannot be
personally authored by both, even with separate decision occasions. -/
theorem no_double_authorship {E : Type*} (I : Setoid S) (stage : Bool → S)
    (lives : Bool → MoralHistory) (yes : EffectivePersuasion (lives false))
    (no : IrrevocableLibertarianRefusal (lives true))
    (fit : ∃ book, Truthful I stage (fun _ => True) (Docket lives splitInvitations) book)
    (author : S → E → Prop) (solo : ∀ s t e, author s e → author t e → I.r s t) :
    ¬ ∃ e, author (stage false) e ∧ author (stage true) e := by
  rintro ⟨e, a, b⟩
  exact (one_end_criterion I stage _ lives yes no).mp fit trivial trivial (solo _ _ e a b)

end Scope

section Original

/-- Grant complete later histories, unindexed answers and both actual subjects.
Both assignments of the earlier stage remain possible. No earlier sole-authorship
links have been asserted. The two models agree even on the later answers. -/
theorem either_original_fits (lives : Bool → MoralHistory) (original : Bool) :
    ∃ I : Setoid (Option Bool), (∀ b, I.r none (some b) ↔ b = original) ∧
      ∃ book, Truthful I some (fun _ => True) (Docket lives (fun _ i => i)) book := by
  obtain ⟨I, apart, assignment⟩ := both_bearer_assignments original
  refine ⟨I, assignment, (book_iff_separation ..).mpr ?_⟩
  rintro h k _ _ _ ⟨i, rfl, pos⟩ ⟨j, rfl, neg⟩ same
  have eq : h = k := by
    cases h <;> cases k
    · rfl
    · exact (apart same).elim
    · exact (apart (I.symm same)).elim
    · rfl
  subst k
  exact consistent_evidence _ _ pos neg

/-- One pair of complete DDF lives tests all three treatments of identity.
The unqualified ending fails for a single bearer. Full indexing succeeds.
Distinct bearers succeed with either assignment of the original. -/
theorem one_fork_compared :
    let one := Setoid.ker (fun _ : Option Bool => ())
    ∃ (past : MoralHistory) (lives : Bool → MoralHistory),
      past.response 0 = .freelyDeclines ∧ (∀ b, AgreesThrough (lives b) past 0) ∧
      EffectivePersuasion (lives false) ∧ IrreversibleRefusalAt (lives true) 1 ∧
      TerminalCessation (lives true) ∧
      (¬ ∃ book, Truthful one some (fun _ => True) (Docket lives splitInvitations) book) ∧
      (∃ book, Truthful one some (fun _ => True) (Docket lives (fun b i => (b, i))) book) ∧
      ∀ choice : Bool, ∃ I : Setoid (Option Bool),
        (∀ b, I.r none (some b) ↔ b = choice) ∧
        ∃ book, Truthful I some (fun _ => True) (Docket lives (fun _ i => i)) book := by
  intro one
  let past : MoralHistory := {
    state := fun _ => .excluded
    initiallyExcluded := rfl
    settled := fun _ _ _ _ => rfl
    response := fun t => if t = 0 then .freelyDeclines else .unrecorded
    silentAfterCessation := by simp
    deadline := some 1
    windowClosed := by
      rintro d hd t ht
      obtain rfl := Option.some.inj hd
      simp [show t ≠ 0 by omega]
    respectsRefusal := by simp
    initialDebt := 2
    infiniteGravity := False
    acts := fun _ => none }
  have room : Room past 0 := by simp [Room, past]
  let a := appendReply past 0 room .freelyAcceptsInvitation .communion (fun _ => rfl)
  let r := appendReply past 0 room .freelyDeclines .ceased (by simp)
  let lives := fun b : Bool => if b then r else a
  have yes : EffectivePersuasion (lives false) := ⟨1, rfl, rfl, 2, by decide, rfl⟩
  have no : IrreversibleRefusalAt (lives true) 1 :=
    final_window_refusal_irreversible rfl rfl rfl
  have stops : TerminalCessation (lives true) :=
    settled_state_lasts (h := lives true) (t := 2)
      (show PersonalState.ceased ≠ .excluded by decide)
  refine ⟨past, lives, rfl, ?_, yes, no, stops, ?_,
    fully_indexed_fits one some _ lives, either_original_fits lives⟩
  · rintro (_ | _)
    · exact keeps_past past.initiallyExcluded room .freelyAcceptsInvitation .communion
        (fun _ => rfl)
    · exact keeps_past past.initiallyExcluded room .freelyDeclines .ceased (by simp)
  · intro book
    exact (one_end_criterion one some _ lives yes
      (irreversible_refusal_entails_actual_refusal no)).mp book trivial trivial rfl

/-- Invariance under exchanging the *earlier* data gives neither successor
when their bearer classes are separate. No symmetry of later choices is assumed. -/
theorem no_original_from_shared_past {S R : Type*} (I : Setoid S) (start : S) (stage : Bool → S)
    (past : Bool → R) (shared : past false = past true)
    (apart : ¬ I.r (stage false) (stage true))
    (invariant : ∀ b c, past b = past c → (I.r start (stage b) ↔ I.r start (stage c))) :
    ∀ b, ¬ I.r start (stage b) := by
  have both := separated_successors_cannot_both_persist I (p := start) apart
  have same := invariant false true shared
  rintro (_ | _) hit
  · exact both ⟨hit, same.mp hit⟩
  · exact both ⟨same.mpr hit, hit⟩

variable {W R P : Type*}

/-- The first bit indexes the two assignments above. The second names the branch.
An artifact can change without its change reaching a witness or their report. -/
def transcript (artifact : Bool → Bool → R) (access : Bool → W → Bool → Prop)
    (tell : W → R → P) (model : Bool) (w : W) (b : Bool) (p : P) : Prop :=
  access model w b ∧ tell w (artifact model b) = p

/-- A precise observational test for identifying the original, conditional on
calibrated channels and a known choice between the two models. -/
theorem original_decodable_iff (artifact : Bool → Bool → R) (access : Bool → W → Bool → Prop)
    (tell : W → R → P) :
    (∃ read : (W → Bool → P → Prop) → Bool, ∀ m, read (transcript artifact access tell m) = m) ↔
    ¬ ∀ w b, (access false w b ↔ access true w b) ∧
      (access false w b → tell w (artifact false b) = tell w (artifact true b)) := by
  classical
  let view := transcript artifact access tell
  have equal : view false = view true ↔
      ∀ w b, (access false w b ↔ access true w b) ∧
        (access false w b → tell w (artifact false b) = tell w (artifact true b)) := by
    constructor
    · intro eq w b
      have same (p) : view false w b p ↔ view true w b p :=
        iff_of_eq (congrFun (congrFun (congrFun eq w) b) p)
      exact ⟨⟨fun a => ((same _).mp ⟨a, rfl⟩).1, fun a => ((same _).mpr ⟨a, rfl⟩).1⟩,
        fun a => ((same _).mp ⟨a, rfl⟩).2.symm⟩
    · intro eq
      funext w b p
      obtain ⟨gate, msg⟩ := eq w b
      exact propext ⟨fun h => ⟨gate.mp h.1, (msg h.1).symm.trans h.2⟩,
        fun h => ⟨gate.mpr h.1, (msg (gate.mpr h.1)).trans h.2⟩⟩
  rw [← equal]
  constructor
  · rintro ⟨read, ok⟩ eq
    exact Bool.false_ne_true ((ok false).symm.trans ((congrArg read eq).trans (ok true)))
  · intro diff
    refine ⟨fun x => if x = view false then false else true, ?_⟩
    rintro (_ | _)
    · exact ite_eq_left rfl
    · exact ite_eq_right (Ne.symm diff)

end Original

end DDF.Explorations.Q08

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
