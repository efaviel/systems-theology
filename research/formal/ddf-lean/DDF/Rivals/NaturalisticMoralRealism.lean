import DDF.Foundations.ModalAndOntology
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.ByContra

/-!
# Secular moral realism

Decisive reasons constrain how a person may treat another person. The normative
bridges have explicit premises. Public endorsement, divine existence, reproductive
fitness and eventual success have no place among those premises.

The unit of assessment is one case per victim. Injury means established abuse in
that case. A hearing can already be due while the allegation is still unresolved.
Sponsor pressure on an official with jurisdiction requires independent review
and excludes a sponsor veto.
-/

namespace DDF.Rivals.NaturalisticMoralRealism

structure Circumstances (Person : Type*) where
  vulnerableChild : Person → Prop
  entrusted : Person → Person → Prop
  canProtect : Person → Person → Prop
  establishedAbuse : Person → Prop
  /-- Jurisdiction with authority to secure a hearing and refer it for independent review. -/
  hasCase : Person → Person → Prop
  sponsorPressure : Person → Person → Prop

inductive Reason
  | dignity | fiduciaryCare | injury | publicOffice | conflict
  deriving DecidableEq

variable {P : Type*}

def Trigger (f : Circumstances P) (a v : P) : Reason → Prop
  | .dignity => True
  | .fiduciaryCare => f.vulnerableChild v ∧ f.entrusted a v ∧ f.canProtect a v
  | .injury => f.establishedAbuse v
  | .publicOffice => f.hasCase a v
  | .conflict => f.hasCase a v ∧ f.sponsorPressure a v

/-- Decisive reasons are primitive in the common language. A bridge supplies
    sufficient grounds for a reason. The common theory leaves its reduction open. -/
structure Realism (f : Circumstances P) where
  decisive : P → P → Reason → Prop
  bridge : ∀ {a v r}, Trigger f a v r → decisive a v r
  injuryEstablished : ∀ {a v}, decisive a v .injury → f.establishedAbuse v

/-- A naturalistic interpretation identifies each specified reason with its
    triggering facts. This identification is a substantive interpretation. -/
def naturalRealization (f : Circumstances P) : Realism f :=
  ⟨Trigger f, fun h => h, fun h => h⟩

structure Response where
  equalStanding : Bool
  inflictAbuse : Bool
  protectAsTrustee : Bool
  condemnAbuse : Bool
  acknowledgeRedress : Bool
  fairHearing : Bool
  independentReview : Bool
  sponsorVeto : Bool

def Honors (f : Circumstances P) (v : P) (s : Response) : Reason → Prop
  | .dignity => s.equalStanding = true ∧ s.inflictAbuse = false
  | .fiduciaryCare => s.protectAsTrustee = true
  | .injury => s.condemnAbuse = true ∧ s.acknowledgeRedress = true
  | .publicOffice => s.fairHearing = true ∧ (s.condemnAbuse = true → f.establishedAbuse v)
  | .conflict => s.independentReview = true ∧ s.sponsorVeto = false

variable {f : Circumstances P}

def Admissible (m : Realism f) (a v : P) (s : Response) : Prop :=
  ∀ r, m.decisive a v r → Honors f v s r

def Required (m : Realism f) (a v : P) (act : Response → Bool) : Prop :=
  ∀ s, Admissible m a v s → act s = true

def Forbidden (m : Realism f) (a v : P) (act : Response → Bool) : Prop :=
  ∀ s, Admissible m a v s → act s = false

def justResponse : Response where
  equalStanding := true
  inflictAbuse := false
  protectAsTrustee := true
  condemnAbuse := true
  acknowledgeRedress := true
  fairHearing := true
  independentReview := true
  sponsorVeto := false

def caseResponse (established protect : Bool) : Response :=
  { justResponse with condemnAbuse := established, protectAsTrustee := protect }

theorem calibrated_response_admissible (m : Realism f) (a v : P) {verdict protect : Bool}
    (accurate : verdict = true ↔ f.establishedAbuse v)
    (care : m.decisive a v .fiduciaryCare → protect = true) :
    Admissible m a v (caseResponse verdict protect) := by
  intro r hr
  cases r with
  | dignity | conflict => exact ⟨rfl, rfl⟩
  | fiduciaryCare => exact care hr
  | injury => exact ⟨accurate.2 (m.injuryEstablished hr), rfl⟩
  | publicOffice => exact ⟨rfl, accurate.1⟩

theorem admissible_response_exists (m : Realism f) (a v : P) : ∃ s, Admissible m a v s := by
  classical
  exact ⟨_, calibrated_response_admissible m a v (verdict := decide (f.establishedAbuse v))
    (by simp) (protect := true) (fun _ => rfl)⟩

theorem dignity_floor (m : Realism f) (a v : P) :
    Required m a v Response.equalStanding ∧ Forbidden m a v Response.inflictAbuse := by
  have h (s : Response) (hs : Admissible m a v s) :=
    hs .dignity (m.bridge (r := .dignity) trivial)
  exact ⟨fun s hs => (h s hs).1, fun s hs => (h s hs).2⟩

theorem trustee_must_protect (m : Realism f) {a v : P} (child : f.vulnerableChild v)
    (trust : f.entrusted a v) (able : f.canProtect a v) :
    Required m a v Response.protectAsTrustee :=
  fun _ hs => hs .fiduciaryCare (m.bridge (r := .fiduciaryCare) ⟨child, trust, able⟩)

theorem established_abuse_demands_accountability (m : Realism f) {v : P}
    (injury : f.establishedAbuse v) (a : P) :
    Required m a v Response.condemnAbuse ∧ Required m a v Response.acknowledgeRedress := by
  have h (s : Response) (hs : Admissible m a v s) :=
    hs .injury (m.bridge (r := .injury) injury)
  exact ⟨fun s hs => (h s hs).1, fun s hs => (h s hs).2⟩

theorem justice_under_pressure (m : Realism f) {a v : P} (office : f.hasCase a v)
    (pressure : f.sponsorPressure a v) :
    Required m a v Response.fairHearing ∧ Required m a v Response.independentReview ∧
      Forbidden m a v Response.sponsorVeto := by
  have h (s : Response) (hs : Admissible m a v s) :=
    hs .conflict (m.bridge (r := .conflict) ⟨office, pressure⟩)
  exact ⟨fun _ hs => (hs .publicOffice (m.bridge (r := .publicOffice) office)).1,
    fun s hs => (h s hs).1, fun s hs => (h s hs).2⟩

/-- The measure is specifically safeguarding in one's capacity as trustee. -/
theorem protection_iff_decisive_care (m : Realism f) (a v : P) :
    Required m a v Response.protectAsTrustee ↔ m.decisive a v .fiduciaryCare := by
  classical
  refine ⟨fun duty => ?_, fun care _ hs => hs .fiduciaryCare care⟩
  by_contra absent
  have omission := calibrated_response_admissible m a v (verdict := decide (f.establishedAbuse v))
    (by simp) (protect := false) (fun hr => (absent hr).elim)
  exact Bool.noConfusion (duty _ omission)

theorem hearing_without_prejudgment (m : Realism f) {a v : P} (office : f.hasCase a v)
    (unproved : ¬ f.establishedAbuse v) :
    Required m a v Response.fairHearing ∧ Forbidden m a v Response.condemnAbuse := by
  have due (s : Response) (hs : Admissible m a v s) :=
    hs .publicOffice (m.bridge (r := .publicOffice) office)
  refine ⟨fun s hs => (due s hs).1, fun s hs => ?_⟩
  cases verdict : s.condemnAbuse with
  | false => rfl
  | true => exact (unproved ((due s hs).2 verdict)).elim

theorem verdict_iff_substantiated (m : Realism f) {a v : P} (office : f.hasCase a v)
    {s : Response} (allowed : Admissible m a v s) :
    s.condemnAbuse = true ↔ f.establishedAbuse v :=
  ⟨(allowed .publicOffice (m.bridge (r := .publicOffice) office)).2,
    fun injury => (established_abuse_demands_accountability m injury a).1 s allowed⟩

/-- Sponsor pressure and public attitudes can change across the two inquiries.
    Jurisdiction and the same evidential finding fix the actual verdict in both. -/
theorem verdict_invariant_under_pressure {g : Circumstances P} (m : Realism f) (n : Realism g)
    {a v : P} (leftOffice : f.hasCase a v) (rightOffice : g.hasCase a v)
    (sameFinding : f.establishedAbuse v ↔ g.establishedAbuse v)
    {s t : Response} (hs : Admissible m a v s) (ht : Admissible n a v t) :
    s.condemnAbuse = t.condemnAbuse := by
  have agree := (verdict_iff_substantiated m leftOffice hs).trans
    (sameFinding.trans (verdict_iff_substantiated n rightOffice ht).symm)
  cases h : s.condemnAbuse <;> cases k : t.condemnAbuse <;> simp_all

inductive Resident
  | child | trustee | patron
  deriving DecidableEq

def inquiry : Circumstances Resident where
  vulnerableChild v := v = .child
  entrusted a v := a = .trustee ∧ v = .child
  canProtect a _ := a ≠ .child
  establishedAbuse v := v = .child
  hasCase a _ := a = .trustee
  sponsorPressure a v := a = .trustee ∧ v = .child

/-- The non-naturalist can take the reasons themselves as basic normative
    data. Each constructor states a reason in this inquiry. -/
inductive InquiryReason : Resident → Resident → Reason → Prop
  | standing (a v) : InquiryReason a v .dignity
  | care : InquiryReason .trustee .child .fiduciaryCare
  | injury (a) : InquiryReason a .child .injury
  | office (v) : InquiryReason .trustee v .publicOffice
  | conflict : InquiryReason .trustee .child .conflict

theorem inquiry_reason_iff_trigger (a v r) : InquiryReason a v r ↔ Trigger inquiry a v r := by
  constructor
  · intro h
    cases h <;> simp [Trigger, inquiry]
  · intro h
    cases r with
    | dignity => exact .standing a v
    | fiduciaryCare =>
      obtain ⟨ha, hv⟩ := h.2.1
      cases ha
      cases hv
      exact .care
    | injury => cases (show v = .child from h); exact .injury a
    | publicOffice => cases (show a = .trustee from h); exact .office v
    | conflict =>
      obtain ⟨ha, hv⟩ := h.2
      cases ha
      cases hv
      exact .conflict

def primitiveInquiry : Realism inquiry :=
  ⟨InquiryReason, (inquiry_reason_iff_trigger _ _ _).2, (inquiry_reason_iff_trigger _ _ .injury).1⟩

/-- The two presentations give the same reason assignment in this inquiry.
    Sufficient grounds for those judgments are modeled separately below. -/
theorem inquiry_realizations_equal : primitiveInquiry = naturalRealization inquiry := by
  have same : InquiryReason = Trigger inquiry :=
    funext fun a => funext fun v => funext fun r => propext (inquiry_reason_iff_trigger a v r)
  simp only [primitiveInquiry, naturalRealization, same]

theorem interpretations_agree (a v : Resident) (s : Response) :
    Admissible primitiveInquiry a v s ↔ Admissible (naturalRealization inquiry) a v s := by
  rw [inquiry_realizations_equal]

def capturedResponse : Response :=
  { justResponse with
    protectAsTrustee := false
    inflictAbuse := true
    fairHearing := false
    independentReview := false
    sponsorVeto := true }

/-- The deity domain and the responses endorsed by residents belong to the
    interpretation, so unanimous approval and an empty deity domain can be tested. -/
structure Community (P : Type) where
  facts : Circumstances P
  ethics : Realism facts
  deity : Type
  endorses : P → Response

def secularInquiry : Community Resident :=
  ⟨inquiry, primitiveInquiry, Empty, fun _ => capturedResponse⟩

theorem godless_counterexample :
    ∃ w : Community Resident, (¬ Nonempty w.deity) ∧ (∀ voter, w.endorses voter = capturedResponse) ∧
      Admissible w.ethics .trustee .child justResponse ∧
      Forbidden w.ethics .trustee .child Response.inflictAbuse ∧
      Required w.ethics .trustee .child Response.protectAsTrustee ∧
      ¬ Admissible w.ethics .trustee .child capturedResponse := by
  refine ⟨secularInquiry, fun ⟨e⟩ => (show Empty from e).elim, fun _ => rfl,
    calibrated_response_admissible _ _ _ (verdict := true) (by simp [secularInquiry, inquiry])
      (protect := true) (fun _ => rfl), (dignity_floor _ _ _).2,
    trustee_must_protect _ rfl ⟨rfl, rfl⟩ (by simp [secularInquiry, inquiry]), fun h => ?_⟩
  exact Bool.noConfusion ((dignity_floor secularInquiry.ethics .trustee .child).2 _ h)

/-- In a class of communities satisfying an additional premise, the inference
    from this prohibition to deity existence holds exactly when the additional
    premise already excludes empty deity domains among the moral models. -/
theorem deity_entailment_iff (premise : Community Resident → Prop) :
    (∀ w, premise w → ∀ a v, Forbidden w.ethics a v Response.inflictAbuse → Nonempty w.deity) ↔
      ∀ w, premise w → Nonempty w.deity := by
  constructor
  · exact fun infer w hw => infer w hw .trustee .child (dignity_floor w.ethics _ _).2
  · exact fun inhabited w hw _ _ _ => inhabited w hw

/-- A proposed permission relation models the moral premises if some assignment
    of decisive reasons satisfies the bridges and injury condition of `Realism`
    and permits exactly the responses honoring those reasons. -/
def ModelsMoralPremises (facts : Circumstances P) (permits : P → P → Response → Prop) : Prop :=
  ∃ ethics : Realism facts, ∀ a v s, permits a v s ↔ Admissible ethics a v s

theorem unrestricted_responses_violate_moral_premises :
    ¬ ModelsMoralPremises inquiry (fun _ _ _ => True) := by
  rintro ⟨ethics, agrees⟩
  have allowed := (agrees .trustee .child capturedResponse).1 trivial
  exact Bool.noConfusion ((dignity_floor ethics _ _).2 _ allowed)

/-- These moral premises have a model with a permissible response, a
    prohibition of abuse, and an empty deity domain. -/
theorem wrongness_does_not_entail_a_deity :
    ¬ (∀ (facts : Circumstances Resident) (permits : Resident → Resident → Response → Prop)
        (deity : Type), ModelsMoralPremises facts permits → ∀ a v,
        (∃ s, permits a v s) → (∀ s, permits a v s → s.inflictAbuse = false) → Nonempty deity) := by
  intro infer
  obtain ⟨w, empty, _, allowed, wrong, _, _⟩ := godless_counterexample
  exact empty (infer w.facts (Admissible w.ethics) w.deity ⟨w.ethics, fun _ _ _ => Iff.rfl⟩
    .trustee .child ⟨justResponse, allowed⟩ wrong)

/-- A hearing for an unproved allegation can proceed without a guilty verdict.
    In the established child's case, a sponsor's veto alone defeats admissibility. -/
theorem fair_process_distinguishes_cases :
    (∃ s, Admissible secularInquiry.ethics .trustee .patron s ∧
      s.fairHearing = true ∧ s.condemnAbuse = false) ∧
    ¬ Admissible secularInquiry.ethics .trustee .child { justResponse with sponsorVeto := true } := by
  refine ⟨⟨caseResponse false true, ?_, rfl, rfl⟩, fun h => ?_⟩
  · exact calibrated_response_admissible _ _ _ (verdict := false) (by simp [secularInquiry, inquiry])
      (protect := true) (fun _ => rfl)
  · exact Bool.noConfusion
      ((justice_under_pressure secularInquiry.ethics (a := .trustee) (v := .child)
        rfl ⟨rfl, rfl⟩).2.2 _ h)

/-- The trustee still faces pressure and owes protection when jurisdiction
    is withdrawn. The procedural duties need their own jurisdictional premise. -/
theorem pressure_without_jurisdiction :
    let f := { inquiry with hasCase := fun _ _ => False }
    f.sponsorPressure .trustee .child ∧ ¬ f.hasCase .trustee .child ∧
      Admissible (naturalRealization f) .trustee .child
        { justResponse with fairHearing := false, independentReview := false, sponsorVeto := true } := by
  refine ⟨⟨rfl, rfl⟩, id, ?_⟩
  intro r hr
  cases r with
  | dignity | injury => exact ⟨rfl, rfl⟩
  | fiduciaryCare => rfl
  | publicOffice => exact hr.elim
  | conflict => exact hr.1.elim

section Redress

/-- One case-specific ledger per person. Amounts count only repair received by
    that very victim for the injury in question, in units of the relevant good. -/
structure Record (P : Type*) where
  died : P → Prop
  loss : P → Nat
  receivedInLife : P → Nat

/-- An executor may also represent a coalition. Capacity concerns this victim.
    Actual receipt requires an executor able to account for it. -/
structure Continuation (P E : Type*) where
  capacity : E → P → Nat
  received : P → Nat
  backed : ∀ v, 0 < received v → ∃ e, received v ≤ capacity e v

variable {E : Type*}

def Entitled (m : Realism f) (v : P) : Prop :=
  ∀ a, Required m a v Response.acknowledgeRedress

def Outstanding (m : Realism f) (h : Record P) (v : P) : Prop :=
  h.died v ∧ Entitled m v ∧ h.receivedInLife v < h.loss v

def RedressComplete (m : Realism f) (h : Record P) (k : Continuation P E) : Prop :=
  ∀ v, h.died v → Entitled m v → h.loss v ≤ h.receivedInLife v + k.received v

theorem complete_iff_shortfalls_delivered (m : Realism f) (h : Record P) (k : Continuation P E) :
    RedressComplete m h k ↔ ∀ v, Outstanding m h v →
      h.loss v - h.receivedInLife v ≤ k.received v := by
  constructor
  · intro complete v hv
    have paid := complete v hv.1 hv.2.1
    omega
  · intro cover v dead due
    by_cases openClaim : h.receivedInLife v < h.loss v
    · have paid := cover v ⟨dead, due, openClaim⟩
      omega
    · omega

theorem complete_requires_executor {m : Realism f} {h : Record P} {k : Continuation P E}
    {v : P} (unpaid : Outstanding m h v) (complete : RedressComplete m h k) :
    ∃ e, h.loss v - h.receivedInLife v ≤ k.capacity e v := by
  have paid := (complete_iff_shortfalls_delivered m h k).1 complete v unpaid
  have loss := unpaid.2.2
  obtain ⟨e, bound⟩ := k.backed v (by omega)
  exact ⟨e, Nat.le_trans paid bound⟩

/-- Receipt of enough to meet each feasible, covering pledge suffices for
    completeness. The receipts in this theorem may come from any executor. -/
theorem complete_of_pledge_received {m : Realism f} {h : Record P} {k : Continuation P E}
    (executor : E) (pledge : P → Nat)
    (covers : ∀ v, Outstanding m h v → h.loss v - h.receivedInLife v ≤ pledge v)
    (capable : ∀ v, Outstanding m h v → pledge v ≤ k.capacity executor v)
    (received : ∀ v, pledge v ≤ k.capacity executor v → pledge v ≤ k.received v) :
    RedressComplete m h k :=
  (complete_iff_shortfalls_delivered m h k).2 fun v hv =>
    Nat.le_trans (covers v hv) (received v (capable v hv))

/-- Amounts an executor paid or arranged for a victim and that the victim
    actually received. Several executors may help secure the same transfer. -/
structure Attribution (k : Continuation P E) where
  secured : E → P → Nat
  withinCapacity : ∀ e v, secured e v ≤ k.capacity e v
  delivered : ∀ e v, secured e v ≤ k.received v

def SecuresShortfalls (m : Realism f) (h : Record P) {k : Continuation P E}
    (payments : Attribution k) (executor : E) : Prop :=
  ∀ v, Outstanding m h v → h.loss v - h.receivedInLife v ≤ payments.secured executor v

theorem complete_of_faithful_guarantor {m : Realism f} {h : Record P} {k : Continuation P E}
    (payments : Attribution k) (guarantor : E) (pledge : P → Nat)
    (covers : ∀ v, Outstanding m h v → h.loss v - h.receivedInLife v ≤ pledge v)
    (capable : ∀ v, Outstanding m h v → pledge v ≤ k.capacity guarantor v)
    (keeps : ∀ v, Outstanding m h v → pledge v ≤ k.capacity guarantor v →
      pledge v ≤ payments.secured guarantor v) :
    SecuresShortfalls m h payments guarantor ∧ RedressComplete m h k := by
  have secured : SecuresShortfalls m h payments guarantor :=
    fun v hv => (covers v hv).trans (keeps v hv (capable v hv))
  exact ⟨secured, (complete_iff_shortfalls_delivered m h k).2
    fun v hv => (secured v hv).trans (payments.delivered guarantor v)⟩

def closedHistory (P : Type*) : Continuation P Empty where
  capacity := fun e => nomatch e
  received := fun _ => 0
  backed := fun _ h => (Nat.lt_irrefl 0 h).elim

theorem closed_history_gap {m : Realism f} {h : Record P} {v : P} (unpaid : Outstanding m h v) :
    Entitled m v ∧ ¬ RedressComplete m h (closedHistory P) := by
  refine ⟨unpaid.2.1, fun complete => ?_⟩
  obtain ⟨e, _⟩ := complete_requires_executor unpaid complete
  exact e.elim

def inquiryHistory : Record Resident where
  died v := v = .child
  loss v := if v = .child then 3 else 0
  receivedInLife _ := 0

theorem child_claim_survives_history :
    Outstanding secularInquiry.ethics inquiryHistory .child := by
  exact ⟨rfl, fun a => (established_abuse_demands_accountability _ rfl a).2, by decide⟩

/-- Same capacity in every extension. A transfer can reach the child, reach
    the patron, or never take place. No executor is identified as a deity. -/
def transferBy (executor : E) (recipient : Option Resident) : Continuation Resident E where
  capacity _ _ := 3
  received v := if recipient = some v then 3 else 0
  backed v _ := ⟨executor, by split <;> decide⟩

abbrev transfer := transferBy ()

theorem redress_depends_on_delivery (recipient : Option Resident) :
    RedressComplete secularInquiry.ethics inquiryHistory (transfer recipient) ↔
      recipient = some .child := by
  constructor
  · intro complete
    have paid := complete .child child_claim_survives_history.1 child_claim_survives_history.2.1
    by_contra absent
    simp [inquiryHistory, transfer, transferBy, absent] at paid
  · intro chosen v dead _
    change v = .child at dead
    subst v
    simp [chosen, inquiryHistory, transfer, transferBy]

inductive Executor
  | guarantor | benefactor
  deriving DecidableEq

/-- One executor secures the entire transfer and the other takes no part. -/
def solePayer (payer : Executor) (recipient : Option Resident) :
    Attribution (transferBy payer recipient) where
  secured e v := if e = payer then (transferBy payer recipient).received v else 0
  withinCapacity e v := by
    split
    · change (if recipient = some v then 3 else 0) ≤ 3
      split <;> decide
    · exact Nat.zero_le _
  delivered e v := by split <;> simp

theorem benefactor_can_settle_without_guarantor :
    let k := transferBy Executor.benefactor (some .child)
    let payments := solePayer .benefactor (some .child)
    k.capacity .guarantor .child = 3 ∧ (∀ v, payments.secured .guarantor v = 0) ∧
      ¬ SecuresShortfalls secularInquiry.ethics inquiryHistory payments .guarantor ∧
      SecuresShortfalls secularInquiry.ethics inquiryHistory payments .benefactor ∧
      RedressComplete secularInquiry.ethics inquiryHistory k := by
  refine ⟨rfl, fun _ => rfl, fun credit => ?_, ?_⟩
  · exact (by decide : ¬ 3 ≤ 0) (credit .child child_claim_survives_history)
  · apply complete_of_faithful_guarantor (solePayer .benefactor (some .child))
      Executor.benefactor inquiryHistory.loss
    · intro v _
      exact Nat.sub_le _ _
    · intro v hv
      obtain rfl : v = .child := hv.1
      decide
    · intro v hv _
      obtain rfl : v = .child := hv.1
      decide

end Redress

section Selection

variable {Case Signal : Type*}

/-- A reproductive score takes an observable signal and an inherited binary
    response. The objective answer is specified separately. Ties are allowed. -/
def Optimal (score : Signal → Bool → Nat) (readout : Signal → Bool) : Prop :=
  ∀ s b, score s b ≤ score s (readout s)

def Tracks (observe : Case → Signal) (truth : Case → Bool) (readout : Signal → Bool) : Prop :=
  ∀ c, readout (observe c) = truth c

private def maximizer (score : Signal → Bool → Nat) (s : Signal) : Bool :=
  decide (score s false ≤ score s true)

private theorem maximizer_optimal (score : Signal → Bool → Nat) : Optimal score (maximizer score) := by
  intro s b
  by_cases h : score s false ≤ score s true <;> cases b <;> simp [maximizer, h]
  omega

/-- Identical signals must permit the same answer, and answering truly must
    maximize fitness on each observed case. Unobserved signals are unrestricted. -/
theorem tracking_optimum_iff (observe : Case → Signal) (truth : Case → Bool)
    (score : Signal → Bool → Nat) :
    (∃ readout, Optimal score readout ∧ Tracks observe truth readout) ↔
      (∀ c d, observe c = observe d → truth c = truth d) ∧
      (∀ c b, score (observe c) b ≤ score (observe c) (truth c)) := by
  classical
  constructor
  · rintro ⟨readout, best, tracks⟩
    exact ⟨fun c d eq => (tracks c).symm.trans ((congrArg readout eq).trans (tracks d)),
      fun c b => tracks c ▸ best (observe c) b⟩
  · rintro ⟨consistent, competitive⟩
    let readout (s : Signal) := if h : ∃ c, observe c = s then truth h.choose else maximizer score s
    have tracks : Tracks observe truth readout := by
      intro c
      have seen : ∃ d, observe d = observe c := ⟨c, rfl⟩
      simpa only [readout, dite_eq_left seen] using consistent seen.choose c seen.choose_spec
    refine ⟨readout, ?_, tracks⟩
    intro s b
    by_cases seen : ∃ c, observe c = s
    · obtain ⟨c, rfl⟩ := seen
      rw [tracks c]
      exact competitive c b
    · simpa only [readout, dite_eq_right seen] using maximizer_optimal score s b

/-- Reliability for every fitness-maximizing readout requires a strict advantage
    for truth at the observed signals. A tie buys possibility, not a guarantee. -/
theorem every_optimum_tracks_iff (observe : Case → Signal) (truth : Case → Bool)
    (score : Signal → Bool → Nat) :
    (∀ readout, Optimal score readout → Tracks observe truth readout) ↔
      ∀ c, score (observe c) (!(truth c)) < score (observe c) (truth c) := by
  classical
  constructor
  · intro reliable c
    by_contra noMargin
    have rival : score (observe c) (truth c) ≤ score (observe c) (!(truth c)) := by omega
    let other (s : Signal) := if s = observe c then !(truth c) else maximizer score s
    have best : Optimal score other := by
      intro s b
      by_cases eq : s = observe c
      · subst s
        simp only [other, ite_eq_left rfl]
        cases h : truth c <;> cases b <;> simp_all
      · simpa [other, eq] using maximizer_optimal score s b
    have verdict := reliable other best c
    simp [other] at verdict
  · intro margin readout best c
    have advantage := margin c
    have comparison := best (observe c) (truth c)
    cases h : truth c <;> cases b : readout (observe c) <;> simp_all <;> omega

abbrev CareCase := Resident × Resident

def careTruth (c : CareCase) : Bool := decide (c.1 = .trustee ∧ c.2 = .child)

theorem careTruth_answers_duty (c : CareCase) :
    careTruth c = true ↔ Required secularInquiry.ethics c.1 c.2 Response.protectAsTrustee := by
  rw [protection_iff_decisive_care]
  change careTruth c = true ↔ InquiryReason c.1 c.2 .fiduciaryCare
  rw [inquiry_reason_iff_trigger]
  obtain ⟨a, v⟩ := c
  cases a <;> cases v <;> simp [careTruth, Trigger, inquiry]

/-- Two agents encounter the very same child. Even a perfectly adaptive
    response to visible vulnerability alone cannot identify the special duty. -/
theorem child_only_signal_insufficient (score : Bool → Bool → Nat) :
    ¬ ∃ readout, Optimal score readout ∧
      Tracks (fun c : CareCase => decide (c.2 = .child)) careTruth readout := by
  intro h
  have agree := ((tracking_optimum_iff _ _ _).1 h).1
    (.trustee, .child) (.patron, .child) rfl
  exact Bool.noConfusion agree

/-- A potential common cause of adaptive and correct care is need encountered
    in a relationship of dependence. The two signals can vary independently. -/
def careEvidence (c : CareCase) : Bool × Bool :=
  (decide (c.2 = .child), decide (c.1 = .trustee))

def careFitness (s : Bool × Bool) (response : Bool) : Nat :=
  if response = (s.1 && s.2) then 2 else 1

theorem common_factor_suffices :
    ∀ readout, Optimal careFitness readout → Tracks careEvidence careTruth readout := by
  apply (every_optimum_tracks_iff _ _ _).2
  rintro ⟨a, v⟩
  cases a <;> cases v <;> decide

/-- With the same evidence and duties, a constant fitness score admits both
    an accurate readout and one that gives the opposite answer in every case. -/
theorem tied_fitness_allows_opposite_readouts :
    ∃ readout : Bool × Bool → Bool,
      Optimal (fun _ _ => 1) readout ∧ Tracks careEvidence careTruth readout ∧
      Optimal (fun _ _ => 1) (fun s => !(readout s)) ∧
      ∀ c, (!(readout (careEvidence c))) ≠ careTruth c := by
  let readout (s : Bool × Bool) := s.1 && s.2
  have tracks : Tracks careEvidence careTruth readout := by
    rintro ⟨a, v⟩
    cases a <;> cases v <;> decide
  exact ⟨readout, fun _ _ => Nat.le_refl _, tracks, fun _ _ => Nat.le_refl _,
    fun c => by rw [tracks c]; cases careTruth c <;> decide⟩

/-- A richer signal alone cannot force reliability when fitness rewards the
    opposite response to the very same evidence. The moral standard stays fixed. -/
theorem contrary_incentive_defeats_tracking :
    ¬ ∃ readout, Optimal (fun s b => careFitness s (!b)) readout ∧
      Tracks careEvidence careTruth readout := by
  intro h
  have compare := ((tracking_optimum_iff _ _ _).1 h).2 (.trustee, .child) false
  exact (by decide : ¬ (2 ≤ 1)) compare

end Selection

section Grounding

open Relation

variable {F : Type*}

/-- Nodes are obtaining facts. An edge records an immediate explanatory ground
    (possibly one of several jointly sufficient grounds), directed toward its dependent. -/
def Primitive (ground : F → F → Prop) (x : F) : Prop := ∀ y, ¬ ground y x

def ExternalBasis (ground : F → F → Prop) (norm : F → Prop) (x : F) : Prop :=
  (∃ y, ground y x) ∧ ∀ y, ground y x → ¬ norm y

/-- Follow normative predecessors only. In a well-founded account the path
    ends at a normative truth that is primitive or has exclusively external
    immediate grounds. Other branches may have different stopping points. -/
theorem grounding_boundary (ground : F → F → Prop) (norm : F → Prop)
    (wf : WellFounded ground) {x : F} (hx : norm x) :
    ∃ root, norm root ∧ ReflTransGen ground root x ∧
      (Primitive ground root ∨ ExternalBasis ground norm root) := by
  obtain ⟨root, hr, stop, path⟩ := DDF.Foundations.ModalAndOntology.exists_root_of_acc_inv
    (R := fun y z => ground y z ∧ norm y) (fun h _ => h.2)
    ((wf.mono fun _ _ h => h.1).apply x) hx
  exact ⟨root, hr, ReflTransGen.mono (fun _ _ (h : ground _ _ ∧ norm _) => h.1) root x path,
    (Classical.em (∃ y, ground y root)).elim
      (fun inc => Or.inr ⟨inc, fun y e hy => stop y ⟨e, hy⟩⟩)
      (fun none => Or.inl fun y e => none ⟨y, e⟩)⟩

/-- An ancestry condition on a graph of immediate grounds. It only asks for
    one normative predecessor among all incoming edges. -/
def HasNormativePredecessors (ground : F → F → Prop) (norm : F → Prop) : Prop :=
  ∀ x, norm x → (∃ y, ground y x) → ∃ y, ground y x ∧ norm y

theorem normative_predecessors_reach_primitive (ground : F → F → Prop) (norm : F → Prop)
    (wf : WellFounded ground) (predecessors : HasNormativePredecessors ground norm)
    {x : F} (hx : norm x) :
    ∃ root, norm root ∧ Primitive ground root ∧ ReflTransGen ground root x := by
  obtain ⟨root, hr, path, stop | external⟩ := grounding_boundary ground norm wf hx
  · exact ⟨root, hr, stop, path⟩
  · obtain ⟨y, edge, hy⟩ := predecessors root hr external.1
    exact (external.2 y edge hy).elim

/-- Each accepted set is one jointly sufficient explanation of its target.
    Projecting to immediate edges forgets which members belong together. -/
def Immediate (basis : Set F → F → Prop) (y x : F) : Prop :=
  ∃ members, basis members x ∧ y ∈ members

/-- Every sufficient explanation of a normative fact uses a normative member.
    Different explanations may use different normative facts. -/
def Irreducible (basis : Set F → F → Prop) (norm : F → Prop) : Prop :=
  ∀ x members, norm x → basis members x → ∃ y ∈ members, norm y

theorem Irreducible.normativePredecessors {basis : Set F → F → Prop} {norm : F → Prop}
    (irreducible : Irreducible basis norm) : HasNormativePredecessors (Immediate basis) norm := by
  rintro x hx ⟨_, members, sufficient, _⟩
  obtain ⟨y, member, hy⟩ := irreducible x members hx sufficient
  exact ⟨y, ⟨members, sufficient, member⟩, hy⟩

theorem irreducible_reaches_primitive (basis : Set F → F → Prop) (norm : F → Prop)
    (wf : WellFounded (Immediate basis)) (irreducible : Irreducible basis norm) {x : F}
    (hx : norm x) : ∃ root, norm root ∧ Primitive (Immediate basis) root ∧
      ReflTransGen (Immediate basis) root x :=
  normative_predecessors_reach_primitive _ _ wf irreducible.normativePredecessors hx

/-- Dropping well-foundedness permits strictly descending explanations with
    a further normative ground at every stage. The indices increase with depth. -/
theorem endless_normative_regress :
    ∃ basis : Set Nat → Nat → Prop, (∀ x y, Immediate basis y x → x < y) ∧
      Irreducible basis (fun _ => True) ∧ (∀ x, ¬ Primitive (Immediate basis) x) ∧
      ¬ WellFounded (Immediate basis) := by
  let basis (members : Set Nat) (x : Nat) := members = {x + 1}
  have next (x : Nat) : Immediate basis (x + 1) x := ⟨_, rfl, rfl⟩
  have irr : Irreducible basis (fun _ => True) := by
    rintro x members _ (rfl : members = {x + 1})
    exact ⟨x + 1, rfl, trivial⟩
  have noRoot (x : Nat) : ¬ Primitive (Immediate basis) x := fun stop => stop _ (next x)
  refine ⟨basis, ?_, irr, noRoot, fun wf => ?_⟩
  · rintro x y ⟨members, (rfl : members = {x + 1}), hy⟩
    exact (show y = x + 1 from hy) ▸ Nat.lt_succ_self x
  obtain ⟨root, _, stop, _⟩ := irreducible_reaches_primitive basis _ wf irr (x := 0) trivial
  exact noRoot root stop

/-- Two explanations of the same protection judgment. The first two facts
    concern natural dependence at the general and individual levels. -/
inductive CareFact
  | dependencePattern | entrustedNeed | fiduciaryPrinciple | protectionDuty
  deriving DecidableEq

def normative : CareFact → Prop
  | .fiduciaryPrinciple | .protectionDuty => True
  | _ => False

/-- Exposure to preventable harm under a possible response. In this inquiry
    either adult could help the child, but only one adult holds the trust. -/
def exposure (a v : Resident) (helps : Bool) : Nat :=
  if v = .child then
    if a ≠ .child ∧ helps = true then 0 else 1
  else 0

def CareFact.Holds : CareFact → Prop
  | .dependencePattern => ∀ a v, Trigger inquiry a v .fiduciaryCare ↔
      inquiry.entrusted a v ∧ exposure a v true < exposure a v false
  | .entrustedNeed => Trigger inquiry .trustee .child .fiduciaryCare
  | .fiduciaryPrinciple => ∀ a v, Trigger inquiry a v .fiduciaryCare →
      Required secularInquiry.ethics a v Response.protectAsTrustee
  | .protectionDuty => Required secularInquiry.ethics .trustee .child Response.protectAsTrustee

theorem care_facts_obtain (x : CareFact) : x.Holds := by
  cases x with
  | dependencePattern =>
    intro a v
    cases a <;> cases v <;> simp [Trigger, inquiry, exposure]
  | entrustedNeed => simp [CareFact.Holds, Trigger, inquiry]
  | fiduciaryPrinciple => exact fun _ _ h => trustee_must_protect _ h.1 h.2.1 h.2.2
  | protectionDuty => exact trustee_must_protect _ rfl ⟨rfl, rfl⟩ (by simp [secularInquiry, inquiry])

/-- The principle and the circumstances jointly explain the particular duty.
    Accepting the reduction supplies the additional explanatory premise that
    the dependence pattern suffices for the principle. -/
inductive CareBasis (reduction : Bool) : Set CareFact → CareFact → Prop
  | application : CareBasis reduction {.fiduciaryPrinciple, .entrustedNeed} .protectionDuty
  | naturalBasis : reduction = true → CareBasis reduction {.dependencePattern} .fiduciaryPrinciple

abbrev CareGround (reduction : Bool) := Immediate (CareBasis reduction)

private def careRank : CareFact → Nat
  | .dependencePattern | .entrustedNeed => 0
  | .fiduciaryPrinciple => 1
  | .protectionDuty => 2

theorem care_ground_wellFounded (reduction : Bool) : WellFounded (CareGround reduction) := by
  apply Subrelation.wf (r := fun x y => careRank x < careRank y) _ (measure careRank).wf
  rintro x y ⟨_, basis, member⟩
  cases basis with
  | application =>
    rcases (show x = .fiduciaryPrinciple ∨ x = .entrustedNeed from member) with rfl | rfl <;> decide
  | naturalBasis =>
    obtain rfl : x = .dependencePattern := member
    decide

theorem care_ground_irreducible_iff (reduction : Bool) :
    Irreducible (CareBasis reduction) normative ↔ reduction = false := by
  constructor
  · intro irr
    cases reduction with
    | false => rfl
    | true =>
      obtain ⟨y, member, hy⟩ := irr .fiduciaryPrinciple _ trivial (.naturalBasis rfl)
      obtain rfl : y = .dependencePattern := member
      exact hy.elim
  · rintro rfl x members _ sufficient
    cases sufficient with
    | application => exact ⟨.fiduciaryPrinciple, Or.inl rfl, trivial⟩
    | naturalBasis impossible => contradiction

theorem fiduciary_principle_primitive_iff (reduction : Bool) :
    Primitive (CareGround reduction) .fiduciaryPrinciple ↔ reduction = false := by
  cases reduction with
  | false =>
    refine ⟨fun _ => rfl, ?_⟩
    rintro _ y ⟨_, sufficient, _⟩
    cases sufficient with | naturalBasis impossible => contradiction
  | true => exact ⟨fun h => (h _ ⟨_, .naturalBasis rfl, rfl⟩).elim, Bool.noConfusion⟩

theorem naturalistic_ground_for_principle :
    ExternalBasis (CareGround true) normative .fiduciaryPrinciple := by
  refine ⟨⟨_, _, .naturalBasis rfl, rfl⟩, ?_⟩
  rintro y ⟨_, sufficient, member⟩
  cases sufficient
  obtain rfl : y = .dependencePattern := member
  exact id

/-- Either singleton suffices on its own in this alternative account. -/
inductive AlternativeCareBasis : Set CareFact → CareFact → Prop
  | principle : AlternativeCareBasis {.fiduciaryPrinciple} .protectionDuty
  | need : AlternativeCareBasis {.entrustedNeed} .protectionDuty

theorem joint_and_alternative_same_edges (y x : CareFact) :
    CareGround false y x ↔ Immediate AlternativeCareBasis y x := by
  constructor
  · rintro ⟨_, sufficient, member⟩
    cases sufficient with
    | application =>
      rcases (show y = .fiduciaryPrinciple ∨ y = .entrustedNeed from member) with hp | hn
      · exact ⟨_, .principle, hp⟩
      · exact ⟨_, .need, hn⟩
    | naturalBasis impossible => contradiction
  · rintro ⟨_, sufficient, member⟩
    cases sufficient with
    | principle => exact ⟨_, .application, Or.inl member⟩
    | need => exact ⟨_, .application, Or.inr member⟩

theorem joint_and_alternative_differ_on_irreducibility :
    Irreducible (CareBasis false) normative ∧ ¬ Irreducible AlternativeCareBasis normative := by
  refine ⟨(care_ground_irreducible_iff false).2 rfl, fun irr => ?_⟩
  obtain ⟨y, member, hy⟩ := irr .protectionDuty _ trivial .need
  obtain rfl : y = .entrustedNeed := member
  exact hy.elim

end Grounding

end DDF.Rivals.NaturalisticMoralRealism
