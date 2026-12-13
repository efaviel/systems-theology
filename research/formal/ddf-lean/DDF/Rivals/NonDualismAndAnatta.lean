import DDF.Foundations.ModalAndOntology
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-dual awareness, dependent origination, and personal claims

Anattā is modeled by conditioned events and practices. Advaita is modeled by
many empirical perspectives presenting one ultimate awareness. The process
model has no awareness-unity premise. Conventional subjects, injuries and
addresses remain available in both interpretations. The comparison asks which
judgments can be recovered after particular distinctions have been forgotten.
-/

namespace DDF.Rivals.NonDualismAndAnatta

noncomputable section

/-! ## Conditioned experience and material renewal -/

namespace Process

/-- Two observations of one aggregate. Material tokens have positions on a
conveyor, and the current body occupies one unit of that conveyor. -/
@[ext] structure Aggregate where
  front : ℝ
  feeling : ℝ

def Aggregate.body (s : Aggregate) : Set ℝ := Set.Ico s.front (s.front + 1)

/-- For a constant environmental cue, the present bodily and affective
conditions jointly determine the rate of renewal. Forward episodes use
nonnegative elapsed time. Negative times extend the same curve. -/
def evolve (s : Aggregate) (cue elapsed : ℝ) : Aggregate :=
  let change := elapsed * (s.feeling - s.front + cue)
  ⟨s.front + change, s.feeling + change⟩

/-- A later stage can serve as the entire initial condition for the next
interval. Composing intervals needs no extra carrier. -/
theorem evolve_add (s : Aggregate) (cue t u : ℝ) :
    evolve (evolve s cue t) cue u = evolve s cue (t + u) := by
  ext <;> dsimp [evolve] <;> ring

/-- Holding the cue fixed, changing the body alone changes the next feeling,
and changing the feeling alone changes the next body. The cue also matters
with the entire preceding aggregate fixed. -/
theorem joint_conditioning :
    (evolve ⟨0, 0⟩ 1 1).feeling ≠ (evolve ⟨1, 0⟩ 1 1).feeling ∧
    (evolve ⟨0, 0⟩ 1 1).front ≠ (evolve ⟨0, 1⟩ 1 1).front ∧
    (evolve ⟨0, 0⟩ 0 1).feeling ≠ (evolve ⟨0, 0⟩ 1 1).feeling := by
  norm_num [evolve]

/-- Separate laws using only the previous value of their own aspect cannot
reproduce this joint law, even for one fixed cue and one unit of time. -/
theorem no_separate_update :
    (¬ ∃ f : ℝ → ℝ, ∀ s : Aggregate, (evolve s 1 1).feeling = f s.feeling) ∧
    (¬ ∃ g : ℝ → ℝ, ∀ s : Aggregate, (evolve s 1 1).front = g s.front) := by
  constructor
  · rintro ⟨f, fits⟩
    exact joint_conditioning.1 ((fits ⟨0, 0⟩).trans (fits ⟨1, 0⟩).symm)
  · rintro ⟨g, fits⟩
    exact joint_conditioning.2.1 ((fits ⟨0, 0⟩).trans (fits ⟨0, 1⟩).symm)

/-- An entire history can be generated from the seed and successive cues. -/
def stream (seed : Aggregate) (cue : ℕ → ℝ) : ℕ → Aggregate
  | 0 => seed
  | n + 1 => evolve (stream seed cue n) (cue n) 1

theorem stream_unique (seed : Aggregate) (cue : ℕ → ℝ) (history : ℕ → Aggregate)
    (starts : history 0 = seed)
    (continues : ∀ n, history (n + 1) = evolve (history n) (cue n) 1) :
    history = stream seed cue := by
  funext n
  induction n with
  | zero => exact starts
  | succ n ih => rw [continues, ih, stream]

/-- A driven history with continuous psychological change and gradual renewal. -/
def flowing (t : ℝ) : Aggregate := evolve ⟨0, 0⟩ 1 t

private theorem flowing_at (t : ℝ) : flowing t = ⟨t, t⟩ := by
  simp [flowing, evolve]

theorem flowing_continues (t u : ℝ) : evolve (flowing t) 1 u = flowing (t + u) :=
  evolve_add _ _ _ _

theorem flux_and_turnover :
    Continuous (fun t => (flowing t).feeling) ∧ StrictMono (fun t => (flowing t).feeling) ∧
    (∀ t, ((flowing t).body).Nonempty) ∧
    (∀ t u, t ≤ u → (((flowing t).body ∩ (flowing u).body).Nonempty ↔ u < t + 1)) := by
  simp only [flowing_at, Aggregate.body]
  refine ⟨continuous_id, strictMono_id, fun t => ⟨t, le_rfl, by linarith⟩, ?_⟩
  intro t u htu
  constructor
  · rintro ⟨x, ⟨_, hxt⟩, hux, _⟩
    exact lt_of_le_of_lt hux hxt
  · intro overlap
    exact ⟨u, ⟨htu, overlap⟩, le_rfl, by linarith⟩

/-- A component proposed as a permanent physical self fails even on the
forward portion of this causally continuous history. -/
theorem no_enduring_component : ¬ ∃ x, ∀ t : ℝ, 0 ≤ t → x ∈ (flowing t).body := by
  rintro ⟨x, always⟩
  have overlap := (flux_and_turnover.2.2.2 0 1 (by norm_num)).1
    ⟨x, always 0 (by norm_num), always 1 (by norm_num)⟩
  norm_num at overlap

/-- The stock of appropriative habit is reinforced by salience when an
experience is taken as mine. Each episode of relinquishment wears it down. -/
def habitStep (appropriates : Bool) (salience stock : ℕ) : ℕ :=
  if appropriates then stock + salience else stock - 1

def habit (appropriates : ℕ → Bool) (salience : ℕ → ℕ) (initial : ℕ) : ℕ → ℕ
  | 0 => initial
  | n + 1 => habitStep (appropriates n) (salience n) (habit appropriates salience initial n)

theorem relinquishment (salience : ℕ → ℕ) (initial n : ℕ) :
    habit (fun _ => false) salience initial n = initial - n := by
  induction n with
  | zero => simp [habit]
  | succ n ih => simp [habit, habitStep, ih, Nat.sub_sub]

/-- A premium paid solely for being mine. Need still contributes at its full
value after the premium disappears. -/
def priority (mine : Bool) (need stock : ℕ) : ℕ := need + if mine then stock else 0

theorem ego_premium_ends_iff (salience : ℕ → ℕ) (initial n need : ℕ) :
    let stock := habit (fun _ => false) salience initial n
    priority true need stock = priority false need stock ↔ initial ≤ n := by
  simp [priority, relinquishment, Nat.sub_eq_zero_iff_le]

theorem appropriation_can_persist (initial n : ℕ) :
    habit (fun _ => true) (fun _ => 1) initial n = initial + n := by
  induction n with
  | zero => simp [habit]
  | succ n ih => simp [habit, habitStep, ih, Nat.add_assoc]

end Process

/-! ## What survives a change of descriptive level -/

/-- A judgment is readable from a view if there is a verdict on that view
which gives the right answer in every underlying case. -/
def Readable {X U : Type*} (view : X → U) (judgment : X → Prop) : Prop :=
  ∃ verdict : U → Prop, ∀ x, verdict (view x) ↔ judgment x

theorem readable_iff {X U : Type*} (view : X → U) (judgment : X → Prop) :
    Readable view judgment ↔ ∀ x y, view x = view y → (judgment x ↔ judgment y) :=
  DDF.Foundations.ModalAndOntology.factors_through_pred_iff view judgment

namespace Advaita

/-- Empirical perspectives present the same ultimate awareness. The witness
prevents empty unity. Empirical plurality is exhibited separately. -/
structure Presentation (Perspective Awareness : Type*) where
  present : Perspective → Awareness
  standpoint : Perspective
  unique : ∀ a b : Awareness, a = b

/-- Ultimate ownership alone cannot justify a first-person premium for equal
need. A policy can nevertheless distinguish arbitrarily many degrees of need. -/
theorem equal_concern {P U : Type*} (m : Presentation P U) {V : Type*}
    (policy : U → ℕ → V) (p q : P) (need : ℕ) :
    policy (m.present p) need = policy (m.present q) need := by
  rw [m.unique (m.present p) (m.present q)]

def sharedAwareness : Presentation Bool Unit := ⟨fun _ => (), false, fun _ _ => Subsingleton.elim ..⟩

/-- An empirical causal relation can be read solely from the ultimate
grounds of its two endpoints exactly when it is uniform across all pairs.
Sharing one ground leaves the empirical interaction law to the level at
which bodily and mental conditions are discernible. -/
theorem interaction_at_ground_iff {P U : Type*} (m : Presentation P U) (causes : P → P → Prop) :
    Readable (fun ab : P × P => (m.present ab.1, m.present ab.2))
      (fun ab => causes ab.1 ab.2) ↔ ∀ a b, causes a b ↔ causes m.standpoint m.standpoint := by
  constructor
  · intro reads a b
    exact (readable_iff ..).mp reads (a, b) (m.standpoint, m.standpoint)
      (Prod.ext (m.unique ..) (m.unique ..))
  · intro uniform
    exact ⟨fun _ => causes m.standpoint m.standpoint, fun ab => (uniform ab.1 ab.2).symm⟩

/-- The embodied dynamics admits a single awareness throughout complete
renewal. At the same time its one-unit transition distinguishes two
outcomes that have precisely the same ultimate ground. -/
theorem joint_dynamics_with_one_awareness :
    ∃ m : Presentation Process.Aggregate Unit,
      (∀ t u, m.present (Process.flowing t) = m.present (Process.flowing u)) ∧
      ¬ Readable (fun ab : Process.Aggregate × Process.Aggregate =>
          (m.present ab.1, m.present ab.2)) (fun ab => Process.evolve ab.1 1 1 = ab.2) := by
  let m : Presentation Process.Aggregate Unit := ⟨fun _ => (), ⟨0, 0⟩, fun _ _ => Subsingleton.elim ..⟩
  refine ⟨m, fun _ _ => m.unique .., ?_⟩
  intro reads
  have uniform := (interaction_at_ground_iff m (fun s t => Process.evolve s 1 1 = t)).mp reads
  have fixed := (uniform m.standpoint (Process.evolve m.standpoint 1 1)).mp rfl
  have sameFeeling := congrArg Process.Aggregate.feeling fixed
  norm_num [m, Process.evolve] at sameFeeling

/-- Empirical standpoints can disagree about a person. Unity entails
impartiality only for priorities which respect the ultimate presentation. -/
theorem two_standpoints :
    ¬ Readable sharedAwareness.present (fun p => p = true) ∧
    ∃ care : Unit → ℕ → ℕ, (∀ n, care (sharedAwareness.present false) n =
      care (sharedAwareness.present true) n) ∧ StrictMono (care ()) := by
  refine ⟨?_, ⟨fun _ n => n, fun n =>
    equal_concern sharedAwareness (fun _ k => k) false true n, strictMono_id⟩⟩
  intro reads
  exact Bool.noConfusion (((readable_iff ..).mp reads true false rfl).mp rfl)

end Advaita

/-! ## Causal consequences and the two parties to a wrong -/

namespace Justice

/-- A cross-date numerical identity claim compares two stages in a common
space of bearers. The space may itself be constructed from a causal history. -/
def SameBearer {P L B : Type*} (thenAt : P → B) (nowAt : L → B) (p : P) (l : L) : Prop :=
  thenAt p = nowAt l

structure Injury (P : Type*) where
  victim : P
  author : P
  loss : ℕ
  positive : 0 < loss

/-- One proceeding about the specified wrong. An answer is a response to
that deed. A payment measures the lost good in its own units. -/
structure Response (L : Type*) where
  payee : L
  respondent : L
  paid : ℕ
  answered : Bool

def Redresses {P L : Type*} (same : P → L → Prop) (w : Injury P) (r : Response L) : Prop :=
  w.loss ≤ r.paid ∧ same w.victim r.payee

def AnswersFor {P L : Type*} (same : P → L → Prop) (w : Injury P) (r : Response L) : Prop :=
  r.answered = true ∧ same w.author r.respondent

/-- In a two-date comparison with one survivor per earlier person and no new
arrivals, a candidate identification is a matching supported by causal links.
An edge alone records influence, which can have multiple destinations. -/
def Fits {P L : Type*} (influences : P → L → Prop) (route : P ≃ L) : Prop :=
  ∀ p, influences p (route p)

def AgreesOnJustice {P L : Type*} (w : Injury P) (first second : P ≃ L) : Prop :=
  ∀ r : Response L,
    (Redresses (SameBearer first id) w r ↔ Redresses (SameBearer second id) w r) ∧
    (AnswersFor (SameBearer first id) w r ↔ AnswersFor (SameBearer second id) w r)

/-- An exact local test. To settle every possible response to this wrong one
needs precisely two endpoints. Other people's identities may remain open. -/
theorem agreement_iff {P L : Type*} (w : Injury P) (first second : P ≃ L) :
    AgreesOnJustice w first second ↔
      first w.victim = second w.victim ∧ first w.author = second w.author := by
  constructor
  · intro agree
    let probe : Response L := ⟨first w.victim, first w.author, w.loss, true⟩
    obtain ⟨pay, answer⟩ := agree probe
    exact ⟨((pay.mp ⟨le_rfl, rfl⟩).2).symm, ((answer.mp ⟨rfl, rfl⟩).2).symm⟩
  · rintro ⟨victim, author⟩ r
    simp only [Redresses, AnswersFor, SameBearer, id_eq, victim, author, and_self]

/-- Causal evidence settles both roles exactly when every compatible
identification agrees on them. The reference route witnesses compatibility. -/
theorem causal_determination_iff {P L : Type*} {edges : P → L → Prop} (w : Injury P)
    (base : P ≃ L) (possible : Fits edges base) :
    (∀ a b, Fits edges a → Fits edges b → AgreesOnJustice w a b) ↔
      ∀ a, Fits edges a → base w.victim = a w.victim ∧ base w.author = a w.author := by
  constructor
  · exact fun allAgree a ha => (agreement_iff ..).mp (allAgree base a possible ha)
  · intro fixed a b ha hb
    obtain ⟨av, aa⟩ := fixed a ha
    obtain ⟨bv, ba⟩ := fixed b hb
    exact (agreement_iff ..).mpr ⟨av.symm.trans bv, aa.symm.trans ba⟩

def exchange : Bool ≃ Bool := Equiv.swap false true
def injury : Injury Bool := ⟨false, true, 1, by decide⟩
def proceeding : Response Bool := ⟨false, true, 1, true⟩

/-- Each of the two earlier streams influences both successors. The complete
causal graph, the payment, and the answer are literally the same evidence
under two admissible completions with opposite verdicts on the same case. -/
theorem mixing_countermodel :
    let edges := fun (_ _ : Bool) => True
    let straight := Equiv.refl Bool
    Fits edges straight ∧ Fits edges exchange ∧
    Redresses (SameBearer straight id) injury proceeding ∧
    AnswersFor (SameBearer straight id) injury proceeding ∧
    ¬ Redresses (SameBearer exchange id) injury proceeding ∧
    ¬ AnswersFor (SameBearer exchange id) injury proceeding := by
  dsimp only
  simp [Fits, Redresses, AnswersFor, SameBearer, injury, proceeding, exchange]

/-- The same benefit and answer occur in a process-only reading where
numerical identity means identity of occurrence. Earlier and later
occurrences have disjoint tags. -/
theorem effects_without_cross_date_identity :
    let same := SameBearer (Sum.inl : Bool → Bool ⊕ Bool) Sum.inr
    0 < proceeding.paid ∧ proceeding.answered = true ∧
    ¬ Redresses same injury proceeding ∧ ¬ AnswersFor same injury proceeding := by
  simp [Redresses, AnswersFor, SameBearer, proceeding, injury]

/-- A process ethic can address both parties by causal descent. If the
causal footprints pick out unique successors, every admissible route gives
the same verdicts. No primitive substance enters the construction. -/
theorem directed_lineage_settles_justice :
    let edges := fun (p l : Bool) => l = !p
    let routed : Response Bool := ⟨true, false, 1, true⟩
    Fits edges exchange ∧ Redresses edges injury routed ∧ AnswersFor edges injury routed ∧
      ∀ a b, Fits edges a → Fits edges b → AgreesOnJustice injury a b := by
  dsimp only
  have fit : Fits (fun (p l : Bool) => l = !p) exchange := by
    intro p
    cases p <;> simp [exchange]
  refine ⟨fit, ⟨le_rfl, rfl⟩, ⟨rfl, rfl⟩, (causal_determination_iff injury exchange fit).mpr ?_⟩
  exact fun a ha => ⟨(fit injury.victim).trans (ha injury.victim).symm,
    (fit injury.author).trans (ha injury.author).symm⟩

end Justice

/-! ## Individual suffering and ultimate moral judgment -/

namespace Suffering

structure Ledger (P : Type*) where
  loss : P → ℕ
  relief : P → ℕ

/-- Historical severity stays on the record after a successful repair. -/
def Suffered {P : Type*} (threshold : ℕ) (p : P) (h : Ledger P) : Prop :=
  threshold ≤ h.loss p

/-- The uncompensated loss of this particular sufferer meets a threshold. -/
def Outstanding {P : Type*} (threshold : ℕ) (p : P) (h : Ledger P) : Prop :=
  threshold ≤ h.loss p - h.relief p

def atPerson {P : Type*} [DecidableEq P] (p : P) (amount : ℕ) (q : P) : ℕ :=
  if q = p then amount else 0

/-- The strong erasure reading of māyā tested here: at fixed relief, an
isolated individual injury and its absence have the same ultimate image.
Empirical suffering and the duty to respond can still be distinguished. -/
def Maya {P U : Type*} [DecidableEq P] (view : Ledger P → U) : Prop :=
  ∀ (p : P) (amount : ℕ) (relief : P → ℕ),
    view ⟨atPerson p amount, relief⟩ = view ⟨fun _ => 0, relief⟩

/-- Exact information needed to retain all patient-specific severity
thresholds: on each fiber of the view the entire loss profile is fixed.
The relief profiles may vary freely. -/
theorem severity_readable_iff {P U : Type*} (view : Ledger P → U) :
    (∀ p t, 0 < t → Readable view (Suffered t p)) ↔
      ∀ h k, view h = view k → h.loss = k.loss := by
  constructor
  · intro reads h k same
    funext p
    have transfer (t : ℕ) : t ≤ h.loss p ↔ t ≤ k.loss p := by
      cases t with
      | zero => simp
      | succ n => exact (readable_iff ..).mp (reads p (n + 1) (Nat.zero_lt_succ n)) h k same
    exact Nat.le_antisymm ((transfer _).mp le_rfl) ((transfer _).mpr le_rfl)
  · intro fixed p t _
    apply (readable_iff ..).mpr
    intro h k same
    simp only [Suffered, fixed h k same]

/-- Even a view that retains how much suffering occurred loses the verdict
about this patient if it identifies a transfer of the injury to someone else. -/
theorem anonymizing_injury_loses_patient {P U : Type*} [DecidableEq P] {p q : P}
    (distinct : p ≠ q) {t : ℕ} (positive : 0 < t) (relief : P → ℕ) (view : Ledger P → U)
    (anonymous : view ⟨atPerson p t, relief⟩ = view ⟨atPerson q t, relief⟩) :
    ¬ Readable view (Suffered t p) :=
  DDF.Foundations.ModalAndOntology.no_readout_of_fiber_split anonymous
    (by simp [Suffered, atPerson]) (by simp [Suffered, atPerson, distinct, Nat.not_le.mpr positive])

/-- A concrete intermediate position counts every unit of suffering as
real. It detects an injury of any positive size but cannot name its victim. -/
theorem total_suffering_countermodel {t : ℕ} (positive : 0 < t) :
    let total := fun h : Ledger Bool => h.loss false + h.loss true
    ¬ Maya total ∧ Readable total (fun h => t ≤ total h) ∧ ¬ Readable total (Suffered t false) := by
  dsimp only
  refine ⟨?_, ⟨fun n => t ≤ n, fun _ => Iff.rfl⟩, ?_⟩
  · intro erases
    have lost := erases false t (fun _ => 0)
    simp [atPerson, Nat.ne_of_gt positive] at lost
  · apply anonymizing_injury_loses_patient (q := true) (by decide) positive (fun _ => 0)
    simp [atPerson]

theorem maya_obstructs_historical_horror {P U : Type*} [DecidableEq P]
    {view : Ledger P → U} (erases : Maya view) (p : P) {t : ℕ} (positive : 0 < t) :
    ¬ Readable view (Suffered t p) := by
  intro reads
  have agree := (readable_iff ..).mp reads _ _ (erases p t (fun _ => 0))
  simp [Suffered, atPerson, Nat.not_le.mpr positive] at agree

/-- Any amount of relief elsewhere leaves the victim's threshold injury
outstanding. Equal relief to the victim herself discharges it. -/
theorem nonfungible_horror {P : Type*} [DecidableEq P] {p q : P} (distinct : p ≠ q)
    {threshold : ℕ} (severe : 0 < threshold) (elsewhere : ℕ) :
    Outstanding threshold p ⟨atPerson p threshold, atPerson q elsewhere⟩ ∧
    ¬ Outstanding threshold p ⟨atPerson q threshold, atPerson p elsewhere⟩ ∧
    ¬ Outstanding threshold p ⟨atPerson p threshold, atPerson p threshold⟩ := by
  simp [Outstanding, atPerson, distinct, Nat.not_le.mpr severe]

/-- The conflict requires a bridge: an ultimately readable verdict on the
particular sufferer's outstanding horror. The threshold and injury are real
inputs to the separating pair of cases. -/
theorem maya_obstructs_ultimate_horror {P U : Type*} [DecidableEq P]
    {view : Ledger P → U} (erases : Maya view) (p : P) {threshold : ℕ} (severe : 0 < threshold) :
    ¬ Readable view (Outstanding threshold p) := by
  intro reads
  have same := erases p threshold (fun _ => 0)
  have agree := (readable_iff ..).mp reads _ _ same
  have injured : Outstanding threshold p ⟨atPerson p threshold, fun _ => 0⟩ := by
    simp [Outstanding, atPerson]
  exact (Nat.not_le.mpr severe) (agree.mp injured)

/-- A two-level model simultaneously exhibits ultimate erasure, ordinary
recognition of this victim's injury, and sensitivity to the address of relief. -/
theorem conventional_horror_survives (elsewhere : ℕ) :
    Maya (fun _ : Ledger Bool => ()) ∧ Readable id (Outstanding 1 false) ∧
    Outstanding 1 false ⟨atPerson false 1, atPerson true elsewhere⟩ ∧
    ¬ Outstanding 1 false ⟨atPerson false 1, atPerson false 1⟩ ∧
    Suffered 1 false ⟨atPerson false 1, atPerson false 1⟩ := by
  obtain ⟨unpaid, _, paid⟩ := nonfungible_horror (p := false) (q := true) (by decide)
    (threshold := 1) (by decide) elsewhere
  exact ⟨fun _ _ _ => rfl, ⟨Outstanding 1 false, fun _ => Iff.rfl⟩, unpaid, paid, le_rfl⟩

end Suffering

/-! ## First-person authorship of a gift and its reply -/

namespace Encounter

/-- Acts are individual tokens. A gift may benefit someone without that
recipient having made the gift. Both acts in an exchange are actual. -/
structure Practice (P Act : Type*) where
  gives : P → Act → Prop
  forGoodOf : Act → P → Prop

/-- A minimal structure within interpersonal love: each gives for the
other's good, and neither can be credited as the giver of the other's act.
This requires no counterfactual willingness to withhold love. -/
def IThou {P Act : Type*} (e : Practice P Act) (i thou : P) : Prop :=
  ∃ gift reply, (e.gives i gift ∧ e.forGoodOf gift thou ∧ ¬ e.gives thou gift) ∧
    (e.gives thou reply ∧ e.forGoodOf reply i ∧ ¬ e.gives i reply)

/-- Only authorship needs to respect the proposed level of identity to
force a distinction there. Beneficence may have a richer description. -/
theorem address_requires_distinction {P U Act : Type*} {e : Practice P Act}
    {i thou : P} (exchange : IThou e i thou) (view : P → U)
    (authorship : ∀ act, Readable view (fun p => e.gives p act)) : view i ≠ view thou := by
  rintro same
  obtain ⟨gift, _, ⟨given, _, exclusive⟩, _⟩ := exchange
  exact exclusive (((readable_iff ..).mp (authorship gift) i thou same).mp given)

private def pairedGifts {P : Type*} (a b : P) : Practice P Bool where
  gives p token := p = if token then b else a
  forGoodOf token p := p = if token then a else b

/-- Distinct endpoints are exactly enough to realize the structure with
two gift tokens. This is a possibility result, not a prediction of love. -/
theorem exchange_possible_iff {P : Type*} (a b : P) :
    (∃ e : Practice P Bool, IThou e a b) ↔ a ≠ b := by
  constructor
  · rintro ⟨e, actual⟩
    exact address_requires_distinction actual id (fun act => ⟨(e.gives · act), fun _ => Iff.rfl⟩)
  · intro distinct
    refine ⟨pairedGifts a b, false, true, ?_⟩
    simp [pairedGifts, distinct, Ne.symm distinct]

/-- Empirical reciprocity coexists with shared awareness. Moving the
authorship of both acts to the ultimate level loses this possibility. -/
theorem two_level_encounter :
    (∃ e : Practice Bool Bool, IThou e false true) ∧
    ¬ ∃ e : Practice Unit Bool, IThou e (Advaita.sharedAwareness.present false)
      (Advaita.sharedAwareness.present true) := by
  exact ⟨(exchange_possible_iff ..).mpr (by decide), fun h =>
    (exchange_possible_iff ..).mp h (Advaita.sharedAwareness.unique _ _)⟩

end Encounter

end

end DDF.Rivals.NonDualismAndAnatta
