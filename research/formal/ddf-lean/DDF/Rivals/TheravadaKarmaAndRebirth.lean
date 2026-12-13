import DDF.Reality.TimeCausationAndPersistence
import DDF.Reality.JusticeRedressAndFinality
import DDF.Foundations.DynamicalSystemsAndControl
import Mathlib.Data.List.Basic
import Mathlib.Basic.NNReal.Basic

/-!
# Intention, rebirth and the end of clinging

A causal stream carries intentional dispositions across successive lives. Two
channels distinguish welcome and painful fruit. The ledger selects seeds that
ripen in later lives. Whole units and a finite date for each seed express a
strong form of exact ripening.
The account concerns the fruit of these seeds. It makes no inference from a
person's injuries to that person's earlier conduct.

The practice model follows the segment of dependent origination from contact
to the distress of renewed birth. Its time indices can still be used to assess
an ended process. A zero birth output generates no further life. Sensation in
the current life, including bodily pain, has a separate causal input.
-/

namespace DDF.Rivals.TheravadaKarmaAndRebirth

open DDF.Reality.TimeCausationAndPersistence (RenewalStage)
open DDF.Reality.JusticeRedressAndFinality
open DDF.Foundations.DynamicalSystemsAndControl (tendsto_reliability_zero)
open Filter
open scoped Topology NNReal

/-! ## Volition and causal continuity -/

inductive Fruit
  | welcome | painful
  deriving DecidableEq

/-- An episode can have a bodily effect even in the absence of cetana.
The weight measures the strength of the intention when one is present. -/
structure Act where
  cetana : Option Fruit
  weight : ℕ
  bodilyEffect : ℕ
  deriving DecidableEq

def Act.seed (a : Act) (f : Fruit) : ℕ :=
  if a.cetana = some f then a.weight else 0

/-- At a fixed outward effect, volition can change the entire moral profile.
Even a very large unintended bodily effect leaves both seed channels empty. -/
theorem intention_changes_profile (effect weight : ℕ) (hw : 0 < weight) :
    ∃ a b : Act, a.bodilyEffect = effect ∧ b.bodilyEffect = effect ∧
      a.seed .painful > b.seed .painful ∧ a.seed .welcome = 0 ∧
      (∀ f, b.seed f = 0) := by
  refine ⟨⟨some .painful, weight, effect⟩, ⟨none, weight, effect⟩, rfl, rfl, ?_, ?_, ?_⟩
  · simpa [Act.seed] using hw
  · simp [Act.seed]
  · intro f
    simp [Act.seed]

/-- The stock coordinate names a conventional causal stream. Each tick here
denotes a different life in the stream. A stage is an occurrence. -/
abbrev Life := RenewalStage

/-- Waiting zero skips no intervening life and ripens in the immediate successor.
Both inputs are impersonal data. The rule has no judge or permission predicate. -/
structure RipeningLaw where
  action : Life → Act
  wait : Life → ℕ

def RipeningLaw.due (k : RipeningLaw) (s : Life) : Life :=
  ⟨s.stock, s.tick + k.wait s + 1⟩

/-- Each seed has exactly one reachable stage at its maturation date.
Two streams can share a clock reading without inheriting one another's fruit. -/
theorem RipeningLaw.unique_recipient (k : RipeningLaw) (s : Life) :
    s.tick < (k.due s).tick ∧
    ∀ t : Life, t.tick = (k.due s).tick →
      (Relation.ReflTransGen RenewalStage.history.step s t ↔ t = k.due s) := by
  have later : s.tick < (k.due s).tick := by dsimp [RipeningLaw.due]; omega
  refine ⟨later, fun t ht => ?_⟩
  rw [RenewalStage.reachable_iff]
  constructor
  · rintro ⟨same, _⟩
    cases s
    cases t
    simp_all [RipeningLaw.due]
  · rintro rfl
    exact ⟨rfl, later.le⟩

/-! ## Exact accounting on finite cohorts of intentional acts -/

namespace RipeningLaw

/-- Issue dates in a cohort belong to a single stream. The two channels are
accounted for separately, so generosity cannot cancel a harmful intention. -/
def issued (k : RipeningLaw) (p : Bool) (f : Fruit) (cohort : Finset ℕ) : ℕ :=
  ∑ i ∈ cohort, (k.action ⟨p, i⟩).seed f

def atDate (k : RipeningLaw) (p : Bool) (f : Fruit) (cohort : Finset ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ cohort, if (k.due ⟨p, i⟩).tick = t then (k.action ⟨p, i⟩).seed f else 0

/-- Outstanding just before date `t`. For a historical balance sheet choose a
cohort of already issued acts, for instance `Finset.range t`. -/
def pending (k : RipeningLaw) (p : Bool) (f : Fruit) (cohort : Finset ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ cohort, if t ≤ (k.due ⟨p, i⟩).tick then (k.action ⟨p, i⟩).seed f else 0

/-- Sum first by the date of experience and then by the date of intention.
Each matured seed contributes exactly once, including when several ripen together. -/
theorem conservation (k : RipeningLaw) (p : Bool) (f : Fruit) (cohort : Finset ℕ) (t : ℕ) :
    (∑ j ∈ Finset.range t, k.atDate p f cohort j) + k.pending p f cohort t =
      k.issued p f cohort := by
  unfold atDate pending issued
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (k.due ⟨p, i⟩).tick < t
  · simp [Finset.sum_ite_eq, h, Nat.not_le_of_lt h]
  · simp [Finset.sum_ite_eq, h, Nat.le_of_not_gt h]

/-- Every finite cohort eventually clears in full, with one deadline for
both channels. The result allows arbitrary stage-dependent delays. -/
theorem eventual_settlement (k : RipeningLaw) (p : Bool) (cohort : Finset ℕ) :
    ∃ deadline, ∀ t ≥ deadline, ∀ f,
      k.pending p f cohort t = 0 ∧
      (∑ j ∈ Finset.range t, k.atDate p f cohort j) = k.issued p f cohort := by
  let maturity := fun i => (k.due ⟨p, i⟩).tick
  refine ⟨cohort.sup maturity + 1, fun t ht f => ?_⟩
  have closed : k.pending p f cohort t = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have bound := Finset.le_sup (f := maturity) hi
    change maturity i ≤ _ at bound
    change (if t ≤ maturity i then _ else _) = 0
    rw [ite_eq_right (by omega)]
  exact ⟨closed, by simpa [closed] using k.conservation p f cohort t⟩

/-- Positive painful seeds that fall due after the proposed cut cannot
disappear by cancellation. This is the precise compatibility test if all
painful fruit is interpreted as future suffering. -/
theorem painless_tail_iff (k : RipeningLaw) (p : Bool) (cohort : Finset ℕ) (cut : ℕ) :
    (∀ t ≥ cut, k.atDate p .painful cohort t = 0) ↔
      ∀ i ∈ cohort, 0 < (k.action ⟨p, i⟩).seed .painful → (k.due ⟨p, i⟩).tick < cut := by
  constructor
  · intro quiet i hi positive
    by_contra! late
    have zero := quiet _ late
    unfold atDate at zero
    have term := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp zero i hi
    exact positive.ne' (by simpa using term)
  · intro early t ht
    apply Finset.sum_eq_zero
    intro i hi
    by_cases due : (k.due ⟨p, i⟩).tick = t
    · rw [ite_eq_left due]
      by_contra! positive
      have := early i hi (Nat.pos_of_ne_zero positive)
      omega
    · exact ite_eq_right due

end RipeningLaw

/-! ## Discipline, collectedness and insight -/

inductive Practice
  | discipline | concentration | insight
  deriving DecidableEq

inductive Training
  | untrained | sila | samadhi | panna
  deriving DecidableEq

/-- Each exercise can consolidate earlier attainments. Completing a new stage
requires its appropriate preparation. Panna here means liberating wisdom. -/
def Training.step : Training → Practice → Training
  | .untrained, .discipline => .sila
  | .sila, .concentration => .samadhi
  | .samadhi, .insight => .panna
  | q, _ => q

def Training.remaining : Training → List Practice
  | .untrained => [.discipline, .concentration, .insight]
  | .sila => [.concentration, .insight]
  | .samadhi => [.insight]
  | .panna => []

def Training.train (q : Training) (work : List Practice) : Training :=
  work.foldl Training.step q

/-- Exact reachability for arbitrary repetitions, omissions and premature
exercises. The required exercises may be separated by other practices. -/
theorem Training.awakens_iff (q : Training) (work : List Practice) :
    q.train work = .panna ↔ q.remaining.Sublist work := by
  induction work generalizing q with
  | nil => cases q <;> simp [train, remaining]
  | cons x xs ih =>
    change (q.step x).train xs = .panna ↔ _
    rw [ih]
    cases q <;> cases x <;>
      simp [step, remaining, List.cons_sublist_cons, List.cons_sublist_cons']

noncomputable section

/-- Residual susceptibility of feeling to appropriation. The intermediate
values fix a scale for this witness model. -/
def Training.susceptibility : Training → ℝ≥0
  | .untrained => 1
  | .sila => 3 / 4
  | .samadhi => 1 / 2
  | .panna => 0

/-- A practice never increases susceptibility. Strict improvement detects
precisely a transition in the threefold training. -/
theorem Training.progress (q : Training) (x : Practice) :
    (q.step x).susceptibility ≤ q.susceptibility ∧
      ((q.step x).susceptibility < q.susceptibility ↔ q.step x ≠ q) := by
  cases q <;> cases x <;> norm_num [step, susceptibility]
  all_goals apply NNReal.coe_le_coe.mp; norm_num

/-! ## The conditioned production of future suffering -/

/-- Nonnegative conditions may vary independently between occasions.
Grasping, becoming, and renewed birth each require their own conditions. -/
structure Occasion where
  contact : ℝ≥0
  sensitivity : ℝ≥0
  graspingGain : ℝ≥0
  becomingGain : ℝ≥0
  birthGain : ℝ≥0
  distressGain : ℝ≥0

def Occasion.feeling (o : Occasion) := o.contact * o.sensitivity
def Occasion.craving (o : Occasion) (q : Training) := o.feeling * q.susceptibility
def Occasion.clinging (o : Occasion) (q : Training) := o.craving q * o.graspingGain
def Occasion.becoming (o : Occasion) (q : Training) := o.clinging q * o.becomingGain
def Occasion.rebirth (o : Occasion) (q : Training) := o.becoming q * o.birthGain
def Occasion.dukkha (o : Occasion) (q : Training) := o.rebirth q * o.distressGain

def receptive : Occasion := ⟨1, 1, 1, 1, 1, 1⟩

/-- Any broken link silences this occasion. Only wisdom breaks the chain
for every possible occasion, including one with all conditions present. -/
theorem cessation_iff (q : Training) :
    (∀ o : Occasion, o.dukkha q = 0) ↔ q = .panna := by
  constructor
  · intro h
    have witness := h receptive
    cases q with
    | panna => rfl
    | _ =>
      norm_num [Occasion.dukkha, Occasion.rebirth, Occasion.becoming, Occasion.clinging,
        Occasion.craving, Occasion.feeling, receptive, Training.susceptibility] at witness
  · rintro rfl o
    simp [Occasion.dukkha, Occasion.rebirth, Occasion.becoming, Occasion.clinging,
      Occasion.craving, Training.susceptibility]

/-- Nibbana is the durable end of appropriation and renewed suffering across
all later exercises and sensory conditions. -/
def Nibbana (q : Training) : Prop :=
  ∀ (later : List Practice) (o : Occasion),
    o.craving (q.train later) = 0 ∧ o.clinging (q.train later) = 0 ∧
    o.rebirth (q.train later) = 0 ∧ o.dukkha (q.train later) = 0

theorem nibbana_iff_training (q : Training) (work : List Practice) :
    Nibbana (q.train work) ↔ q.remaining.Sublist work := by
  rw [← q.awakens_iff]
  constructor
  · intro free
    apply (cessation_iff _).mp
    exact fun o => (free [] o).2.2.2
  · intro awakened later o
    have stays := (Training.awakens_iff .panna later).2 (List.nil_sublist _)
    rw [awakened, stays]
    simp [Occasion.dukkha, Occasion.rebirth, Occasion.becoming, Occasion.clinging,
      Occasion.craving, Training.susceptibility]

/-- Repeated attenuation at the concentration stage converges to zero while
leaving strictly positive susceptibility at every finite iteration. -/
theorem concentration_limit_without_cessation :
    let r := (Training.samadhi.susceptibility : ℝ)
    Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) ∧
      (∀ n : ℕ, 0 < r ^ n) ∧ ¬ Nibbana .samadhi := by
  dsimp only
  have pos : 0 < (Training.samadhi.susceptibility : ℝ) := by norm_num [Training.susceptibility]
  have small : (Training.samadhi.susceptibility : ℝ) < 1 := by norm_num [Training.susceptibility]
  refine ⟨tendsto_reliability_zero pos.le small, pow_pos pos, fun free => ?_⟩
  have impossible := (nibbana_iff_training .samadhi []).mp free
  simp [Training.remaining] at impossible

/-- The underlying clock indexes possible lives. An actual edge additionally
requires positive production of rebirth at its source. -/
def rebirthHistory (q : Life → Training) (o : Life → Occasion) :
    DDF.Reality.TimeCausationAndPersistence.CausalHistory Life ℕ where
  step s t := s.next = t ∧ 0 < (o s).rebirth (q s)
  date := RenewalStage.tick
  advances := by
    rintro s _ ⟨rfl, _⟩
    exact Nat.lt_succ_self _

/-- A later life is actually reached precisely when it belongs to the same
stream and every intervening life sustains the conditions for renewed birth. -/
theorem rebirth_reachable_iff (q : Life → Training) (o : Life → Occasion) (s t : Life) :
    Relation.ReflTransGen (rebirthHistory q o).step s t ↔
      s.stock = t.stock ∧ s.tick ≤ t.tick ∧
        ∀ i, s.tick ≤ i → i < t.tick →
          0 < (o ⟨s.stock, i⟩).rebirth (q ⟨s.stock, i⟩) := by
  constructor
  · intro path
    induction path with
    | refl => exact ⟨rfl, le_rfl, fun _ lower upper => (Nat.not_lt_of_ge lower upper).elim⟩
    | @tail b c _ edge ih =>
      obtain ⟨rfl, fuel⟩ := edge
      obtain ⟨stock, order, prior⟩ := ih
      refine ⟨stock, Nat.le_succ_of_le order, fun i lower upper => ?_⟩
      change i < b.tick + 1 at upper
      rcases (Nat.lt_succ_iff.mp upper).lt_or_eq with earlier | rfl
      · exact prior i lower earlier
      · simpa only [stock] using fuel
  · obtain ⟨p, first⟩ := s
    obtain ⟨p', last⟩ := t
    rintro ⟨rfl, ordered, fuel⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ordered
    clear ordered
    change ∀ i, first ≤ i → i < first + n → _ at fuel
    induction n with
    | zero => exact .refl
    | succ n ih =>
      have earlier := ih (fun i lower upper => fuel i lower (Nat.lt_succ_of_lt upper))
      exact earlier.tail (show (rebirthHistory q o).step ⟨p, first + n⟩ ⟨p, first + n + 1⟩ from
        ⟨rfl, fuel _ (by omega) (Nat.lt_succ_self _)⟩)

/-- Every action stream and every finite delay schedule have an impersonal
realization. For each intention and each valence there is a unique actual
later life at the due date receiving exactly the originally issued weight.
The witness keeps the conditions for rebirth active throughout both streams. -/
theorem impersonal_accountability (action : Life → Act) (wait : Life → ℕ) :
    let k : RipeningLaw := ⟨action, wait⟩
    ∃ (q : Life → Training) (o : Life → Occasion), ∀ s f, ∃! t : Life,
      Relation.ReflTransGen (rebirthHistory q o).step s t ∧
      s.tick < t.tick ∧ t.tick = (k.due s).tick ∧
      k.atDate t.stock f {s.tick} t.tick = (action s).seed f := by
  let k : RipeningLaw := ⟨action, wait⟩
  let q : Life → Training := fun _ => .untrained
  let o : Life → Occasion := fun _ => receptive
  refine ⟨q, o, fun s f => ?_⟩
  have later := (k.unique_recipient s).1
  refine ⟨k.due s, ⟨?_, later, rfl, ?_⟩, ?_⟩
  · apply (rebirth_reachable_iff q o s (k.due s)).2
    refine ⟨rfl, later.le, fun _ _ _ => ?_⟩
    norm_num [q, o, receptive, Occasion.rebirth, Occasion.becoming, Occasion.clinging,
      Occasion.craving, Occasion.feeling, Training.susceptibility]
  · cases s
    simp [RipeningLaw.atDate, RipeningLaw.due, k]
  · rintro t ⟨path, _, due, _⟩
    have stock := ((rebirth_reachable_iff q o s t).mp path).1
    exact congrArg₂ RenewalStage.mk stock.symm due

/-- Once craving ceases, the reflexive path is the only remaining future
path. The proof tests the very first edge of any proposed continuation. -/
theorem awakened_reachable_iff (q : Life → Training) (o : Life → Occasion)
    (s t : Life) (free : Nibbana (q s)) :
    Relation.ReflTransGen (rebirthHistory q o).step s t ↔ t = s := by
  constructor
  · intro path
    obtain ⟨stock, ordered, fuel⟩ := (rebirth_reachable_iff q o s t).mp path
    have same : s.tick = t.tick := by
      apply le_antisymm ordered
      by_contra! later
      have burns : 0 < (o s).rebirth (q s) := fuel s.tick le_rfl later
      exact burns.ne' (free [] (o s)).2.2.1
    exact congrArg₂ RenewalStage.mk stock.symm same.symm
  · rintro rfl
    exact .refl

/-- If every productive intention must ripen in an actual later life, a
liberated agent can act only without issuing a new seed in either channel.
This follows from reachability and strict delay even with arbitrary weights. -/
theorem no_fresh_seed_at_awakening (k : RipeningLaw) (q : Life → Training)
    (o : Life → Occasion) (s : Life) (free : Nibbana (q s))
    (realized : ∀ f, 0 < (k.action s).seed f →
      Relation.ReflTransGen (rebirthHistory q o).step s (k.due s)) :
    ∀ f, (k.action s).seed f = 0 := by
  intro f
  by_contra! nonzero
  have same := (awakened_reachable_iff q o s (k.due s) free).mp
    (realized f (Nat.pos_of_ne_zero nonzero))
  exact (k.unique_recipient s).1.ne (congrArg RenewalStage.tick same.symm)

/-! ## A dated injury and its possible resolutions -/

/-- One intentional act amid inert episodes. The law can be instantiated with
either moral valence, any dose, and any number of intervening lives. -/
def singleAct (stream : Bool) (date delay : ℕ) (a : Act) : RipeningLaw where
  action s := if s.tick = date ∧ s.stock = stream then a else ⟨none, 0, 0⟩
  wait _ := delay

/-- The response to an isolated act is a pulse of the same weight on exactly
one stream, in exactly one channel and at exactly one future date. This also
specifies the response when the observing cohort omits the act. -/
theorem singleAct_response (stream p : Bool) (date delay : ℕ) (a : Act)
    (cohort : Finset ℕ) (f : Fruit) (t : ℕ) :
    (singleAct stream date delay a).atDate p f cohort t =
      if date ∈ cohort ∧ p = stream ∧ date + delay + 1 = t then a.seed f else 0 := by
  unfold RipeningLaw.atDate
  calc
    _ = ∑ i ∈ cohort, if i = date then
        (if p = stream ∧ date + delay + 1 = t then a.seed f else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = date
      · subst i
        by_cases hp : p = stream <;> by_cases ht : date + delay + 1 = t <;>
          simp [RipeningLaw.due, singleAct, hp, ht, Act.seed]
      · simp [RipeningLaw.due, singleAct, hi, Act.seed]
    _ = _ := by
      by_cases hd : date ∈ cohort <;> simp [Finset.sum_ite_eq', hd]

abbrev Injury := VictimLoss Bool ℕ Unit Unit
abbrev Shipment := Redress Bool ℕ Unit Unit Unit
abbrev Supply := DeliverySchedule Bool ℕ Unit Unit Unit

/-- The two conventional persons are distinct. Event date and loss size
belong to the incident, so a later similar injury has its own claim. -/
def injury (date extra : ℕ) : Injury :=
  ⟨⟨true, false, date⟩, (), extra + 1, Nat.zero_lt_succ _, ()⟩

def injuryLaw (loss : Injury) (delay : ℕ) : RipeningLaw :=
  singleAct loss.wrong.offender loss.wrong.event delay
    ⟨some .painful, loss.required, loss.required⟩

/-- The embodied input includes both a nonkammic cause and whatever painful
fruit actually ripens. The current body can register either source. -/
def painfulOccasion (k : RipeningLaw) (p : Bool) (cohort : Finset ℕ) (t otherPain : ℕ) :
    Occasion :=
  { receptive with contact := ↑(otherPain + k.atDate p .painful cohort t) }

/-- A single history realizes painful fruition in the final embodied life
and complete freedom from the suffering of renewed birth. Earlier lives
can carry the seed across an arbitrarily long delay. -/
theorem ripening_at_awakening (date extra delay otherPain : ℕ) :
    let loss := injury date extra
    let k := injuryLaw loss delay
    let t := date + delay + 1
    let o := painfulOccasion k true {date} t otherPain
    let q := Training.untrained.train [.discipline, .concentration, .insight]
    k.atDate true .painful {date} t = loss.required ∧
      o.feeling = ↑(otherPain + loss.required) ∧
      Nibbana q ∧ o.dukkha q = 0 ∧
      ∀ u > t, k.atDate true .painful {date} u = 0 := by
  dsimp only
  have pulse (u : ℕ) :
      (injuryLaw (injury date extra) delay).atDate true .painful {date} u =
        if date + delay + 1 = u then extra + 1 else 0 := by
    simp [injuryLaw, injury, singleAct_response, Act.seed]
  have free : Nibbana (.panna : Training) :=
    (nibbana_iff_training .untrained [.discipline, .concentration, .insight]).2 (.refl _)
  refine ⟨by rw [pulse, ite_eq_left rfl]; rfl, ?_, free, (free [] _).2.2.2, ?_⟩
  · simp only [painfulOccasion, Occasion.feeling, receptive, mul_one, pulse, ↓reduceIte]
    rfl
  · intro u hu
    simp [pulse, Nat.ne_of_lt hu]

/-- The scheduled recipient in this family is an actual final life. All stages
between the injury and maturation sustain renewed birth, and the awakened
recipient has no path to any distinct successor. -/
theorem final_life_receives_fruit (date extra delay : ℕ) :
    let k := injuryLaw (injury date extra) delay
    let s : Life := ⟨true, date⟩
    let last := k.due s
    ∃ (q : Life → Training) (o : Life → Occasion),
      Relation.ReflTransGen (rebirthHistory q o).step s last ∧
      (∀ u, Relation.ReflTransGen (rebirthHistory q o).step last u → u = last) ∧
      Nibbana (q last) ∧ k.atDate true .painful {date} last.tick = extra + 1 ∧
      (o last).feeling = ↑(extra + 1) ∧ (o last).dukkha (q last) = 0 := by
  let cutoff := date + delay + 1
  let k := injuryLaw (injury date extra) delay
  let q (s : Life) : Training := if s.tick < cutoff then .samadhi else .panna
  let o (s : Life) : Occasion :=
    if s.tick < cutoff then receptive else painfulOccasion k s.stock {date} s.tick 0
  let last : Life := ⟨true, cutoff⟩
  have attained : q last = .panna := by simp [q, last]
  have free : Nibbana (q last) := attained ▸ (nibbana_iff_training .panna []).2 (.refl [])
  have settles := ripening_at_awakening date extra delay 0
  refine ⟨q, o, ?_, ?_, free, settles.1, ?_, (free [] _).2.2.2⟩
  · apply (rebirth_reachable_iff q o ⟨true, date⟩ last).2
    refine ⟨rfl, by dsimp [last, cutoff]; omega, fun i _ upper => ?_⟩
    change i < cutoff at upper
    norm_num [q, o, upper, receptive, Occasion.rebirth, Occasion.becoming, Occasion.clinging,
      Occasion.craving, Occasion.feeling, Training.susceptibility]
  · exact fun u => (awakened_reachable_iff q o last u free).mp
  · change (o last).feeling = _
    simpa [o, last, k, cutoff, injury] using settles.2.1

/-- A shipment carries one incident-indexed credit within its physical budget. -/
def shipment (loss : Injury) (recipient : Bool) : Shipment where
  deliveredTo := recipient
  good := ()
  quantity := loss.required
  credit c := if c = ⟨recipient, loss, (), 0⟩ then loss.required else 0
  budget cs := by
    classical
    by_cases h : (⟨recipient, loss, (), 0⟩ : RemedyClaim Bool ℕ Unit Unit Unit) ∈ cs <;>
      simp [Finset.sum_ite_eq', h]
  canUse _ _ := True
  available _ := Set.univ

/-- The sole delivery coincides with fruition. Its recipient is separately
specified, and the public record identifies the same wrongdoing. -/
def supply (loss : Injury) (t : ℕ) (recipient : Bool) : Supply where
  verdict := {loss.wrong}
  delivered u := if u = t then [shipment loss recipient] else []

def DirectPayment (loss : Injury) (s : Supply) : Prop :=
  ∃ t r, r ∈ s.delivered t ∧
    RedressCondition.reachesVictim.Holds s.verdict loss r ∧
    RedressCondition.addressesDeprivation.Holds s.verdict loss r

/-- Routing is both necessary and sufficient here because the good, amount
and incident credit were fixed when the shipment was constructed. -/
theorem direct_payment_iff (loss : Injury) (t : ℕ) (recipient : Bool) :
    DirectPayment loss (supply loss t recipient) ↔ recipient = loss.wrong.victim := by
  constructor
  · rintro ⟨u, r, sent, reaches, _⟩
    by_cases dated : u = t
    · have eq : r = shipment loss recipient := by simpa [supply, dated] using sent
      subst r
      exact reaches
    · simp [supply, dated] at sent
  · intro routed
    let c : RemedyClaim Bool ℕ Unit Unit Unit := ⟨recipient, loss, (), 0⟩
    refine ⟨t, shipment loss recipient, by simp [supply], routed, rfl, c, routed, rfl, ?_⟩
    simp [shipment, c]

/-- Consent determines whether safe contact occurs in this family. Both
parties retain a truthful record even when they stay apart. -/
def response (loss : Injury) (together : Bool) : RelationalResponse loss.wrong :=
  let w := loss.wrong
  let meeting : Set (Wrongdoing Bool ℕ) := {x | x = w ∧ together = true}
  ⟨false, ⟨{w}, meeting, {w}, {w}, {w}, meeting, ∅, ∅, ∅⟩⟩

/-- All four combinations of payment and safe reconciliation occur for the
same positively settled offense. The injured stream bears none of its fruit.
In particular both personal outcomes may fail, or either may hold alone. -/
theorem settlement_and_personal_outcomes (date extra delay : ℕ) (pay meet : Bool) :
    let loss := injury date extra
    let k := injuryLaw loss delay
    let t := date + delay + 1
    ∃ (s : Supply) (r : RelationalResponse loss.wrong),
      k.atDate loss.wrong.offender .painful {date} t = extra + 1 ∧
      k.pending loss.wrong.offender .painful {date} (t + 1) = 0 ∧
      (∀ u, k.atDate loss.wrong.victim .painful {date} u = 0) ∧
      (DirectPayment loss s ↔ pay = true) ∧ (SafeReconciliation r ↔ meet = true) := by
  dsimp only
  let loss := injury date extra
  let recipient := if pay then loss.wrong.victim else loss.wrong.offender
  refine ⟨supply loss (date + delay + 1) recipient, response loss meet, ?_, ?_, ?_, ?_, ?_⟩
  · simp [injuryLaw, injury, singleAct_response, Act.seed]
  · simp [RipeningLaw.pending, RipeningLaw.due, injuryLaw, injury, singleAct]
  · intro u
    simp [injuryLaw, injury, singleAct_response]
  · rw [direct_payment_iff]
    cases pay <;> simp [recipient, loss, injury]
  · simp [response, loss, SafeReconciliation, Forgiveness, TruthfulCondemnation]

/-! ## Interpersonal communion and appropriation -/

/-- These are the freely offered levels of fellowship from each of two
distinct persons toward the other. Communion requires reciprocity. -/
structure Fellowship where
  offered : ℝ≥0
  returned : ℝ≥0

def Fellowship.mutual (f : Fellowship) := min f.offered f.returned

/-- This evaluative premise counts enduring reciprocal fellowship as a
necessary good of personal fulfillment. It makes no demand for possession. -/
def CommunionTelos (h : ℕ → Fellowship) (fromDate : ℕ) : Prop :=
  ∀ t ≥ fromDate, 0 < (h t).mutual

/-- The coefficient measures suffering held to be intrinsic to relationship
itself. Ordinary craving-driven distress has already been counted in dukkha. -/
def relationalBurden (inherent : ℝ≥0) (f : Fellowship) (o : Occasion) (q : Training) :=
  o.dukkha q + inherent * f.mutual

/-- A quiet future for all sensory conditions and all further practice.
The two-person history is held fixed across those variations. -/
def PeaceFrom (inherent : ℝ≥0) (h : ℕ → Fellowship) (fromDate : ℕ) (q : Training) : Prop :=
  ∀ t ≥ fromDate, ∀ (later : List Practice) (o : Occasion),
    relationalBurden inherent (h t) o (q.train later) = 0

/-- Exact hinge for any history meeting the communion telos. Positive mutual
fellowship forces the intrinsic cost to vanish. Varying the sensory occasion
also forces the training to have reached liberating wisdom. -/
theorem communion_peace_iff (inherent : ℝ≥0) (h : ℕ → Fellowship) (start : ℕ)
    (q : Training) (work : List Practice) (telos : CommunionTelos h start) :
    PeaceFrom inherent h start (q.train work) ↔
      inherent = 0 ∧ q.remaining.Sublist work := by
  constructor
  · intro peace
    have quiet (o : Occasion) := peace start le_rfl [] o
    have split (o : Occasion) : o.dukkha (q.train work) = 0 ∧ inherent * (h start).mutual = 0 :=
      add_eq_zero.mp (quiet o)
    have cost := (mul_eq_zero.mp (split receptive).2).resolve_right (telos start le_rfl).ne'
    exact ⟨cost, (q.awakens_iff work).mp ((cessation_iff _).mp fun o => (split o).1)⟩
  · rintro ⟨rfl, path⟩ t _ later o
    have free := (nibbana_iff_training q work).2 path later o
    simpa [relationalBurden] using free.2.2.2

/-- Existence and obstruction use the same criterion. Constant reciprocal
fellowship witnesses existence for an unbounded future. -/
theorem eternal_communion_possible_iff (inherent : ℝ≥0) (q : Training)
    (work : List Practice) (start : ℕ) :
    (∃ h, CommunionTelos h start ∧ PeaceFrom inherent h start (q.train work)) ↔
      inherent = 0 ∧ q.remaining.Sublist work := by
  constructor
  · rintro ⟨h, telos, peace⟩
    exact (communion_peace_iff inherent h start q work telos).mp peace
  · intro compatible
    let h : ℕ → Fellowship := fun _ => ⟨1, 1⟩
    have telos : CommunionTelos h start := fun _ _ => by norm_num [h, Fellowship.mutual]
    exact ⟨h, telos, (communion_peace_iff inherent h start q work telos).mpr compatible⟩

/-- An unreturned offer can endure without appropriation. Cessation alone
therefore cannot supply the interpersonal good required by the communion telos. -/
theorem peace_without_reciprocity (inherent : ℝ≥0) (start : ℕ) :
    ∃ h, (∀ t, (h t).offered = 1) ∧ PeaceFrom inherent h start .panna ∧
      ¬ CommunionTelos h start := by
  let h : ℕ → Fellowship := fun _ => ⟨1, 0⟩
  have free : Nibbana .panna :=
    (nibbana_iff_training .panna []).2 (List.nil_sublist _)
  refine ⟨h, fun _ => rfl, ?_, ?_⟩
  · intro t _ later o
    simpa [relationalBurden, h, Fellowship.mutual] using (free later o).2.2.2
  · intro telos
    simpa [h, Fellowship.mutual] using telos start le_rfl

end

end DDF.Rivals.TheravadaKarmaAndRebirth
