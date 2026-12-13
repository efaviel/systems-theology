import DDF.FrontierDiscovery.ConstitutiveBearerTwoClockRestorationAndStagePrivation
import DDF.Theology.NewCreationResurrectionAndContinuity
import DDF.Extensions.AttachmentAndTraumaDynamics
import DDF.Extensions.ProportionalJusticeAndRestorativeGame

/-!
# Q19. What can a wound still tell us when it can no longer hurt us?

John 20:19-29, Isaiah 65:16-18 and Revelation 21:1-6. Why does the resurrected
Jesus still have wounds if heaven removes suffering? Can God preserve complete
historical truth and ownership while removing every mechanism by which the past
keeps injuring a person? Can two honest witnesses retain a shared event but
experience it differently? Does genuine redress require preserving some information?

## Reading and answer

Peace comes before the display of Jesus' hands and side. The disciples rejoice
when they recognize him. Thomas missed that encounter. Jesus meets his stated
objection a week later and Thomas addresses him as Lord and God. John gives us
the invitation to touch, leaves the touch itself unreported, and blesses people
without this visual access. My reading is that Jesus can show them exactly what
was done to him because the one who suffered now stands before them alive and
offers peace. The marks serve recognition. No one can infer from the display how
they feel, whether they remain visible forever or whether another survivor must
exhibit anything. A perfect duplicate of the marks would still need a warrant
of identity.

Isaiah moves from former troubles hidden from sight to former things no longer
coming to mind, then to joy in Jerusalem. The stronger reading, actual loss of
access to some past events, deserves to remain open alongside a reading about
what commands attention. Revelation places the end of pain, mourning and death
in God's dwelling with humanity in a renewed creation. John describes an earlier
encounter. These texts do not specify one architecture of memory. I think God
can preserve whose story it is and what happened while ending its power to hurt.
A sufferer's perpetual rehearsal of the evidence would be a strange condition
to put on God's ability to do justice.

## What the model finds

* DDF's two clocks retain a historical graph. Excision protects against removed
  causes. A retained mark could still activate a different route. We characterize
  when the active graph admits a closed region containing every cue and avoiding
  every injury endpoint. This tests indirect paths as well as direct edges.
  Every other surviving vertex can be reached in some graph with those same
  nodes. Excision by itself gives no guarantee about a mark that stays.
  Even keeping every node, a repair by pruning dependencies is possible
  precisely when every edge leaving some such region can be revised.
* DDF's bodily passage supplies a separate identity test. On the stated total
  transmission premise the renewed record reflects every modeled dated event
  and bond, including partner identity. A witness may have limited access to it.
  Two accurate reports can coincide even as two alarm trajectories diverge.
  Even two settled witnesses can learn different amounts. The same identifying
  evidence can eliminate many possibilities for one and none for the other.
  Thomas and the others did not have the same evidence at the first encounter.
* There is a cost to identifying memory with the thing that triggers alarm.
  Suppose a single integer signal is both the entire readable code and the
  input cue. After voluntary responsive care, zero residual load and release
  from either incoming mode permit exactly security + delivered + release + 1
  distinct levels, counting zero. More histories cannot all be distinguished.
  Separating the signal paths permits even an unbounded exact record with a
  bounded cue. In the example the cue still varies when the bound is positive.
* Take N distinct unit losses for the same recipient and good. Keep actual
  verdicts, usability and choices fixed and adequate. One signal must select
  one shipment covering every loss indistinguishable at that signal. At stock K
  the exact feasibility bound is N ≤ K times the number of safe levels. This is
  an allocation problem for an already adjudicated ledger. A common shipment
  can credit multiple real losses, paying separately for each. Nothing permits
  inventing a false verdict. Distinct victims cannot share a shipment even with
  unlimited stock. A controller allocating to the proper bearer therefore needs
  access to relevant distinctions, but they need not reside in felt distress,
  visible scars or the victim's report. The ledger itself still names losses.

## Limits and next test

Alarm and load are model variables. They do not exhaust suffering or imply a
clinical treatment. A complete inventory of harmful routes, the actual passage,
and God's manner of renewing a person are open premises. The graph result is
conditional on its chosen endpoints and edges. The numerical bound depends on
the deliberately restrictive direct coupling. Try replacing discrete levels
with noisy overlapping observations, heterogeneous claims and evolving cues.
Ask which families of records can share a remedy after every accessible replay
without giving a bystander access to the private history.

## Scripture references
* https://bible.usccb.org/bible/john/20 (19-29)
* https://www.biblegateway.com/passage/?search=Isaiah+65%3A16-18&version=NRSVUE
* https://bible.usccb.org/bible/revelation/21 (1-6)
-/

namespace DDF.Explorations.Q19

open DDF.FrontierDiscovery.ConstitutiveBearerTwoClockRestorationAndStagePrivation
open DDF.Theology.NewCreationResurrectionAndContinuity
open DDF.Extensions.AttachmentAndTraumaDynamics
open DDF.Extensions.ProportionalJusticeAndRestorativeGame
open DDF.Foundations.ResourceAllocationAndFairness
open DDF.Reality.HumanBecomingAndDevelopment
open DDF.Reality.JusticeRedressAndFinality

section Paths

variable {V : Type*}

/-- A local test for protection against *all* routes from a set of retained
cues. A cue that is itself an injury endpoint fails the test at length zero. -/
theorem protected_region_iff (g : CausalDAG V) (cues injuries : Set V) :
    (∃ region : Set V, cues ⊆ region ∧ Disjoint region injuries ∧
      ∀ ⦃x y⦄, x ∈ region → g.edge x y → y ∈ region) ↔
    ∀ x ∈ cues, ∀ y ∈ injuries, ¬ Relation.ReflTransGen g.edge x y := by
  constructor
  · rintro ⟨region, start, safe, closed⟩ x hx y hy path
    have inside : y ∈ region := by
      clear hy
      induction path with
      | refl => exact start hx
      | tail _ e ih => exact closed ih e
    exact Set.disjoint_left.mp safe inside hy
  · intro noPath
    refine ⟨{y | ∃ x ∈ cues, Relation.ReflTransGen g.edge x y},
      fun x hx => ⟨x, hx, .refl⟩, Set.disjoint_left.mpr ?_, ?_⟩
    · rintro y ⟨x, hx, path⟩ hy
      exact noPath x hx y hy path
    · rintro y z ⟨x, hx, path⟩ edge
      exact ⟨x, hx, path.tail edge⟩

/-- Choose which dependencies may change *before* asking for protection.
A successful revision exists exactly when a region can be drawn with every
outgoing edge revisable. The construction keeps even the revisable edges
within the region, outside it and entering it. Every vertex survives. -/
theorem repair_by_changing_edges_iff (g : CausalDAG V) (cues injuries : Set V)
    (revisable : V → V → Prop) :
    (∃ repaired : CausalDAG V, repaired.nodes = g.nodes ∧
      (∀ x y, repaired.edge x y → g.edge x y) ∧
      (∀ x y, g.edge x y → ¬ revisable x y → repaired.edge x y) ∧
      ∀ x ∈ cues, ∀ y ∈ injuries, ¬ Relation.ReflTransGen repaired.edge x y) ↔
    ∃ region : Set V, cues ⊆ region ∧ Disjoint region injuries ∧
      ∀ x y, g.edge x y → x ∈ region → y ∉ region → revisable x y := by
  constructor
  · rintro ⟨repaired, _, _, keep, safe⟩
    obtain ⟨region, starts, clean, closed⟩ :=
      (protected_region_iff repaired cues injuries).mpr safe
    refine ⟨region, starts, clean, ?_⟩
    intro x y edge inside outside
    by_contra fixed
    exact outside (closed inside (keep x y edge fixed))
  · rintro ⟨region, starts, clean, crossing⟩
    let repaired : CausalDAG V := {
      nodes := g.nodes
      edge := fun x y => g.edge x y ∧ (x ∈ region → y ∈ region)
      edge_mem_left := fun h => g.edge_mem_left h.1
      edge_mem_right := fun h => g.edge_mem_right h.1
      rank := g.rank
      rank_lt_of_edge := fun h => g.rank_lt_of_edge h.1 }
    refine ⟨repaired, rfl, fun _ _ h => h.1, ?_,
      (protected_region_iff repaired cues injuries).mp
        ⟨region, starts, clean, fun _ _ inside h => h.2 inside⟩⟩
    intro x y edge fixed
    refine ⟨edge, fun inside => ?_⟩
    by_contra outside
    exact fixed (crossing x y edge inside outside)

/-- The historical occasion remains. Excision covers every discarded source.
For a retained mark, every injury downstream of it needs a separate check. -/
theorem history_and_protection_iff [DecidableEq V] (st : TwoClockState V)
    (p : PersonalPartition V) (before : st.livingConfig = p.config)
    (r : RestorationOperator V p.corrupted) (g : CausalDAG V)
    (nodes : g.nodes = r.restoredConfig st.livingConfig)
    {source mark : V} (bad : source ∈ p.corrupted) (keep : mark ∈ p.preservedGoods)
    (past : HistoricalOccasion st.histGraph source mark) (injuries : Set V) :
    let after := st.applyRestoration r g nodes
    HistoricalOccasion after.histGraph source mark ∧
      p.bearer ∈ after.livingConfig ∧ mark ∈ after.livingConfig ∧
      (∀ x ∈ p.corrupted, ∀ y, ¬ SustainingAncestor after.sustainingGraph x y) ∧
      ((∃ region : Set V, mark ∈ region ∧ Disjoint region injuries ∧
         ∀ ⦃x y⦄, x ∈ region → g.edge x y → y ∈ region) ↔
        ∀ y ∈ injuries, ¬ Relation.ReflTransGen g.edge mark y) := by
  have hn : g.nodes = r.restoredConfig p.config := by rw [nodes, before]
  obtain ⟨_, _, bearer, _, retained, _⟩ :=
    historical_occasion_not_sustaining_of_excision g p r hn bad keep
  refine ⟨past, ?_, ?_, ?_, ?_⟩
  · change p.bearer ∈ r.restoredConfig st.livingConfig
    rwa [before]
  · change mark ∈ r.restoredConfig st.livingConfig
    rwa [before]
  · intro x hx y path
    have live := g.left_mem_of_path path
    rw [hn] at live
    exact Finset.disjoint_left.mp (r.restoredConfig_disjoint_corrupted _) live hx
  · simpa only [Set.singleton_subset_iff, Set.forall_mem_singleton] using
      protected_region_iff g {mark} injuries

/-- A surviving vertex set alone leaves every distinct live target
reachable in some compatible sustaining graph. A single edge suffices.
If injury is an output of a retained faculty, protection therefore needs
evidence about the edges. -/
theorem possible_route_iff [DecidableEq V] (p : PersonalPartition V)
    (r : RestorationOperator V p.corrupted) {mark target : V}
    (keep : mark ∈ p.preservedGoods) (different : mark ≠ target) :
    (∃ g : CausalDAG V, g.nodes = r.restoredConfig p.config ∧
      SustainingAncestor g mark target) ↔ target ∈ r.restoredConfig p.config := by
  constructor
  · rintro ⟨g, nodes, path⟩
    rw [← nodes]
    exact g.right_mem_of_path path
  · intro live
    let g : CausalDAG V := {
      nodes := r.restoredConfig p.config
      edge := fun x y => x = mark ∧ y = target
      edge_mem_left := by
        rintro x y ⟨rfl, rfl⟩
        exact r.preserves_goods p keep
      edge_mem_right := by
        rintro x y ⟨rfl, rfl⟩
        exact live
      rank := fun x => if x = mark then 0 else 1
      rank_lt_of_edge := by
        rintro x y ⟨rfl, rfl⟩
        simp [Ne.symm different] }
    exact ⟨g, rfl, .single ⟨rfl, rfl⟩⟩

end Paths

section Record

variable {A B Event Bond : Type*}

/-- Read the earthly part of a renewed record back along bodily transmission.
A partner name travels through the very same embedding as its owner. -/
theorem read_back_owned_history (p : Passage A B) (total : p.Total)
    (e : EarthlyPhase A Event Bond) (later : B → Record B Event Bond) (a : A) :
    p.sameBearer a (p.returnBody total a) ∧
    ∀ age day, day ≤ p.lastDay →
      (p.carry total) ⁻¹' ((renew p e later).memory age (p.returnBody total a) day) =
        e.history a day := by
  have edge := p.returnBody_spec total a
  have mem := renew_remembers p e later edge (fun _ _ _ other _ => total other)
  refine ⟨(p.continuity_tests ..).1.mpr edge, ?_⟩
  intro age day past
  exact Set.ext fun q => historical_fact_iff p e _ mem total age day past q

variable {X M U W : Type*}

/-- The physical mark, each witness's access, the resulting reports, and
the pressure the common encounter induces are separate operations. -/
theorem concordant_reports_split_iff (b : Calibration) (initial : Alarm)
    (mark : X → M) (see₁ : M → U) (see₂ : M → W) (say₁ : U → X) (say₂ : W → X)
    (accurate₁ : ∀ x, say₁ (see₁ (mark x)) = x)
    (accurate₂ : ∀ x, say₂ (see₂ (mark x)) = x) (stress : M → ℕ) (x : X) :
    let p := stress (mark x)
    (∃ u v, say₁ (see₁ (mark x)) = say₂ (see₂ (mark x)) ∧
      b.replay initial [u, p] ≠ b.replay initial [v, p]) ↔
    b.release < p ∧ p < b.trip := by
  simp only [accurate₁, accurate₂, true_and, b.reachable_split_iff]

end Record

section Signals

variable {X : Type*}

/-- The old alarm can start in either mode. The stronger demand of zero
carried load is tracked separately from the observable alarm. -/
def Quiet (b : Calibration) (f : FormationState) (cue : X → ℕ) : Prop :=
  f.traumaLoad = 0 ∧ ∀ x old, b.sample old (pressure f (cue x)) = .settled

def levels (b : Calibration) (s : State) (ps : List (Pipeline ℕ)) : ℕ :=
  s.formation.attachmentSecurity + delivered ps + b.release + 1

theorem quiet_iff (b : Calibration) (s : State) (c : ℕ) (ps : List (Pipeline ℕ))
    (cue : X → ℕ) :
    Quiet b (course b s c ps).formation cue ↔
      s.formation.traumaLoad ≤ delivered ps ∧ ∀ x, cue x < levels b s ps := by
  obtain ⟨sec, load, _⟩ := course_balance b s c ps
  unfold Quiet levels
  constructor
  · rintro ⟨empty, settled⟩
    refine ⟨by omega, fun x => ?_⟩
    have low := (b.sample_settled_iff .guarded _).mp (settled x .guarded)
    simp only [reduceCtorEq, false_and, or_false, pressure] at low
    omega
  · rintro ⟨enough, bound⟩
    refine ⟨by omega, fun x old => (b.sample_settled_iff old _).mpr (Or.inl ?_)⟩
    specialize bound x
    unfold pressure
    omega

/-- Any nonempty finite replay settles even from a guarded start, with no
assumption on the order, multiplicity or length of the remembered sequence.
This relay holds the repaired formation fixed during replay. -/
theorem quiet_every_replay (b : Calibration) (f : FormationState) (cue : X → ℕ)
    (h : Quiet b f cue) (old : Alarm) (xs : List X) (nonempty : xs ≠ []) :
    b.replay old (xs.map fun x => pressure f (cue x)) = .settled := by
  induction xs generalizing old with
  | nil => exact (nonempty rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => exact h.2 x old
    | cons y ys => exact ih _ (by simp)

/-- Sharp limit when no independent channel is allowed. The same number
must distinguish every history and also be safe as the raw cue. -/
theorem direct_code_iff (X : Type*) [Fintype X] [Nonempty X]
    (b : Calibration) (s : State) (c : ℕ) (ps : List (Pipeline ℕ)) :
    (∃ (mark : X → ℕ) (report : ℕ → X), Function.LeftInverse report mark ∧
      Quiet b (course b s c ps).formation mark) ↔
      s.formation.traumaLoad ≤ delivered ps ∧ Fintype.card X ≤ levels b s ps := by
  constructor
  · rintro ⟨mark, report, exactRead, safe⟩
    obtain ⟨enough, bound⟩ := (quiet_iff ..).mp safe
    let code : X → Fin (levels b s ps) := fun x => ⟨mark x, bound x⟩
    have inj : Function.Injective code := fun _ _ eq =>
      exactRead.injective (congrArg Fin.val eq)
    exact ⟨enough, by simpa using Fintype.card_le_of_injective code inj⟩
  · rintro ⟨enough, size⟩
    let mark (x : X) := (Fintype.equivFin X x).val
    have inj : Function.Injective mark := fun _ _ eq =>
      (Fintype.equivFin X).injective (Fin.ext eq)
    exact ⟨mark, Function.invFun mark, Function.leftInverse_invFun inj,
      (quiet_iff ..).mpr ⟨enough, fun x => (Fintype.equivFin X x).isLt.trans_le size⟩⟩

/-- Even the entire unbounded stream of natural labels can be recovered
exactly while one branch of the readout saturates. Direct coupling fails.
The result uses neither deletion of labels nor a bound on the labels. -/
theorem saturating_branch (b : Calibration) (s : State) (c : ℕ) (ps : List (Pipeline ℕ))
    (enough : s.formation.traumaLoad ≤ delivered ps) :
    let view := fun n : ℕ => (n, min n (levels b s ps - 1))
    Function.LeftInverse Prod.fst view ∧
      Quiet b (course b s c ps).formation (fun n => (view n).2) ∧
      ¬ Quiet b (course b s c ps).formation (id : ℕ → ℕ) := by
  refine ⟨fun _ => rfl, (quiet_iff ..).mpr ⟨enough, ?_⟩, ?_⟩
  · intro n
    exact lt_of_le_of_lt (min_le_right _ _) (by unfold levels; omega)
  · intro raw
    exact Nat.lt_irrefl _ (((quiet_iff ..).mp raw).2 (levels b s ps))

/-- Even when both alarms settle, recognition can be confirmation for one
and a disclosure for another. Measure the difference by how many previously
live alternatives the very same observation excludes. The mark need only
identify this event among the larger set of alternatives. -/
theorem settled_witnesses_learn_differently {M : Type*} [DecidableEq M]
    (b : Calibration) (f : FormationState) (mark : X → M) (cue : M → ℕ)
    (safe : Quiet b f (cue ∘ mark)) (x : X) (narrow broad : Finset X)
    (prior : x ∈ narrow) (more : narrow ⊂ broad)
    (specific : ∀ y ∈ broad, mark y = mark x → y = x) :
    let after := fun s : Finset X => s.filter fun y => mark y = mark x
    after narrow = {x} ∧ after broad = {x} ∧
      narrow.card - (after narrow).card < broad.card - (after broad).card ∧
      ∀ old, b.sample old (pressure f (cue (mark x))) = .settled := by
  intro after
  have sub : narrow ⊆ broad := (Finset.ssubset_iff_subset_ne.mp more).1
  have identify (s : Finset X) (incl : s ⊆ broad) (here : x ∈ s) : after s = {x} := by
    ext y
    rw [Finset.mem_singleton]
    exact ⟨fun h => specific y (incl (Finset.mem_filter.mp h).1) (Finset.mem_filter.mp h).2,
      fun eq => eq.symm ▸ Finset.mem_filter.mpr ⟨here, rfl⟩⟩
  have left := identify narrow sub prior
  have right := identify broad (Finset.Subset.refl _) (sub prior)
  refine ⟨left, right, ?_, safe.2 x⟩
  rw [left, right, Finset.card_singleton]
  have size := Finset.card_lt_card more
  have pos := Finset.card_pos.mpr ⟨x, prior⟩
  omega

end Signals

section Justice

variable {A B I G C R X M O : Type*}

/-- An observation that selects a single effective shipment cannot merge
claims of different original bearers. Even the entire post-return budget is
irrelevant to this obstruction. The observation can include private side data. -/
theorem redress_separates_original_owners (p : Passage A B) (owner : X → A)
    (loss : X → VictimLoss B I G C)
    (lineage : ∀ x, p.Warranted (owner x) (loss x).wrong.victim)
    (mark : X → M) (access : M → O) (plan : O → Redress B I G C R)
    (verdict : Verdict B I)
    (works : ∀ x, EffectiveRedress verdict (loss x) (plan (access (mark x))))
    {x y : X} (same : access (mark x) = access (mark y)) :
    owner x = owner y := by
  have first : (plan (access (mark x))).deliveredTo = (loss x).wrong.victim :=
    works x .reachesVictim
  have second : (plan (access (mark y))).deliveredTo = (loss y).wrong.victim :=
    works y .reachesVictim
  rw [same] at first
  have equal := first.symm.trans second
  exact p.partialMatching.noFusion (equal ▸ lineage x) (lineage y)

variable [Fintype X]

/-- The ledger records *distinct* losses. A selector can distinguish them
only through one integer. The same credit allocation must work throughout
each fiber. -/
noncomputable def batch (loss : X → VictimLoss A I G C) (signal : X → ℕ) (n : ℕ) :
    Finset (VictimLoss A I G C) := by
  classical
  exact (Finset.univ.filter fun x => signal x = n).image loss

/-- The individual, non-quantity terms are exposed so that the counting
theorem cannot supply consent, agency, a verdict, or a recipient by fiat. -/
def TermsFit (t : DeliveryTerms A I G C) (loss : X → VictimLoss A I G C) : Prop :=
  ∀ x, t.recipient = (loss x).wrong.victim ∧ t.good = (loss x).deprivedGood ∧
    t.usable (loss x).wrong.victim (loss x).deprivedGood ∧
    TruthfulCondemnation t.verdict (loss x).wrong ∧
    (loss x).lostChoice ∈ t.choices (loss x).wrong.victim

theorem batch_iff (t : DeliveryTerms A I G C) (loss : X → VictimLoss A I G C)
    (distinct : Function.Injective loss) (unit : ∀ x, (loss x).required = 1)
    (fit : TermsFit t loss) (signal : X → ℕ) (n : ℕ) :
    t.CanComplete Unit (batch loss signal n) ↔
      (Finset.univ.filter fun x => signal x = n).card ≤ t.stock := by
  classical
  have amount : (∑ l ∈ batch loss signal n, l.required) =
      (Finset.univ.filter fun x => signal x = n).card := by
    unfold batch
    rw [Finset.sum_image distinct.injOn]
    simp [unit]
  rw [DeliveryTerms.canComplete_iff, amount]
  refine ⟨And.left, fun enough => ⟨enough, fun _ => ⟨()⟩, ?_⟩⟩
  intro l hl
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hl
  exact fit x

/-- A sharp resource and information tradeoff. Necessity partitions the
ledger by the observed cue. For sufficiency, embed the losses in a rectangle
of safe levels by available units. Only the first coordinate is observed.
The second certifies capacity, and DDF constructs the common credit function. -/
theorem quiet_redress_iff (t : DeliveryTerms A I G C) (loss : X → VictimLoss A I G C)
    (distinct : Function.Injective loss) (unit : ∀ x, (loss x).required = 1)
    (fit : TermsFit t loss) (b : Calibration) (s : State) (c : ℕ) (ps : List (Pipeline ℕ)) :
    (∃ signal : X → ℕ, Quiet b (course b s c ps).formation signal ∧
      ∀ n, t.CanComplete Unit (batch loss signal n)) ↔
      s.formation.traumaLoad ≤ delivered ps ∧ Fintype.card X ≤ levels b s ps * t.stock := by
  classical
  constructor
  · rintro ⟨signal, safe, pay⟩
    obtain ⟨enough, bound⟩ := (quiet_iff ..).mp safe
    refine ⟨enough, ?_⟩
    calc
      Fintype.card X = ∑ n ∈ Finset.range (levels b s ps),
          (Finset.univ.filter fun x => signal x = n).card :=
        Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (f := signal)
          (t := Finset.range (levels b s ps)) (fun x _ => Finset.mem_range.mpr (bound x))
      _ ≤ ∑ _n ∈ Finset.range (levels b s ps), t.stock :=
        Finset.sum_le_sum fun n _ => (batch_iff t loss distinct unit fit signal n).mp (pay n)
      _ = _ := by simp
  · rintro ⟨enough, size⟩
    obtain ⟨place⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card X ≤ Fintype.card (Fin (levels b s ps) × Fin t.stock) by
        simpa using size)
    let code : X → ℕ := fun x => (place x).1.val
    refine ⟨code, (quiet_iff ..).mpr ⟨enough, fun x => (place x).1.isLt⟩, fun n =>
      (batch_iff t loss distinct unit fit code n).mpr ?_⟩
    let group := Finset.univ.filter fun x => code x = n
    let slot : X → Fin t.stock := fun x => (place x).2
    have unique : Set.InjOn slot (group : Set X) := by
      intro x hx y hy eq
      have ex := (Finset.mem_filter.mp hx).2
      have ey := (Finset.mem_filter.mp hy).2
      exact place.injective (Prod.ext (Fin.ext (ex.trans ey.symm)) eq)
    change group.card ≤ t.stock
    rw [← Finset.card_image_of_injOn unique]
    simpa using Finset.card_le_univ (group.image slot)

end Justice

#print axioms history_and_protection_iff
#print axioms repair_by_changing_edges_iff
#print axioms possible_route_iff
#print axioms read_back_owned_history
#print axioms concordant_reports_split_iff
#print axioms quiet_every_replay
#print axioms direct_code_iff
#print axioms saturating_branch
#print axioms settled_witnesses_learn_differently
#print axioms redress_separates_original_owners
#print axioms quiet_redress_iff

end DDF.Explorations.Q19
