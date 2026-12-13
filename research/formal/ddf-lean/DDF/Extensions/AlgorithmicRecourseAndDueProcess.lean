import DDF.Foundations.CausalGraphsAndProvenance
import DDF.Reality.InstitutionsPowerAndAccountability
import Mathlib.Order.Interval.Finset.Nat

/-!
# Auditing automated public decisions

A finite audit checks issued decisions against independently established outcomes. For a
single contested case, an ordered copy log determines which original records can affect
replay. A human reviewer can replace a verdict on the routes covered by a timely order
and by the reviewer's delegation. Time is discrete, and a posting at the cutoff counts.
-/

namespace DDF.Extensions.AlgorithmicRecourseAndDueProcess

open DDF.Foundations.CausalGraphsAndProvenance
open DDF.Reality.InstitutionsPowerAndAccountability

namespace Audit

variable {Case : Type*} [DecidableEq Case]

/-- Cases in the docket whose issued outcome differs from the warranted outcome. -/
def errors (docket : Finset Case) (issued warranted : Case → Bool) : Finset Case :=
  docket.filter fun i => issued i ≠ warranted i

/-- A completion must respect every adjudicated label, including labels outside the docket. -/
def Compatible (checked : Finset Case) (label truth : Case → Bool) : Prop :=
  ∀ i ∈ checked, truth i = label i

/-- The audit identifies an interval of error sets under inclusion. Every set in that
interval is realized by a single total ground truth. -/
theorem compatible_error_sets_iff (docket checked : Finset Case) (issued label : Case → Bool)
    (candidate : Finset Case) :
    (∃ truth, Compatible checked label truth ∧ errors docket issued truth = candidate) ↔
      errors (docket ∩ checked) issued label ⊆ candidate ∧
      candidate ⊆ errors (docket ∩ checked) issued label ∪ (docket \ checked) := by
  constructor
  · rintro ⟨truth, agrees, rfl⟩
    constructor
    · intro i hi
      obtain ⟨⟨hd, hc⟩, bad⟩ := (Finset.mem_filter.mp hi).imp_left Finset.mem_inter.mp
      exact Finset.mem_filter.mpr ⟨hd, by simpa [agrees i hc] using bad⟩
    · intro i hi
      obtain ⟨hd, bad⟩ := Finset.mem_filter.mp hi
      by_cases hc : i ∈ checked
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_inter.mpr ⟨hd, hc⟩, by simpa [agrees i hc] using bad⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hd, hc⟩)
  · rintro ⟨lower, upper⟩
    let truth (i : Case) :=
      if i ∈ checked then label i else if i ∈ candidate then !(issued i) else issued i
    refine ⟨truth, fun i hi => by simp [truth, hi], ?_⟩
    ext i
    constructor
    · intro hi
      obtain ⟨hd, bad⟩ := Finset.mem_filter.mp hi
      by_cases hc : i ∈ checked
      · exact lower (Finset.mem_filter.mpr
          ⟨Finset.mem_inter.mpr ⟨hd, hc⟩, by simpa [truth, hc] using bad⟩)
      · by_contra absent
        exact bad (by simp [truth, hc, absent])
    · intro hi
      rcases Finset.mem_union.mp (upper hi) with audited | unseen
      · obtain ⟨⟨hd, hc⟩, bad⟩ := (Finset.mem_filter.mp audited).imp_left Finset.mem_inter.mp
        exact Finset.mem_filter.mpr ⟨hd, by simpa [truth, hc] using bad⟩
      · obtain ⟨hd, hc⟩ := Finset.mem_sdiff.mp unseen
        exact Finset.mem_filter.mpr ⟨hd, by cases hv : issued i <;> simp [truth, hc, hi, hv]⟩

/-- Sharp bounds on the error count, including all intermediate counts. -/
theorem compatible_error_counts_iff (docket checked : Finset Case) (issued label : Case → Bool)
    (n : ℕ) :
    (∃ truth, Compatible checked label truth ∧ (errors docket issued truth).card = n) ↔
      (errors (docket ∩ checked) issued label).card ≤ n ∧
      n ≤ (errors (docket ∩ checked) issued label).card + (docket \ checked).card := by
  let known := errors (docket ∩ checked) issued label
  let unknown := docket \ checked
  have apart : Disjoint known unknown := by
    apply Finset.disjoint_left.mpr
    intro i hk hu
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_inter.mp (Finset.mem_filter.mp hk).1).2
  constructor
  · rintro ⟨truth, agrees, rfl⟩
    obtain ⟨lo, hi⟩ := (compatible_error_sets_iff docket checked issued label _).1
      ⟨truth, agrees, rfl⟩
    exact ⟨Finset.card_le_card lo,
      (Finset.card_le_card hi).trans_eq (Finset.card_union_of_disjoint apart)⟩
  · change known.card ≤ n ∧ n ≤ known.card + unknown.card → _
    rintro ⟨lo, hi⟩
    obtain ⟨extra, sub, size⟩ := Finset.exists_subset_card_eq
      (show n - known.card ≤ unknown.card by omega)
    obtain ⟨truth, agrees, realized⟩ :=
      (compatible_error_sets_iff docket checked issued label (known ∪ extra)).2
        ⟨Finset.subset_union_left, Finset.union_subset_union_right sub⟩
    refine ⟨truth, agrees, ?_⟩
    rw [realized, Finset.card_union_of_disjoint (apart.mono_right sub), size]
    omega

/-- Exact identification of the count for arbitrary binary ground truth requires
checking every case in the docket. Even one unchecked case permits two counts. -/
theorem error_count_identified_iff (docket checked : Finset Case) (issued label : Case → Bool) :
    (∃! n, ∃ truth, Compatible checked label truth ∧ (errors docket issued truth).card = n) ↔
      docket ⊆ checked := by
  let k := (errors (docket ∩ checked) issued label).card
  have possible := compatible_error_counts_iff docket checked issued label
  constructor
  · rintro ⟨n, _, unique⟩
    have low := unique k ((possible k).2 ⟨le_rfl, Nat.le_add_right ..⟩)
    have high := unique (k + (docket \ checked).card)
      ((possible _).2 ⟨Nat.le_add_right .., le_rfl⟩)
    apply Finset.sdiff_eq_empty_iff_subset.mp
    exact Finset.card_eq_zero.mp (by omega)
  · intro sub
    have empty := Finset.sdiff_eq_empty_iff_subset.mpr sub
    refine ⟨k, (possible k).2 ⟨le_rfl, Nat.le_add_right ..⟩, fun n hn => ?_⟩
    obtain ⟨low, high⟩ := (possible n).1 hn
    exact le_antisymm (by simpa [empty, k] using high) low

/-- Knowing the total number of awards, even with a nonempty audit, can leave the
identity of the wrongly denied applicant undetermined. Both worlds have one false denial. -/
theorem equal_totals_hide_identity :
    ∃ a b : Fin 3 → Bool, Compatible {0} a b ∧
      (Finset.univ.filter (fun i => a i = true)).card = (Finset.univ.filter (fun i => b i = true)).card ∧
      errors Finset.univ (fun _ => false) a = {1} ∧
      errors Finset.univ (fun _ => false) b = {2} := by
  refine ⟨fun i => decide (i = 1), fun i => decide (i = 2), ?_, by decide, by decide, by decide⟩
  intro i hi
  obtain rfl := Finset.mem_singleton.mp hi
  decide

/-- One observed denial error and one observed correct award in a four-person docket
permit precisely one, two, or three errors across the whole docket. -/
theorem mixed_audit_exact_count_range (n : ℕ) :
    let issued := fun i : Fin 4 => decide (i = 1)
    (∃ truth, Compatible {0, 1} (fun _ => true) truth ∧
      (errors Finset.univ issued truth).card = n) ↔ 1 ≤ n ∧ n ≤ 3 := by
  dsimp only
  rw [compatible_error_counts_iff]
  rfl

/-- A fixed replay is warranted for every completion of an audit exactly when the
case was checked and replay is reliable for its checked label. An unchecked individual
has two audit-compatible truth assignments with opposite entitlements. -/
theorem certified_replay_iff {Site Rule : Type*} (f : DecisionFootprint Site Rule)
    (evaluate : Site ⊕ Rule → Bool) (checked : Finset Case) (label : Case → Bool) (i : Case) :
    (∀ truth, Compatible checked label truth → f.ReliableDecision evaluate (truth i)) ↔
      i ∈ checked ∧ f.ReliableDecision evaluate (label i) := by
  constructor
  · intro cert
    have baseline := cert label (fun _ _ => rfl)
    refine ⟨?_, baseline⟩
    by_contra absent
    let other := Function.update label i (!(label i))
    have consistent : Compatible checked label other := by
      intro j hj
      have distinct : j ≠ i := fun eq => absent (eq ▸ hj)
      exact Function.update_of_ne distinct _ _
    have clash := f.reliable_decision_unique baseline (cert other consistent)
    simp [other] at clash
  · rintro ⟨hi, reliable⟩ truth consistent
    rwa [consistent i hi]

end Audit

namespace Lineage

variable {Site Record Verdict : Type*} [DecidableEq Site]

abbrev CopyStep (g : RankedDAG Site) := {e : Site × Site // g.edges e.1 e.2}

/-- Run the actual copy log on source identifiers to retain the last writer's provenance. -/
def origin (g : RankedDAG Site) (steps : List (CopyStep g)) : Site → Site :=
  DataLineage.applyCopies g id steps

/-- Interpreting values commutes with every copy, even with repeated destinations. -/
theorem map_applyCopies {Value : Type*} (g : RankedDAG Site) (steps : List (CopyStep g))
    (read : Record → Value) (store : Site → Record) :
    DataLineage.applyCopies g (read ∘ store) steps = read ∘ DataLineage.applyCopies g store steps := by
  induction steps generalizing store with
  | nil => rfl
  | cons step rest ih =>
    change DataLineage.applyCopies g
      (Function.update (read ∘ store) step.val.2 (read (store step.val.1))) rest = _
    have eq : Function.update (read ∘ store) step.val.2 (read (store step.val.1)) =
        read ∘ Function.update store step.val.2 (store step.val.1) := by
      funext i
      by_cases h : i = step.val.2
      · subst i
        simp
      · simp [h]
    rw [eq]
    exact ih _

/-- A single provenance run explains every possible initial database. -/
theorem applyCopies_eq_read_origin (g : RankedDAG Site) (steps : List (CopyStep g))
    (store : Site → Record) :
    DataLineage.applyCopies g store steps = store ∘ origin g steps :=
  map_applyCopies g steps store id

/-- Last-writer origins always have a directed path to the recipient. -/
theorem origin_reaches (g : RankedDAG Site) (steps : List (CopyStep g)) (v : Site) :
    g.Reach (origin g steps v) v := by
  suffices inv : ∀ (tags : Site → Site), (∀ i, g.Reach (tags i) i) →
      ∀ i, g.Reach (DataLineage.applyCopies g tags steps i) i by
    exact inv id (fun _ => .refl) v
  induction steps with
  | nil => exact fun _ h => h
  | cons step rest ih =>
    intro tags h
    apply ih
    intro i
    by_cases he : i = step.val.2
    · subst i
      simpa using (h step.val.1).tail step.property
    · simpa [Function.update_of_ne he] using h i

/-- Reachability exactly characterizes possible origin over all legal schedules. -/
theorem attainable_origin_iff (g : RankedDAG Site) (s v : Site) :
    (∃ steps, origin g steps v = s) ↔ g.Reach s v := by
  constructor
  · rintro ⟨steps, rfl⟩
    exact origin_reaches g steps v
  · intro path
    obtain ⟨final, chain⟩ := (DataLineage.propagation_iff_reachable g id s v).2 path
    obtain ⟨steps, run⟩ := chain.exists_schedule
    exact ⟨steps, (congrFun run v).trans chain.value_at_last⟩

/-- Revising one initial record changes a replay precisely when it supplied that replay
and the interpreter distinguishes the old and new records. -/
theorem changed_verdict_iff (g : RankedDAG Site) (steps : List (CopyStep g))
    (store : Site → Record) (s v : Site) (newValue : Record) (read : Record → Verdict) :
    read (DataLineage.applyCopies g (Function.update store s newValue) steps v) ≠
        read (DataLineage.applyCopies g store steps v) ↔
      origin g steps v = s ∧ read newValue ≠ read (store s) := by
  rw [applyCopies_eq_read_origin, applyCopies_eq_read_origin]
  by_cases h : origin g steps v = s <;> simp [Function.comp_apply, h]

end Lineage

/-- All times are offsets from issuance. Preparation follows notice. Service begins
after both filing and reviewer availability, and includes delivery of the signed order. -/
structure AppealWindow where
  notice : ℕ
  preparation : ℕ
  filingClose : ℕ
  reviewerReady : ℕ
  service : ℕ
  cutoff : ℕ

namespace AppealWindow

variable (w : AppealWindow)

def earliest := w.notice + w.preparation

def postedAt (filed : ℕ) := max filed w.reviewerReady + w.service

def Admissible (filed : ℕ) : Prop := w.earliest ≤ filed ∧ filed ≤ w.filingClose

instance (filed : ℕ) : Decidable (w.Admissible filed) :=
  inferInstanceAs (Decidable (_ ≤ _ ∧ _ ≤ _))

def Timely (filed : ℕ) : Prop := w.Admissible filed ∧ w.postedAt filed ≤ w.cutoff

instance (filed : ℕ) : Decidable (w.Timely filed) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∧ _ ≤ _))

/-- The three inequalities are separately observable feasibility tests. -/
theorem exists_timely_iff :
    (∃ filed, w.Timely filed) ↔ w.earliest ≤ w.filingClose ∧
      w.earliest + w.service ≤ w.cutoff ∧ w.reviewerReady + w.service ≤ w.cutoff := by
  simp only [Timely, Admissible, postedAt]
  constructor
  · rintro ⟨_, ⟨low, high⟩, finish⟩
    omega
  · rintro ⟨close, finish, ready⟩
    exact ⟨w.earliest, ⟨le_rfl, close⟩, by omega⟩

/-- A guarantee for every admissible filing requires capacity even at filing close.
The nonempty filing requirement excludes a guarantee obtained by closing intake. -/
theorem all_filings_timely_iff :
    ((∃ filed, w.Admissible filed) ∧ ∀ filed, w.Admissible filed → w.Timely filed) ↔
      w.earliest ≤ w.filingClose ∧ max w.filingClose w.reviewerReady + w.service ≤ w.cutoff := by
  constructor
  · rintro ⟨⟨_, low, high⟩, all⟩
    exact ⟨low.trans high, (all _ ⟨low.trans high, le_rfl⟩).2⟩
  · rintro ⟨openWindow, finish⟩
    refine ⟨⟨_, le_rfl, openWindow⟩, fun filed h => ⟨h, ?_⟩⟩
    exact (Nat.add_le_add_right (max_le_max_right w.reviewerReady h.2) _).trans finish

/-- Enumerate submissions which actually get a decision posted in time. -/
def timelyFilings : Finset ℕ := (Finset.range (w.filingClose + 1)).filter w.Timely

/-- Counting rather than merely finding a filing distinguishes a single usable tick
from a long opportunity to seek review. Truncated subtraction handles exhausted time. -/
theorem timely_filings_card :
    w.timelyFilings.card = if w.reviewerReady + w.service ≤ w.cutoff then
      min (w.filingClose + 1) (w.cutoff + 1 - w.service) - w.earliest else 0 := by
  by_cases capacity : w.reviewerReady + w.service ≤ w.cutoff
  · rw [ite_eq_left capacity]
    have interval : w.timelyFilings =
        Finset.Ico w.earliest (min (w.filingClose + 1) (w.cutoff + 1 - w.service)) := by
      ext filed
      simp only [timelyFilings, Finset.mem_filter, Finset.mem_range, Timely, Admissible,
        postedAt, Finset.mem_Ico]
      omega
    rw [interval, Nat.card_Ico]
  · rw [ite_eq_right capacity, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro filed hf
    have finish := (Finset.mem_filter.mp hf).2.2
    unfold postedAt at finish
    omega

end AppealWindow

/-- An authenticated human finding, with the set of replay routes named in the order.
The delegation registry independently specifies where each signer has authority. -/
structure ReviewOrder (Reviewer Site Rule Verdict : Type*) where
  signer : Reviewer
  finding : Verdict
  requested : Finset (Site ⊕ Rule)

namespace ReviewOrder

variable {Reviewer Site Rule Verdict : Type*} [DecidableEq Site] [DecidableEq Rule]
variable (o : ReviewOrder Reviewer Site Rule Verdict)
variable (delegated : Reviewer → Finset (Site ⊕ Rule)) (w : AppealWindow) (filed : ℕ)

/-- Routes on which the posted order can bind at the cutoff. -/
def effectiveScope : Finset (Site ⊕ Rule) :=
  if w.Timely filed then o.requested ∩ delegated o.signer else ∅

/-- Route-level verdict at the cutoff after enforcement of one signed order. -/
def afterReview (base : Site ⊕ Rule → Verdict) (s : Site ⊕ Rule) : Verdict :=
  if s ∈ o.effectiveScope delegated w filed then o.finding else base s

variable [DecidableEq Verdict] (f : DecisionFootprint Site Rule)
  (base : Site ⊕ Rule → Verdict) (truth : Verdict)

/-- Uncovered errors survive. An incorrect finding also infects every covered operative route,
including routes whose original verdict was correct. -/
theorem stale_after_review :
    f.staleSources (o.afterReview delegated w filed base) truth =
      let scope := o.effectiveScope delegated w filed
      (f.staleSources base truth \ scope) ∪
      (if o.finding = truth then ∅ else f.operative ∩ scope) := by
  dsimp only
  apply Finset.ext
  intro s
  have membership (evaluate : Site ⊕ Rule → Verdict) :
      s ∈ f.staleSources evaluate truth ↔ s ∈ f.operative ∧ evaluate s ≠ truth :=
    Finset.mem_filter
  rw [membership, Finset.mem_union, Finset.mem_sdiff, membership]
  by_cases hs : s ∈ o.effectiveScope delegated w filed <;> by_cases hg : o.finding = truth <;>
    simp [afterReview, hs, hg]

/-- Reliability allows a mistaken order only if it binds no operative route. -/
theorem reliable_after_review_iff :
    f.ReliableDecision (o.afterReview delegated w filed base) truth ↔
      let scope := o.effectiveScope delegated w filed
      f.operative.Nonempty ∧ f.staleSources base truth ⊆ scope ∧
      ((f.operative ∩ scope).Nonempty → o.finding = truth) := by
  dsimp only
  rw [f.reliable_iff_live_and_agrees]
  constructor
  · rintro ⟨live, correct⟩
    refine ⟨live, ?_, ?_⟩
    · intro s hs
      obtain ⟨active, wrong⟩ := Finset.mem_filter.mp hs
      by_contra absent
      exact wrong (by simpa [afterReview, absent] using correct s active)
    · rintro ⟨s, hs⟩
      obtain ⟨active, included⟩ := Finset.mem_inter.mp hs
      simpa [afterReview, included] using correct s active
  · rintro ⟨live, cover, finding⟩
    refine ⟨live, fun s active => ?_⟩
    by_cases hs : s ∈ o.effectiveScope delegated w filed
    · simpa [afterReview, hs] using finding ⟨s, Finset.mem_inter.mpr ⟨active, hs⟩⟩
    · simp only [afterReview, ite_eq_right hs]
      exact by_contra fun wrong => hs (cover (Finset.mem_filter.mpr ⟨active, wrong⟩))

/-- In the presence of an actual replay error, timeliness, a correct human finding,
requested coverage, and delegated coverage are independently necessary and jointly sufficient. -/
theorem repairs_existing_error_iff (error : (f.staleSources base truth).Nonempty) :
    f.ReliableDecision (o.afterReview delegated w filed base) truth ↔
      w.Timely filed ∧ o.finding = truth ∧
      f.staleSources base truth ⊆ o.requested ∧ f.staleSources base truth ⊆ delegated o.signer := by
  rw [o.reliable_after_review_iff]
  dsimp only
  obtain ⟨s, hs⟩ := error
  have active := (Finset.mem_filter.mp hs).1
  constructor
  · rintro ⟨_, cover, good⟩
    have included := cover hs
    have timely : w.Timely filed := by
      by_contra late
      simp [effectiveScope, late] at included
    have both : f.staleSources base truth ⊆ o.requested ∩ delegated o.signer := by
      simpa [effectiveScope, timely] using cover
    exact ⟨timely, good ⟨s, Finset.mem_inter.mpr ⟨active, included⟩⟩,
      fun _ h => (Finset.mem_inter.mp (both h)).1, fun _ h => (Finset.mem_inter.mp (both h)).2⟩
  · rintro ⟨timely, correct, request, authority⟩
    exact ⟨⟨s, active⟩, fun i hi => by
      simpa [effectiveScope, timely] using Finset.mem_inter.mpr ⟨request hi, authority hi⟩,
      fun _ => correct⟩

end ReviewOrder

/-- With a fixed registry, an applicant can obtain a reliable outcome through some single
signed order exactly when one available reviewer has jurisdiction over all outstanding errors.
The existential order expresses capacity to correct, without assuming reviewer accuracy. -/
theorem single_reviewer_feasible_iff {Reviewer Site Rule Verdict : Type*}
    [DecidableEq Site] [DecidableEq Rule] [DecidableEq Verdict]
    (roster : Finset Reviewer) (delegated : Reviewer → Finset (Site ⊕ Rule)) (w : AppealWindow)
    (f : DecisionFootprint Site Rule) (base : Site ⊕ Rule → Verdict) (truth : Verdict)
    (error : (f.staleSources base truth).Nonempty) :
    (∃ (o : ReviewOrder Reviewer Site Rule Verdict) (filed : ℕ), o.signer ∈ roster ∧
      f.ReliableDecision (o.afterReview delegated w filed base) truth) ↔
      (∃ filed, w.Timely filed) ∧ ∃ r ∈ roster, f.staleSources base truth ⊆ delegated r := by
  constructor
  · rintro ⟨o, filed, member, fixed⟩
    obtain ⟨onTime, _, _, cover⟩ :=
      (o.repairs_existing_error_iff delegated w filed f base truth error).1 fixed
    exact ⟨⟨filed, onTime⟩, o.signer, member, cover⟩
  · rintro ⟨⟨filed, onTime⟩, r, member, cover⟩
    let o : ReviewOrder Reviewer Site Rule Verdict := ⟨r, truth, f.staleSources base truth⟩
    exact ⟨o, filed, member, (o.repairs_existing_error_iff delegated w filed f base truth error).2
      ⟨onTime, rfl, Finset.Subset.rfl, cover⟩⟩

section Replay

open Lineage

variable {Site Rule Record Verdict Reviewer : Type*}
  [DecidableEq Site] [DecidableEq Rule] [DecidableEq Verdict]
variable (g : RankedDAG Site) (steps : List (CopyStep g)) (store : Site → Record)
  (read : Site → Record → Verdict) (policy : Rule → Verdict)

/-- A replay can consult a current replica or invoke a standing rule directly. -/
def replay : Site ⊕ Rule → Verdict :=
  Sum.elim (fun s => read s (DataLineage.applyCopies g store steps s)) policy

/-- Prospective error audit using just the original records, the copy log, and the rules. -/
def exposedRoutes (f : DecisionFootprint Site Rule) (truth : Verdict) : Finset (Site ⊕ Rule) :=
  (f.consulted.filter fun s => read s (store (origin g steps s)) ≠ truth).disjSum
    (f.active.filter fun k => policy k ≠ truth)

omit [DecidableEq Rule] in
theorem stale_replay_eq_exposed (f : DecisionFootprint Site Rule) (truth : Verdict) :
    f.staleSources (replay g steps store read policy) truth =
      exposedRoutes g steps store read policy f truth := by
  ext s
  cases s <;> simp [DecisionFootprint.staleSources, DecisionFootprint.operative, replay,
    exposedRoutes, applyCopies_eq_read_origin]

/-- End-to-end criterion for an enforceable correction of an existing error. All tests on
the right can be made before choosing a filing time or executing the copy schedule. -/
theorem auditable_recourse_iff (f : DecisionFootprint Site Rule) (truth : Verdict)
    (o : ReviewOrder Reviewer Site Rule Verdict) (delegated : Reviewer → Finset (Site ⊕ Rule))
    (w : AppealWindow) (error : (exposedRoutes g steps store read policy f truth).Nonempty) :
    (∃ filed, f.ReliableDecision
      (o.afterReview delegated w filed (replay g steps store read policy)) truth) ↔
      let exposed := exposedRoutes g steps store read policy f truth
      (w.earliest ≤ w.filingClose ∧ w.earliest + w.service ≤ w.cutoff ∧
        w.reviewerReady + w.service ≤ w.cutoff) ∧
      o.finding = truth ∧ exposed ⊆ o.requested ∧ exposed ⊆ delegated o.signer := by
  dsimp only
  have audit := stale_replay_eq_exposed g steps store read policy f truth
  have present := audit.symm ▸ error
  simp only [o.repairs_existing_error_iff delegated w _ f _ truth present, audit,
    exists_and_right, w.exists_timely_iff]

end Replay

namespace Examples

open Lineage

/-- Three offices, with permission to copy toward a higher-indexed office. -/
def offices : RankedDAG (Fin 3) where
  edges a b := a < b
  rank a := a.val
  rank_lt _ _ edge := edge

def firstHop : CopyStep offices := ⟨(0, 1), show (0 : Fin 3) < 1 by decide⟩
def secondHop : CopyStep offices := ⟨(1, 2), show (1 : Fin 3) < 2 by decide⟩
def directHop : CopyStep offices := ⟨(0, 2), show (0 : Fin 3) < 2 by decide⟩

def forwardLog := [firstHop, secondHop]
def backwardLog := forwardLog.reverse

/-- Only the source starts with the warranted award. -/
def initialAward (i : Fin 3) := decide (i = 0)

/-- The same two transfers deliver opposite verdicts under reversal. An additional
legal transfer from a stale office can even undo a successful direct delivery. -/
theorem transfer_order_and_overwrite :
    offices.Reach 0 2 ∧
      origin offices forwardLog 2 = 0 ∧ origin offices backwardLog 2 = 1 ∧
      DataLineage.applyCopies offices initialAward forwardLog 2 = true ∧
      DataLineage.applyCopies offices initialAward backwardLog 2 = false ∧
      DataLineage.applyCopies offices initialAward [directHop] 2 = true ∧
      DataLineage.applyCopies offices initialAward [directHop, secondHop] 2 = false := by
  exact ⟨.single directHop.property, by decide⟩

/-- Even a delivered change can preserve a verdict under a nonconstant interpreter.
A material change is visible only when the schedule delivers its source. -/
theorem revision_visibility_boundary :
    let view := fun steps n =>
      DataLineage.applyCopies offices (Function.update (fun _ => 0) 0 n) steps 2 % 2
    view forwardLog 0 = view forwardLog 2 ∧
      view forwardLog 0 ≠ view forwardLog 1 ∧ view backwardLog 0 = view backwardLog 1 := by
  decide

/-- Each failure misses its threshold by exactly one tick. -/
def thresholdWindow (intake applicant reviewer : Bool) : AppealWindow :=
  let notice := if applicant then 1 else 2
  ⟨notice, 1, if intake then notice + 1 else notice, if reviewer then 2 else 3, 1, 3⟩

/-- All eight combinations of the three feasibility tests occur. -/
theorem independent_timing_obstacles (intake applicant reviewer : Bool) :
    let w := thresholdWindow intake applicant reviewer
    (w.earliest ≤ w.filingClose ↔ intake = true) ∧
      (w.earliest + w.service ≤ w.cutoff ↔ applicant = true) ∧
      (w.reviewerReady + w.service ≤ w.cutoff ↔ reviewer = true) ∧
      ((∃ filed, w.Timely filed) ↔ intake = true ∧ applicant = true ∧ reviewer = true) := by
  dsimp only
  rw [AppealWindow.exists_timely_iff]
  cases intake <;> cases applicant <;> cases reviewer <;> decide

def hearingWindow (onTime : Bool) : AppealWindow :=
  ⟨1, 1, 4, 2, 2, if onTime then 4 else 3⟩

/-- Intake stays open for three filing ticks. Submission on the first tick posts
exactly at cutoff. One tick later the applicant can still file, but relief is late. -/
theorem filing_is_weaker_than_timely_relief :
    let w := hearingWindow true
    w.timelyFilings = {2} ∧ w.postedAt 2 = w.cutoff ∧
      w.Admissible 3 ∧ ¬ w.Timely 3 ∧ w.Admissible 4 := by
  decide

abbrev Route := Fin 3 ⊕ Unit
def replica : Route := .inl 2
def standingRule : Route := .inr ()
def footprint : DecisionFootprint (Fin 3) Unit := ⟨{0, 2}, {()}⟩
def verdicts (steps : List (CopyStep offices)) : Route → Bool :=
  replay offices steps initialAward (fun _ => id) (fun _ => false)

def scope (includesRule : Bool) : Finset Route :=
  if includesRule then {replica, standingRule} else {replica}

def order (finding includesRule : Bool) : ReviewOrder Unit (Fin 3) Unit Bool :=
  ⟨(), finding, scope includesRule⟩

/-- A mistaken replica and a standing denial supply two genuinely operative errors.
The four review requirements can be varied independently while preserving that docket. -/
theorem independent_override_conditions (onTime accurate requested authorized : Bool) :
    footprint.ReliableDecision
      ((order accurate requested).afterReview (fun _ => scope authorized)
        (hearingWindow onTime) 2 (verdicts backwardLog)) true ↔
      onTime = true ∧ accurate = true ∧ requested = true ∧ authorized = true := by
  rw [ReviewOrder.repairs_existing_error_iff _ _ _ _ _ _ _
    (show (footprint.staleSources (verdicts backwardLog) true).Nonempty from ⟨replica, by decide⟩)]
  cases onTime <;> cases accurate <;> cases requested <;> cases authorized <;> decide

/-- Forward delivery makes a rule-only order sufficient. Reversing that same log
restores a possible denial alongside a possible award under the identical order. -/
theorem delivery_changes_minimal_order :
    let ruleOnly : ReviewOrder Unit (Fin 3) Unit Bool := ⟨(), true, {standingRule}⟩
    let reviewed := fun log =>
      ruleOnly.afterReview (fun _ => scope true) (hearingWindow true) 2 (verdicts log)
    footprint.staleSources (verdicts forwardLog) true = {standingRule} ∧
      footprint.staleSources (verdicts backwardLog) true = {replica, standingRule} ∧
      footprint.ReliableDecision (reviewed forwardLog) true ∧
      footprint.PossibleDecision (reviewed backwardLog) true ∧
      footprint.PossibleDecision (reviewed backwardLog) false := by
  dsimp only
  refine ⟨by decide, by decide, ?_, ⟨standingRule, by decide, by decide⟩,
    ⟨replica, by decide, by decide⟩⟩
  apply (footprint.reliable_iff_live_and_agrees ..).2
  exact ⟨⟨standingRule, by decide⟩, by decide⟩

/-- Both reviewers together cover the errors, and a timely filing exists. Neither can
issue a single binding order that settles this case on every operative route. -/
theorem split_delegations_block_single_order :
    let registry : Bool → Finset Route := fun b => if b then {replica} else {standingRule}
    let roster : Finset Bool := Finset.univ
    let base := verdicts backwardLog
    footprint.staleSources base true = registry false ∪ registry true ∧
      (∃ filed, (hearingWindow true).Timely filed) ∧
      ¬ ∃ (o : ReviewOrder Bool (Fin 3) Unit Bool) (filed : ℕ), o.signer ∈ roster ∧
        footprint.ReliableDecision (o.afterReview registry (hearingWindow true) filed base) true := by
  dsimp only
  refine ⟨by decide, ⟨2, by decide⟩, ?_⟩
  rw [single_reviewer_feasible_iff _ _ _ _ _ _
    (show (footprint.staleSources (verdicts backwardLog) true).Nonempty from ⟨replica, by decide⟩)]
  intro h
  exact (by decide : ¬ ∃ r ∈ (Finset.univ : Finset Bool),
    footprint.staleSources (verdicts backwardLog) true ⊆
      (if r then {replica} else {standingRule})) h.2

/-- A mistaken order can create errors where every replay used to agree. The very
same order arriving late leaves that initially sound decision reliable. -/
theorem mistaken_override_can_create_error :
    let review := fun onTime => (order false true).afterReview
      (fun _ => scope true) (hearingWindow onTime) 2 (fun _ => true)
    footprint.ReliableDecision (review false) true ∧
      footprint.staleSources (review true) true = {replica, standingRule} ∧
      footprint.PossibleDecision (review true) true ∧
      footprint.PossibleDecision (review true) false := by
  dsimp only
  refine ⟨?_, by decide, ⟨.inl 0, by decide, by decide⟩, ⟨replica, by decide, by decide⟩⟩
  apply (footprint.reliable_iff_live_and_agrees ..).2
  exact ⟨⟨replica, by decide⟩, by decide⟩

/-- An empty decision footprint defeats a correct, timely, fully delegated order even
though it has no stale routes. The case still lacks an operative award. -/
theorem empty_replay_defeats_review :
    let empty : DecisionFootprint (Fin 3) Unit := ⟨∅, ∅⟩
    let evaluated := (order true true).afterReview (fun _ => Finset.univ) (hearingWindow true) 2
      (verdicts backwardLog)
    (hearingWindow true).Timely 2 ∧ empty.staleSources evaluated true = ∅ ∧
      ¬ empty.ReliableDecision evaluated true := by
  dsimp only
  exact ⟨by decide, by decide, DecisionFootprint.empty_footprint_has_no_reliable_decision _
    (by decide) _ _⟩

end Examples

end DDF.Extensions.AlgorithmicRecourseAndDueProcess
