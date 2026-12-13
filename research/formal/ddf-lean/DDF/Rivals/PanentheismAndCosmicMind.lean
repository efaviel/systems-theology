import DDF.Foundations.ModalAndOntology
import DDF.Reality.GroundAndContingency
import DDF.Reality.GoodPrivationAndSuffering
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Panentheism and cosmic consciousness

The primitive state is a field of first-person contents belonging to one cosmic subject.
A creature experiences the field on a finite region. Two perspectives can share a token
of experience, and a site outside the entire embodied world belongs to the same life.
Physical reports can be functions of this field. This is a model of phenomenal priority,
with no transition from a wholly nonexperiential base in its construction.

The modal question concerns a subject able to exist without creating. The moral question
concerns the subject to whom an act is imputable. Sites index occurrences, whereas moral
verdicts are indexed by subjects and acts. Sharing an occurrence alone settles neither
the identity of its author nor the author's degree of responsibility.
-/

namespace DDF.Rivals.PanentheismAndCosmicMind

open DDF.Foundations.ModalAndOntology
open DDF.Reality.GroundAndContingency
open DDF.Reality.GoodPrivationAndSuffering (DistressTrace distress_burden_pos_iff)
open scoped BigOperators NNReal ENNReal

variable {C S V W G E : Type*}

/-- The type of sites is the whole divine life. A site can occur in several creaturely
perspectives. The witness of transcendence lies outside all of them simultaneously. -/
structure Interior (C S : Type*) where
  part : C → Finset S
  inhabited : ∀ c, (part c).Nonempty
  beyond : ∃ s, ∀ c, s ∉ part c

namespace Interior

variable (I : Interior C S)

/-- The embodied world, taking each shared site just once. -/
def world : Set S := {s | ∃ c, s ∈ I.part c}

theorem world_proper : I.world ⊂ Set.univ := by
  obtain ⟨s, hs⟩ := I.beyond
  refine ⟨Set.subset_univ _, fun h => ?_⟩
  obtain ⟨d, hd⟩ := h (Set.mem_univ s)
  exact hs d hd

theorem part_proper (c : C) : (I.part c : Set S).Nonempty ∧ (I.part c : Set S) ⊂ Set.univ :=
  ⟨I.inhabited c, lt_of_le_of_lt (show (I.part c : Set S) ⊆ I.world from fun _ h => ⟨c, h⟩)
    I.world_proper⟩

/-- A family of finite first-person perspectives with contents of type `V`. -/
abbrev Perspectives (V : Type*) := (c : C) → {s // s ∈ I.part c} → V

def restrict (field : S → V) : I.Perspectives V := fun _ s => field s.val

def Compatible (p : I.Perspectives V) : Prop :=
  ∀ c d s (hc : s ∈ I.part c) (hd : s ∈ I.part d), p c ⟨s, hc⟩ = p d ⟨s, hd⟩

/-- All the finite perspectives together distinguish exactly the contents on their union. -/
theorem same_perspectives_iff (f g : S → V) :
    I.restrict f = I.restrict g ↔ Set.EqOn f g I.world := by
  constructor
  · rintro eq s ⟨c, hc⟩
    exact congrFun (congrFun eq c) ⟨s, hc⟩
  · intro agree
    funext c s
    exact agree ⟨c, s.property⟩

/-- A physical observable recovers all finite experiences exactly when equal readings
preclude disagreement on every embodied site. Intrinsic sites can remain unresolved. -/
theorem physical_readout_iff {P : Type*} (observe : (S → V) → P) :
    (∃ read : Set.range observe → I.Perspectives V, ∀ f,
      read (Set.rangeFactorization observe f) = I.restrict f) ↔
    ∀ f g, observe f = observe g → Set.EqOn f g I.world := by
  rw [readout_exists_iff]
  constructor
  · intro read f g same
    exact (I.same_perspectives_iff f g).mp (read f g same)
  · intro agree f g same
    exact (I.same_perspectives_iff f g).mpr (agree f g same)

/-- A compatible family glues to a unique cosmic field once the unembodied contents
are specified. Necessity includes equality of the actual contents at each overlap. -/
theorem compatible_iff_unique_extension (p : I.Perspectives V) (background : S → V) :
    I.Compatible p ↔ ∃! f : S → V,
      I.restrict f = p ∧ Set.EqOn f background I.worldᶜ := by
  classical
  constructor
  · intro agree
    let f (s : S) := if h : ∃ c, s ∈ I.part c then p h.choose ⟨s, h.choose_spec⟩
      else background s
    have realizes : I.restrict f = p := by
      funext c ⟨s, hc⟩
      change f s = p c ⟨s, hc⟩
      have h : ∃ d, s ∈ I.part d := ⟨c, hc⟩
      simpa only [f, dite_eq_left h] using agree h.choose c s h.choose_spec hc
    have outside : Set.EqOn f background I.worldᶜ := by
      intro s hs
      exact dite_eq_right (show ¬ ∃ c, s ∈ I.part c from hs)
    refine ⟨f, ⟨realizes, outside⟩, ?_⟩
    intro g hg
    funext s
    by_cases hs : s ∈ I.world
    · exact ((I.same_perspectives_iff g f).mp (hg.1.trans realizes.symm)) hs
    · exact (hg.2 hs).trans (outside hs).symm
  · rintro ⟨f, ⟨rfl, _⟩, _⟩
    intro c d s hc hd
    rfl

/-- Even complete agreement among creatures leaves room for different intrinsic contents. -/
theorem same_perspectives_distinct_lives {a b : V} (different : a ≠ b) :
    ∃ f g : S → V, I.restrict f = I.restrict g ∧ f ≠ g := by
  classical
  obtain ⟨s, outside⟩ := I.beyond
  let g (t : S) := if t = s then b else a
  refine ⟨fun _ => a, g, (I.same_perspectives_iff _ _).2 ?_, ?_⟩
  · rintro t ⟨c, hc⟩
    have ne : t ≠ s := fun h => outside c (h ▸ hc)
    simp [g, ne]
  · intro eq
    exact different (by simpa [g] using congrFun eq s)

end Interior

section Suffering

/-- Felt burden is integrated over distinct sites and over a common window. Duration
and intensity are the primitive subject's own readings, with zero duration recording
no exposure. A local window uses the very same readings at the very same times. -/
noncomputable def feltBurden (trace : DistressTrace S) (window : Finset ℕ) (region : Finset S) :
    ℝ≥0 := ∑ s ∈ region, trace.burden window s

theorem positive_burden_iff_episode (trace : DistressTrace S) (window : Finset ℕ)
    (region : Finset S) :
    0 < feltBurden trace window region ↔ ∃ s ∈ region, ∃ t ∈ window,
      0 < trace.duration s t ∧ 0 < trace.intensity s t := by
  simp only [feltBurden, Finset.sum_pos_iff_of_nonneg (fun _ _ => zero_le),
    distress_burden_pos_iff]

/-- The sum over the entire life also exists for infinitely many sites. An unbounded
family of finite partial sums has infinite burden in the extended nonnegative reals. -/
noncomputable def cosmicBurden (trace : DistressTrace S) (window : Finset ℕ) : ℝ≥0∞ :=
  ∑' s, (trace.burden window s : ℝ≥0∞)

/-- A finite wound is present in the cosmic subject at the original instant. Even its
full integrated magnitude is a lower bound for the burden of the entire subject. -/
theorem immediate_cosuffering (I : Interior C S) (c : C) (trace : DistressTrace S)
    (window : Finset ℕ) (wound : 0 < feltBurden trace window (I.part c)) :
    (∃ s ∈ I.part c, ∃ t ∈ window, 0 < trace.duration s t ∧
      0 < trace.intensity s t ∧ 0 < cosmicBurden trace {t}) ∧
    (feltBurden trace window (I.part c) : ℝ≥0∞) ≤ cosmicBurden trace window := by
  obtain ⟨s, hs, t, ht, duration, intensity⟩ :=
    (positive_burden_iff_episode trace window _).1 wound
  have now := (distress_burden_pos_iff trace {t} s).2
    ⟨t, Finset.mem_singleton_self _, duration, intensity⟩
  refine ⟨⟨s, hs, t, ht, duration, intensity, (ENNReal.coe_pos.mpr now).trans_le
    (le_tsum (fun u => (trace.burden {t} u : ℝ≥0∞)) s)⟩, ?_⟩
  rw [feltBurden, ENNReal.ofNNReal_finsetSum]
  exact sum_le_tsum _

/-- Adding the reports double counts precisely the common burden. Strict overcounting
is equivalent to a shared site and instant with positive felt exposure. -/
theorem overcount_iff_shared_episode [DecidableEq S] (trace : DistressTrace S)
    (window : Finset ℕ) (left right : Finset S) :
    feltBurden trace window (left ∪ right) < feltBurden trace window left +
      feltBurden trace window right ↔
    ∃ s ∈ left ∩ right, ∃ t ∈ window, 0 < trace.duration s t ∧ 0 < trace.intensity s t := by
  have balance : feltBurden trace window (left ∪ right) + feltBurden trace window (left ∩ right) =
      feltBurden trace window left + feltBurden trace window right := Finset.sum_union_inter
  rw [← balance, lt_add_iff_pos_right, positive_burden_iff_episode]

end Suffering

section Creation

variable (A : CreativeAgency W G) (divine : Set W) (w : W)

/-- Essentiality is conditional on the divine subject existing at the accessible world. -/
def EssentialCosmos : Prop := w ∈ A.frame.box {v | v ∈ divine → A.outcome v ≠ none}

/-- A living subject can intentionally and effectively refrain. A failed attempt to
create, or a world lacking the subject altogether, cannot witness this possibility. -/
def FreeToRefrain : Prop :=
  w ∈ A.frame.dia {v | v ∈ divine ∧ A.wills v = none ∧ A.outcome v = none}

/-- The accessible counterexample to essential embodiment must retain the divine subject. -/
theorem essential_iff_no_unembodied_life :
    EssentialCosmos A divine w ↔ ¬ w ∈ A.frame.dia {v | v ∈ divine ∧ A.outcome v = none} := by
  constructor
  · rintro required ⟨v, hv, lives, empty⟩
    exact required v hv lives empty
  · intro excluded v hv lives empty
    exact excluded ⟨v, hv, lives, empty⟩

/-- This direction needs no assumption about the efficacy of intentions. -/
theorem essential_excludes_free_refraining (required : EssentialCosmos A divine w) :
    ¬ FreeToRefrain A divine w := by
  rintro ⟨v, hv, lives, _, empty⟩
  exact (essential_iff_no_unembodied_life A divine w).mp required ⟨v, hv, lives, empty⟩

/-- Essential embodiment excludes successful abstention. Conversely, efficacy turns
every accessible divine life without a cosmos into a witness of intentional abstention. -/
theorem essential_iff_no_free_refraining
    (effective : w ∈ A.frame.box {v | A.outcome v = A.wills v}) :
    EssentialCosmos A divine w ↔ ¬ FreeToRefrain A divine w := by
  constructor
  · exact essential_excludes_free_refraining A divine w
  · intro noChoice v hv lives empty
    exact noChoice ⟨v, hv, lives, (effective v hv).symm.trans empty, empty⟩

/-- Under realizable fitting choices and efficacy, essential embodiment amounts to
excluding abstention from the fitting menu if the subject exists and is perfect throughout. -/
theorem essential_iff_refraining_unfitting {fitting : Option G → Prop}
    (freedom : CreativeFreedom A w fitting) (perfect : w ∈ A.frame.box A.perfect)
    (lives : w ∈ A.frame.box divine) :
    EssentialCosmos A divine w ↔ ¬ fitting none := by
  have effects := necessary_effect_iff_all_fitting A w fitting freedom perfect (· ≠ none)
  constructor
  · intro essential permitted
    exact effects.mp (fun v hv => essential v hv (lives v hv)) none permitted rfl
  · intro excluded v hv _
    exact effects.mpr (fun o fits h => excluded (h ▸ fits)) v hv

/-- Inhabitants of a realized cosmos occupy their own finite perspectives. This allows
a cosmos with no creatures to be distinguished from abstention. -/
def embodiedAt (I : Interior C S) (members : G → Set C) (v : W) : Set S :=
  {s | ∃ g, A.outcome v = some g ∧ ∃ c ∈ members g, s ∈ I.part c}

theorem embodied_nonempty_iff (I : Interior C S) (members : G → Set C) (v : W) :
    (embodiedAt A I members v).Nonempty ↔ ∃ g, A.outcome v = some g ∧ (members g).Nonempty := by
  constructor
  · rintro ⟨_, g, hg, c, hc, _⟩
    exact ⟨g, hg, c, hc⟩
  · rintro ⟨g, hg, c, hc⟩
    obtain ⟨s, hs⟩ := I.inhabited c
    exact ⟨s, g, hg, c, hc, hs⟩

end Creation

section Imputation

/-- Each act occurs in its author's internal perspective. Culpability is supplied on
acts, independently of the distribution of painful episodes among those affected. -/
structure Acts (I : Interior C S) (E : Type*) where
  author : E → C
  site : E → S
  internal : ∀ e, site e ∈ I.part (author e)
  culpable : Set E

namespace Acts

variable {I : Interior C S} (acts : Acts I E)

/-- Occurrences are literal event tokens in the cosmic field. Restriction preserves
the token even when several perspectives contain the site of commission. -/
def occurrences (s : S) : Set E := {e | acts.site e = s}

/-- Every act is a token in the embodied world. A creature has that very token in
its perspective exactly when its region contains the site of the act. -/
theorem occurrence_in_perspective (e : E) :
    acts.site e ∈ I.world ∧ ∀ c, (∃ s : {s // s ∈ I.part c},
      e ∈ I.restrict acts.occurrences c s) ↔ acts.site e ∈ I.part c := by
  refine ⟨⟨acts.author e, acts.internal e⟩, fun c => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨s, hs⟩, seen⟩
    exact (show acts.site e = s from seen) ▸ hs
  · intro hs
    exact ⟨⟨acts.site e, hs⟩, rfl⟩

/-- A subject is a class of presentations. The cosmic presentation is `none` and a
creaturely presentation is `some c`. The equivalence relation can identify the two.
Verdicts on this quotient respect subject identity for each fixed act. -/
def SeparateBlame (subjects : Setoid (Option C)) : Prop :=
  ∃ blame : Quotient subjects → E → Prop, ∀ e ∈ acts.culpable,
    blame (Quotient.mk subjects (some (acts.author e))) e ∧ ¬ blame (Quotient.mk subjects none) e

/-- A boundary is necessary and sufficient for separate verdicts to be possible.
Its sufficiency constructs one attribution. It places no constraint on other grounds
for holding an additional subject responsible. -/
theorem separateBlame_iff (subjects : Setoid (Option C)) :
    acts.SeparateBlame subjects ↔ ∀ e ∈ acts.culpable, ¬ subjects (some (acts.author e)) none := by
  constructor
  · rintro ⟨blame, verdict⟩ e he identified
    obtain ⟨guilty, innocent⟩ := verdict e he
    exact innocent (Quotient.sound identified ▸ guilty)
  · intro boundary
    refine ⟨fun subject e => e ∈ acts.culpable ∧
      Quotient.mk subjects (some (acts.author e)) = subject, ?_⟩
    intro e he
    exact ⟨⟨he, rfl⟩, fun h => boundary e he (Quotient.exact h.2)⟩

/-- For partial identity information the exact obstruction is a finite zigzag, even
if no individual identification directly connects the culprit to the cosmic subject.
One subject partition must work for all culpable acts simultaneously. -/
theorem boundary_completion_iff (link : Option C → Option C → Prop) :
    (∃ subjects : Setoid (Option C), link ≤ subjects.r ∧ acts.SeparateBlame subjects) ↔
    ∀ e ∈ acts.culpable, ¬ Relation.EqvGen link (some (acts.author e)) none := by
  constructor
  · rintro ⟨subjects, respects, separate⟩ e he
    exact (exists_separating_setoid_iff link _ _).mp
      ⟨subjects, respects, (acts.separateBlame_iff subjects).mp separate e he⟩
  · intro boundary
    exact ⟨Relation.EqvGen.setoid link, Relation.EqvGen.rel,
      (acts.separateBlame_iff _).mpr boundary⟩

end Acts
end Imputation

namespace FourSites

/-- Two private sites, a site literally shared by the creatures, and an intrinsic site. -/
inductive Site
  | left | right | shared | depth
  deriving DecidableEq

def privateSite : Bool → Site
  | false => .left
  | true => .right

def interior : Interior Bool Site where
  part c := {privateSite c, .shared}
  inhabited c := ⟨.shared, by simp⟩
  beyond := ⟨.depth, by intro c; cases c <;> decide⟩

def allSites : Finset Site := {.left, .right, .shared, .depth}

/-- Two possible cosmic fields with the same total peripheral activation. -/
def signal (side : Bool) (s : Site) : ℝ≥0 :=
  if s = .shared then 1 else if s = privateSite side then 2 else 0

def localReport : interior.Perspectives ℝ≥0 :=
  fun c s => if s.val = .shared then 1 else if c then 0 else 2

/-- Independently specified reports glue, with an explicit realizing field. Uniqueness
also fixes the contents at depth by prescribing the unembodied background. -/
theorem coherent_realization :
    interior.restrict (signal false) = localReport ∧
    ∃! f : Site → ℝ≥0, interior.restrict f = localReport ∧
      Set.EqOn f (signal false) interior.worldᶜ := by
  have realized : interior.restrict (signal false) = localReport := by
    funext c ⟨s, hs⟩
    have mem : s = privateSite c ∨ s = .shared := by
      simpa [interior] using hs
    cases c <;> rcases mem with rfl | rfl <;> rfl
  refine ⟨realized, (interior.compatible_iff_unique_extension _ _).mp ?_⟩
  rw [← realized]
  intro c d s hc hd
  rfl

/-- A physical instrument separately reports total peripheral, shared and deep activation. -/
def meter (f : Site → ℝ≥0) : ℝ≥0 × ℝ≥0 × ℝ≥0 := (f .left + f .right, f .shared, f .depth)

/-- The creature's private content is read directly from the phenomenal field. Even
on attainable instrument reports there is no readout recovering that same content. -/
theorem private_feeling_exceeds_meter :
    ¬ ∃ read : Set.range meter → ℝ≥0, ∀ f,
      read (Set.rangeFactorization meter f) = interior.restrict f false ⟨.left, by decide⟩ := by
  apply no_readout_of_collision (x := signal false) (y := signal true)
  · norm_num [meter, signal, privateSite]
  · norm_num [Interior.restrict, signal, privateSite]

/-- One unit of exposure at the first instant. The signal specifies first-person intensity. -/
def pulse (side : Bool) : DistressTrace Site where
  duration _ t := if t = 0 then 1 else 0
  intensity s _ := signal side s

/-- Both finite subjects suffer at the same instant. Their burdens are three and one,
and the inclusive burden is three because the unit at the shared site occurs once. -/
theorem witnessed_cosuffering :
    (∀ s : Site, s ∈ allSites) ∧
    (∀ c : Bool, (pulse false).duration .shared 0 * (pulse false).intensity .shared 0 > 0 ∧
      Site.shared ∈ interior.part c) ∧
    feltBurden (pulse false) {0} (interior.part false) = 3 ∧
    feltBurden (pulse false) {0} (interior.part true) = 1 ∧
    cosmicBurden (pulse false) {0} = 3 := by
  have complete (s : Site) : s ∈ allSites := by cases s <;> decide
  have total : cosmicBurden (pulse false) {0} = (feltBurden (pulse false) {0} allSites : ℝ≥0∞) := by
    rw [cosmicBurden, feltBurden, ENNReal.ofNNReal_finsetSum]
    exact tsum_eq_sum (fun s hs => (hs (complete s)).elim)
  refine ⟨complete, ?_, ?_⟩
  · intro c
    exact ⟨by norm_num [pulse, signal], by simp [interior]⟩
  · rw [total]
    norm_num [feltBurden, DistressTrace.burden, pulse, signal, interior, allSites, privateSite]

/-- Both creatures can belong to one created cosmos. The very same intrinsic field
can also subsist at a world at which the subject successfully refrains. -/
theorem optional_cosmos (w : Bool) :
    let A := lovingChoice optionalGift
    CreativeFreedom A w (· ∈ optionalGiftMenu) ∧ FreeToRefrain A Set.univ w ∧
      ¬ EssentialCosmos A Set.univ w ∧
      embodiedAt A interior (fun _ => Set.univ) true = interior.world ∧
      embodiedAt A interior (fun _ => Set.univ) false = ∅ ∧
      ∃ experience : Bool → Site → ℝ≥0, experience false = experience true ∧
        experience false .depth = 1 ∧ interior.restrict (experience true) = localReport := by
  let A := lovingChoice optionalGift
  have free : FreeToRefrain A Set.univ w := ⟨false, trivial, trivial, rfl, rfl⟩
  refine ⟨(free_creation_with_personal_love w).1, free,
    fun h => essential_excludes_free_refraining A Set.univ w h free, ?_, ?_, ?_⟩
  · ext s
    simp [embodiedAt, Interior.world, lovingChoice, optionalGift]
  · ext s
    simp [embodiedAt, lovingChoice, optionalGift]
  · have compatible := (interior.compatible_iff_unique_extension _ _).mpr coherent_realization.2
    obtain ⟨f, ⟨realizes, outside⟩, _⟩ :=
      (interior.compatible_iff_unique_extension localReport (fun _ => 1)).mp compatible
    have deep (c : Bool) : Site.depth ∉ interior.part c := by cases c <;> decide
    exact ⟨fun _ => f, rfl, outside (fun ⟨c, hc⟩ => deep c hc), realizes⟩

/-- A different model requires a cosmos while allowing each creature to be absent.
The common site is always embodied, even though there is no necessary occupant. -/
theorem essential_cosmos_with_variable_occupants (w : Bool) :
    let A := lovingChoice (some : Bool → Option Bool)
    let region := embodiedAt A interior (fun g => {g})
    EssentialCosmos A Set.univ w ∧ ¬ FreeToRefrain A Set.univ w ∧
      (∀ v, Site.shared ∈ region v) ∧
      ∀ c : Bool, ∃ v, A.access w v ∧ privateSite c ∉ region v := by
  let A := lovingChoice (some : Bool → Option Bool)
  have essential : EssentialCosmos A Set.univ w := fun v _ _ => Option.some_ne_none v
  refine ⟨essential, essential_excludes_free_refraining A Set.univ w essential, ?_, ?_⟩
  · intro v
    exact ⟨v, rfl, v, rfl, by simp [interior]⟩
  · intro c
    refine ⟨!c, trivial, ?_⟩
    cases c <;> simp [embodiedAt, lovingChoice, privateSite, interior]

/-- An intention that always fails produces an empty world with a living subject.
This witnesses the need for an efficacy hypothesis in the converse modal inference. -/
theorem failed_creation :
    let A : CreativeAgency Unit Unit :=
      ⟨KripkeFrame.universal Unit, Set.univ, fun _ => some (), fun _ => none⟩
    ¬ EssentialCosmos A Set.univ () ∧ ¬ FreeToRefrain A Set.univ () := by
  refine ⟨fun required => required () trivial trivial rfl, ?_⟩
  rintro ⟨v, _, _, intended, _⟩
  exact Option.some_ne_none () intended

def sharedAct : Acts interior Unit where
  author _ := false
  site _ := .shared
  internal _ := by decide
  culpable := Set.univ

/-- Keep the event, its author and all local experiences fixed. Distinct subjects
allow separate verdicts. On the collapsed partition every verdict assigning the
culprit blame for this act necessarily assigns the cosmic subject blame for it. -/
theorem same_act_opposite_imputations :
    (∀ c : Bool, () ∈ interior.restrict sharedAct.occurrences c ⟨.shared, by simp [interior]⟩) ∧
    sharedAct.SeparateBlame (Setoid.ker (id : Option Bool → Option Bool)) ∧
    let merged := Setoid.ker (fun _ : Option Bool => ())
    ¬ sharedAct.SeparateBlame merged ∧
    ∀ verdict : Quotient merged → Unit → Prop,
      verdict (Quotient.mk merged (some false)) () → verdict (Quotient.mk merged none) () := by
  refine ⟨fun _ => rfl, (sharedAct.separateBlame_iff _).mpr ?_, ?_, ?_⟩
  · intro e _
    exact Option.some_ne_none _
  · intro separated
    exact (sharedAct.separateBlame_iff _).mp separated () trivial rfl
  · intro verdict guilty
    have identified : Quotient.mk (Setoid.ker (fun _ : Option Bool => ())) (some false) =
        Quotient.mk _ none := Quotient.sound rfl
    exact identified ▸ guilty

/-- Identifying each presentation with a third one also merges the two subjects.
The raw relation has no edge between the culprit and the cosmic presentation. -/
theorem indirect_identity_obstruction :
    let link (x y : Option Bool) := (x = some false ∨ x = none) ∧ y = some true
    ¬ link (some false) none ∧ ¬ link none (some false) ∧
      ¬ ∃ subjects : Setoid (Option Bool), link ≤ subjects.r ∧ sharedAct.SeparateBlame subjects := by
  dsimp only
  refine ⟨by decide, by decide, fun completion => ?_⟩
  apply (sharedAct.boundary_completion_iff _).mp completion () trivial
  exact Relation.EqvGen.trans _ (some true) _ (.rel _ _ ⟨Or.inl rfl, rfl⟩)
    (.symm _ _ (.rel _ _ ⟨Or.inr rfl, rfl⟩))

end FourSites
end DDF.Rivals.PanentheismAndCosmicMind
