import AseityInformation
import ParticularUnderstanding
import MeaningAndFreedom

/-!
# What can the source know from support and immediate access together?

The same acts occur in both accounts. A plan may keep an unused option
open. A successful response can force access to an act without forcing
its exercise. We characterize the pairs of histories that can still be
confused, including on restricted families of histories.

See docs/research/theology/divine-knowledge.md for the argument and replay.
-/

namespace DDF.Research.DivineKnowledge.Combined

open DDF.Foundations.ModalAndOntology (KripkeFrame)
open DDF.Research.ParticularUnderstanding
open DDF.Research.ParticularUnderstanding.Options
open DDF.Research.MeaningAndFreedom
open DDF.Research.MeaningAndFreedom.Immediacy
open DDF.Theology.PrayerPetitionAndProvidentialInteraction (Valuation)
open DDF.Research.DivineKnowledge.Positive (Aware Returns ReflexiveInfo along)

set_option autoImplicit false

/-- W indexes histories, X concrete occurrences, P grounding principles,
M the features by which powers are grouped, Q independent purposes and
L plans ordered by withdrawal of support. Tests and purposes may be empty. -/
structure Study (W X P M Q L : Type) [SemilatticeInf L] where
  family : Family W X P
  acts : Set X
  profile : X → M
  tests : Set (Test family)
  eligible : ∀ t ∈ tests, t.act ∈ acts
  value : Valuation
  range : value.InRange
  enables : L → Set X
  keep : Q → Set X
  plan : W → Q → L
  meet : Intersects enables
  fit : ∀ w, Serves enables (plan w) keep (family.facts w ∩ acts)
  cuts : ∀ w q, Independent enables (plan w q)

namespace Study

variable {W X P M Q L : Type} [SemilatticeInf L] (D : Study W X P M Q L)

def actual (w : W) := D.family.facts w ∩ D.acts
def tested : Set X := {x | ∃ t ∈ D.tests, D.profile t.act = D.profile x}
def visible (a : Set X) (w : W) := D.actual w ∩ a
def outside (w : W) := D.actual w \ Hidden D.keep

/-- The subject can distinguish its own plans. Positive acquaintance
excludes alternatives missing a presented occurrence. These are separate
epistemic premises. Test performance concerns only the allowed basis. -/
structure Admissible (ret : Bool) (a : Set X) (I : KripkeFrame W) : Prop where
  uniform : Uniform D.acts D.profile a
  passes : ∀ t ∈ D.tests, t.passes D.value a
  factive : ReflexiveInfo I
  returns : ret = true → Returns I
  support : ∀ u v, I.access u v → D.plan u = D.plan v
  positive : Aware I (D.visible a)

/-- What must be preserved in every alternative the subject leaves open? -/
def Forces (ret : Bool) (target : W → W → Prop) : Prop :=
  ∀ a I, D.Admissible ret a I → ∀ u v, I.access u v → target u v

theorem same_plan_iff (u v : W) : D.plan u = D.plan v ↔ D.outside u = D.outside v := by
  have eq := compatible_iff (t := D.actual v) (D.fit u) (D.cuts u)
  constructor
  · intro same
    have fit : Serves D.enables (D.plan u) D.keep (D.actual v) := same.symm ▸ D.fit v
    have agree := eq.mp fit
    ext x
    exact ⟨fun hx => ⟨(agree x hx.2).mpr hx.1,hx.2⟩,
      fun hx => ⟨(agree x hx.2).mp hx.1,hx.2⟩⟩
  · intro same
    have fit := eq.mpr (fun x h => by
      have e := Set.ext_iff.mp same x
      simpa only [outside,actual,Set.mem_sdiff,h,not_false_eq_true,and_true] using e.symm)
    funext q
    exact minimal_unique D.meet (fit q) (D.fit v q)

/-- The largest relation consistent with all the evidence. The two
coordinates are the residual support record and the direct observations
forced by the tests. No arbitrary recombination of worlds is required. -/
def remaining (ret : Bool) : KripkeFrame W :=
  ⟨fun u v => D.outside u = D.outside v ∧ D.visible D.tested u ⊆ D.visible D.tested v ∧
    (ret = true → D.visible D.tested v ⊆ D.visible D.tested u)⟩

theorem attainable (ret : Bool) : D.Admissible ret D.tested (D.remaining ret) where
  uniform := by
    intro x _ y _ same
    change (∃ t ∈ D.tests, D.profile t.act = D.profile x) ↔
      ∃ t ∈ D.tests, D.profile t.act = D.profile y
    rw [same]
  passes := fun t ht => (t.passes_iff D.range D.tested).mpr ⟨t,ht,rfl⟩
  factive := fun _ => ⟨rfl,Set.Subset.rfl,fun _ => Set.Subset.rfl⟩
  returns := fun h _ _ e => .single ⟨e.1.symm,e.2.2 h,fun _ => e.2.1⟩
  support := fun u v e => (D.same_plan_iff u v).mpr e.1
  positive := fun _ _ e => e.2.1

theorem maximal {a : Set X} {I : KripkeFrame W} {ret : Bool} (h : D.Admissible ret a I)
    (u v : W) (edge : I.access u v) : (D.remaining ret).access u v := by
  have transfer (s t : W) (inc : D.visible a s ⊆ D.visible a t) :
      D.visible D.tested s ⊆ D.visible D.tested t := by
    intro x hx
    have seen := (covered_iff D.range D.acts D.profile D.tests D.eligible
      hx.1.1 hx.1.2).mpr hx.2 a h.uniform h.passes
    exact ⟨(inc (show x ∈ D.visible a s from ⟨hx.1,seen.2⟩)).1,hx.2⟩
  exact ⟨(D.same_plan_iff u v).mp (h.support u v edge),transfer u v (h.positive u v edge),
    fun r => transfer v u (along h.positive (h.returns r u v edge))⟩

/-- Sharp for arbitrary questions, including those with correlated acts. -/
theorem criterion (ret : Bool) (target : W → W → Prop) :
    D.Forces ret target ↔ ∀ u v, (D.remaining ret).access u v → target u v :=
  ⟨fun h => h _ _ (D.attainable ret),
    fun h _ _ ok u v e => h u v (D.maximal ok u v e)⟩

/-- Only acts kept possible under every purpose need independent coverage
to guarantee every positive occurrence. -/
def Covered : Prop := D.acts ∩ Hidden D.keep ⊆ D.tested

theorem knows_positives (covered : D.Covered) (ret : Bool) :
    D.Forces ret (fun u v => D.actual u ⊆ D.actual v) := by
  rw [D.criterion]
  intro u v e x here
  by_cases reserved : x ∈ Hidden D.keep
  · exact (e.2.1 (show x ∈ D.visible D.tested u from
      ⟨here,covered ⟨here.2,reserved⟩⟩)).1
  · have h : x ∈ D.outside u := ⟨here,reserved⟩
    rw [e.1] at h
    exact h.1

theorem knows_actual (covered : D.Covered) :
    D.Forces true (fun u v => D.actual u = D.actual v) := by
  intro a I ok u v e
  have pos : Aware I D.actual := D.knows_positives covered true a I ok
  exact Set.Subset.antisymm (pos u v e) (along pos (ok.returns rfl u v e))

/-- For each exercise there is at least one pair differing only by that
exercise among the designated acts. Effects outside that set may change. -/
def Omissions : Prop :=
  ∀ x ∈ D.acts, ∃ u v, x ∉ D.actual v ∧ D.actual u = insert x (D.actual v)

theorem omission_pair {x : X} {u v : W} (reserved : x ∈ Hidden D.keep)
    (add : D.actual u = insert x (D.actual v)) :
    (D.remaining false).access v u ∧
      (x ∉ D.tested → (D.remaining true).access u v) := by
  have same : D.outside u = D.outside v := by
    ext y
    by_cases eq : y = x
    · subst y
      simp [outside,add,reserved]
    · simp [outside,add,eq]
  have forward : D.visible D.tested v ⊆ D.visible D.tested u := by
    intro y h
    exact ⟨add.symm ▸ Set.mem_insert_of_mem _ h.1,h.2⟩
  refine ⟨⟨same.symm,forward,by simp⟩,fun miss => ⟨same,?_,fun _ => forward⟩⟩
  intro y h
  have yin := h.1
  rw [add] at yin
  rcases yin with eq | tail
  · exact (miss (eq ▸ h.2)).elim
  · exact ⟨tail,h.2⟩

/-- On independently omissible acts, one tested profile for every
permanently reserved act is necessary as well as sufficient. -/
theorem exact_with_returns (pairs : D.Omissions) :
    D.Forces true (fun u v => D.actual u = D.actual v) ↔ D.Covered := by
  refine ⟨fun force x hx => ?_,D.knows_actual⟩
  by_contra missing
  obtain ⟨u,v,no,add⟩ := pairs x hx.1
  have e := (D.omission_pair hx.2 add).2 missing
  have eq : D.actual u = D.actual v := force _ _ (D.attainable true) u v e
  apply no
  rw [← eq,add]
  exact Set.mem_insert _ _

/-- Even direct positive access to all exercises does not in general
exclude additional ones. Knowing the exact support does exclude them if
nothing in the selected domain is permanently reserved. -/
theorem exact_without_returns (pairs : D.Omissions) :
    D.Forces false (fun u v => D.actual u = D.actual v) ↔
      ∀ x ∈ D.acts, x ∉ Hidden D.keep := by
  constructor
  · intro force x hx reserved
    obtain ⟨u,v,no,add⟩ := pairs x hx
    have e := (D.omission_pair reserved add).1
    have eq : D.actual v = D.actual u := force _ _ (D.attainable false) v u e
    apply no
    rw [eq,add]
    exact Set.mem_insert _ _
  · intro exposed
    have full (w : W) : D.outside w = D.actual w :=
      Set.Subset.antisymm (fun _ hx => hx.1) (fun x hx => ⟨hx,exposed x hx.2⟩)
    intro a I ok u v e
    exact (full u).symm.trans (((D.same_plan_iff u v).mp (ok.support u v e)).trans (full v))

end Study

namespace Example

open DDF.Research.MeaningAndFreedom.Episode
open DDF.Research.MeaningAndFreedom.Episode.Site

/-- There are three independently selectable addressees. Always make it
possible to address i. Support other directed exercises just when used.
This is an outward relation to acts, not an antecedent determination. -/
def caseStudy (i : Person) : Study Selection Site Unit Site Unit (Set Site) where
  family := frame
  acts := choices
  profile := id
  tests := {invitationTest i}
  eligible := by
    intro t ht
    rw [Set.mem_singleton_iff.mp ht]
    exact ⟨i,rfl⟩
  value := ⟨1,2,1⟩
  range := by norm_num [Valuation.InRange]
  enables := id
  keep := fun _ => {settles i}
  plan := fun w _ => (frame.facts w ∩ choices) ∪ {settles i}
  meet := fun _ _ => rfl
  fit := fun _ _ => ⟨Set.Subset.rfl,fun _ strict sub => (not_le_of_gt strict) sub⟩
  cuts := by
    intro w q x hx
    let s := (frame.facts w ∩ choices) ∪ {settles i}
    exact ⟨s \ {x},lt_of_le_not_ge Set.sdiff_subset
      (fun sub => (sub hx).2 rfl),fun hit => hit.2 rfl,fun _ hy ne => ⟨hy,ne⟩⟩

theorem occurs_iff (i j : Person) (s : Selection) :
    settles j ∈ (caseStudy i).actual s ↔ j ∈ s :=
  ⟨fun h => h.1,fun h => ⟨h,j,rfl⟩⟩

theorem omit_one (i : Person) : (caseStudy i).Omissions := by
  rintro x ⟨j,rfl⟩
  refine ⟨{j},∅,fun h => Set.notMem_empty j ((occurs_iff i j ∅).mp h),?_⟩
  ext y
  constructor
  · rintro ⟨yes,k,rfl⟩
    exact .inl (congrArg settles (show k = j from yes))
  · rintro (eq | ⟨yes,k,rfl⟩)
    · change y = settles j at eq
      subst y
      exact (occurs_iff i j {j}).mpr rfl
    · exact (Set.notMem_empty k yes).elim

theorem covers (i : Person) : (caseStudy i).Covered := by
  intro x hx
  have eq : x = settles i := hx.2 ()
  exact ⟨invitationTest i,rfl,congrArg id eq.symm⟩

/-- Plans alone confuse a request addressed to i with silence. The
objects forced by the single test confuse a different address with
silence. Together they distinguish every selection with returns.
Without returns all positives still follow but not all omissions. -/
theorem together (i j : Person) (distinct : j ≠ i) :
    let D := caseStudy i
    D.plan {i} = D.plan ∅ ∧
    D.visible D.tested {j} = D.visible D.tested ∅ ∧
    D.Forces true (fun u v => u = v) ∧
    D.Forces false (fun u v => u ⊆ v) ∧
    ¬ D.Forces false (fun u v => u = v) := by
  let D := caseStudy i
  have decode {u v : Selection} (sub : D.actual u ⊆ D.actual v) : u ⊆ v :=
    fun k hk => (occurs_iff i k v).mp (sub ((occurs_iff i k u).mpr hk))
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply (D.same_plan_iff {i} ∅).mpr
    ext x
    constructor
    · rintro ⟨⟨yes,k,rfl⟩,no⟩
      exact (no (fun _ => congrArg settles (show k = i from yes))).elim
    · rintro ⟨⟨yes,k,rfl⟩,_⟩
      exact (Set.notMem_empty k yes).elim
  · ext x
    constructor
    · rintro ⟨⟨yes,k,rfl⟩,t,ht,eq⟩
      have teq : t = invitationTest i := ht
      subst t
      have ik : settles i = settles k := eq
      exact (distinct ((show k = j from yes).symm.trans (Site.settles.inj ik.symm))).elim
    · rintro ⟨⟨yes,k,rfl⟩,_⟩
      exact (Set.notMem_empty k yes).elim
  · intro a I ok u v edge
    have eq := D.knows_actual (covers i) a I ok u v edge
    exact Set.Subset.antisymm (decode eq.subset) (decode eq.symm.subset)
  · exact fun a I ok u v edge => decode (D.knows_positives (covers i) false a I ok u v edge)
  · intro all
    have out := (D.exact_without_returns (omit_one i)).mp
      (fun a I ok u v e => congrArg D.actual (all a I ok u v e))
    exact out (settles i) ⟨i,rfl⟩ (fun _ => rfl)

end Example

end DDF.Research.DivineKnowledge.Combined
