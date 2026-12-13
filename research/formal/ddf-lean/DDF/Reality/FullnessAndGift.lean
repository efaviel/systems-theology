import DDF.Reality.GroundAndContingency
import DDF.Reality.AseityCoverage

/-!
# What would distinguish a gift from a side effect?

A creative proposal has a profile of candidate reasons. An upward closed warrant
licenses proposals, without obliging the giver to act on any of them. Refraining
has its own fittingness condition. We recover the whole range of warrants that
respect the same DDF agency, accessible alternatives and independent exclusions.
The profile order, the menu and the exclusions are inputs to the argument.
-/

namespace DDF.Reality.FullnessAndGift

open DDF.Reality.GroundAndContingency

/-- Feasibility is prior to appraisal. A missing infeasible option carries no
information about reasons. An independent veto can test an off-menu profile. -/
structure Inquiry (World Gift Profile : Type*) where
  agency : CreativeAgency World Gift
  here : World
  restFits : Prop
  feasible : Gift → Prop
  profile : Gift → Profile
  veto : Set Profile

namespace Inquiry

variable {W G P : Type*} (D : Inquiry W G P)

def occurs (o : Option G) : Prop :=
  Possibly D.agency.access D.here (fun v => D.agency.outcome v = o)

def fitting (R : P → Prop) : Option G → Prop
  | none => D.restFits
  | some g => D.feasible g ∧ R (D.profile g)

def refused (x : P) : Prop :=
  x ∈ D.veto ∨ ∃ g, D.feasible g ∧ ¬ D.occurs (some g) ∧ D.profile g = x

def Perfect : Prop := D.here ∈ D.agency.frame.box D.agency.perfect

variable [Preorder P]

def Explains (R : P → Prop) : Prop :=
  Monotone R ∧ (∀ x ∈ D.veto, ¬ R x) ∧
    CreativeFreedom D.agency D.here (D.fitting R)

/-- The smallest and largest candidate extensions in the order of inclusion. -/
def lower (x : P) : Prop := ∃ g, D.occurs (some g) ∧ D.profile g ≤ x

def upper (x : P) : Prop := ∀ y, D.refused y → ¬ x ≤ y

/-- A test stated entirely in terms of input data, without a warrant variable. -/
structure Coherent : Prop where
  effective : Necessarily D.agency.access D.here (fun v => D.agency.outcome v = D.agency.wills v)
  rest : D.occurs none ↔ D.restFits
  feasible : ∀ g, D.occurs (some g) → D.feasible g
  separated : ∀ g, D.occurs (some g) → D.upper (D.profile g)

theorem lower_mono : Monotone D.lower := by
  rintro x y hxy ⟨g, hg, h⟩
  exact ⟨g, hg, h.trans hxy⟩

theorem upper_mono : Monotone D.upper := by
  intro x y hxy hx z hz hyz
  exact hx z hz (hxy.trans hyz)

theorem occurs_iff_fitting {R : P → Prop} (perfect : D.Perfect) (law : D.Explains R)
    (o : Option G) : D.occurs o ↔ D.fitting R o := by
  constructor
  · rintro ⟨v, hv, chosen⟩
    have eq : D.agency.wills v = o := (law.2.2.effective v hv).symm.trans chosen
    exact eq ▸ law.2.2.sound v hv (perfect v hv)
  · intro fits
    obtain ⟨v, hv, chosen⟩ := law.2.2.realizable o fits
    exact ⟨v, hv, (law.2.2.effective v hv).trans chosen⟩

/-- Every monotone rule between the two bounds works, even on infinite menus
and preorders with incomparable reasons. This also diagnoses inconsistent data. -/
theorem explains_iff_bounds (perfect : D.Perfect) (R : P → Prop) :
    D.Explains R ↔ D.Coherent ∧ Monotone R ∧ D.lower ≤ R ∧ R ≤ D.upper := by
  constructor
  · intro law
    have eqv := D.occurs_iff_fitting perfect law
    have issued (g) (h : D.occurs (some g)) : D.feasible g ∧ R (D.profile g) :=
      (eqv _).mp h
    have high : R ≤ D.upper := by
      rintro x hx y (veto | ⟨g, hf, absent, rfl⟩) hxy
      · exact law.2.1 _ veto (law.1 hxy hx)
      · exact absent ((eqv _).mpr ⟨hf, law.1 hxy hx⟩)
    refine ⟨⟨law.2.2.effective, eqv none, fun g h => (issued g h).1,
      fun g h => high _ (issued g h).2⟩, law.1, ?_, high⟩
    rintro x ⟨g, hg, hx⟩
    exact law.1 hx (issued g hg).2
  · rintro ⟨ok, mono, low, high⟩
    have eqv (o : Option G) : D.occurs o ↔ D.fitting R o := by
      cases o with
      | none => exact ok.rest
      | some g =>
        constructor
        · intro hg
          exact ⟨ok.feasible g hg, low _ ⟨g, hg, le_rfl⟩⟩
        · rintro ⟨hf, hr⟩
          by_contra absent
          exact high _ hr _ (.inr ⟨g, hf, absent, rfl⟩) le_rfl
    refine ⟨mono, fun x hx hr => high _ hr x (.inl hx) le_rfl, ⟨?_, ?_, ok.effective⟩⟩
    · intro v hv _
      exact (eqv _).mp ⟨v, hv, ok.effective v hv⟩
    · intro o ho
      obtain ⟨v, hv, chosen⟩ := (eqv o).mpr ho
      exact ⟨v, hv, (ok.effective v hv).symm.trans chosen⟩

theorem extremal_warrants (perfect : D.Perfect) (ok : D.Coherent) :
    D.Explains D.lower ∧ D.Explains D.upper := by
  have le : D.lower ≤ D.upper := by
    rintro _ ⟨g, hg, hx⟩
    exact D.upper_mono hx (ok.separated _ hg)
  exact ⟨(D.explains_iff_bounds perfect _).mpr ⟨ok, D.lower_mono, le_rfl, le⟩,
    (D.explains_iff_bounds perfect _).mpr ⟨ok, D.upper_mono, le, le_rfl⟩⟩

theorem exists_warrant_iff (perfect : D.Perfect) :
    (∃ R, D.Explains R) ↔ D.Coherent :=
  ⟨fun ⟨R, hr⟩ => ((D.explains_iff_bounds perfect R).mp hr).1,
    fun ok => ⟨_, (D.extremal_warrants perfect ok).1⟩⟩

/-- Exactly one extension survives when the positive and negative comparisons
settle every profile. Distinct intentions can still have the same extension. -/
theorem unique_warrant_iff (perfect : D.Perfect) (ok : D.Coherent) :
    (∃! R, D.Explains R) ↔ ∀ x, D.lower x ∨ ∃ z, D.refused z ∧ x ≤ z := by
  obtain ⟨small, large⟩ := D.extremal_warrants perfect ok
  constructor
  · rintro ⟨_, _, uniq⟩ x
    have eq := (uniq _ small).trans (uniq _ large).symm
    rw [eq]
    by_cases bad : ∃ z, D.refused z ∧ x ≤ z
    · exact .inr bad
    · exact .inl fun z hz le => bad ⟨z, hz, le⟩
  · intro covers
    refine ⟨_, small, ?_⟩
    intro R law
    obtain ⟨_, _, low, high⟩ := (D.explains_iff_bounds perfect R).mp law
    funext x
    apply propext
    refine ⟨fun hx => ?_, low x⟩
    rcases covers x with pos | ⟨z, hz, le⟩
    · exact pos
    · exact (high x hx z hz le).elim

/-- Changing the designated world within one equivalence class preserves
*all* explanatory rules. This holds even if there is exactly one such rule. -/
theorem abstaining_twin (perfect : D.Perfect) (ok : D.Coherent)
    (eqv : Equivalence D.agency.access) (rest : D.restFits) {g : G}
    (created : D.agency.outcome D.here = some g) :
    ∃ v, v ≠ D.here ∧ D.agency.access D.here v ∧ D.agency.outcome v = none ∧
      ({D with here := v}).Perfect ∧
      ∀ R, D.Explains R ↔ ({D with here := v}).Explains R := by
  obtain ⟨v, access, absent⟩ := ok.rest.mpr rest
  have distinct : v ≠ D.here := by
    rintro rfl
    exact (Option.some_ne_none g) (created.symm.trans absent)
  refine ⟨v, distinct, access, absent, fun u hu => perfect u (eqv.trans access hu), ?_⟩
  intro R
  have transfer {a b : W} (ab : D.agency.access a b) (law : ({D with here := a}).Explains R) :
      ({D with here := b}).Explains R := by
    refine ⟨law.1, law.2.1, ⟨fun u hu => law.2.2.sound u (eqv.trans ab hu), ?_,
      fun u hu => law.2.2.effective u (eqv.trans ab hu)⟩⟩
    intro o ho
    obtain ⟨u, hu, choice⟩ := law.2.2.realizable o ho
    exact ⟨u, eqv.trans (eqv.symm ab) hu, choice⟩
  exact ⟨transfer access, transfer (eqv.symm access)⟩

/-- Characterize all counterfactual contrasts forced across explanations.
The test profiles need not themselves be feasible proposals. -/
theorem contrast_iff (perfect : D.Perfect) (ok : D.Coherent) (x y : P) :
    (∀ R, D.Explains R → R x ∧ ¬ R y) ↔
      D.lower x ∧ ∃ z, D.refused z ∧ y ≤ z := by
  constructor
  · intro h
    obtain ⟨small, large⟩ := D.extremal_warrants perfect ok
    refine ⟨(h _ small).1, ?_⟩
    by_contra absent
    exact (h _ large).2 fun z hz hyz => absent ⟨z, hz, hyz⟩
  · rintro ⟨allowed, z, hz, hyz⟩ R law
    obtain ⟨_, _, low, high⟩ := (D.explains_iff_bounds perfect R).mp law
    exact ⟨low _ allowed, fun hy => high _ hy z hz hyz⟩

/-- Can a rule that sees only a chosen projection still explain the entire
modal record? If it can, the upward closure of projected grants suffices. -/
theorem projected_warrant_iff {Q : Type*} [Preorder Q] (f : P → Q) (mf : Monotone f)
    (perfect : D.Perfect) (ok : D.Coherent) :
    (∃ S : Q → Prop, Monotone S ∧ D.Explains (fun x => S (f x))) ↔
      ∀ g, D.occurs (some g) → ∀ z, D.refused z → ¬ f (D.profile g) ≤ f z := by
  constructor
  · rintro ⟨S, ms, h⟩ g hg z hz hle
    obtain ⟨_, _, low, high⟩ := (D.explains_iff_bounds perfect _).mp h
    exact high z (ms hle (low _ ⟨g, hg, le_rfl⟩)) z hz le_rfl
  · intro separates
    let S (q : Q) := ∃ g, D.occurs (some g) ∧ f (D.profile g) ≤ q
    have ms : Monotone S := by
      rintro _ _ h ⟨g, hg, hq⟩
      exact ⟨g, hg, hq.trans h⟩
    refine ⟨S, ms, (D.explains_iff_bounds perfect _).mpr ⟨ok, ms.comp mf, ?_, ?_⟩⟩
    · rintro x ⟨g, hg, hx⟩
      exact ⟨g, hg, mf hx⟩
    · rintro x ⟨g, hg, hx⟩ z hz h
      exact separates g hg z hz (hx.trans (mf h))

section Beneficiaries

/-! The first coordinate collects every proposed end other than goods to
recipients. The second is a set of particular benefits, for example pairs of
a named creature and a good. Neither cardinalities nor totals enter the order. -/

variable {Q B : Type*} [Preorder Q] (C : Inquiry W G (Q × Set B))

/-- Removing all recipient goods while holding the other ends fixed reverses
the warrant. This is a test of reasons, not an assertion of a second creation. -/
def RecipientDependent (R : Q × Set B → Prop) (x : Q × Set B) : Prop :=
  R x ∧ ¬ R (x.1, ∅)

/-- A positive warrant survives when the other ends are set to their baseline. -/
def RecipientReason (R : Q × Set B → Prop) (x : Q × Set B) (base : Q) : Prop :=
  RecipientDependent R x ∧ R (base, x.2)

theorem recipient_dependence_iff_rejected_cover (perfect : C.Perfect) (ok : C.Coherent)
    {g : G} (hg : C.occurs (some g)) :
    (∀ R, C.Explains R → RecipientDependent R (C.profile g)) ↔
      ∃ z, C.refused z ∧ (C.profile g).1 ≤ z.1 := by
  unfold RecipientDependent
  rw [C.contrast_iff perfect ok (C.profile g) ((C.profile g).1, ∅)]
  exact ⟨fun ⟨_, z, hz, le⟩ => ⟨z, hz, le.1⟩,
    fun ⟨z, hz, le⟩ => ⟨⟨g, hg, le_rfl⟩, z, hz, le, Set.empty_subset _⟩⟩

/-- A quantifier exchange. If no rule ignoring beneficiaries fits the record,
one and the same issued proposal needs recipient goods in *every* explanation. -/
theorem no_blind_warrant_iff (perfect : C.Perfect) (ok : C.Coherent) :
    (¬ ∃ S : Q → Prop, Monotone S ∧ C.Explains (fun x => S x.1)) ↔
      ∃ g, C.occurs (some g) ∧
        ∀ R, C.Explains R → RecipientDependent R (C.profile g) := by
  rw [C.projected_warrant_iff Prod.fst monotone_fst perfect ok]
  constructor
  · intro h
    by_contra absent
    exact h fun g hg z hz le =>
      absent ⟨g, hg, (C.recipient_dependence_iff_rejected_cover perfect ok hg).mpr ⟨z, hz, le⟩⟩
  · rintro ⟨g, hg, all⟩ separates
    obtain ⟨z, hz, le⟩ := (C.recipient_dependence_iff_rejected_cover perfect ok hg).mp all
    exact separates g hg z hz le

/-- At a fixed baseline, the exact two tests for dependence AND sufficiency
are a negative control above the stripped proposal and a positive control below
the normalized one. These controls can be different proposals. -/
theorem recipient_reason_iff (perfect : C.Perfect) (ok : C.Coherent)
    {g : G} (hg : C.occurs (some g)) (base : Q) :
    (∀ R, C.Explains R → RecipientReason R (C.profile g) base) ↔
      (∃ z, C.refused z ∧ (C.profile g).1 ≤ z.1) ∧ C.lower (base, (C.profile g).2) := by
  constructor
  · intro h
    exact ⟨(C.recipient_dependence_iff_rejected_cover perfect ok hg).mp
      (fun R law => (h R law).1), (h _ (C.extremal_warrants perfect ok).1).2⟩
  · rintro ⟨cover, allowed⟩ R law
    exact ⟨(C.recipient_dependence_iff_rejected_cover perfect ok hg).mpr cover R law,
      ((C.explains_iff_bounds perfect R).mp law).2.2.1 _ allowed⟩

/-- With only one refusal, an act with no advantage and no recipient good,
the bound on all other ends is both sufficient and necessary for identification. -/
theorem sole_null_test_iff (perfect : C.Perfect) (ok : C.Coherent)
    {g : G} (hg : C.occurs (some g)) (base : Q)
    (only : ∀ z, C.refused z ↔ z = (base, ∅)) :
    (∀ R, C.Explains R → RecipientReason R (C.profile g) base) ↔
      (C.profile g).1 ≤ base := by
  rw [C.recipient_reason_iff perfect ok hg base]
  constructor
  · rintro ⟨⟨z, hz, le⟩, _⟩
    rw [(only z).mp hz] at le
    exact le
  · intro le
    exact ⟨⟨_, (only _).mpr rfl, le⟩, g, hg, le, le_rfl⟩

/-- The exact evidence needed for one named benefit. The negative comparison
must retain every other benefit, and it necessarily omits the one tested. -/
theorem indispensable_iff (perfect : C.Perfect) (ok : C.Coherent)
    {g : G} (hg : C.occurs (some g)) (b : B) :
    (∀ R, C.Explains R → ¬ R ((C.profile g).1, (C.profile g).2 \ {b})) ↔
      ∃ z, C.refused z ∧ (C.profile g).1 ≤ z.1 ∧
        (C.profile g).2 \ {b} ⊆ z.2 ∧ b ∉ z.2 := by
  have test := C.contrast_iff perfect ok (C.profile g) ((C.profile g).1, (C.profile g).2 \ {b})
  constructor
  · intro h
    obtain ⟨_, z, hz, le⟩ := test.mp fun R law =>
      ⟨((C.occurs_iff_fitting perfect law _).mp hg).2, h R law⟩
    refine ⟨z, hz, le.1, le.2, fun hb => ok.separated g hg z hz ⟨le.1, ?_⟩⟩
    intro a ha
    by_cases eq : a = b
    · exact eq.symm ▸ hb
    · exact le.2 ⟨ha, eq⟩
  · rintro ⟨z, hz, le, incl, _⟩ R law
    exact (test.mpr ⟨⟨g, hg, le_rfl⟩, z, hz, le, incl⟩ R law).2

/-- Distinct tests of individual indispensability cannot use the same refusal.
The bound is an injection and needs no finiteness assumption. -/
theorem distinct_refusals (perfect : C.Perfect) (ok : C.Coherent)
    {g : G} (hg : C.occurs (some g))
    (each : ∀ b ∈ (C.profile g).2, ∀ R, C.Explains R →
      ¬ R ((C.profile g).1, (C.profile g).2 \ {b})) :
    Nonempty (↥(C.profile g).2 ↪ {z // C.refused z}) := by
  have witnesses (b : ↥(C.profile g).2) := (C.indispensable_iff perfect ok hg b.val).mp
    (each b.val b.property)
  choose z hz using witnesses
  refine ⟨⟨fun b => ⟨z b, (hz b).1⟩, ?_⟩⟩
  intro b c eq
  have same : z b = z c := congrArg Subtype.val eq
  apply Subtype.ext
  by_contra different
  have present : b.val ∈ (z c).2 := (hz c).2.2.1 ⟨b.property, different⟩
  rw [← same] at present
  exact (hz b).2.2.2 present

end Beneficiaries

section Fullness

variable {I E B : Type*} [Preorder I] [Preorder E] (C : Inquiry W G ((I × E) × Set B))

/-- The no-gain consequence of fullness across the modeled intrinsic axes.
It does not assume a bound on any extrinsic end. -/
def NoIntrinsicGain (i : I) : Prop := ∀ g, C.feasible g → (C.profile g).1.1 ≤ i

/-- The other ends of this particular act must be checked separately. A null
act is a proposal to produce something without any gain or recipient good.
Refraining is a distinct option, so rejecting a null act leaves it open. -/
theorem fullness_and_gift (perfect : C.Perfect) (ok : C.Coherent)
    {i : I} {e : E} (full : C.NoIntrinsicGain i)
    (idle : C.refused ((i, e), ∅)) {g : G} (hg : C.occurs (some g))
    (other : (C.profile g).1.2 ≤ e) :
    (C.profile g).2.Nonempty ∧
      ∀ R, C.Explains R → RecipientReason R (C.profile g) (i, e) := by
  have le : (C.profile g).1 ≤ (i, e) := ⟨full g (ok.feasible g hg), other⟩
  refine ⟨?_, (C.recipient_reason_iff perfect ok hg _).mpr
    ⟨⟨_, idle, le⟩, g, hg, le, le_rfl⟩⟩
  by_contra empty
  exact ok.separated g hg _ idle ⟨le, fun b hb => (empty ⟨b, hb⟩).elim⟩

/-- A conditional reason for actual giving, the possibility of refraining,
and DDF dependence on a self-existent giver hold on the same agency. The
grounding frame here is specifically the recipient construction of DDF. -/
theorem elective_gift (perfect : C.Perfect) (ok : C.Coherent)
    (self : C.agency.access C.here C.here) (rest : C.restFits)
    {i : I} {e : E} (full : C.NoIntrinsicGain i)
    (idle : C.refused ((i, e), ∅)) {g : G} (actual : C.agency.outcome C.here = some g)
    (other : (C.profile g).1.2 ≤ e) :
    let F := C.agency.recipientGrounding C.here
    GroundingAdequacy F ∧ SelfExistentGround F (.inl ()) ∧
      DependsOn F (.inr g) (.inl ()) ∧ Contingent F (.inr g) ∧ C.occurs none ∧
      (C.profile g).2.Nonempty ∧
      ∀ R, C.Explains R → RecipientReason R (C.profile g) (i, e) := by
  have abstain := ok.rest.mpr rest
  obtain ⟨v, _, hv⟩ := abstain
  exact ⟨recipientGrounding_adequate _ _,
    ⟨fun _ => trivial, fun y => by cases y <;> exact id⟩, .inl actual,
    ⟨actual, v, fun h => (Option.some_ne_none g) (h.symm.trans hv)⟩, ok.rest.mpr rest,
    C.fullness_and_gift perfect ok full idle ⟨C.here, self, actual⟩ other⟩

end Fullness

end Inquiry

namespace Examples

open Inquiry

abbrev Profile (B : Type*) := (ℕ × ℕ) × Set B

/-- Every example uses DDF's fixed reciprocal love between distinct poles.
The two worlds give or refrain. The numerical coordinates record proposed
advantages above a baseline, independently of the benefits received. -/
def trial {B : Type*} (i e : ℕ) (excluded : Set (Profile B)) :
    Inquiry Bool Unit (Profile B) where
  agency := lovingChoice optionalGift
  here := true
  restFits := True
  feasible _ := True
  profile _ := ((i, e), Set.univ)
  veto := excluded

variable {B : Type*} {i e : ℕ} {excluded : Set (Profile B)}

theorem trial_perfect : (trial i e excluded).Perfect :=
  fun _ _ => mutual_love_of_distinct_poles

theorem trial_issues : (trial i e excluded).occurs (some ()) := ⟨true, trivial, rfl⟩

theorem trial_explains_iff (R : Profile B → Prop) :
    (trial i e excluded).Explains R ↔
      Monotone R ∧ (∀ x ∈ excluded, ¬ R x) ∧ R ((i, e), Set.univ) := by
  constructor
  · rintro ⟨m, v, law⟩
    exact ⟨m, v, (law.sound true trivial mutual_love_of_distinct_poles).2⟩
  · rintro ⟨m, v, grant⟩
    refine ⟨m, v, ⟨?_, ?_, fun _ _ => rfl⟩⟩
    · intro w _ _
      cases w with
      | false => exact trivial
      | true => exact ⟨trivial, grant⟩
    · rintro (_ | ⟨⟩) _
      · exact ⟨false, trivial, rfl⟩
      · exact ⟨true, trivial, rfl⟩

def nullVeto : Set (Profile Bool) := {((0, 0), ∅)}

def benefit (x : Profile Bool) : Prop := x.2.Nonempty

def control (x : Profile Bool) : Prop := 0 < x.1.2

theorem benefit_explains (a b : ℕ) : (trial a b nullVeto).Explains benefit := by
  refine (trial_explains_iff _).mpr ⟨?_, ?_, ⟨true, Set.mem_univ _⟩⟩
  · rintro _ _ le ⟨p, hp⟩
    exact ⟨p, le.2 hp⟩
  · rintro _ rfl ⟨p, hp⟩
    exact hp

/-- The same contingent creation, internal love, lack of intrinsic gain and
rejection of an idle act fit three rules. The mixed rule needs recipients but
also requires a gain in control. The second test distinguishes it. -/
theorem control_rival :
    let C := trial 0 1 nullVeto
    let mixed := fun x => benefit x ∧ control x
    C.Perfect ∧ C.NoIntrinsicGain 0 ∧ C.occurs none ∧ C.occurs (some ()) ∧
      C.Explains benefit ∧ C.Explains control ∧ C.Explains mixed ∧
      RecipientReason benefit (C.profile ()) (0, 0) ∧
      ¬ RecipientDependent control (C.profile ()) ∧
      RecipientDependent mixed (C.profile ()) ∧ ¬ RecipientReason mixed (C.profile ()) (0, 0) := by
  intro C mixed
  have care := benefit_explains 0 1
  have power : C.Explains control := by
    refine (trial_explains_iff _).mpr ⟨?_, ?_, Nat.zero_lt_one⟩
    · exact fun _ _ h hp => Nat.lt_of_lt_of_le hp h.1.2
    · rintro _ rfl
      exact Nat.lt_irrefl _
  have both : C.Explains mixed := by
    refine (trial_explains_iff _).mpr ⟨?_, ?_, ⟨⟨true, Set.mem_univ _⟩, Nat.zero_lt_one⟩⟩
    · exact fun _ _ h hx => ⟨care.1 h hx.1, power.1 h hx.2⟩
    · exact fun x hx h => care.2.1 x hx h.1
  have takes : benefit (C.profile ()) := ⟨true, Set.mem_univ _⟩
  have misses : ¬ benefit ((C.profile ()).1, ∅) := fun ⟨_, hp⟩ => hp
  exact ⟨trial_perfect, fun _ _ => le_rfl, ⟨false, trivial, rfl⟩, trial_issues,
    care, power, both, ⟨⟨takes, misses⟩, takes⟩, fun h => h.2 Nat.zero_lt_one,
    ⟨⟨takes, Nat.zero_lt_one⟩, fun h => misses h.1⟩, fun h => Nat.lt_irrefl 0 h.2.2⟩

/-- Two independent failures. Without the null veto, sheer indifference fits.
With the veto but an intrinsic improvement, acquisition alone fits. -/
theorem indifference_and_acquisition :
    (trial 0 0 (∅ : Set (Profile Bool))).Explains (fun _ => True) ∧
      (trial 1 0 nullVeto).Explains (fun x => 0 < x.1.1) ∧
      ¬ (trial 1 0 nullVeto).NoIntrinsicGain 0 := by
  refine ⟨(trial_explains_iff _).mpr
    ⟨fun _ _ _ _ => trivial, fun _ h => h.elim, trivial⟩,
    (trial_explains_iff _).mpr ⟨?_, ?_, Nat.zero_lt_one⟩, fun h => Nat.not_succ_le_zero _ (h () trivial)⟩
  · exact fun _ _ le hp => Nat.lt_of_lt_of_le hp le.1.1
  · rintro _ rfl
    exact Nat.lt_irrefl _

/-- Keeping the same reciprocal love and feasible positive benefits, a rule
granting no proposals at all can consistently accompany universal abstention. -/
theorem uncreated_alternative :
    let C := { trial 0 0 nullVeto with agency := lovingChoice (fun _ => none) }
    C.Perfect ∧ C.NoIntrinsicGain 0 ∧ C.feasible () ∧ (C.profile ()).2.Nonempty ∧
      C.Explains (fun _ => False) ∧ Necessarily C.agency.access C.here
        (fun v => C.agency.outcome v = none) := by
  refine ⟨fun _ _ => mutual_love_of_distinct_poles, fun _ _ => le_rfl, trivial,
    ⟨true, Set.mem_univ _⟩, ⟨fun _ _ _ h => h, fun _ _ h => h,
      ⟨fun _ _ _ => trivial, ?_, fun _ _ => rfl⟩⟩, fun _ _ => rfl⟩
  rintro (_ | _) h
  · exact ⟨true, trivial, rfl⟩
  · exact h.2.elim

/-- With the null veto and no other advantage, every explanation needs
recipient goods. One such explanation can spare either named benefit. -/
theorem collective_without_individual :
    let C := trial 0 0 nullVeto
    C.Perfect ∧ C.Coherent ∧
      (∀ R, C.Explains R → RecipientReason R (C.profile ()) (0, 0)) ∧
      (∃ R, C.Explains R ∧ ∀ b : Bool, R ((0, 0), Set.univ \ {b})) := by
  intro C
  have ok : C.Coherent := (C.exists_warrant_iff trial_perfect).mp ⟨_, benefit_explains 0 0⟩
  have result := C.fullness_and_gift trial_perfect ok (i := 0) (e := 0)
    (fun _ _ => le_rfl) (.inl rfl) trial_issues le_rfl
  refine ⟨trial_perfect, ok, result.2, benefit, benefit_explains 0 0, fun b => ?_⟩
  exact ⟨!b, Set.mem_univ _, by cases b <;> decide⟩

def omission (b : B) : Profile B := ((0, 0), Set.univ \ {b})

/-- The injection bound is attained for any type of beneficiaries. Omitting
each one in turn gives a bijection onto the entire family of refused profiles. -/
theorem sharp_refusals (B : Type*) :
    let C := trial 0 0 (Set.range (omission (B := B)))
    C.Perfect ∧ C.Coherent ∧ C.occurs (some ()) ∧ C.occurs none ∧
      (∀ b : B, ∀ R, C.Explains R → ¬ R (omission b)) ∧
      Function.Bijective (fun b : B =>
        (⟨omission b, .inl ⟨b, rfl⟩⟩ : {z // C.refused z})) := by
  intro C
  have all : C.Explains (fun x => ∀ b, b ∈ x.2) := by
    refine (trial_explains_iff _).mpr ⟨?_, ?_, Set.mem_univ⟩
    · exact fun _ _ h hx b => h.2 (hx b)
    · rintro _ ⟨b, rfl⟩ h
      exact (h b).2 rfl
  refine ⟨trial_perfect, (C.exists_warrant_iff trial_perfect).mp ⟨_, all⟩, trial_issues,
    ⟨false, trivial, rfl⟩, fun b _ law => law.2.1 _ ⟨b, rfl⟩, ?_, ?_⟩
  · intro b c eq
    have same : omission b = omission c := congrArg Subtype.val eq
    by_contra diff
    have mem : b ∈ (omission c).2 := ⟨Set.mem_univ _, diff⟩
    rw [← same] at mem
    exact mem.2 rfl
  · rintro ⟨z, ⟨b, rfl⟩ | ⟨⟨⟩, _, absent, _⟩⟩
    · exact ⟨b, rfl⟩
    · exact (absent trial_issues).elim

end Examples

/-! ## One population for the grounding law and the quantified modal classifier -/

open DDF.Rivals.ClassicalThomisticSimplicity (GroundOrder Aseity)
open DDF.Reality.AseityCoverage (Covers Solves aseity_solves_iff unique)
open DDF.FrontierDiscovery.QuantifiedModalOntologyAndHigherOrderCollapse (Model Switches)
open DDF.FrontierDiscovery.QuantifiedModalOntologyAndHigherOrderCollapse.Witness
  (pointed pointed_godlike pointed_deReGodlike)

namespace Inquiry

variable {W G P : Type*} (D : Inquiry W G P)

abbrev ground := D.agency.recipientGrounding D.here

/-- One designated grounding frame supplies all the world slices. Only presence
and dependence enter the aseity law. The auxiliary fields carry no evidence. -/
def slice (w : W) : GroundOrder (Unit ⊕ G) Unit where
  present := D.ground.existsAt w
  subsists := D.ground.existsAt w
  prior := D.ground.sustains
  properPrinciple _ _ := False
  passive _ _ := False

/-- A particular supported interpretation. The generator is an explicit choice.
The alignment theorem below also treats arbitrary supported interpretations. -/
def modal : Model W (Unit ⊕ G) :=
  pointed ⟨D.agency.frame, fun w => {x | D.ground.existsAt w x}⟩ D.here
    (.inl ()) (fun _ => trivial)

theorem necessary_generator : D.modal.UniqueNecessaryGodlike := pointed_godlike ..

/-- A gift exists ungrounded in a slice precisely if it occurs there but is
outside the actual and accessible range used to construct the grounding frame. -/
theorem extra_root_iff (w : W) (g : G) :
    Aseity (D.slice w) (.inr g) ↔ D.agency.outcome w = some g ∧
      D.agency.outcome D.here ≠ some g ∧ ¬ D.occurs (some g) := by
  constructor
  · rintro ⟨present, root⟩
    exact ⟨present, fun h => root (.inl ()) (.inl h), fun h => root (.inl ()) (.inr h)⟩
  · rintro ⟨present, absent, never⟩
    refine ⟨present, ?_⟩
    rintro (⟨⟩ | _) h
    · exact h.elim absent never
    · exact h

/-- The recursive law has a unique solution at every slice, including those
with extra roots. Its extension is exactly the singleton giver at successors. -/
theorem slice_solution (w : W) :
    (∃! S, Solves (D.slice w) S) ∧
    (∀ S, Solves (D.slice w) S → S = Aseity (D.slice w)) ∧
    (D.agency.access D.here w → ∀ x, Aseity (D.slice w) x ↔ x = .inl ()) := by
  have root : Aseity (D.slice w) (.inl ()) :=
    ⟨trivial, fun y => by cases y <;> exact id⟩
  have covers : Covers (D.slice w) := by
    rintro x _ ⟨y, edge⟩
    rcases y with ⟨⟩ | g
    · exact ⟨_, .single edge, root⟩
    · cases x <;> exact edge.elim
  have solution := (aseity_solves_iff _).mpr covers
  refine ⟨⟨_, solution, fun _ h => unique _ h solution⟩,
    fun _ h => unique _ h solution, ?_⟩
  rintro hw (⟨⟩ | g)
  · exact ⟨fun _ => rfl, fun _ => root⟩
  · constructor
    · intro h
      obtain ⟨present, _, absent⟩ := (D.extra_root_iff w g).mp h
      exact (absent ⟨w, hw, present⟩).elim
    · intro h
      cases h

/-- Any supported model with these populations must identify the necessary
generator with the aseity root if no one particular gift is ever-present.
Reachability makes the comparison global. -/
theorem alignment_iff (M : Model W (Unit ⊕ G))
    (same : ∀ w x, x ∈ M.existsAt w ↔ D.ground.existsAt w x)
    (reach : ∀ w, D.agency.access D.here w)
    (varies : ¬ ∃ g, ∀ w, D.agency.outcome w = some g) :
    M.UniqueNecessaryGodlike ↔ ∀ w x, M.ActualGodlike w x ↔ Aseity (D.slice w) x := by
  have roots (w : W) := (D.slice_solution w).2.2 (reach w)
  constructor
  · rintro ⟨g, hg, _⟩
    have giver : g = .inl () := by
      rcases g with ⟨⟩ | gift
      · rfl
      · exact (varies ⟨gift, fun v => (same v _).mp (hg v).1.1⟩).elim
    intro w x
    rw [roots w, ← giver]
    exact ⟨fun hx => M.positivity.godlike_unique M.ultra hx.2 (hg w).1.2,
      fun eq => eq.symm ▸ (hg w).1⟩
  · intro agree
    apply M.unique_necessary_iff_common_generator.mpr
    exact ⟨.inl (), fun w => (M.actualGodlike_iff_generatesAt _ _).mp
      ((agree w _).mpr ((roots w _).mpr rfl))⟩

/-- Vary positivity while fixing the actual world, accessibility and every
resident. Ask whether every common generator agrees with the grounding law. -/
def IdentifiesSource : Prop :=
  ∀ M : Model W (Unit ⊕ G), M.actual = D.here →
    M.toVaryingDomainFrame = D.modal.toVaryingDomainFrame →
    M.UniqueNecessaryGodlike → ∀ w x, M.ActualGodlike w x ↔ Aseity (D.slice w) x

/-- The converse uses a rival generator at a perpetually sustained recipient.
Even the entire grounding frame can stay fixed while its interpretation as
the source of modal positivity changes. -/
theorem identifies_source_iff (reach : ∀ w, D.agency.access D.here w) :
    D.IdentifiesSource ↔ ¬ ∃ g, ∀ w, D.agency.outcome w = some g := by
  constructor
  · rintro identify ⟨g, always⟩
    let rival := pointed D.modal.toVaryingDomainFrame D.here (.inr g) always
    have chosen : rival.ActualGodlike D.here (.inr g) :=
      (pointed_deReGodlike D.modal.toVaryingDomainFrame D.here (.inr g) always D.here).1
    have root := (identify rival rfl rfl (pointed_godlike ..) _ _).mp chosen
    exact root.2 (.inl ()) (.inl (always _))
  · intro varies M _ fixed necessary
    have same (w : W) (x : Unit ⊕ G) : x ∈ M.existsAt w ↔ D.ground.existsAt w x := by
      -- Fixing the frame fixes each resident set independently of positivity.
      rw [fixed]
      rfl
    exact (D.alignment_iff M same reach varies).mp necessary

variable [Preorder P]

/-- Losing this particular creation permits two alternatives. A different
licensed creation can replace it even when abstention is unfitting. -/
theorem contingent_creation_iff {R : P → Prop} (perfect : D.Perfect) (law : D.Explains R)
    {g : G} (made : D.agency.outcome D.here = some g) :
    D.modal.GodlikeWithContingentCreation ↔
      D.restFits ∨ ∃ h, h ≠ g ∧ D.feasible h ∧ R (D.profile h) := by
  have offered := D.occurs_iff_fitting perfect law
  constructor
  · rintro ⟨_, (⟨⟩ | a), present, v, hv, absent⟩
    · exact (absent trivial).elim
    have eq : a = g := Option.some.inj (Eq.trans (Eq.symm present) made)
    subst a
    cases out : D.agency.outcome v with
    | none => exact .inl ((offered none).mp ⟨v, hv, out⟩)
    | some h =>
      exact .inr ⟨h, fun e => absent (e ▸ out), (offered _).mp ⟨v, hv, out⟩⟩
  · intro alternative
    refine ⟨D.necessary_generator, .inr g, made, ?_⟩
    rcases alternative with rest | ⟨h, ne, fits⟩
    · obtain ⟨v, hv, out⟩ := (offered none).mpr rest
      exact ⟨v, hv, fun present => Option.some_ne_none g (present.symm.trans out)⟩
    · obtain ⟨v, hv, out⟩ := (offered (some h)).mpr fits
      exact ⟨v, hv, fun present => ne (Option.some.inj (out.symm.trans present))⟩

/-- With an actual creation, source identification across every supported
positivity assignment is equivalent to exactly the same alternatives that
make this creation contingent. Feasibility alone does not license a rival. -/
theorem identification_by_alternatives {R : P → Prop} (perfect : D.Perfect)
    (law : D.Explains R) (reach : ∀ w, D.agency.access D.here w)
    {g : G} (made : D.agency.outcome D.here = some g) :
    D.IdentifiesSource ↔ D.restFits ∨ ∃ h, h ≠ g ∧ D.feasible h ∧ R (D.profile h) := by
  rw [D.identifies_source_iff reach, ← D.contingent_creation_iff perfect law made]
  constructor
  · intro varies
    refine ⟨D.necessary_generator, .inr g, made, ?_⟩
    by_contra never
    exact varies ⟨g, fun w => by
      by_contra absent
      exact never ⟨w, reach w, absent⟩⟩
  · rintro ⟨_, (⟨⟩ | h), present, v, _, absent⟩ ⟨k, all⟩
    · exact absent trivial
    have eq : h = k := Option.some.inj (Eq.trans (Eq.symm present) (all _))
    exact absent (eq.symm ▸ all v)

/-- Shrinkage is equivalent to uniqueness among licensed gifts together
with closure of abstention under accessibility. All worlds here must be in
the range of the inquiry, since the switch quantifies over every edge. -/
theorem shrinking_iff {R : P → Prop} (perfect : D.Perfect) (law : D.Explains R)
    (reach : ∀ w, D.agency.access D.here w) {g : G}
    (made : D.agency.outcome D.here = some g) :
    D.modal.Shrinking ↔
      (∀ h, D.feasible h → R (D.profile h) → h = g) ∧
      (∀ a b, D.agency.access a b → D.agency.outcome a = none → D.agency.outcome b = none) := by
  have offered := D.occurs_iff_fitting perfect law
  constructor
  · intro shrinks
    constructor
    · intro h hf hr
      obtain ⟨v, hv, out⟩ := (offered (some h)).mpr ⟨hf, hr⟩
      have atBase : D.agency.outcome D.here = some h := shrinks hv (a := .inr h) out
      exact Option.some.inj (atBase.symm.trans made)
    · intro a b ab empty
      cases hb : D.agency.outcome b with
      | none => rfl
      | some h =>
        have ha : D.agency.outcome a = some h := shrinks ab (a := .inr h) hb
        exact (Option.some_ne_none h (ha.symm.trans empty)).elim
  · rintro ⟨only, closed⟩
    have fixed (w : W) (h : G) (hw : D.agency.outcome w = some h) : h = g := by
      obtain ⟨hf, hr⟩ := (offered (some h)).mp ⟨w, reach w, hw⟩
      exact only h hf hr
    rintro a b ab (⟨⟩ | h) hb
    · exact trivial
    cases ha : D.agency.outcome a with
    | none => exact (Option.some_ne_none h (hb.symm.trans (closed a b ab ha))).elim
    | some k =>
      have eq := (fixed a k ha).trans (fixed b h hb).symm
      exact eq ▸ ha

end Inquiry

namespace Examples

/-- The actual world gives, and has access to itself and to abstention.
The switch controls just the reverse edge from abstention to giving. -/
def twoChoices (shrink : Bool) : Inquiry Bool Unit (Profile Bool) :=
  { trial 0 1 nullVeto with
    agency := { lovingChoice optionalGift with
      frame := ⟨fun w v => if w then True else v = false ∨ shrink = false⟩ } }

theorem twoChoices_explains (s : Bool) (R : Profile Bool → Prop) :
    (twoChoices s).Explains R ↔ (trial 0 1 nullVeto).Explains R := by
  constructor <;> intro h <;>
    exact ⟨h.1, h.2.1, ⟨h.2.2.sound, h.2.2.realizable, h.2.2.effective⟩⟩

/-- Both directions of the switch preserve the entire grounding frame and
every possible warrant, including their off-menu behavior. -/
theorem unchanged_data (s t : Bool) :
    (twoChoices s).ground = (twoChoices t).ground ∧
    (twoChoices s).agency.wills = (twoChoices t).agency.wills ∧
    (twoChoices s).agency.outcome = (twoChoices t).agency.outcome ∧
    ∀ R, (twoChoices s).Explains R ↔ (twoChoices t).Explains R :=
  ⟨rfl, rfl, rfl, fun R => (twoChoices_explains s R).trans (twoChoices_explains t R).symm⟩

theorem twoChoices_shrinks (s : Bool) :
    (twoChoices s).modal.Shrinking ↔ s = true := by
  have hp : (twoChoices s).Perfect := fun _ _ => mutual_love_of_distinct_poles
  have law := (twoChoices_explains s benefit).mpr (benefit_explains 0 1)
  rw [(twoChoices s).shrinking_iff hp law (fun _ => trivial) (g := ()) rfl]
  constructor
  · rintro ⟨_, closed⟩
    cases s with
    | false => exact (Option.some_ne_none () (closed false true (.inr rfl) rfl)).elim
    | true => rfl
  · rintro rfl
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_⟩
    intro a b ab empty
    cases a <;> cases b
    · rfl
    · exact ab.elim Bool.noConfusion Bool.noConfusion
    · exact (Option.some_ne_none () empty).elim
    · exact (Option.some_ne_none () empty).elim

/-- Restricting the classifier to two-world models with a unique sustaining
ground, an exact recursive solution, freedom to refrain, internal love and
competing motives costs no contingent-creation switch profile. -/
theorem motive_classification (s : Switches) :
    s.Allows Model.GodlikeWithContingentCreation ↔
    let D := twoChoices s.shrinks
    s.Realized D.modal ∧ D.modal.GodlikeWithContingentCreation ∧
    D.Perfect ∧ D.NoIntrinsicGain 0 ∧ D.occurs none ∧ D.IdentifiesSource ∧
    D.Explains benefit ∧ D.Explains control ∧
    Inquiry.RecipientReason benefit (D.profile ()) (0, 0) ∧
    ¬ Inquiry.RecipientDependent control (D.profile ()) ∧
    GroundingAdequacy D.ground ∧ SelfExistentGround D.ground (.inl ()) ∧
    Contingent D.ground (.inr ()) ∧ DependsOn D.ground (.inr ()) (.inl ()) ∧
    ∀ w, (∃! S, Solves (D.slice w) S) ∧
      ∀ x, Aseity (D.slice w) x ↔ x = .inl () := by
  let D := twoChoices s.shrinks
  constructor
  · intro allowed
    obtain ⟨adm, loss⟩ := s.allows_mixed_iff.mp allowed
    have distinct : s.distinct = true := by
      cases hd : s.distinct with
      | true => rfl
      | false => exact Bool.noConfusion (loss.symm.trans (adm.2 hd).1)
    have rigid : s.rigid = false := by rw [adm.1, distinct]; rfl
    have edge : D.modal.DistinctEdge := ⟨true, false, trivial, Bool.noConfusion⟩
    have hp : D.Perfect := fun _ _ => mutual_love_of_distinct_poles
    have law := (twoChoices_explains s.shrinks benefit).mpr (benefit_explains 0 1)
    have mixed := (D.contingent_creation_iff hp law (g := ()) rfl).mpr (.inl trivial)
    have lossAt : ¬ D.modal.Expanding := D.modal.loss_iff_not_expanding.mp
      ⟨true, .inr (), rfl, false, trivial, fun h => Option.some_ne_none () h.symm⟩
    have realized : s.Realized D.modal :=
      ⟨by rw [D.modal.rigid_iff_no_distinct_edge, rigid]; simp [edge],
        by rw [loss]; simp [lossAt], twoChoices_shrinks _,
        ⟨fun _ => distinct, fun _ => edge⟩⟩
    obtain ⟨_, _, _, _, _, power, _, positive, blind, _⟩ := control_rival
    exact ⟨realized, mixed, hp, fun _ _ => le_rfl, ⟨false, trivial, rfl⟩,
      (D.identification_by_alternatives hp law (fun _ => trivial) (g := ()) rfl).mpr (.inl trivial),
      law, (twoChoices_explains _ control).mpr power, positive, blind, recipientGrounding_adequate _ _,
      ⟨fun _ => trivial, fun y => by cases y <;> exact id⟩,
      ⟨rfl, false, fun h => Option.some_ne_none () h.symm⟩, .inl rfl,
      fun w => ⟨(D.slice_solution w).1, (D.slice_solution w).2.2 trivial⟩⟩
  · rintro ⟨realized, mixed, _⟩
    exact ⟨_, _, D.modal, realized, mixed⟩

end Examples

/-- Split complete proposals into arbitrary populations, allowing the same
creature to occur in several. The candidates for the necessary generator
are exactly the individuals common to all licensed populations. -/
theorem common_generator_iff {W G P E : Type*} [Preorder P] (D : Inquiry W G P)
    {R : P → Prop} (perfect : D.Perfect) (law : D.Explains R)
    (reach : ∀ w, D.agency.access D.here w) (population : Option G → Set E) (x : E) :
    (∃ M : Model W E, M.actual = D.here ∧
      M.toVaryingDomainFrame = ⟨D.agency.frame, fun w => population (D.agency.outcome w)⟩ ∧
      ∀ w, M.DeReGodlike w x) ↔
    ∀ o, D.fitting R o → x ∈ population o := by
  have offers := D.occurs_iff_fitting perfect law
  constructor
  · rintro ⟨M, _, frame, common⟩ o ho
    obtain ⟨w, _, h⟩ := (offers o).mpr ho
    have mem : x ∈ M.existsAt w := (common w).1.1
    rw [frame] at mem
    have eq : D.agency.outcome w = o := h
    exact eq ▸ (show x ∈ population (D.agency.outcome w) from mem)
  · intro common
    have mem (w : W) : x ∈ population (D.agency.outcome w) :=
      common _ ((offers _).mp ⟨w, reach w, rfl⟩)
    exact ⟨pointed ⟨D.agency.frame, fun w => population (D.agency.outcome w)⟩ D.here x mem,
      rfl, rfl, pointed_deReGodlike _ _ _ _⟩

end DDF.Reality.FullnessAndGift
