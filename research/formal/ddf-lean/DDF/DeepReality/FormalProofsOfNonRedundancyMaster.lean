import DDF.Reality.DisputeResolutionEngine
import DDF.Meta.CompleteDisputeDecisionCatalog
import Mathlib.Tactic.FinCases

/-!
# Semantic independence and complete families of countermodels

A countermodel to a single principle can distinguish two conjunctions even if
the full conjunction has no model. To realize a prescribed pattern of several
failures, the witnesses must also combine. We give two exact criteria for this
combination and construct a family of sixteen distinct interpretations.
-/

namespace DDF.DeepReality.FormalProofsOfNonRedundancyMaster

open DDF.Reality.DisputeResolutionEngine
open DDF.Meta.CompleteDisputeDecisionCatalog

universe u

variable {M : Type u} {n : ℕ} {A : Fin n → M → Prop}

/-- Satisfaction of every principle except the one at the specified index. -/
def AllBut (A : Fin n → M → Prop) (i : Fin n) (m : M) : Prop :=
  ∀ j, j ≠ i → A j m

/-- Each principle has a countermodel satisfying all its companions. -/
def SemanticallyIndependent (A : Fin n → M → Prop) : Prop :=
  ∀ i, ∃ m, AllBut A i m ∧ ¬ A i m

def JointlySatisfiable (A : Fin n → M → Prop) : Prop :=
  ∃ m, ∀ i, A i m

/-- Admissible models for the conjunction indexed by the retained set. -/
def ModelsOf (A : Fin n → M → Prop) (retained : Set (Fin n)) : Set M :=
  {m | ∀ i ∈ retained, A i m}

theorem SemanticallyIndependent.not_forced (h : SemanticallyIndependent A) (i : Fin n) :
    ¬ ForcedBy (AllBut A i) (A i) := by
  obtain ⟨m, others, fails⟩ := h i
  exact fun forced => fails (forced m others)

theorem independent_iff_not_forced :
    SemanticallyIndependent A ↔ ∀ i, ¬ ForcedBy (AllBut A i) (A i) := by
  refine ⟨fun h => h.not_forced, ?_⟩
  intro h i
  by_contra missing
  apply h i
  intro m others
  by_contra fails
  exact missing ⟨m, others, fails⟩

/-- A retained conjunction forces precisely the listed coordinates. -/
theorem SemanticallyIndependent.forced_iff_mem (h : SemanticallyIndependent A)
    (retained : Set (Fin n)) (i : Fin n) :
    ForcedBy (fun m => m ∈ ModelsOf A retained) (A i) ↔ i ∈ retained := by
  refine ⟨?_, fun hi m hm => hm i hi⟩
  intro forced
  by_contra omitted
  obtain ⟨m, others, fails⟩ := h i
  apply fails (forced m ?_)
  intro j hj
  exact others j (fun e => omitted (e ▸ hj))

/-- Inclusion of admissible classes recovers the reverse inclusion of requirements. -/
theorem SemanticallyIndependent.models_subset_iff (h : SemanticallyIndependent A)
    (s t : Set (Fin n)) : ModelsOf A t ⊆ ModelsOf A s ↔ s ⊆ t := by
  constructor
  · intro incl i hi
    exact (h.forced_iff_mem t i).mp (fun m hm => incl hm i hi)
  · intro incl m hm i hi
    exact hm i (incl hi)

theorem SemanticallyIndependent.models_ssubset_iff (h : SemanticallyIndependent A)
    (s t : Set (Fin n)) : ModelsOf A t ⊂ ModelsOf A s ↔ s ⊂ t := by
  simp only [Set.ssubset_def, h.models_subset_iff]

/-- Dropping any nonempty collection strictly enlarges the model class. -/
theorem SemanticallyIndependent.strict_drop (h : SemanticallyIndependent A)
    {dropped : Set (Fin n)} (nonempty : dropped.Nonempty) :
    ModelsOf A Set.univ ⊂ ModelsOf A droppedᶜ := by
  apply (h.models_ssubset_iff _ _).2
  obtain ⟨i, hi⟩ := nonempty
  exact ⟨Set.subset_univ _, fun back => (back (Set.mem_univ i)) hi⟩

/-- Singleton deletions suffice for the converse of strict shrinkage. -/
theorem independent_iff_strict_drop :
    SemanticallyIndependent A ↔ ∀ s : Set (Fin n), s.Nonempty →
      ModelsOf A Set.univ ⊂ ModelsOf A sᶜ := by
  refine ⟨fun h _ hs => h.strict_drop hs, ?_⟩
  intro drops i
  obtain ⟨m, others, outside⟩ := Set.exists_of_ssubset
    (drops {i} (Set.singleton_nonempty i))
  have except : AllBut A i m := fun j hj => others j hj
  refine ⟨m, except, fun hi => outside ?_⟩
  intro j _
  by_cases eq : j = i
  · exact eq ▸ hi
  · exact except j eq

/-- Joint satisfaction supplies the positive side of the verdict on every omission. -/
theorem SemanticallyIndependent.underdetermined (h : SemanticallyIndependent A)
    (joint : JointlySatisfiable A) (i : Fin n) : Underdetermined (AllBut A i) (A i) := by
  obtain ⟨m, all⟩ := joint
  exact ⟨⟨m, fun j _ => all j, all i⟩, h i⟩

/-! ## Realization and coordinate changes -/

def Matches (A : Fin n → M → Prop) (m : M) (bits : Fin n → Bool) : Prop :=
  ∀ i, A i m ↔ bits i = true

/-- Specialize the catalogue semantics to the entire ambient model type. -/
abbrev CountermodelComplete (A : Fin n → M → Prop) : Prop :=
  RealizesAll (fun _ : M => True) A

theorem complete_iff_matches :
    CountermodelComplete A ↔ ∀ bits, ∃ m, Matches A m bits := by
  constructor
  · intro h bits
    obtain ⟨m, _, values⟩ := h bits
    exact ⟨m, values⟩
  · intro h bits
    obtain ⟨m, values⟩ := h bits
    exact ⟨m, trivial, values⟩

theorem Matches.unique {m : M} {p q : Fin n → Bool}
    (hp : Matches A m p) (hq : Matches A m q) : p = q :=
  funext fun i => Bool.eq_iff_iff.mpr ((hp i).symm.trans (hq i))

theorem CountermodelComplete.joint (h : CountermodelComplete A) : JointlySatisfiable A := by
  obtain ⟨m, values⟩ := complete_iff_matches.mp h (fun _ => true)
  exact ⟨m, fun i => (values i).mpr rfl⟩

/-- Truth pattern of the countermodel to the principle at index `i`. -/
def singleFailure (i : Fin n) : Fin n → Bool := fun j => decide (j ≠ i)

theorem Matches.single_failure {i : Fin n} {m : M} (h : Matches A m (singleFailure i)) :
    AllBut A i m ∧ ¬ A i m := by
  refine ⟨fun j hj => (h j).mpr (by simp [singleFailure, hj]), ?_⟩
  simpa [singleFailure] using h i

theorem CountermodelComplete.independent (h : CountermodelComplete A) :
    SemanticallyIndependent A := by
  intro i
  obtain ⟨m, values⟩ := complete_iff_matches.mp h (singleFailure i)
  exact ⟨m, values.single_failure⟩

/-- Every occupied truth profile allows either value at one coordinate while the
other coordinates retain their truth values. The ambient type may be empty. -/
def Orthogonal (A : Fin n → M → Prop) : Prop :=
  ∀ (m : M) (i : Fin n) (b : Bool), ∃ m',
    (A i m' ↔ b = true) ∧ ∀ j, j ≠ i → (A j m' ↔ A j m)

theorem CountermodelComplete.orthogonal (h : CountermodelComplete A) : Orthogonal A := by
  classical
  intro m i b
  let bits := fun j => decide (A j m)
  obtain ⟨m', values⟩ := complete_iff_matches.mp h (Function.update bits i b)
  refine ⟨m', by simpa using values i, fun j hj => ?_⟩
  simpa [Function.update_of_ne hj, bits] using values j

/-- Starting at any model, prescribe coordinates on a finite set and preserve
the initial truth values everywhere outside it. -/
theorem Orthogonal.patch (h : Orthogonal A) (start : M) (bits : Fin n → Bool)
    (s : Finset (Fin n)) : ∃ m,
    (∀ j ∈ s, A j m ↔ bits j = true) ∧ (∀ j ∉ s, A j m ↔ A j start) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨start, by simp, fun _ _ => Iff.rfl⟩
  | insert i s _ ih =>
    obtain ⟨m, inside, outside⟩ := ih
    obtain ⟨m', atIndex, rest⟩ := h m i (bits i)
    refine ⟨m', ?_, ?_⟩
    · intro j hj
      by_cases eq : j = i
      · exact eq ▸ atIndex
      · exact (rest j eq).trans (inside j ((Finset.mem_insert.mp hj).resolve_left eq))
    · intro j hj
      have ne : j ≠ i := fun eq => hj (Finset.mem_insert.mpr (Or.inl eq))
      have out : j ∉ s := fun mem => hj (Finset.mem_insert.mpr (Or.inr mem))
      exact (rest j ne).trans (outside j out)

/-- A seed and independent one-coordinate changes characterize the whole cube,
including its single empty profile when there are no coordinates. -/
theorem complete_iff_nonempty_and_orthogonal :
    CountermodelComplete A ↔ Nonempty M ∧ Orthogonal A := by
  constructor
  · intro h
    obtain ⟨m, _⟩ := h.joint
    exact ⟨⟨m⟩, h.orthogonal⟩
  · rintro ⟨⟨start⟩, h⟩
    apply complete_iff_matches.mpr
    intro bits
    obtain ⟨m, inside, _⟩ := h.patch start bits Finset.univ
    exact ⟨m, fun j => inside j (Finset.mem_univ j)⟩

theorem CountermodelComplete.card_bound [Fintype M] (h : CountermodelComplete A) :
    2 ^ n ≤ Fintype.card M := by
  classical
  simpa [Fintype.card_subtype_true] using RealizesAll.card_bound h

/-- Count distinct truth profiles even if the ambient interpretation space is infinite. -/
noncomputable def realizedProfiles (A : Fin n → M → Prop) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter (fun bits => ∃ m, Matches A m bits)

theorem complete_iff_profile_count :
    CountermodelComplete A ↔ (realizedProfiles A).card = 2 ^ n := by
  classical
  calc
    CountermodelComplete A ↔ ∀ bits, bits ∈ realizedProfiles A := by
      simp only [complete_iff_matches, realizedProfiles, Finset.mem_filter, Finset.mem_univ, true_and]
    _ ↔ realizedProfiles A = Finset.univ := Finset.eq_univ_iff_forall.symm
    _ ↔ (realizedProfiles A).card = 2 ^ n := by
      simpa using (realizedProfiles A).card_eq_iff_eq_univ.symm

/-- With at least one principle, independence supplies a seed countermodel.
Orthogonal changes then reach each of the Boolean profiles from that seed. -/
theorem Orthogonal.independent_iff_profile_count (orth : Orthogonal A) (positive : 0 < n) :
    SemanticallyIndependent A ↔ (realizedProfiles A).card = 2 ^ n := by
  rw [← complete_iff_profile_count]
  refine ⟨fun indep => ?_, fun complete => complete.independent⟩
  obtain ⟨m, _, _⟩ := indep ⟨0, positive⟩
  exact complete_iff_nonempty_and_orthogonal.mpr ⟨⟨m⟩, orth⟩

/-! ## Combining single failures -/

/-- Two models can be combined so that exactly their common principles survive. -/
def MeetClosed (A : Fin n → M → Prop) : Prop :=
  ∀ x y : M, ∃ z, ∀ i, A i z ↔ A i x ∧ A i y

theorem CountermodelComplete.meetClosed (h : CountermodelComplete A) : MeetClosed A := by
  classical
  intro x y
  obtain ⟨z, values⟩ := complete_iff_matches.mp h (fun i => decide (A i x ∧ A i y))
  exact ⟨z, fun i => by simpa using values i⟩

/-- Intersect the full model with a single-failure witness for each omitted index. -/
theorem MeetClosed.exact_failures (closed : MeetClosed A) (joint : JointlySatisfiable A)
    (indep : SemanticallyIndependent A) (s : Finset (Fin n)) :
    ∃ m, ∀ i, A i m ↔ i ∉ s := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨m, all⟩ := joint
    exact ⟨m, fun i => ⟨fun _ => Finset.notMem_empty i, fun _ => all i⟩⟩
  | insert i s _ ih =>
    obtain ⟨x, profile⟩ := ih
    obtain ⟨y, others, fails⟩ := indep i
    obtain ⟨z, meet⟩ := closed x y
    refine ⟨z, fun j => ?_⟩
    by_cases eq : j = i
    · subst j
      simp [meet, fails]
    · simp [meet, profile, others j eq, eq]

/-- Under intersection closure, joint satisfaction and ordinary independence are
exactly equivalent to realizing all Boolean assignments. -/
theorem MeetClosed.complete_iff (closed : MeetClosed A) :
    CountermodelComplete A ↔ JointlySatisfiable A ∧ SemanticallyIndependent A := by
  refine ⟨fun h => ⟨h.joint, h.independent⟩, ?_⟩
  rintro ⟨joint, indep⟩
  apply complete_iff_matches.mpr
  intro bits
  obtain ⟨m, values⟩ := closed.exact_failures joint indep
    (Finset.univ.filter (fun i => bits i = false))
  exact ⟨m, fun i => by simpa using values i⟩

theorem complete_iff_joint_independent_meetClosed :
    CountermodelComplete A ↔ JointlySatisfiable A ∧ SemanticallyIndependent A ∧ MeetClosed A :=
  ⟨fun h => ⟨h.joint, h.independent, h.meetClosed⟩,
    fun ⟨joint, indep, closed⟩ => closed.complete_iff.mpr ⟨joint, indep⟩⟩

/-! ## Independence without completeness -/

namespace SingleOmission

/-- Three models: the full conjunction and the two possible single omissions. -/
def holds (i : Fin 2) (omitted : Option (Fin 2)) : Prop := omitted ≠ some i

theorem joint : JointlySatisfiable holds := ⟨none, fun _ => by simp [holds]⟩

theorem independent : SemanticallyIndependent holds := by
  intro i
  refine ⟨some i, fun j hj => ?_, fun hi => hi rfl⟩
  simpa [holds] using hj.symm

theorem incomplete : ¬ CountermodelComplete holds := by
  intro complete
  obtain ⟨m, values⟩ := complete_iff_matches.mp complete (fun _ => false)
  have omitted (i : Fin 2) : m = some i := by
    by_contra ne
    exact Bool.noConfusion ((values i).mp ne)
  exact (by decide : some (0 : Fin 2) ≠ some 1) ((omitted 0).symm.trans (omitted 1))

end SingleOmission

/-! ## Ground, contingency, a non-fungible floor, and redress -/

namespace EthicalCore

/-- Two possible circumstances, two candidate grounds, and two recipients.
The policy takes a recipient's own allocation and the other's allocation.
The loss and repair ledger indexes both entries by recipient. -/
structure World where
  sustains : Bool → Bool → Bool
  history : Bool → ℕ
  permits : ℕ → ℕ → Bool
  loss : Bool → ℕ
  repair : Bool → ℕ

/-- A common source sustains the outcome in every circumstance. -/
def Ground (w : World) : Prop := ∃ source, ∀ state, w.sustains source state = true

/-- The outcome could have been different across the two possible circumstances. -/
def Contingency (w : World) : Prop := w.history false ≠ w.history true

/-- No amount allocated elsewhere licenses an allocation below the recipient's floor. -/
def NonFungibleFloor (w : World) : Prop := ∀ own other, w.permits own other = true → 1 ≤ own

/-- Each person's repair covers that same person's loss. -/
def Redress (w : World) : Prop := ∀ person, w.loss person ≤ w.repair person

def principles : Fin 4 → World → Prop := ![Ground, Contingency, NonFungibleFloor, Redress]

/-- The grounding relation and the possible histories vary separately. A permissive
policy accepts one unit elsewhere in place of a personal minimum. A fixed unit of
repair goes either to the injured recipient or to the other recipient. -/
def exhibit (bits : Fin 4 → Bool) : World where
  sustains source _ := source && bits 0
  history state := if state && bits 1 then 1 else 0
  permits own other := decide (1 ≤ own ∨ (bits 2 = false ∧ 1 ≤ other))
  loss person := if person then 1 else 0
  repair person := if person = bits 3 then 1 else 0

theorem ground_exhibit (bits : Fin 4 → Bool) : Ground (exhibit bits) ↔ bits 0 = true := by
  constructor
  · rintro ⟨source, sustains⟩
    exact (Bool.and_eq_true_iff.mp (sustains false)).2
  · intro yes
    exact ⟨true, fun _ => by simp [exhibit, yes]⟩

theorem contingency_exhibit (bits : Fin 4 → Bool) :
    Contingency (exhibit bits) ↔ bits 1 = true := by
  cases h : bits 1 <;> simp [Contingency, exhibit, h]

theorem floor_exhibit (bits : Fin 4 → Bool) :
    NonFungibleFloor (exhibit bits) ↔ bits 2 = true := by
  cases h : bits 2
  · have allowed : (exhibit bits).permits 0 1 = true := by simp [exhibit, h]
    refine ⟨fun floor => ?_, Bool.noConfusion⟩
    have bound := floor 0 1 allowed
    omega
  · exact ⟨fun _ => rfl, fun _ own other allowed => by simpa [exhibit, h] using allowed⟩

theorem redress_exhibit (bits : Fin 4 → Bool) : Redress (exhibit bits) ↔ bits 3 = true := by
  cases h : bits 3
  · constructor
    · intro paid
      simpa [exhibit, h] using paid true
    · exact Bool.noConfusion
  · refine ⟨fun _ => rfl, fun _ person => ?_⟩
    cases person <;> simp [exhibit, h]

theorem exhibit_matches (bits : Fin 4 → Bool) : Matches principles (exhibit bits) bits := by
  intro i
  fin_cases i
  · exact ground_exhibit bits
  · exact contingency_exhibit bits
  · exact floor_exhibit bits
  · exact redress_exhibit bits

theorem complete : CountermodelComplete principles :=
  complete_iff_matches.mpr fun bits => ⟨exhibit bits, exhibit_matches bits⟩

/-- A computable countermodel for each named omission. -/
def countermodel (i : Fin 4) : World := exhibit (singleFailure i)

theorem countermodel_spec (i : Fin 4) :
    AllBut principles i (countermodel i) ∧ ¬ principles i (countermodel i) :=
  (exhibit_matches (singleFailure i)).single_failure

theorem independent : SemanticallyIndependent principles :=
  fun i => ⟨countermodel i, countermodel_spec i⟩

theorem joint : JointlySatisfiable principles := complete.joint

theorem orthogonal : Orthogonal principles := complete.orthogonal

theorem strict_drop {s : Set (Fin 4)} (hs : s.Nonempty) :
    ModelsOf principles Set.univ ⊂ ModelsOf principles sᶜ := independent.strict_drop hs

theorem no_redundant_principle (i : Fin 4) :
    ¬ ForcedBy (AllBut principles i) (principles i) := independent.not_forced i

theorem exhibit_injective : Function.Injective exhibit := by
  intro p q equal
  exact (exhibit_matches p).unique (equal.symm ▸ exhibit_matches q)

/-- A finite catalogue inside the larger interpretation space. Its members are
distinct even though arbitrary worlds may share a truth profile. -/
def witnesses : Finset World := Finset.univ.map ⟨exhibit, exhibit_injective⟩

theorem witnesses_card : witnesses.card = 16 := by simp [witnesses]

theorem witnesses_cover (bits : Fin 4 → Bool) : ∃ m ∈ witnesses, Matches principles m bits :=
  ⟨exhibit bits, Finset.mem_map.mpr ⟨bits, Finset.mem_univ _, rfl⟩, exhibit_matches bits⟩

end EthicalCore

end DDF.DeepReality.FormalProofsOfNonRedundancyMaster
