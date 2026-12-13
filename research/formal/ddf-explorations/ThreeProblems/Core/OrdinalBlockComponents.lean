import Core.OrdinalBlocks

/-! In a finite strict order the components of the incomparability
relation have a canonical position, measured by the number of events
strictly below the entire component. -/

namespace ThreeProblems.Core.OrdinalBlocks

open Finset Relation DeckLocal.Components
open scoped Classical
noncomputable section

variable {V : Type} (r : V → V → Prop)
abbrev Linked (x y : V) := EqvGen (incomparable r) x y

private theorem same_side (tr : ∀ {a b c},r a b → r b c → r a c)
    {x y : V} (h : Linked r x y) (z : V) (out : ¬Linked r z x) :
    r z x ↔ r z y := by
  induction h with
  | rel a b inc =>
    have ab : Linked r a b := .rel a b inc
    have other : ¬ Linked r z b := fun l => out (.trans _ _ _ l (.symm _ _ ab))
    constructor
    · intro za
      by_contra no
      exact other (.rel _ _ ⟨no,fun bz => inc.2 (tr bz za)⟩)
    · intro zb
      by_contra no
      exact out (.rel _ _ ⟨no,fun az => inc.1 (tr az zb)⟩)
  | refl => rfl
  | symm a b ab ih => exact (ih (fun l => out (.trans _ _ _ l ab))).symm
  | trans a b c ab bc ih jh =>
    exact (ih out).trans (jh (fun l => out (.trans _ _ _ l (.symm _ _ ab))))

variable [Fintype V]

def prior (x : V) := univ.filter fun z => r z x ∧ ¬ Linked r z x
def level (x : V) : Fin (Fintype.card V+1) :=
  ⟨(prior r x).card,Nat.lt_succ_of_le (card_le_univ _)⟩

private theorem same_prior (tr : ∀ {a b c},r a b → r b c → r a c)
    {x y : V} (h : Linked r x y) : prior r x=prior r y := by
  ext z
  simp only [prior,mem_filter,mem_univ,true_and]
  have eq : Linked r z x ↔ Linked r z y :=
    ⟨fun zx => .trans _ _ _ zx h,fun zy => .trans _ _ _ zy (.symm _ _ h)⟩
  by_cases l : Linked r z x
  · simp [l,eq.mp l]
  · have ny : ¬Linked r z y := fun zy => l (eq.mpr zy)
    simp [l,ny,same_side r tr h z l]

private theorem before_level (irr : ∀ x,¬r x x) (tr : ∀ {a b c},r a b → r b c → r a c)
    {x y : V} (xy : r x y) (sep : ¬ Linked r x y) : level r x < level r y := by
  change (prior r x).card < (prior r y).card
  apply card_lt_card
  apply ssubset_iff.mpr
  refine ⟨x,by simp [prior,irr],?_⟩
  intro z hz
  rcases mem_insert.mp hz with eq|hz
  · simpa [prior,eq] using And.intro xy sep
  · obtain ⟨zx,apart⟩ := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ _,tr zx xy,?_⟩
    intro zy
    have xz := (same_side r tr (.symm _ _ zy) x sep).mp xy
    exact irr x (tr xz zx)

theorem level_eq (irr : ∀ x,¬r x x) (tr : ∀ {a b c},r a b → r b c → r a c) (x y : V) :
    level r x=level r y ↔ Linked r x y := by
  refine ⟨fun eq => ?_,fun h => Fin.ext (congrArg card (same_prior r tr h))⟩
  by_contra sep
  by_cases xy : r x y
  · exact (before_level r irr tr xy sep).ne eq
  by_cases yx : r y x
  · exact (before_level r irr tr yx (fun l => sep (.symm _ _ l))).ne eq.symm
  exact sep (.rel _ _ ⟨xy,yx⟩)

theorem level_ordered (irr : ∀ x,¬r x x) (tr : ∀ {a b c},r a b → r b c → r a c) :
    Ordered r (level r) := by
  intro x y lt
  have sep : ¬ Linked r x y := fun h => lt.ne ((level_eq r irr tr x y).mpr h)
  have no : ¬r y x := fun yx => (not_lt_of_gt lt) (before_level r irr tr yx (fun h => sep (.symm _ _ h)))
  exact ⟨by by_contra xy; exact sep (.rel _ _ ⟨xy,no⟩),no⟩

theorem level_component (irr : ∀ x,¬r x x) (tr : ∀ {a b c},r a b → r b c → r a c)
    (i : Fin (Fintype.card V+1)) (u : Cell (level r) i) :
    IsComponent (incomparable r) {x | level r x=i} := by
  classical
  let p (x : V) : Cell (level r) i := if h : level r x=i then ⟨x,h⟩ else u
  have lift {x y : V} (l : Linked r x y) :
      EqvGen (incomparable (localRel r (level r) i)) (p x) (p y) := by
    induction l with
    | rel a b inc =>
      have e := (level_eq r irr tr a b).mpr (.rel _ _ inc)
      by_cases h : level r a=i
      · have hb := e.symm.trans h
        exact EqvGen.rel _ _ (by simpa only [p,dite_eq_left h,dite_eq_left hb,incomparable,localRel] using inc)
      · have hb : level r b≠i := fun eq => h (e.trans eq)
        simp only [p,dite_eq_right h,dite_eq_right hb]
        exact .refl _
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
  constructor
  · refine ⟨⟨u⟩,?_⟩
    intro x y
    have l := (level_eq r irr tr x.1 y.1).mp (x.2.trans y.2.symm)
    have project (a : Cell (level r) i) : p a.1=a := by simp [p,a.2]
    exact (project x) ▸ (project y) ▸ lift l
  · intro x hx y hy
    have no : ¬ Linked r x y := fun l => hy (((level_eq r irr tr x y).mpr l).symm.trans hx)
    exact ⟨iff_false_intro fun h => no (.rel _ _ h),iff_false_intro fun h => no (.symm _ _ (.rel _ _ h))⟩

#print axioms level_component

end
end ThreeProblems.Core.OrdinalBlocks
