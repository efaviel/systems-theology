import Std

/- Rows can have arbitrary extra labels. Membership is written X i.
R is the predicate of actual rows, V the set of core points. -/
namespace CommonExclusivity

variable {α : Type}
abbrev Row (α : Type) := α → Prop
def sub (U Y : Row α) := ∀ p, U p → Y p
def join (X U : Row α) : Row α := fun i => X i ∨ U i
def closed (R : Row α → Prop) : Prop :=
  ∀ X U, R X → R U → R (join X U)

/-- Exterior coordinates of a possible source match Y except at z. -/
def sameExterior (V X Y : Row α) (z : α) : Prop :=
  ∀ p, Y p → ¬ V p → p ≠ z → X p

def forced (R : Row α → Prop) (Y : Row α) (y i : α) : Prop :=
  ∀ Z, R Z → sub Z Y → Z y → Z i

def sliceForced (R : Row α → Prop) (V Y : Row α) (i : α) : Prop :=
  ∀ B, R B → sub B Y → (∀ p, Y p → ¬ V p → B p) → B i

variable {R : Row α → Prop} {V X Y U T : Row α} {y z i : α}

theorem force_global (uc : closed R)
    (actual : R X) (inside : sub X Y) (omits : ¬ X i)
    (same : sameExterior V X Y y)
    (h : sliceForced R V Y i) : forced R Y y i := by
  intro Z hZ inc hy
  have below : sub (join X Z) Y := by
    intro p hp
    exact Or.elim hp (inside p) (inc p)
  have ext : ∀ p, Y p → ¬ V p → join X Z p := by
    intro p hp hn
    by_cases e : p = y
    · subst p
      exact Or.inr hy
    · exact Or.inl (same p hp hn e)
  exact (h _ (uc X Z actual hZ) below ext).resolve_left omits

theorem upper_endpoint (h : forced R Y y i)
    (hy : Y y) (ne : y ≠ i) : ¬ R (fun p => Y p ∧ p ≠ i) := by
  intro hu
  exact (h _ hu (fun _ e => e.1) ⟨hy,ne⟩).2 rfl

/-- An ordinary arrival or another selected common leaf cannot spend i at Y. -/
theorem exclusive (h : forced R Y y i) (hy : Y y) (out : ¬ V y)
    (actual : R U) (inside : sub U Y) (same : sameExterior V U Y z)
    (omits : ¬ U i) : y = z := by
  apply Classical.byContradiction
  intro ne
  exact omits (h U actual inside (same y hy out ne))

/-- The direction is also disjoint from an internal reserve created by a
missing row with an actual source U and an arbitrary internal cause T. -/
theorem no_reserve (h : forced R Y y i) (hy : Y y) (out : ¬ V y)
    (hi : V i) (actual : R U) (support : sub T V)
    (cause : ∀ p, (Y p ∧ p ≠ i) ↔ (U p ∨ T p)) : False := by
  have ne : y ≠ i := fun e => out (e.symm ▸ hi)
  have uy : U y := ((cause y).mp ⟨hy,ne⟩).resolve_right (fun ht => out (support y ht))
  have inside : sub U Y := fun p hp => ((cause p).mpr (Or.inl hp)).1
  have ui := h U actual inside uy
  exact ((cause i).mpr (Or.inl ui)).2 rfl

#print axioms force_global
#print axioms upper_endpoint
#print axioms exclusive
#print axioms no_reserve
end CommonExclusivity
