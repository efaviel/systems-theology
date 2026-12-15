import DDF.Reality.AseityCoverage
import DDF.Reality.GroundingObservations

/-!
# What a unique ground leaves undetermined

A single source supports a layer of intermediate causes, which support events.
Every event has at least one intermediate cause. All points are present.

At each level the same modal formulas hold whenever the atoms only describe
levels. Nevertheless the order remembers the entire incidence relation.
This construction uses ordinary incidence orders with a least element.
Its logic is the DDF modal language, not all of first-order logic.
-/

set_option autoImplicit false

namespace DDF.Reality.GroundingIncidence

open DDF.Rivals.ClassicalThomisticSimplicity
open DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDimensionHomologyAndGroundingGL
open DDF.Reality.GroundingObservations (OneRoot orderOf)
open DDF.Reality.AseityCoverage (Covers Solves covers_iff aseity_solves_iff)

inductive Point (V E : Type) where
  | source
  | vertex (v : V)
  | event (e : E)

open Point

variable {V E V' E' P : Type}

def level : Point V E → ℕ
  | source => 0
  | vertex _ => 1
  | event _ => 2

structure Incidence (V E : Type) where
  onEdge : V → E → Prop
  inhabitedEdge : ∀ e, ∃ v, onEdge v e

variable (G : Incidence V E) (H : Incidence V' E')

def prior : Point V E → Point V E → Prop
  | source, vertex _ | source, event _ => True
  | vertex v, event e => G.onEdge v e
  | _, _ => False

def grounding := orderOf (prior G)

theorem rises {x y : Point V E} (h : prior G x y) : level x < level y := by
  cases x <;> cases y <;> simp_all [prior, level]

theorem trans {x y z : Point V E} (h : prior G x y) (k : prior G y z) :
    prior G x z := by
  cases x <;> cases y <;> cases z <;> simp_all [prior]

theorem access (x y : Point V E) :
    groundAccess (grounding G) x y ↔ prior G y x := by
  constructor
  · intro h
    induction h with
    | single h => exact h
    | tail _ h ih => exact trans G ih h
  · exact Relation.TransGen.single

theorem wellFounded : WellFounded (grounding G).prior :=
  Subrelation.wf (fun h => rises G h) (measure level).wf

theorem roots (x : Point V E) : Aseity (grounding G) x ↔ x = source := by
  cases x with
  | source =>
    exact iff_of_true ⟨trivial, fun y => by cases y <;> simp [grounding, GroundingObservations.orderOf, prior]⟩ rfl
  | vertex v => exact iff_of_false (fun h => h.2 source trivial) (by simp)
  | event e => exact iff_of_false (fun h => h.2 source trivial) (by simp)

theorem covers : Covers (grounding G) := by
  intro x _ h
  refine ⟨source, (access G x source).mpr ?_, (roots G source).mpr rfl⟩
  cases x with
  | source =>
    obtain ⟨p,hp⟩ := h
    exact False.elim (((roots G source).mpr rfl).2 p hp)
  | vertex | event => trivial

theorem unique_ground :
    OneRoot (grounding G) ∧ Solves (grounding G) (Aseity (grounding G)) ∧
    ∃! S, Solves (grounding G) S := by
  exact ⟨⟨source, (roots G source).mpr rfl, fun x h => (roots G x).mp h⟩,
    (aseity_solves_iff _).mpr (covers G), ((covers_iff _).mp (covers G)).1⟩

/-- Each possible lower level occurs below every point of greater level. -/
theorem below (x : Point V E) (n : ℕ) :
    (∃ y, prior G y x ∧ level y = n) ↔ n < level x := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact rises G hy
  · intro hn
    cases x with
    | source => exact False.elim (Nat.not_lt_zero _ hn)
    | vertex v =>
      refine ⟨source, trivial, ?_⟩
      simp [level] at hn
      exact hn.symm
    | event e =>
      change n < 2 at hn
      obtain ⟨v,hv⟩ := G.inhabitedEdge e
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · exact ⟨source, trivial, rfl⟩
      · exact ⟨vertex v, hv, rfl⟩

def observe (A : P → Set ℕ) (p : P) : Set (Point V E) :=
  {x | level x ∈ A p}

/-- Exact reduction to the three levels, at every formula depth. -/
theorem modal (A : P → Set ℕ) (φ : ModalFormula P) (x : Point V E) :
    ModalFormula.satisfies (groundAccess (grounding G)) (observe A) x φ ↔
    ModalFormula.satisfies (fun i j : ℕ => j < i) A (level x) φ := by
  induction φ generalizing x with
  | var | bot => rfl
  | imp _ _ ih ik => exact imp_congr (ih _) (ik _)
  | box ψ ih =>
    rw [ModalFormula.satisfies_box, ModalFormula.satisfies_box]
    constructor
    · intro h n hn
      obtain ⟨y,hy,rfl⟩ := (below G x n).mpr hn
      exact (ih y).mp (h y ((access G x y).mpr hy))
    · intro h y hy
      exact (ih y).mpr (h _ (rises G ((access G x y).mp hy)))

theorem indistinguishable (A : P → Set ℕ) (φ : ModalFormula P)
    (x : Point V E) (y : Point V' E') (h : level x = level y) :
    ModalFormula.satisfies (groundAccess (grounding G)) (observe A) x φ ↔
    ModalFormula.satisfies (groundAccess (grounding H)) (observe A) y φ := by
  rw [modal, modal, h]

/-- Only the order is supplied. No level names are part of the isomorphism. -/
def SameOrder : Prop :=
  ∃ f : Point V E ≃ Point V' E', ∀ x y, prior G x y ↔ prior H (f x) (f y)

def SameIncidence : Prop :=
  ∃ (v : V ≃ V') (e : E ≃ E'), ∀ i j, G.onEdge i j ↔ H.onEdge (v i) (e j)

private theorem isVertex (x : Point V E) :
    (∃ v, x = vertex v) ↔
    (∃ y, prior G y x) ∧ ¬ ∃ y z, prior G y z ∧ prior G z x := by
  cases x with
  | source =>
    refine iff_of_false (by simp) ?_
    rintro ⟨⟨y,hy⟩,_⟩
    cases y <;> cases hy
  | vertex v =>
    refine iff_of_true ⟨v, rfl⟩ ⟨⟨source,trivial⟩, ?_⟩
    rintro ⟨y,z,hy,hz⟩
    have h := rises G hy
    have k := rises G hz
    change level z < 1 at k
    omega
  | event e =>
    obtain ⟨v,hv⟩ := G.inhabitedEdge e
    exact iff_of_false (by simp) (fun h => h.2 ⟨source,vertex v,trivial,hv⟩)

private theorem isEvent (x : Point V E) :
    (∃ e, x = event e) ↔ ∃ y z, prior G y z ∧ prior G z x := by
  constructor
  · rintro ⟨e,rfl⟩
    obtain ⟨v,hv⟩ := G.inhabitedEdge e
    exact ⟨source,vertex v,trivial,hv⟩
  · rintro ⟨y,z,hy,hz⟩
    have h := rises G hy
    have k := rises G hz
    cases x with
    | source => exact False.elim (Nat.not_lt_zero _ k)
    | vertex v =>
      change level z < 1 at k
      omega
    | event e => exact ⟨e,rfl⟩

private theorem lifts {A B X Y : Type} (f : X ≃ Y) (i : A → X) (j : B → Y)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (h : ∀ x, (∃ a, x = i a) ↔ ∃ b, f x = j b) :
    ∃ g : A ≃ B, ∀ a, f (i a) = j (g a) := by
  choose g hg using fun a => (h (i a)).mp ⟨a,rfl⟩
  have inj : Function.Injective g := by
    intro a b hab
    exact hi (f.injective (by rw [hg,hg,hab]))
  have surj : Function.Surjective g := by
    intro b
    obtain ⟨x,hx⟩ := f.surjective (j b)
    obtain ⟨a,rfl⟩ := (h x).mpr ⟨b,hx⟩
    exact ⟨a, hj ((hg a).symm.trans hx)⟩
  exact ⟨Equiv.ofBijective g ⟨inj,surj⟩,hg⟩

/-- All the incidence information can be recovered up to relabeling. -/
theorem recovery : SameOrder G H ↔ SameIncidence G H := by
  constructor
  · rintro ⟨f,hf⟩
    have h1 (x : Point V E) :
        (∃ y, prior G y x) ↔ ∃ y, prior H y (f x) := by
      constructor
      · rintro ⟨y,hy⟩
        exact ⟨f y,(hf _ _).mp hy⟩
      · rintro ⟨y,hy⟩
        obtain ⟨u,rfl⟩ := f.surjective y
        exact ⟨u,(hf _ _).mpr hy⟩
    have h2 (x : Point V E) :
        (∃ y z, prior G y z ∧ prior G z x) ↔
        ∃ y z, prior H y z ∧ prior H z (f x) := by
      constructor
      · rintro ⟨y,z,a,b⟩
        exact ⟨f y,f z,(hf _ _).mp a,(hf _ _).mp b⟩
      · rintro ⟨y,z,a,b⟩
        obtain ⟨u,rfl⟩ := f.surjective y
        obtain ⟨v,rfl⟩ := f.surjective z
        exact ⟨u,v,(hf _ _).mpr a,(hf _ _).mpr b⟩
    obtain ⟨v,hv⟩ := lifts f vertex vertex
      (fun _ _ h => vertex.inj h) (fun _ _ h => vertex.inj h)
      (fun x => by rw [isVertex G, isVertex H, h1, h2])
    obtain ⟨e,he⟩ := lifts f event event
      (fun _ _ h => event.inj h) (fun _ _ h => event.inj h)
      (fun x => by rw [isEvent G, isEvent H, h2])
    refine ⟨v,e,fun i j => ?_⟩
    have h := hf (vertex i) (event j)
    rw [hv,he] at h
    exact h
  · rintro ⟨v,e,h⟩
    let f : Point V E ≃ Point V' E' :=
      { toFun := fun x => match x with
          | source => source
          | vertex i => vertex (v i)
          | event j => event (e j)
        invFun := fun x => match x with
          | source => source
          | vertex i => vertex (v.symm i)
          | event j => event (e.symm j)
        left_inv := by intro x; cases x <;> simp
        right_inv := by intro x; cases x <;> simp }
    refine ⟨f, ?_⟩
    intro x y
    cases x <;> cases y <;> first | exact h _ _ | rfl

/-- A star, compared with a triangle and an isolated fourth vertex. -/
def star : Incidence (Fin 4) (Fin 3) where
  onEdge v e := v.val = 3 ∨ v.val = e.val
  inhabitedEdge := fun _ => ⟨3, Or.inl rfl⟩

def triangle : Incidence (Fin 4) (Fin 3) where
  onEdge v e := v.val < 3 ∧ v.val ≠ e.val
  inhabitedEdge := by decide

instance : ∀ i j, Decidable (star.onEdge i j) := by
  intro i j
  change Decidable (i.val = 3 ∨ i.val = j.val)
  infer_instance

instance : ∀ i j, Decidable (triangle.onEdge i j) := by
  intro i j
  change Decidable (i.val < 3 ∧ i.val ≠ j.val)
  infer_instance

def overlap (K : Incidence (Fin 4) (Fin 3)) [∀ v e, Decidable (K.onEdge v e)]
    (i j : Fin 3) : ℕ :=
  (Finset.univ.filter fun v => K.onEdge v i ∧ K.onEdge v j).card

/-- Even the full matrix of pairwise overlap counts agrees. -/
theorem same_pairs : ∀ i j, overlap star i j = overlap triangle i j := by decide

theorem triple_separates :
    (∃ v, ∀ e, star.onEdge v e) ∧ ¬ (∃ v, ∀ e, triangle.onEdge v e) := by decide

theorem different : ¬ SameOrder star triangle := by
  intro h
  obtain ⟨v,e,hve⟩ := (recovery _ _).mp h
  have a : ∀ j, triangle.onEdge (v 3) j := by
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact (hve 3 i).mp (Or.inl rfl)
  have no : ¬ ∃ i, ∀ j, triangle.onEdge i j := by
    simp only [triangle]
    decide
  exact no ⟨v 3,a⟩

end DDF.Reality.GroundingIncidence
