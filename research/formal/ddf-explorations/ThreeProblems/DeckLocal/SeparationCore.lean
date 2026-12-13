import DeckLocal.SeparationOrder
import Mathlib.Logic.Equiv.Fintype

/-! After the joint degree profiles have been aligned, the only
induced relation requiring comparison is that on the events of the
source lying in disjoint two-chain configurations. -/

namespace DeckLocal.Separation

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness

/-- A prescribed finite set of color-matched labels can be fixed inside
any full matching of two equal color histograms. -/
theorem extend_matching {α β κ ι : Type*} [Finite ι] (a : α → κ) (b : β → κ)
    (base : α ≃ β) (valid : ∀ x, b (base x) = a x)
    (f : ι ↪ α) (g : ι ↪ β) (names : ∀ i, b (g i) = a (f i)) :
    ∃ d : α ≃ β, (∀ x, b (d x) = a x) ∧ ∀ i, d (f i) = g i := by
  classical
  let J := fun v => {i : ι // a (f i)=v}
  let K := fun v => {z : β // b z=v}
  let F (v : κ) (i : J v) : K v := ⟨base (f i.1),(valid _).trans i.2⟩
  let G (v : κ) (i : J v) : K v := ⟨g i.1,(names _).trans i.2⟩
  have pieces (v : κ) : ∃ p : Equiv.Perm (K v), ∀ i : J v, p (F v i) = G v i :=
    Equiv.Perm.exists_extending_pair (F v) (G v)
      (fun _ _ e => Subtype.ext (f.injective (base.injective (congrArg Subtype.val e))))
      (fun _ _ e => Subtype.ext (g.injective (congrArg Subtype.val e)))
  choose perm fix using pieces
  let p : Equiv.Perm β := Equiv.ofFiberEquiv (f := b) (g := b) perm
  refine ⟨base.trans p,fun x => (Equiv.ofFiberEquiv_map perm (base x)).trans (valid x),?_⟩
  intro i
  exact congrArg Subtype.val (fix (b (base (f i))) ⟨i,(valid (f i)).symm⟩)

def InCross {α : Type*} (r : α → α → Prop) (x : α) : Prop :=
  ∃ a b c d, Cross r a b c d ∧ (x=a ∨ x=b ∨ x=c ∨ x=d)

noncomputable def crossCore {α : Type*} [Fintype α] (r : α → α → Prop) : Finset α := by
  classical
  exact univ.filter (InCross r)

@[simp] theorem mem_crossCore {α : Type*} [Fintype α] {r : α → α → Prop} {x : α} :
    x ∈ crossCore r ↔ InCross r x := by
  classical
  simp [crossCore]

theorem outside_row {α : Type*} [Fintype α] (P : CausalSet α) [DecidableRel P.before]
    (x : α) (out : x ∉ crossCore P.before) : ComparableFuture P.before x := by
  by_contra h
  obtain ⟨b,c,d,shape⟩ := (exceptional_row_iff P x).mp h
  exact out (mem_crossCore.mpr ⟨x,b,c,d,shape,Or.inl rfl⟩)

theorem outside_column {α : Type*} [Fintype α] (P : CausalSet α) [DecidableRel P.before]
    (y : α) (out : y ∉ crossCore P.before) : ComparablePast P.before y := by
  by_contra h
  obtain ⟨a,c,d,shape⟩ := (exceptional_column_iff P y).mp h
  exact out (mem_crossCore.mpr ⟨a,y,c,d,shape,Or.inr (Or.inl rfl)⟩)

/-- An embedding of just the source's two-chain obstruction core,
preserving full ambient degrees there and the induced comparisons,
suffices against any relation with the same joint degree histogram. -/
theorem iso_of_colored_core {α β : Type*} [Fintype α] [Fintype β]
    (P : CausalSet α) [DecidableRel P.before] (s : β → β → Prop) [DecidableRel s]
    (profile : degreeProfile P.before = degreeProfile s)
    (g : ↥(crossCore P.before) ↪ β)
    (colors : ∀ i, outDeg s (g i) = outDeg P.before i.1 ∧ inDeg s (g i) = inDeg P.before i.1)
    (inside : ∀ i j, s (g i) (g j) ↔ P.before i.1 j.1) : Nonempty (P.before ≃r s) := by
  classical
  obtain ⟨e,degs⟩ := degree_alignment P.before s profile
  let a := fun x => (outDeg P.before x,inDeg P.before x)
  let b := fun z => (outDeg s z,inDeg s z)
  let f : ↥(crossCore P.before) ↪ α := Function.Embedding.subtype _
  obtain ⟨d,matchAll,named⟩ := extend_matching a b e
    (fun x => Prod.ext (degs x).1 (degs x).2) f g (fun i => Prod.ext (colors i).1 (colors i).2)
  have aligned (x : α) : outDeg s (d x)=outDeg P.before x ∧ inDeg s (d x)=inDeg P.before x :=
    ⟨congrArg Prod.fst (matchAll x),congrArg Prod.snd (matchAll x)⟩
  refine ⟨⟨d,fun {x y} => ?_⟩⟩
  by_cases hx : x ∈ crossCore P.before
  · by_cases hy : y ∈ crossCore P.before
    · have nx : d x = g ⟨x,hx⟩ := named ⟨x,hx⟩
      have ny : d y = g ⟨y,hy⟩ := named ⟨y,hy⟩
      change s (d x) (d y) ↔ P.before x y
      rw [nx,ny]
      exact inside ⟨x,hx⟩ ⟨y,hy⟩
    · exact entry_fixed d aligned x y (Or.inr (outside_column P y hy))
  · exact entry_fixed d aligned x y (Or.inl (outside_row P x hx))

private theorem cross_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (e : r ↪r s) {a b c d : α} (h : Cross r a b c d) :
    Cross s (e a) (e b) (e c) (e d) := by
  have apart {x y : α} (ha : ApartEvents r x y) : ApartEvents s (e x) (e y) :=
    ⟨e.injective.ne ha.1,fun h => ha.2.1 (e.map_rel_iff.mp h),fun h => ha.2.2 (e.map_rel_iff.mp h)⟩
  exact ⟨e.map_rel_iff.mpr h.1,e.map_rel_iff.mpr h.2.1,apart h.2.2.1,
    apart h.2.2.2.1,apart h.2.2.2.2.1,apart h.2.2.2.2.2⟩

abbrev CoreRel {α : Type*} [Fintype α] (r : α → α → Prop) (i j : ↥(crossCore r)) : Prop :=
  r i.1 j.1

/-- Every occurrence of the obstruction core inside its own source lands
on the original core, since the four-event witnesses are themselves in it. -/
theorem core_image {α : Type*} [Fintype α] (r : α → α → Prop)
    (e : CoreRel r ↪r r) (i : ↥(crossCore r)) : e i ∈ crossCore r := by
  obtain ⟨a,b,c,d,cr,pos⟩ := mem_crossCore.mp i.2
  let A : ↥(crossCore r) := ⟨a,mem_crossCore.mpr ⟨a,b,c,d,cr,Or.inl rfl⟩⟩
  let B : ↥(crossCore r) := ⟨b,mem_crossCore.mpr ⟨a,b,c,d,cr,Or.inr (Or.inl rfl)⟩⟩
  let C : ↥(crossCore r) := ⟨c,mem_crossCore.mpr ⟨a,b,c,d,cr,Or.inr (Or.inr (Or.inl rfl))⟩⟩
  let D : ↥(crossCore r) := ⟨d,mem_crossCore.mpr ⟨a,b,c,d,cr,Or.inr (Or.inr (Or.inr rfl))⟩⟩
  have source : Cross (CoreRel r) A B C D := by
    have ap {x y : ↥(crossCore r)} (h : ApartEvents r x.1 y.1) : ApartEvents (CoreRel r) x y :=
      ⟨fun eq => h.1 (congrArg Subtype.val eq),h.2⟩
    exact ⟨cr.1,cr.2.1,ap cr.2.2.1,ap cr.2.2.2.1,ap cr.2.2.2.2.1,ap cr.2.2.2.2.2⟩
  refine mem_crossCore.mpr ⟨e A,e B,e C,e D,cross_map e source,?_⟩
  rcases pos with h | h | h | h
  · exact Or.inl (congrArg e (Subtype.ext h : i=A))
  · exact Or.inr (Or.inl (congrArg e (Subtype.ext h : i=B)))
  · exact Or.inr (Or.inr (Or.inl (congrArg e (Subtype.ext h : i=C))))
  · exact Or.inr (Or.inr (Or.inr (congrArg e (Subtype.ext h : i=D))))

theorem core_occurrence_is_aut {α : Type*} [Fintype α] (r : α → α → Prop)
    (e : CoreRel r ↪r r) : ∃ p : CoreRel r ≃r CoreRel r, ∀ i, (p i).1 = e i := by
  let f := fun i => (⟨e i,core_image r e i⟩ : ↥(crossCore r))
  have inj : Function.Injective f := fun _ _ h => e.injective (congrArg Subtype.val h)
  exact ⟨⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),e.map_rel_iff⟩,fun _ => rfl⟩

#print axioms extend_matching
#print axioms iso_of_colored_core
#print axioms core_occurrence_is_aut

end DeckLocal.Separation

