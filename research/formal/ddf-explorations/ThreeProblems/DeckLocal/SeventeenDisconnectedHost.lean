import DeckLocal.SeventeenDisconnectedMoments
import DeckLocal.SeparationDual
import DeckLocal.Separation

/-! Degree palettes and edge counts on the original finite carriers. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {A : Type} [Fintype A]

def colors (r : A → A → Prop) [DecidableRel r] := univ.image (color r)

def multiplicity (r : A → A → Prop) [DecidableRel r] (o : Color) := (univ.filter fun x => color r x=o).card

theorem colors_congr {B : Type} [Fintype B] {r : A → A → Prop} {s : B → B → Prop}
    [DecidableRel r] [DecidableRel s] (deg : degreeProfile r=degreeProfile s) : colors r=colors s := by
  obtain ⟨e,labels⟩ := Separation.degree_alignment r s deg
  have col (x) : color s (e x)=color r x := Prod.ext (labels x).1 (labels x).2
  ext c
  constructor
  · rintro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨e x,mem_univ _,col x⟩
  · rintro h
    obtain ⟨y,_,rfl⟩ := mem_image.mp h
    obtain ⟨x,rfl⟩ := e.surjective y
    exact mem_image.mpr ⟨x,mem_univ _,(col x).symm⟩

theorem selected_card {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] :
    (selected r (1,0)).card=multiplicity r (1,0) := by
  classical
  simp only [selected,multiplicity,card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  by_cases col : color r x=(1,0)
  · have one := congrArg Prod.fst col
    change outDeg r x=1 at one
    simpa [col,outDeg] using one
  · simp [col]

theorem degree_out_pos {r : A → A → Prop} [DecidableRel r] {x y : A} (xy : r x y) :
    0<(color r x).1 := card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,xy⟩⟩

theorem degree_in_pos {r : A → A → Prop} [DecidableRel r] {x y : A} (xy : r x y) :
    0<(color r y).2 := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,xy⟩⟩

theorem unique_above {r : A → A → Prop} [DecidableRel r] {x y z : A} (xy : r x y)
    (xz : r x z) (one : outDeg r x=1) : y=z := by
  obtain ⟨w,eq⟩ := card_eq_one.mp one
  have a : y∈univ.filter (r x) := mem_filter.mpr ⟨mem_univ _,xy⟩
  have b : z∈univ.filter (r x) := mem_filter.mpr ⟨mem_univ _,xz⟩
  rw [eq,mem_singleton] at a b
  exact a.trans b.symm

theorem maximal_neighbor (P : CausalSet A) [DecidableRel P.before] {x y : A} (xy : P.before x y)
    (one : outDeg P.before x=1) : outDeg P.before y=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have yz := (mem_filter.mp hz).2
  have eq := unique_above xy (P.trans xy yz) one
  exact P.irrefl y (eq ▸ yz)

def LeafEdge (r : A → A → Prop) [DecidableRel r] : Prop :=
  ∃ x y,r x y ∧ color r x=(1,0) ∧ color r y=(0,1)

theorem leaf_iff_selected {n : ℕ} (P : CausalSet (Fin n)) [DecidableRel P.before] :
    LeafEdge P.before ↔ 1∈(selected P.before (1,0)).val.map (fun e => inDeg P.before e.2) := by
  constructor
  · rintro ⟨x,y,xy,cl,cu⟩
    exact Multiset.mem_map.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,xy,cl⟩,congrArg Prod.snd cu⟩
  · rintro h
    obtain ⟨⟨x,y⟩,edge,one⟩ := Multiset.mem_map.mp h
    obtain ⟨_,xy,cl⟩ := mem_filter.mp edge
    exact ⟨x,y,xy,cl,Prod.ext (maximal_neighbor P xy (congrArg Prod.fst cl)) one⟩

def reversePoset (P : CausalSet A) : CausalSet A :=
  ⟨flipRel P.before,P.irrefl,fun h j => P.trans j h,fun _ _ => Set.toFinite _⟩

instance (P : CausalSet A) [d : DecidableRel P.before] : DecidableRel (reversePoset P).before :=
  fun x y => d y x

theorem leaf_reverse (P : CausalSet A) [DecidableRel P.before] :
    LeafEdge (reversePoset P).before ↔ LeafEdge P.before := by
  constructor <;> rintro ⟨x,y,xy,hx,hy⟩ <;> exact ⟨y,x,xy,
    Prod.ext (congrArg Prod.snd hy) (congrArg Prod.fst hy),Prod.ext (congrArg Prod.snd hx) (congrArg Prod.fst hx)⟩

#print axioms leaf_iff_selected

end DeckLocal.Seventeen
