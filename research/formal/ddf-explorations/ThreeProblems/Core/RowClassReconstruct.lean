import Core.RowClasses

/-! With uniform outgoing neighborhoods in each class, a column's in-degree
is the sum of the sizes of its incident row classes. Uniqueness of those
subset sums turns the deck observations into a full isomorphism. -/

namespace ThreeProblems.Core.RowClasses

open Finset SmallSource
open DeckLocal.Separation (degreeCode)
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

variable {n k : ℕ}
def shape (q : Fin n → Fin n → Prop) [DecidableRel q] (y : Fin n) :=
  (palette q).filter fun c => 0<columnCount q c y

private theorem split_incoming (q : Fin n → Fin n → Prop) [DecidableRel q] (y : Fin n) :
    inDeg q y=∑ c∈palette q,columnCount q c y := by
  let S := univ.filter (fun x => q x y)
  have all (x : Fin n) (hx : x∈S) : degreeCode q x∈palette q :=
    mem_image_of_mem _ ((active_iff _ _).2 ⟨y,(mem_filter.mp hx).2⟩)
  have cut (c : ℤ) : S.filter (fun x => degreeCode q x=c)=(rows q c).filter (fun x => q x y) := by
    ext x
    simp only [S,rows,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨hit,eq⟩ => ⟨⟨(active_iff _ _).2 ⟨y,hit⟩,eq⟩,hit⟩,
      fun ⟨⟨_,eq⟩,hit⟩ => ⟨hit,eq⟩⟩
  have h := Finset.card_eq_sum_card_fiberwise (f:=degreeCode q) (s:=S) (t:=palette q) all
  change S.card = _
  simpa only [cut,columnCount] using h

theorem sum_classes (q : Fin n → Fin n → Prop) [DecidableRel q]
    (U : ∀ c∈palette q,uniform q c) (y : Fin n) :
    ∑ c∈shape q y,(rows q c).card=inDeg q y := by
  rw [split_incoming,shape,Finset.sum_filter]
  apply sum_congr rfl
  intro c hc
  rcases U c hc y with z|full
  · simp [z]
  · by_cases pos : 0<columnCount q c y
    · rw [ite_eq_left pos,full]
    · rw [ite_eq_right pos]; omega

private theorem present_iff (q : Fin n → Fin n → Prop) [DecidableRel q]
    (U : ∀ c∈palette q,uniform q c) (x y : Fin n) (activeX : x∈active q) :
    q x y ↔ degreeCode q x∈shape q y := by
  let c := degreeCode q x
  have inPal : c∈palette q := mem_image_of_mem _ activeX
  have own : x∈rows q c := mem_filter.mpr ⟨activeX,rfl⟩
  constructor
  · intro h
    exact mem_filter.mpr ⟨inPal,card_pos.mpr ⟨x,mem_filter.mpr ⟨own,h⟩⟩⟩
  · intro h
    have pos : 0<columnCount q c y := (mem_filter.mp h).2
    have full : columnCount q c y=(rows q c).card := (U c inPal y).resolve_left pos.ne'
    have eq : (rows q c).filter (fun x => q x y)=rows q c :=
      eq_of_subset_of_card_le (filter_subset _ _) full.ge
    have member : x ∈ (rows q c).filter (fun w => q w y) := eq.symm ▸ own
    exact (mem_filter.mp member).2

/-- Require uniqueness only for the subset sums that are realized as
incoming degrees. Row-class multiplicities can be arbitrarily large. -/
def readable (q : Fin n → Fin n → Prop) [DecidableRel q] : Prop :=
  ∀ y (T : Finset ℤ), T⊆palette q → (∑ c∈T,(rows q c).card)=inDeg q y → T=shape q y

theorem reconstruct {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (kn : k ≤ n) (degree : degreeProfile r=degreeProfile s)
    (budget : 2*(palette r).card+1≤k) (U : ∀ c∈palette r,uniform r c) (identify : readable r) :
    ∃ e : Fin n ≃ Fin n,∀ x y,r x y ↔ s (e x) (e y) := by
  obtain ⟨pal,sizes⟩ := same_palette degree
  have V (c : ℤ) (hc : c∈palette s) : uniform s c := by
    have hr : c∈palette r := pal.symm ▸ hc
    exact uniform_transfer deck kn degree c hr budget (U c hr)
  obtain ⟨e,D⟩ := DeckLocal.Separation.degree_alignment r s degree
  have code (x : Fin n) : degreeCode s (e x)=degreeCode r x := by simp [degreeCode,(D x).1,(D x).2]
  have live (x : Fin n) : e x∈active s ↔ x∈active r := by simp [active,(D x).1]
  have mask (y : Fin n) : shape s (e y)=shape r y := by
    apply identify
    · rw [pal]; exact filter_subset _ _
    · simp only [sizes,sum_classes s V,(D y).2]
  refine ⟨e,fun x y => ?_⟩
  by_cases hx : x∈active r
  · rw [present_iff r U x y hx,present_iff s V (e x) (e y) ((live _).2 hx),code,mask]
  · exact iff_of_false (fun h => hx ((active_iff _ _).2 ⟨_,h⟩))
      (fun h => hx ((live _).1 ((active_iff _ _).2 ⟨_,h⟩)))

/-- Four distinct active row classes are permitted at nine cards for any
number of actual vertices, including any multiplicities in each class. -/
theorem nine {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (kn : 9 ≤ n) (degree : degreeProfile r=degreeProfile s)
    (few : (palette r).card≤4) (U : ∀ c∈palette r,uniform r c) (identify : readable r) :
    ∃ e : Fin n ≃ Fin n,∀ x y,r x y ↔ s (e x) (e y) :=
  reconstruct deck kn degree (by omega) U identify

#print axioms reconstruct
#print axioms nine

end
end ThreeProblems.Core.RowClasses
