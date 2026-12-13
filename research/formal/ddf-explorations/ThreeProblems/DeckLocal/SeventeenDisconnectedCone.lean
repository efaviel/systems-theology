import DeckLocal.SeventeenDisconnectedRaw
import DeckLocal.SeventeenDisconnectedActive

/-! A rooted copy of a finite order with a universal minimum has a range
determined by its first point when the root attains its internal degree. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Components DeckLocal.Overlaps
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open scoped Classical

variable {I : Type} [Fintype I] {n : ℕ}

def coneSet (q : Fin n → Fin n → Prop) (x : Fin n) : Set (Fin n) := {y | y=x ∨ q x y}

noncomputable abbrev coneMarks (H : CausalSet I) [DecidableRel H.before] (i : I)
    (q : Fin n → Fin n → Prop) [DecidableRel q] :=
  marked (Diagram H.before) q i (Fintype.card I-1,0)

def Least (H : CausalSet I) (i : I) := ∀ j,j≠i → H.before i j

theorem least_color (H : CausalSet I) [DecidableRel H.before] {i : I} (least : Least H i) :
    color H.before i=(Fintype.card I-1,0) := by
  classical
  have inc : (univ.filter fun j => H.before j i)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    have ji := (mem_filter.mp hj).2
    by_cases same : j=i
    · exact H.irrefl _ (same ▸ ji)
    · exact H.asymm ji (least j same)
  have area := (degree_area H i).2.mpr (fun j h => Or.inl (least j h))
  have empty : inDeg H.before i=0 := (filter_card_irrel ..).trans ((congrArg Finset.card inc).trans card_empty)
  have := congrArg Prod.snd (show color H.before i=(outDeg H.before i,inDeg H.before i) from rfl)
  change outDeg H.before i+inDeg H.before i+1=Fintype.card I at area
  exact Prod.ext (by change outDeg H.before i=_; omega) empty

omit [Fintype I] in
theorem fixed_least (H : CausalSet I) {i : I} (least : Least H i) (e : H.before ≃r H.before) : e i=i := by
  by_contra ne
  have lt := least (e i) ne
  have other := least (e.symm i) (fun eq => ne (by simpa using (congrArg e eq).symm))
  exact H.asymm lt (by simpa using e.map_rel_iff.mpr other)

theorem cone_range (H : CausalSet I) [DecidableRel H.before] {i : I} (least : Least H i)
    {q : Fin n → Fin n → Prop} [DecidableRel q] {a : I → Fin n} (ha : a∈coneMarks H i q) :
    Set.range a=coneSet q (a i) := by
  classical
  obtain ⟨cm,exactSize⟩ := mem_filter.mp ha
  have ok := mem_copies.mp cm
  let e := copyEmbedding ok
  have sub : (univ.erase i).map e.toEmbedding⊆univ.filter (q (a i)) := by
    intro w hw
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hw
    exact mem_filter.mpr ⟨mem_univ _,e.map_rel_iff.mpr (least j (mem_erase.mp hj).1)⟩
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_map,card_erase_of_mem (mem_univ i),card_univ]
    exact (filter_card_irrel ..).le.trans (show outDeg q (a i)≤Fintype.card I-1 from (congrArg Prod.fst exactSize).le))
  ext w
  constructor
  · rintro ⟨j,rfl⟩
    by_cases ji : j=i
    · exact Or.inl (congrArg a ji)
    · exact Or.inr (e.map_rel_iff.mpr (least j ji))
  · rintro (same|rel)
    · exact ⟨i,same.symm⟩
    · have h : w∈univ.filter (q (a i)) := mem_filter.mpr ⟨mem_univ _,rel⟩
      rw [←eq] at h
      obtain ⟨j,_,jw⟩ := mem_map.mp h
      exact ⟨j,jw⟩

noncomputable def coneIso (H : CausalSet I) [DecidableRel H.before] {i : I} (least : Least H i)
    {q : Fin n → Fin n → Prop} [DecidableRel q] {a : I → Fin n} (ha : a∈coneMarks H i q)
    (x : Fin n) (ax : a i=x) : H.before ≃r restrict q (coneSet q x) := by
  let f (j : I) : coneSet q x := ⟨a j,(ax ▸ cone_range H least ha) ▸ Set.mem_range_self j⟩
  have inj := (mem_copies.mp (mem_filter.mp ha).1).1
  have onto (w : coneSet q x) : ∃j,f j=w := by
    obtain ⟨y,mem⟩ := w
    rw [←ax,←cone_range H least ha] at mem
    obtain ⟨j,hj⟩ := mem
    exact ⟨j,Subtype.ext hj⟩
  exact ⟨Equiv.ofBijective f ⟨fun _ _ eq => inj (congrArg Subtype.val eq),onto⟩,
    fun {_ _} => (copyEmbedding (mem_copies.mp (mem_filter.mp ha).1)).map_rel_iff⟩

theorem coneIso_val (H : CausalSet I) [DecidableRel H.before] {i : I} (least : Least H i)
    {q : Fin n → Fin n → Prop} [DecidableRel q] {a : I → Fin n} (ha : a∈coneMarks H i q)
    (x : Fin n) (ax : a i=x) (j : I) : (coneIso H least ha x ax j).val=a j := rfl

theorem cone_fiber_card (H : CausalSet I) [DecidableRel H.before] {i : I} (least : Least H i)
    {q : Fin n → Fin n → Prop} [DecidableRel q] {a : I → Fin n} (ma : a∈coneMarks H i q) :
    ((coneMarks H i q).filter fun b => b i=a i).card=Nat.card (H.before ≃r H.before) := by
  classical
  let X := (coneMarks H i q).filter fun b => b i=a i
  let Ea := coneIso H least ma (a i) rfl
  let act (e : H.before ≃r H.before) : I → Fin n := a ∘ e
  have ca := mem_copies.mp (mem_filter.mp ma).1
  have root (e : H.before ≃r H.before) : act e i=a i := congrArg a (fixed_least H least e)
  have mark (e : H.before ≃r H.before) : act e∈X := by
    have ok : IsCopy (Diagram H.before) q (act e) := ⟨ca.1.comp e.injective,fun j k =>
      (ca.2 (e j) (e k)).trans (decide_eq_decide.mpr e.map_rel_iff)⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_copies.mpr ok,(root e).symm ▸ (mem_filter.mp ma).2⟩,root e⟩
  let f (e : H.before ≃r H.before) : X := ⟨act e,mark e⟩
  have inj : Function.Injective f := by
    intro e g eq
    exact RelIso.ext fun j => ca.1 (congrFun (congrArg Subtype.val eq) j)
  have sur (b : X) : ∃ e,f e=b := by
    have mb := mem_filter.mp b.2
    let Eb := coneIso H least mb.1 (a i) mb.2
    let e := Eb.trans Ea.symm
    refine ⟨e,Subtype.ext (funext fun j => ?_)⟩
    exact congrArg Subtype.val (Ea.apply_symm_apply (Eb j))
  exact (Nat.card_eq_finsetCard _).symm.trans (Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)).symm

#print axioms cone_fiber_card

end DeckLocal.Seventeen
