import DeckLocal.DeletionClamp
import DeckLocal.Separation
import DeckLocal.ComponentsMargins

/-! Ordered degrees and open intervals under the two bounding events. -/

namespace DeckLocal.Deletion

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] {m : ℕ}

open Components (out_left out_right in_left in_right)

private theorem same_profile {r : A → A → Prop} {s : B → B → Prop} [DecidableRel r] [DecidableRel s]
    (e : A ≃ B) (h : ∀ x,(outDeg r x,inDeg r x)=(outDeg s (e x),inDeg s (e x))) :
    degreeProfile r=degreeProfile s := by
  unfold degreeProfile
  calc
    _ = (univ : Finset A).val.map (fun x => (outDeg s (e x),inDeg s (e x))) :=
      Multiset.map_congr rfl fun x _ => h x
    _ = ((univ : Finset A).map e.toEmbedding).val.map (fun x => (outDeg s x,inDeg s x)) := by
      rw [map_val,Multiset.map_map]
      rfl
    _ = _ := by rw [map_univ_equiv]

theorem degree_join {r s : B → B → Prop} [DecidableRel r] [DecidableRel s]
    (profile : degreeProfile r=degreeProfile s) (a : A → A → Prop) [DecidableRel a] (lr rl : Prop) :
    degreeProfile (Components.join lr rl a r)=degreeProfile (Components.join lr rl a s) := by
  classical
  obtain ⟨f,hf⟩ := Separation.degree_alignment r s profile
  let E := Equiv.sumCongr (Equiv.refl A) f
  apply same_profile E
  rintro (x|i)
  · simp [E,out_left,in_left]
  · simp [E,out_right,in_right,(hf i).1,(hf i).2]

theorem degree_capped {r s : Fin m → Fin m → Prop} [DecidableRel r] [DecidableRel s]
    (h : degreeProfile r=degreeProfile s) : degreeProfile (addBoundsRel r)=degreeProfile (addBoundsRel s) := by
  classical
  let empty := fun _ _ : Unit => False
  exact (degreeProfile_congr (tipsIso r)).symm.trans
    ((degree_join (degree_join h empty False True) empty True False).trans (degreeProfile_congr (tipsIso s)))

theorem middle_exact_degrees (r : Fin m → Fin m → Prop) [DecidableRel r] (i : Fin m) :
    outDeg (addBoundsRel r) (middle m i)=1+outDeg r i ∧
    inDeg (addBoundsRel r) (middle m i)=1+inDeg r i := by
  classical
  have o := (outDeg_congr (tipsIso r) (.inr (.inr i))).symm
  have b := (inDeg_congr (tipsIso r) (.inr (.inr i))).symm
  refine ⟨o.trans ?_,b.trans ?_⟩
  · simp [orderedTips,out_right]
  · simp [orderedTips,in_right]

private theorem positive_in (r : A → A → Prop) [DecidableRel r] (x : A) :
    0 < inDeg r x ↔ ∃y,r y x := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := card_pos.mp h
    exact ⟨y,(mem_filter.mp hy).2⟩
  · rintro ⟨y,hy⟩
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩

private theorem positive_out (r : A → A → Prop) [DecidableRel r] (x : A) :
    0 < outDeg r x ↔ ∃y,r x y := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := card_pos.mp h
    exact ⟨y,(mem_filter.mp hy).2⟩
  · rintro ⟨y,hy⟩
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩

/-- The joint degree data are equivalent before and after bounding. -/
theorem degree_capped_iff {r s : Fin m → Fin m → Prop} [DecidableRel r] [DecidableRel s] :
    degreeProfile (addBoundsRel r)=degreeProfile (addBoundsRel s) ↔ degreeProfile r=degreeProfile s := by
  classical
  refine ⟨?_,degree_capped⟩
  intro h
  obtain ⟨e,labels⟩ := Separation.degree_alignment _ _ h
  have mem (x : Fin (m+2)) : x∈interiorSet m ↔ e x∈interiorSet m := by
    rw [middle_iff_neighbors r,middle_iff_neighbors s,←positive_in,←positive_out,←positive_in,
      ←positive_out,(labels x).1,(labels x).2]
  let E := (middleIso r).toEquiv.trans ((e.subtypeEquiv mem).trans (middleIso s).toEquiv.symm)
  have comm (i : Fin m) : middle m (E i)=e (middle m i) := congrArg Subtype.val
    ((middleIso s).apply_symm_apply ((e.subtypeEquiv mem) ((middleIso r) i)))
  apply same_profile E
  intro i
  obtain ⟨o,b⟩ := labels (middle m i)
  rw [←comm,(middle_exact_degrees s _).1,(middle_exact_degrees r _).1] at o
  rw [←comm,(middle_exact_degrees s _).2,(middle_exact_degrees r _).2] at b
  exact Prod.ext (Nat.add_left_cancel o).symm (Nat.add_left_cancel b).symm

private theorem middle_card (m : ℕ) : (interiorSet m).card=m := by simp [interiorSet]

private theorem interval_subset {r : Fin m → Fin m → Prop} [DecidableRel r] (x y : Fin (m+2)) :
    intervalPoints (addBoundsRel r) x y ⊆ interiorSet m := by
  intro z hz
  obtain ⟨xz,zy⟩ := (mem_filter.mp hz).2
  rcases middle_cases z with rfl|rfl|⟨i,rfl⟩
  · exact ((Nat.lt_irrefl 0) (before_positive xz)).elim
  · exact ((Nat.lt_irrefl (m+1)) (before_below zy)).elim
  · exact mem_map.mpr ⟨i,mem_univ _,rfl⟩

private theorem full_interval (r : Fin m → Fin m → Prop) [DecidableRel r] :
    intervalPoints (addBoundsRel r) 0 (highPoint m)=interiorSet m := by
  apply Subset.antisymm (interval_subset _ _)
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_map.mp hz
  exact mem_filter.mpr ⟨mem_univ _,Or.inl ⟨rfl,Nat.zero_lt_succ i.val⟩,
    Or.inr (.inl ⟨Nat.succ_lt_succ i.isLt,rfl⟩)⟩

private theorem unique_full_interval (P : CausalSet (Fin m)) [DecidableRel P.before]
    (x y : Fin (m+2)) (edge : addBoundsRel P.before x y)
    (size : (intervalPoints (addBoundsRel P.before) x y).card=m) : x=0 ∧ y=highPoint m := by
  have eq := eq_of_subset_of_card_le (interval_subset x y) ((middle_card m).trans size.symm).le
  constructor
  · rcases middle_cases x with low|rfl|⟨i,rfl⟩
    · exact low
    · exact ((Nat.lt_irrefl (m+1)) (before_below edge)).elim
    · have hit : middle m i ∈ intervalPoints (addBoundsRel P.before) (middle m i) y :=
        eq ▸ (mem_map.mpr ⟨i,mem_univ _,rfl⟩ : middle m i∈interiorSet m)
      exact ((capped P).irrefl _ (mem_filter.mp hit).2.1).elim
  · rcases middle_cases y with rfl|top|⟨i,rfl⟩
    · exact ((Nat.lt_irrefl 0) (before_positive edge)).elim
    · exact top
    · have hit : middle m i ∈ intervalPoints (addBoundsRel P.before) x (middle m i) :=
        eq ▸ (mem_map.mpr ⟨i,mem_univ _,rfl⟩ : middle m i∈interiorSet m)
      exact ((capped P).irrefl _ (mem_filter.mp hit).2.2).elim

private theorem high_bins (P : CausalSet (Fin m)) [DecidableRel P.before] {t : ℕ} (high : m ≤ t) :
    intervalAbundance (addBoundsRel P.before) t = if t=m then 1 else 0 := by
  classical
  unfold intervalAbundance
  split_ifs with ht
  · subst t
    apply card_eq_one.mpr
    refine ⟨(0,highPoint m),?_⟩
    ext z
    constructor
    · intro hz
      obtain ⟨x,y⟩ := unique_full_interval P z.1 z.2 (mem_filter.mp hz).2.1 (mem_filter.mp hz).2.2
      exact mem_singleton.mpr (Prod.ext x y)
    · intro hz
      obtain rfl := mem_singleton.mp hz
      exact mem_filter.mpr ⟨mem_univ _,Or.inl ⟨rfl,Nat.zero_lt_succ m⟩,
        (congrArg Finset.card (full_interval P.before)).trans (middle_card m)⟩
  · apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    rintro ⟨x,y⟩ _ ⟨_,hc⟩
    have small := card_le_card (interval_subset (r:=P.before) x y)
    rw [hc,middle_card] at small
    exact ht (Nat.le_antisymm small high)

theorem intervals_capped (P Q : CausalSet (Fin m)) [DecidableRel P.before] [DecidableRel Q.before]
    (profile : degreeProfile P.before=degreeProfile Q.before)
    (intervals : ∀ t,intervalAbundance P.before t=intervalAbundance Q.before t) (t : ℕ) :
    intervalAbundance (addBoundsRel P.before) t=intervalAbundance (addBoundsRel Q.before) t := by
  classical
  by_cases h : t < m
  · rw [intervalAbundance_addBounds_lt _ h,intervalAbundance_addBounds_lt _ h,intervals]
    have out := congrArg (Multiset.countP (fun d : ℕ × ℕ => d.1=t)) profile
    have ins := congrArg (Multiset.countP (fun d : ℕ × ℕ => d.2=t)) profile
    simp only [degreeProfile,Multiset.countP_map,← Finset.filter_val,Finset.card_val] at out ins
    rw [ins,out]
  · rw [high_bins P (Nat.le_of_not_gt h),high_bins Q (Nat.le_of_not_gt h)]

#print axioms degree_capped
#print axioms intervals_capped

end DeckLocal.Deletion
