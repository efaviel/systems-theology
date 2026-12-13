import DeckLocal.SeventeenDisconnectedActive

/-! Center selection when reversing the order preserves its joint degree
multiset. The reflected rays have at most one common interior color. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness

theorem symmetric_color_tag {t l N : ℕ} (ht : 0<t) (D : Finset Color) (sym : transposeColors D=D)
    (base : ∀ x∈internal D,x.1+x.2≠t)
    (total : 2*(otherAt t D).card+(internal D).card+2*l≤N) :
    ∃ L : List Line,L.length+l≤(N+1)/2 ∧ value L (t,0)≠0 ∧ ∀ x∈D,0<x.1 → x≠(t,0) → value L x=0 := by
  let V := internal D
  let f := direction t
  let g := fun x : Color => direction t x.swap
  obtain ⟨a,ha⟩ := max_group V f
  let X := group V f a
  let Y := group V g a
  have xs : X⊆V := filter_subset ..
  have ys : Y⊆V := filter_subset ..
  have overlap : (X∩Y).card≤1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xf,xg⟩ := mem_inter.mp hx
    obtain ⟨yf,yg⟩ := mem_inter.mp hy
    obtain ⟨_,xp,xq⟩ := mem_filter.mp (xs xf)
    obtain ⟨_,yp,yq⟩ := mem_filter.mp (xs yf)
    exact direction_pair_injective ht xp xq yp yq (base x (xs xf))
      ((mem_filter.mp xf).2.trans (mem_filter.mp yf).2.symm)
      ((mem_filter.mp xg).2.trans (mem_filter.mp yg).2.symm)
  have xy : X.card=Y.card := by
    have tr : transposeColors V=V := (internal_transpose D).symm.trans (congrArg internal sym)
    change (group V (direction t) a).card=_
    conv_lhs => rw [←tr,group_swap,transposeColors,card_map]
  have ab := card_union_add_card_inter X Y
  have bound := card_le_card (union_subset xs ys)
  obtain ⟨L,le,live,clear⟩ := extremal_lines t D a ha
  have cost : L.length+l≤(N+1)/2 := by
    change L.length ≤ max (max _ X.card) ((_+V.card+1)/2) at le
    change 2*_+V.card+2*l≤N at total
    omega
  exact ⟨L,cost,live,clear⟩

theorem frequency_congr {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (h : degreeProfile r=degreeProfile s) (o : Color) : frequency (color r) o=frequency (color s) o := by
  obtain ⟨e,labels⟩ := Separation.degree_alignment r s h
  have col (x) : color s (e x)=color r x := Prod.ext (labels x).1 (labels x).2
  simpa only [frequency,card_filter,col] using e.sum_comp (fun y => if color s y=o then (1:ℕ) else 0)

theorem frequency_swap {n : ℕ} (P : CausalSet (Fin n)) [DecidableRel P.before] (z : Color) :
    frequency (color (reversePoset P).before) z=frequency (color P.before) z.swap := by
  unfold frequency
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_univ,true_and,Prod.ext_iff]
  exact and_comm

theorem leaves_inactive {n t : ℕ} (f : Fin n → Color) (ht : 2≤t) :
    (activePoints f t).card+frequency f (1,0)+frequency f (0,1)≤n := by
  apply le_trans (b := ∑ _ : Fin n,(1:ℕ)) _ (by simp)
  simp only [activePoints,frequency,card_filter,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  obtain ⟨x,y⟩ := f i
  simp only [active,Prod.mk.injEq]
  by_cases first : x=1 ∧ y=0
  · obtain ⟨rfl,rfl⟩ := first
    simp
    omega
  by_cases second : x=0 ∧ y=1
  · obtain ⟨rfl,rfl⟩ := second
    simp
    omega
  simp only [first,second,ite_false,add_zero]
  by_cases h : t≤x ∨ t≤y <;> simp [h]

theorem symmetric_active_tag {n t : ℕ} (P : CausalSet (Fin n)) [DecidableRel P.before]
    (ht : 0<t) (sym : degreeProfile P.before=degreeProfile (reversePoset P).before) :
    ∃ L : List Line,L.length+frequency (color P.before) (t,0)≤((activePoints (color P.before) t).card+1)/2 ∧ value L (t,0)≠0 ∧
      ∀ z∈colors P.before,t≤z.1 → z≠(t,0) → value L z=0 := by
  let D := activeColors (colors P.before) t
  have ds : transposeColors D=D := by
    rw [←active_swap]
    exact congrArg (fun C => activeColors C t) ((colors_swap_image (color P.before)).trans (colors_congr sym).symm)
  have counts (c : Color) := (frequency_congr sym c).trans (frequency_swap P c)
  have pop : frequency (color P.before) (t,0)=frequency (color P.before) (0,t) := counts (t,0)
  have use := active_allocation (color P.before) t ht
  change (otherAt t D).card+(otherAt t (transposeColors D)).card+(internal D).card+_+_≤_ at use
  rw [ds,←pop] at use
  have base (z) (hz : z∈internal D) : z.1+z.2≠t := by
    obtain ⟨inc,p,q⟩ := mem_filter.mp hz
    obtain ⟨_,a|b⟩ := mem_filter.mp inc <;> omega
  obtain ⟨L,cost,live,clear⟩ := symmetric_color_tag ht D ds base
    (show 2*(otherAt t D).card+(internal D).card+2*frequency (color P.before) (t,0)≤(activePoints (color P.before) t).card by omega)
  exact ⟨L,cost,live,fun z hz ge ne => clear z (mem_filter.mpr ⟨hz,Or.inl ge⟩) (by omega) ne⟩

theorem symmetric_center_tag {n t : ℕ} (P : CausalSet (Fin n)) [DecidableRel P.before]
    (ht : 2≤t) (sym : degreeProfile P.before=degreeProfile (reversePoset P).before)
    (leaves : t≤frequency (color P.before) (0,1)) :
    ∃ L : List Line,L.length+frequency (color P.before) (t,0)+t≤(n+1)/2 ∧ value L (t,0)≠0 ∧
      ∀ z∈colors P.before,t≤z.1 → z≠(t,0) → value L z=0 := by
  obtain ⟨L,cost,live,clear⟩ := symmetric_active_tag P (by omega : 0<t) sym
  have pp : frequency (color P.before) (1,0)=frequency (color P.before) (0,1) :=
    (frequency_congr sym (1,0)).trans (frequency_swap P (1,0))
  have nt := leaves_inactive (color P.before) ht
  exact ⟨L,by omega,live,clear⟩

#print axioms symmetric_center_tag

end DeckLocal.Seventeen
