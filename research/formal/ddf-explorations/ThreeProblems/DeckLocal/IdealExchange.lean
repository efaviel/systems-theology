import DeckLocal.IdealTwinData

/-! Equal indegree multisets on the exchanged predecessor classes
are sufficient to extend their matching to a full order isomorphism. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness

private theorem fiber_match {α κ : Type*} [Fintype α] (A B : Finset α) (w : α → κ)
    (h : A.val.map w=B.val.map w) : ∃ e : ↥A ≃ ↥B, ∀ x : A, w (e x).1 = w x.1 := by
  classical
  have mapped (T : Finset α) :
      (univ : Finset T).val.map (fun z => w z.1) = T.val.map w := by
    simpa [Subtype.restrict_def,Finset.filter_mem_eq_inter] using
      (univ_val_map_subtype_restrict w (· ∈ T))
  have tags := (mapped A).trans (h.trans (mapped B).symm)
  have cards (v : κ) : Fintype.card {x : A // w x.1 = v}=Fintype.card {x : B // w x.1 = v} := by
    have eq := congrArg (Multiset.count v) tags
    simp only [Multiset.count,Multiset.countP_map,← Finset.filter_val,Finset.card_val] at eq
    simpa [Fintype.card_subtype,Function.comp_def,eq_comm] using eq
  let pieces (v : κ) := Fintype.equivOfCardEq (cards v)
  exact ⟨Equiv.ofFiberEquiv pieces,Equiv.ofFiberEquiv_map pieces⟩

private theorem flip_classes {α : Type*} (A B : Finset α) (sep : ∀ x∈B,x∉A) (e : ↥A ≃ ↥B) :
    ∃ p : Equiv.Perm α, (∀ x : A,p x.1 = (e x).1) ∧ (∀ x : B,p x.1=(e.symm x).1) ∧
      ∀ x,x∉A → x∉B → p x=x := by
  classical
  let f (x : α) : α := if ha : x∈A then (e ⟨x,ha⟩).1 else
    if hb : x∈B then (e.symm ⟨x,hb⟩).1 else x
  have left (x : A) : f x.1=(e x).1 := by simp [f,x.property]
  have right (x : B) : f x.1=(e.symm x).1 := by simp [f,sep x.1 x.property,x.property]
  have fixed (x : α) (ha : x∉A) (hb : x∉B) : f x=x := by simp [f,ha,hb]
  have inv (x : α) : f (f x)=x := by
    by_cases ha : x∈A
    · let z : A := ⟨x,ha⟩
      change f (f z.1)=z.1
      rw [left,right,e.symm_apply_apply]
    by_cases hb : x∈B
    · let z : B := ⟨x,hb⟩
      change f (f z.1)=z.1
      rw [right,left,e.apply_symm_apply]
    rw [fixed x ha hb,fixed x ha hb]
  exact ⟨⟨f,f,inv,inv⟩,left,right,fixed⟩

theorem TwoColumns.iso_of_matched {α : Type} [Fintype α] (P : CausalSet α)
    [DecidableRel P.before] {s : α → α → Prop} [DecidableRel s] {c d : α}
    (h : TwoColumns P.before s c d) (comp : ComparableOutside P.before c d)
    (matched : (lost P.before s c).val.map (inDeg P.before) =
      (lost s P.before c).val.map (inDeg P.before)) : Nonempty (P.before ≃r s) := by
  classical
  let A := lost P.before s c
  let B := lost s P.before c
  have sep (x : α) (hb : x∈B) (ha : x∈A) := (mem_lost.mp hb).2 (mem_lost.mp ha).1
  obtain ⟨m,values⟩ := fiber_match A B (inDeg P.before) matched
  obtain ⟨p,left,right,fixed⟩ := flip_classes A B sep m
  have pair {u v : α} (hu : u∈A) (hv : v∈B) (value : inDeg P.before u=inDeg P.before v) :
      (∀ z,s v z ↔ P.before u z) ∧ (∀ z,s u z ↔ P.before v z) ∧
      (∀ z,P.before z u ↔ P.before z v) := by
    obtain ⟨uc,ud,us,ut⟩ := h.loss_data hu
    obtain ⟨vs,vt,vc,vd⟩ := h.swap.loss_data hv
    have sq : Crossing P.before u v c d := ⟨uc,vd,ud,vc⟩
    obtain ⟨uc',ud',_⟩ := sq.disjoint P.irrefl P.trans
    refine ⟨?_,?_,equal_ideals (comp u uc' ud') value⟩
    · intro z
      by_cases ez : z=c
      · subst z
        simp [uc,vs]
      by_cases dz : z=d
      · subst z
        simp [ud,vt]
      exact (h.away v z ez dz).symm.trans (comparable_rows_agree sq comp ez dz).symm
    · intro z
      by_cases ez : z=c
      · subst z
        simp [us,vc]
      by_cases dz : z=d
      · subst z
        simp [ut,vd]
      exact (h.away u z ez dz).symm.trans (comparable_rows_agree sq comp ez dz)
  have both (x : α) : (∀ z,s (p x) z ↔ P.before x z) ∧ (∀ z,P.before z (p x) ↔ P.before z x) := by
    by_cases ha : x∈A
    · let a : A := ⟨x,ha⟩
      have e : p x=(m a).1 := left a
      rw [e]
      have links := pair ha (m a).2 (values a).symm
      exact ⟨links.1,fun z => (links.2.2 z).symm⟩
    by_cases hb : x∈B
    · let b : B := ⟨x,hb⟩
      have e : p x=(m.symm b).1 := right b
      rw [e]
      have eq : inDeg P.before (m.symm b).1=inDeg P.before x := by
        simpa only [m.apply_symm_apply] using (values (m.symm b)).symm
      have links := pair (m.symm b).2 hb eq
      exact ⟨links.2.1,links.2.2⟩
    rw [fixed x ha hb]
    exact ⟨fun z => (h.agree_outside_loss ha hb z).symm,fun _ => Iff.rfl⟩
  exact ⟨⟨p,fun {x y} => ((both x).1 (p y)).trans ((both y).2 x)⟩⟩

#print axioms TwoColumns.iso_of_matched

end DeckLocal.Ideal

