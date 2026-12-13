import DeckLocal.RigidCoreSymmetry

/-! If a twin quotient has only one nonsingleton fiber, its product of
fiber sizes achieves the minimum allowed by their total. One quotient
vertex beyond the base card locates this fiber up to automorphism. -/

namespace DeckFork.SeventeenAnchor.OneHeavy
open Finset DeckLocal.RigidCore
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

private theorem first_terms {I : Type*} (T : Finset I) (a : I→ℕ) :
    1+∑ i∈T,a i ≤ ∏i∈T,(a i+1) := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons i T hi ih =>
    rw [sum_cons,prod_cons]
    have expand : 1+(a i+∑j∈T,a j) ≤ (a i+1)*(1+∑j∈T,a j) := by
      nlinarith only [Nat.zero_le (a i*(∑j∈T,a j))]
    exact expand.trans (Nat.mul_le_mul_left _ ih)

private theorem concentrated {I : Type*} [Fintype I] (a : I→ℕ)
    (minimum : (∏ i,(a i+1))=1+∑ i,a i) {i j : I} (p : 0<a i) (q : 0<a j) : i=j := by
  classical
  by_contra diff
  let T := (univ : Finset I).erase i
  have jIn : j∈T := mem_erase.2 ⟨Ne.symm diff,mem_univ _⟩
  have qT : 0<∑x∈T,a x := q.trans_le (single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) jIn)
  have sp : (∏x,(a x+1))=(a i+1)*∏x∈T,(a x+1) :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  have ss : (∑x,a x)=a i+∑x∈T,a x := (add_sum_erase _ _ (mem_univ i)).symm
  have lo := Nat.mul_le_mul_left (a i+1) (first_terms T a)
  have strict : 1+(a i+∑x∈T,a x)<(a i+1)*(1+∑x∈T,a x) := by
    have := Nat.mul_pos p qT
    nlinarith
  rw [sp,ss] at minimum
  omega

private theorem sum_weights {n : ℕ} {I : Type*} [Fintype I] (f : Fin n→I) : (∑ i,fiberSize f i)=n := by
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv f)
  simpa only [Nat.card_sigma,Nat.card_fin,fiberSize] using h

private theorem minimal_weights {I : Type*} [Fintype I] (w v : I→ℕ) (p : I)
    (off : ∀i,i≠p → w i=1) (pw : ∀i,0<w i) (pv : ∀i,0<v i)
    (total : (∑ i,w i)=∑ i,v i) (base : (∏ i,w i)=∏i,v i)
    {i j : I} (iLarge : 1<v i) (jLarge : 1<v j) : i=j := by
  classical
  let a (i : I) := v i-1
  let b (i : I) := w i-1
  have plusA (i) : a i+1=v i := by have := pv i; dsimp [a]; omega
  have plusB (i) : b i+1=w i := by have := pw i; dsimp [b]; omega
  have ps : (∏ i,w i)=w p := prod_eq_single p (fun i _ ne => off i ne) (by simp)
  have ss : (∑ i,b i)=b p := sum_eq_single p (fun i _ ne => by simp [b,off i ne]) (by simp)
  have sums : (∑ i,a i)=(∑ i,b i) := by
    have l : (∑ i,(a i+1))=∑ i,(b i+1) := by simp only [plusA,plusB,total]
    simpa only [sum_add_distrib,add_left_inj] using l
  have minimum : (∏i,(a i+1))=1+∑i,a i := by
    rw [sums,ss,add_comm 1,plusB]
    simpa only [plusA] using base.symm.trans ps
  exact concentrated a minimum (show 0<a i by dsimp [a]; omega) (show 0<a j by dsimp [a]; omega)

/-- Reconstruction against an arbitrary mate. The only hypotheses on the
source are a quotient smaller than the card and a single nonsingleton
fiber. Neither connectivity nor transitivity is required. -/
theorem reconstruct {n k : ℕ} {r s : Fin n→Fin n→Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hk : k≤n) (small : Fintype.card (Classes r)<k)
    (p : Classes r) (heavy : 1<fiberSize (classOf r) p)
    (off : ∀i,i≠p → fiberSize (classOf r) i=1) : Nonempty (r ≃r s) := by
  obtain ⟨h⟩ := quotient_of_small deck hk small
  let H := quotientRel r
  let cr := classOf r
  let cs := h.toEquiv.symm ∘ classOf s
  let w := fiberSize cr
  let v := fiberSize cs
  have pr (x y) : r x y ↔ H (cr x) (cr y) := (quotient_pull r x y).symm
  have ps (x y) : s x y ↔ H (cs x) (cs y) := (quotient_pull s x y).symm.trans h.symm.map_rel_iff.symm
  have pos (f : Fin n→Classes r) (onto : Function.Surjective f) (i : Classes r) : 0<fiberSize f i := by
    obtain ⟨x,hx⟩ := onto i
    exact Nat.card_pos_iff.mpr ⟨⟨x,hx⟩,inferInstance⟩
  have pw := pos cr (class_onto r)
  have pv := pos cs (h.toEquiv.symm.surjective.comp (class_onto s))
  have total : (∑i,w i)=∑i,v i := (sum_weights cr).trans (sum_weights cs).symm
  have base := base_product_eq deck hk (quotient_twinFree r) cr cs pr ps small.le
  have moment := orbit_moment deck hk (quotient_twinFree r) cr cs (class_onto r) pr ps
    (fun _ : Fin 1 => p) (by rw [Fintype.card_fin]; exact small)
  have means : (∑ e : H ≃r H,w (e p))=∑ e : H ≃r H,v (e p) := by simpa [w,v,H] using moment
  have hit : ∃ e : H ≃r H,1<v (e p) := by
    by_contra! no
    have ones (e : H ≃r H) : v (e p)=1 := Nat.le_antisymm (no e) (pv (e p))
    have large : (∑ _ : H ≃r H,1)<∑ e : H ≃r H,w (e p) := by
      exact sum_lt_sum (fun e _ => pw (e p)) ⟨RelIso.refl H,mem_univ _,heavy⟩
    simp only [means,ones,lt_self_iff_false] at large
  obtain ⟨g,hg⟩ := hit
  have rest (i) (ni : i≠p) : w i=v (g i) := by
    change fiberSize cr i=_
    rw [off i ni]
    have positive : 0<v (g i) := pv _
    by_contra ne
    have big : 1<v (g i) := by omega
    have same := minimal_weights w v p off pw pv total base big hg
    exact ni (g.injective same)
  have all (i) : w i=v (g i) := by
    by_cases eq : i=p
    · subst i
      have full : (∑i,w i)=∑i,v (g i) := total.trans (Equiv.sum_comp g.toEquiv v).symm
      have wa := add_sum_erase (univ : Finset (Classes r)) w (mem_univ p)
      have va := add_sum_erase (univ : Finset (Classes r)) (fun i => v (g i)) (mem_univ p)
      have outside : (∑ i∈(univ.erase p),w i)=∑i∈(univ.erase p),v (g i) :=
        sum_congr rfl (fun i m => rest i (ne_of_mem_erase m))
      exact Nat.add_right_cancel (wa.trans (full.trans (va.symm.trans (congrArg (v (g p)+·) outside.symm))))
    · exact rest i eq
  let cb := g.toEquiv.symm ∘ cs
  have pt (x y) : s x y ↔ H (cb x) (cb y) := (ps x y).trans g.symm.map_rel_iff.symm
  apply isomorphic_of_fibers cr cb pr pt
  intro i
  have corr : Nat.card {x // cb x=i}=fiberSize cs (g i) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => g.toEquiv.symm_apply_eq)
  exact (all i).trans corr.symm

#print axioms reconstruct
end
end DeckFork.SeventeenAnchor.OneHeavy

