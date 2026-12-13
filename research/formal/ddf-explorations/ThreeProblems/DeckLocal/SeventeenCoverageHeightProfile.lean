import DeckLocal.SeventeenCoverageDegreeSpectrum
import DeckLocal.SeventeenCoverageMiddleDelete
import DeckLocal.ComponentsOrdinal

/-! A directed eight-deck determines both degree marginals on fourteen points.
For a height-two order their joint distribution follows. -/

namespace DeckLocal.SeventeenCoverage.Spectrum

open Finset DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

private def hist (f : Fin 14 → Fin 14) (x : Fin 14) : ℕ := (univ.filter fun i => f i=x).card

private theorem hist_weight (f : Fin 14 → Fin 14) (w : Fin 14 → ℤ) :
    (∑ i,(hist f i:ℤ)*w i)=∑ x,w (f x) := by
  classical
  calc
    _ = ∑ i : Fin 14,∑ x : Fin 14,if f x=i then w i else 0 := by
      apply sum_congr rfl
      intro i _
      rw [←sum_filter]
      simp [hist]
    _ = _ := by rw [sum_comm]; simp

private theorem hist_mass (f : Fin 14 → Fin 14) : ∑ i,hist f i=14 := by
  have h := hist_weight f (fun _ => 1)
  simp only [mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_ofNat] at h
  exact_mod_cast h

private theorem degree_lt (r : Fin 14 → Fin 14 → Prop) [DecidableRel r] (irr : ∀ x,¬r x x) (x : Fin 14) :
    outDeg r x<14 := by
  have proper : univ.filter (r x)≠univ := by
    intro eq
    exact irr x ((mem_filter.mp (eq ▸ mem_univ x)).2)
  simpa [outDeg] using card_lt_card (ssubset_univ_iff.mpr proper)

private def degrees (r : Fin 14 → Fin 14 → Prop) [DecidableRel r] (irr : ∀ x,¬r x x) (x : Fin 14) : Fin 14 :=
  ⟨outDeg r x,degree_lt r irr x⟩

theorem out_marginal {r s : Fin 14 → Fin 14 → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 8) (ir : ∀ x,¬r x x) (is' : ∀ x,¬s x x) (w : ℕ → ℤ) :
    (∑ x,w (outDeg r x))=∑ x,w (outDeg s x) := by
  let f := degrees r ir
  let g := degrees s is'
  have mom (j : Fin 8) : (∑ x,(hist f x:ℤ)*(x.val:ℤ)^j.val)=∑ x,(hist g x:ℤ)*(x.val:ℤ)^j.val := by
    rw [hist_weight,hist_weight]
    exact_mod_cast power deck (by decide) j.val (by omega)
  have same := unique _ _ (hist_mass f) (hist_mass g) mom
  exact (hist_weight f (fun x => w x.val)).symm.trans ((congrArg (fun h : Fin 14 → ℕ =>
    ∑ x,(h x:ℤ)*w x.val) same).trans (hist_weight g (fun x => w x.val)))

theorem in_marginal {r s : Fin 14 → Fin 14 → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 8) (ir : ∀ x,¬r x x) (is' : ∀ x,¬s x x) (w : ℕ → ℤ) :
    (∑ x,w (inDeg r x))=∑ x,w (inDeg s x) :=
  out_marginal (sameDeck_flip deck (by decide)) ir is' w

private theorem joint_split (r : Fin 14 → Fin 14 → Prop) [DecidableRel r]
    (pure : ∀ x,outDeg r x=0 ∨ inDeg r x=0) (w : ℕ × ℕ → ℤ) :
    (∑ x,w (outDeg r x,inDeg r x))+(∑ _ : Fin 14,w (0,0))=
      (∑ x,w (outDeg r x,0))+(∑ x,w (0,inDeg r x)) := by
  simp only [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases pure x with h|h
  · simp [h,add_comm]
  · simp [h]

private theorem count_eq_sum (r : Fin 14 → Fin 14 → Prop) [DecidableRel r] (a : ℕ×ℕ) :
    ((degreeProfile r).count a:ℤ)=∑ x : Fin 14,if (outDeg r x,inDeg r x)=a then 1 else 0 := by
  rw [degreeProfile,Multiset.count_map,sum_boole]
  simp only [eq_comm (a:=a)]
  rfl

/-- An ordinary directed eight-deck determines the ordered degree profile of
each fourteen-point height-two base. Both orientations are kept. -/
theorem height_two_profile {r s : Fin 14 → Fin 14 → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 8) (ir : ∀ x,¬r x x) (is' : ∀ x,¬s x x)
    (hr : ∀ x,outDeg r x=0 ∨ inDeg r x=0) (hs : ∀ x,outDeg s x=0 ∨ inDeg s x=0) :
    degreeProfile r=degreeProfile s := by
  apply Multiset.ext.mpr
  intro a
  let w (v : ℕ×ℕ) : ℤ := if v=a then 1 else 0
  have left := joint_split r hr w
  have right := joint_split s hs w
  have out := out_marginal deck ir is' (fun d => w (d,0))
  have inn := in_marginal deck ir is' (fun d => w (0,d))
  have eq : (∑ x,w (outDeg r x,inDeg r x))=∑ x,w (outDeg s x,inDeg s x) := by omega
  exact_mod_cast (count_eq_sum r a).trans (eq.trans (count_eq_sum s a).symm)

#print axioms height_two_profile
#print axioms out_marginal

end
end DeckLocal.SeventeenCoverage.Spectrum

