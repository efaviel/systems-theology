import DeckLocal.SeventeenDisconnectedHost
import DeckLocal.SeventeenDisconnectedPalette

/-! Reconstruction of isolated two-point components from the joint degree
profile and cards of size at least half the interior size plus two. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem colors_swap_image {n : ℕ} (c : Fin n → Color) :
    transposeColors (univ.image c)=univ.image (fun x => (c x).swap) := by
  ext z
  simp only [mem_transpose,mem_image,mem_univ,true_and]
  constructor <;> rintro ⟨x,h⟩ <;> exact ⟨x,by simpa using congrArg Prod.swap h⟩

private theorem allocation {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] :
    (otherMin (colors r)).card+(otherMin (transposeColors (colors r))).card+
      (internal (colors r)).card+multiplicity r (1,0)+multiplicity r (0,1)≤n := by
  classical
  let c := color r
  let low (z : Color) := 0<z.1 ∧ z.2=0 ∧ z.1≠1
  let mid (z : Color) := 0<z.1 ∧ 0<z.2
  have bound (f : Fin n → Color) (P : Color → Prop) :
      ((univ.image f).filter P).card≤(univ.filter fun x => P (f x)).card := by
    apply (card_le_card (show (univ.image f).filter P ⊆ (univ.filter (fun x => P (f x))).image f from ?_)).trans card_image_le
    intro x hx
    obtain ⟨im,yes⟩ := mem_filter.mp hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp im
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,yes⟩,rfl⟩
  have first := bound c low
  have second := bound (fun x => (c x).swap) low
  have middle := bound c mid
  change (otherMin (univ.image c)).card+(otherMin (transposeColors (univ.image c))).card+_+_+_≤n
  rw [colors_swap_image]
  have a : (otherMin (univ.image c)).card≤(univ.filter fun x => low (c x)).card := by simpa [otherMin,low] using first
  have b : (otherMin (univ.image fun x => (c x).swap)).card≤(univ.filter fun x => low (c x).swap).card := by simpa [otherMin,low] using second
  have m : (internal (colors r)).card≤(univ.filter fun x => mid (c x)).card := by simpa [internal,colors,c,mid] using middle
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add a b) m) (multiplicity r (1,0))) (multiplicity r (0,1))).trans ?_
  conv_rhs => rw [show n=∑ _ : Fin n,(1:ℕ) by simp]
  simp only [multiplicity,card_filter,←sum_add_distrib]
  apply sum_le_sum
  intro x _
  change (if low (c x) then 1 else 0)+(if low (c x).swap then 1 else 0)+
    (if mid (c x) then 1 else 0)+(if c x=(1,0) then 1 else 0)+(if c x=(0,1) then 1 else 0)≤1
  obtain ⟨a,b⟩ := c x
  simp only [low,mid,Prod.swap,Prod.mk.injEq]
  split_ifs <;> omega

def maxDegrees (D : Finset Color) := insert 1 ((otherMin (transposeColors D)).image Prod.fst)

private theorem maxDegree_hit {n : ℕ} (P : CausalSet (Fin n)) [DecidableRel P.before] {D : Finset Color}
    (cover : colors P.before=D) : ∀ e∈selected P.before (1,0),inDeg P.before e.2∈maxDegrees D := by
  rintro ⟨x,y⟩ he
  obtain ⟨_,xy,cl⟩ := mem_filter.mp he
  by_cases unit : inDeg P.before y=1
  · exact mem_insert.mpr (Or.inl unit)
  · refine mem_insert.mpr (Or.inr (mem_image.mpr ⟨(color P.before y).swap,?_,rfl⟩))
    apply mem_filter.mpr
    refine ⟨mem_transpose.mpr ?_,degree_in_pos xy,maximal_neighbor P xy (congrArg Prod.fst cl),unit⟩
    rw [← cover]
    exact mem_image.mpr ⟨y,mem_univ _,rfl⟩

private theorem use_plan {n k : ℕ} (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    {D : Finset Color} (pn : colors P.before=D) (qn : colors Q.before=D)
    (deck : SameDeck P.before Q.before k) (fit : k≤n) (budget : n/2+2≤k)
    (p : Plan D (multiplicity P.before (1,0)) (n/2)) :
    LeafEdge P.before ↔ LeafEdge Q.before := by
  have sep (r : Fin n → Fin n → Prop) [DecidableRel r] (h : colors r=D) (x y : Fin n)
      (xy : r x y) (ne : color r x≠(1,0)) : value p.lines (color r x)=0 := by
    apply p.clear _ _ (degree_out_pos xy) ne
    rw [← h]
    exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
  have card : (maxDegrees D).card-1≤(otherMin (transposeColors D)).card := by
    have a := card_insert_le 1 ((otherMin (transposeColors D)).image Prod.fst)
    have b := card_image_le (s := otherMin (transposeColors D)) (f := Prod.fst)
    dsimp [maxDegrees]
    omega
  have size := p.size
  have b : p.lines.length+min (selected P.before (1,0)).card ((maxDegrees D).card-1)+2≤k := by
    rw [selected_card]
    omega
  have e := target_degrees_eq deck fit (by omega) (1,0) p.lines p.live (sep _ pn) (sep _ qn)
    _ (maxDegree_hit P pn) (maxDegree_hit Q qn) b
  rw [leaf_iff_selected,leaf_iff_selected,e]

/-- An isolated comparison in the first order forces one in every mate.
The assertion applies at every size. -/
theorem leaf_edge_transfer {n k : ℕ} (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (profile : degreeProfile P.before=degreeProfile Q.before) (deck : SameDeck P.before Q.before k)
    (fit : k≤n) (budget : n/2+2≤k) (leaf : LeafEdge P.before) : LeafEdge Q.before := by
  have start := leaf
  obtain ⟨x,y,_,hx,hy⟩ := start
  have p (r : Fin n → Fin n → Prop) [DecidableRel r] (z : Fin n) {o : Color} (hz : color r z=o) :
      0 < multiplicity r o := card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  have choice := choose_plan (colors P.before) (p _ x hx) (p _ y hy) (allocation P.before)
  have pq := colors_congr profile
  rcases choice with ⟨forward⟩|⟨back⟩
  · exact (use_plan P Q rfl pq.symm deck fit budget (Classical.choice forward)).mp leaf
  · have cp (R : CausalSet (Fin n)) [DecidableRel R.before] :
        colors (reversePoset R).before = transposeColors (colors R.before) := (colors_swap_image (color R.before)).symm
    have mult : multiplicity (reversePoset P).before (1,0)=multiplicity P.before (0,1) := by
      unfold multiplicity
      congr 1
      ext i
      simp only [mem_filter,mem_univ,true_and,Prod.ext_iff]
      exact and_comm
    rw [← mult] at back
    have get := use_plan (reversePoset P) (reversePoset Q) (cp P) ((cp Q).trans (congrArg _ pq.symm))
      (Separation.sameDeck_flip deck) fit budget (Classical.choice back)
    exact (leaf_reverse Q).mp (get.mp ((leaf_reverse P).mpr leaf))

#print axioms leaf_edge_transfer

end DeckLocal.Seventeen
