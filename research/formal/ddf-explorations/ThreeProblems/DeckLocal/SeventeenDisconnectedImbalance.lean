import DeckLocal.SeventeenDisconnectedCone
import DeckLocal.SeventeenDisconnectedMirror

/-! A component with a least point but no greatest point forces at least
two additional degree-ineligible vertices in a reversal-symmetric host. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open scoped Classical

def imbalance (z : Color) : ℤ := (z.2:ℤ)-z.1

@[simp] theorem imbalance_swap (z : Color) : imbalance z.swap = -imbalance z := by dsimp [imbalance]; ring

theorem full_balance {I : Type} [Fintype I] (r : I → I → Prop) [DecidableRel r] :
    (∑ x,imbalance (color r x))=0 := by
  classical
  have eq : (∑ x,inDeg r x)=∑ x,outDeg r x := by
    simp only [inDeg,outDeg,card_filter]
    rw [sum_comm]
  simp only [imbalance,color,sum_sub_distrib,←Nat.cast_sum,eq,sub_self]

theorem inactive_balance {n : ℕ} (P : CausalSet (Fin n)) [DecidableRel P.before] (t : ℕ)
    (sym : degreeProfile P.before=degreeProfile (reversePoset P).before) :
    (∑ z∈univ.filter (fun z => ¬active t (color P.before z)),imbalance (color P.before z))=0 := by
  obtain ⟨e,matchDeg⟩ := Separation.degree_alignment P.before (reversePoset P).before sym
  have ec (x : Fin n) : color P.before (e x)=(color P.before x).swap := Prod.ext (matchDeg x).2 (matchDeg x).1
  let w (x : Fin n) := if ¬active t (color P.before x) then imbalance (color P.before x) else 0
  have anti (x) : w (e x) = -w x := by
    have eq : active t (color P.before x).swap ↔ active t (color P.before x) := or_comm
    by_cases h : active t (color P.before x) <;> simp [w,ec,eq,h]
  have eq := e.sum_comp w
  simp only [anti,sum_neg_distrib] at eq
  rw [sum_filter]
  change (∑ z,w z)=0
  omega

theorem inactive_extra {n d : ℕ} (f : Fin n → Color) (pos : 0<d) (T : Finset (Fin n))
    (sub : T⊆univ.filter (fun x => ¬active d (f x))) (size : T.card=d)
    (smallSum : (∑ x∈T,imbalance (f x))=d)
    (zero : (∑ x∈univ.filter (fun z => ¬active d (f z)),imbalance (f x))=0) :
    (activePoints f d).card+d+2≤n := by
  classical
  let U := univ.filter fun z => ¬active d (f z)
  let S := U\T
  have sum := sum_sdiff sub (f:=fun z => imbalance (f z))
  change (∑ x∈S,imbalance (f x))+(∑ x∈T,imbalance (f x))=_ at sum
  rw [smallSum,zero] at sum
  have length : 2≤S.card := by
    by_contra! less
    by_cases empty : S=∅
    · simp [empty] at sum
      omega
    · obtain ⟨z,eq⟩ := card_eq_one.mp (show S.card=1 by have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty); omega)
      have hz : z∈U := (mem_sdiff.mp (show z∈S by simp [eq])).1
      have small := (mem_filter.mp hz).2
      change ¬(d≤(f z).1 ∨ d≤(f z).2) at small
      rw [eq,sum_singleton] at sum
      dsimp [imbalance] at sum
      omega
  have sc := card_sdiff_add_card_eq_card sub
  change S.card+T.card=U.card at sc
  have total := card_filter_add_card_filter_not (s:=(univ : Finset (Fin n))) (p:=fun x => active d (f x))
  rw [card_univ,Fintype.card_fin] at total
  change (activePoints f d).card+U.card=n at total
  omega

theorem inactive_in_cone {I : Type} [Fintype I] {n : ℕ} (H : CausalSet I) [DecidableRel H.before]
    {i : I} (least : Least H i) (pos : 0<Fintype.card I-1)
    (nogreatest : ∀ j,inDeg H.before j<Fintype.card I-1)
    (P : CausalSet (Fin n)) [DecidableRel P.before] (sym : degreeProfile P.before=degreeProfile (reversePoset P).before)
    {S : Set (Fin n)} (cut : matchesCut False False P.before S) (e : H.before ≃r restrict P.before S) :
    (activePoints (color P.before) (Fintype.card I-1)).card+(Fintype.card I-1)+2≤n := by
  classical
  let d := Fintype.card I-1
  let a : I ↪ Fin n := ⟨fun j => (e j).val,Subtype.val_injective.comp e.injective⟩
  have col (j) : color P.before (a j)=color H.before j :=
    (cut_color P cut (e j)).trans ((color_irrel (e j)).trans (chart_color e j))
  let T := (univ.erase i).map a
  have size : T.card=d := by simp [T,d]
  have sub : T⊆univ.filter (fun x => ¬active d (color P.before x)) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
    have up := least j (mem_erase.mp hj).1
    have p : 0 < inDeg H.before j := degree_in_pos up
    have bound := (degree_area H j).1
    change outDeg H.before j+inDeg H.before j+1≤Fintype.card I at bound
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [col]
    change ¬(d≤outDeg H.before j ∨ d ≤ inDeg H.before j)
    have := nogreatest j
    dsimp [d]
    omega
  have er := sum_erase_add (s:=univ) (fun j => imbalance (color H.before j)) (mem_univ i)
  rw [least_color H least,full_balance] at er
  simp only [imbalance,Nat.cast_zero,zero_sub] at er
  have total : (∑ x∈T,imbalance (color P.before x))=d := by
    simp only [T,sum_map,col]
    dsimp [imbalance] at *
    omega
  exact inactive_extra _ pos T sub size total (inactive_balance P d sym)

#print axioms inactive_in_cone

end DeckLocal.Seventeen
