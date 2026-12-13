import DeckFork.SeventeenAnchorOneHeavy
import DeckFork.SeventeenAnchorTwoOrbits
import DeckLocal.RigidCoreSevenAll

/-! The ordinary nine-deck reconstructs any strict finite order with
at most seven vertices outside one twin class. A single moving orbit
whose complement is fixed pointwise is such a class or part of one. -/

namespace DeckFork.SeventeenAnchor.OneHeavy
open Finset DeckLocal.RigidCore
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

theorem seven_outside {n : ℕ} {r s : Fin n→Fin n→Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (hk : 9≤n) (irr : ∀x,¬r x x)
    (tr : ∀{x y z},r x y → r y z → r x z) (p : Classes r) (bound : n≤fiberSize (classOf r) p+7) :
    Nonempty (r ≃r s) := by
  classical
  let w := fiberSize (classOf r)
  let T := (univ : Finset (Classes r)).erase p
  have hp (i : Classes r) : 1≤w i := by
    obtain ⟨x,hx⟩ := class_onto r i
    exact Nat.card_pos_iff.mpr ⟨⟨x,hx⟩,inferInstance⟩
  have total : (∑i,w i)=n := by
    have h := Nat.card_congr (Equiv.sigmaFiberEquiv (classOf r))
    simpa only [w,Nat.card_sigma,Nat.card_fin,fiberSize] using h
  have rest : w p+∑i∈T,w i=n := (add_sum_erase _ _ (mem_univ p)).trans total
  have size : T.card+1=Fintype.card (Classes r) := by simpa [T] using card_erase_add_one (mem_univ p)
  have lower : T.card≤∑i∈T,w i := by
    simpa using sum_le_sum (s:=T) (f:=fun _ => 1) (g:=w) (fun i _ => hp i)
  by_cases few : Fintype.card (Classes r)≤7
  · exact seven_class_nine deck hk irr tr few
  change n≤w p+7 at bound
  have eight : Fintype.card (Classes r)=8 := by omega
  have cardT : T.card=7 := by omega
  have off (i : Classes r) (ne : i≠p) : w i=1 := by
    by_contra more
    have big : 1<w i := lt_of_le_of_ne (hp i) (Ne.symm more)
    have all : (∑_i∈T,1)<∑i∈T,w i := sum_lt_sum (fun i _ => hp i) ⟨i,mem_erase.2 ⟨ne,mem_univ _⟩,big⟩
    have lt : T.card < ∑i∈T,w i := by simpa using all
    omega
  apply reconstruct deck hk (by omega) p _ off
  change 1<w p
  omega

/-- A group acting transitively on O and fixing its complement pointwise
cannot distinguish the two-sided rows of any two vertices of O. -/
theorem transitive_orbit_rows {n : ℕ} {r : Fin n→Fin n→Prop} (irr : ∀x,¬r x x)
    (tr : ∀{x y z},r x y → r y z → r x z) (O : Finset (Fin n))
    (action : ∀ x∈O,∀ y∈O,∃ e : r ≃r r,e x=y ∧ ∀z,z∉O → e z=z)
    {x y : Fin n} (hx : x∈O) (hy : y∈O) : classOf r x=classOf r y := by
  have none {v w : Fin n} (hv : v∈O) (hw : w∈O) : ¬r v w := by
    obtain ⟨e,eq,_⟩ := action v hv w hw
    exact eq ▸ TwoOrbits.incomparable_image irr tr e v
  obtain ⟨e,eq,fixed⟩ := action x hx y hy
  apply Subtype.ext
  funext z
  change (r x z,r z x)=(r y z,r z y)
  by_cases hz : z∈O
  · exact Prod.ext (propext (iff_of_false (none hx hz) (none hy hz))) (propext (iff_of_false (none hz hx) (none hz hy)))
  · have fz := fixed z hz
    exact Prod.ext (propext (by simpa only [eq,fz] using (e.map_rel_iff (a:=x) (b:=z)).symm))
      (propext (by simpa only [eq,fz] using (e.map_rel_iff (a:=z) (b:=x)).symm))

theorem orbit_seven_outside {n : ℕ} {r s : Fin n→Fin n→Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (hk : 9≤n) (irr : ∀x,¬r x x) (tr : ∀{x y z},r x y → r y z → r x z)
    (O : Finset (Fin n)) (bound : n≤O.card+7)
    (action : ∀x∈O,∀y∈O,∃ e : r ≃r r,e x=y ∧ ∀z,z∉O → e z=z) :
    Nonempty (r ≃r s) := by
  obtain ⟨p,hp⟩ := card_pos.1 (show 0<O.card by omega)
  let c := classOf r p
  let f (i : ↥O) : {x // classOf r x=c} := ⟨i.val,transitive_orbit_rows irr tr O action i.property hp⟩
  have inject : Function.Injective f := fun _ _ eq => Subtype.ext (congrArg (fun t : {x // classOf r x=c} => t.val) eq)
  have le := Fintype.card_le_of_injective f inject
  have size : O.card≤fiberSize (classOf r) c := by
    simpa only [Fintype.card_coe,fiberSize,Nat.card_eq_fintype_card] using le
  exact seven_outside deck hk irr tr c (by omega)

#print axioms seven_outside
#print axioms orbit_seven_outside
end
end DeckFork.SeventeenAnchor.OneHeavy

