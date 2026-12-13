import DeckLocal.EightAtSeventeenSeparateSmall
import DeckLocal.EightAtSeventeenSeparateFixed

namespace DeckLocal.EightAtSeventeen.Separate

open DeckLocal.RigidCore DeckLocal.Components
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

variable {I : Type} {H : I → I → Prop} {L : Set I}

theorem cut_free (free : TwinFree H) (cut : matchesCut False False H L) :
    TwinFree (restrict H L) := by
  intro u v obs
  apply Subtype.ext
  apply free
  funext z
  by_cases h : z ∈ L
  · exact congrFun obs ⟨z,h⟩
  · exact Prod.ext (propext ((cut _ u.property _ h).1.trans (cut _ v.property _ h).1.symm))
      (propext ((cut _ u.property _ h).2.trans (cut _ v.property _ h).2.symm))

theorem cut_membership (cut : matchesCut False False H L) {u v : I} (edge : H u v) :
    u ∈ L ↔ v ∈ L := by
  constructor
  · intro h
    by_contra no
    exact (cut _ h _ no).1.mp edge
  · intro h
    by_contra no
    exact (cut _ h _ no).2.mp edge

theorem cut_action (cut : matchesCut False False H L) (lconn : Connected (restrict H L))
    (rconn : Connected (restrict H Lᶜ)) (g : H ≃r H) :
    (∀ x, x∈L ↔ g x∈L) ∨ (∀ x, x∈L ↔ g x∈Lᶜ) := by
  classical
  obtain ⟨l⟩ := lconn.1
  obtain ⟨r⟩ := rconn.1
  have atSide {S : Set I} (con : Connected (restrict H S)) (x y : S) :
      g x.val ∈ L ↔ g y.val ∈ L := by
    exact Iff.of_eq (constant_connected con (fun i => g i.val ∈ L)
      (fun _ _ edge => propext (cut_membership cut (g.map_rel_iff.mpr edge))) x y)
  have lc (x) (hx : x∈L) := atSide lconn ⟨x,hx⟩ l
  have rc (x) (hx : x∉L) := atSide rconn ⟨x,hx⟩ r
  have sameImpossible (eq : g l.val ∈ L ↔ g r.val ∈ L) : False := by
    have all (x : I) : g x∈L ↔ g l.val∈L := by
      by_cases hx : x∈L
      · exact lc x hx
      · exact (rc x hx).trans eq.symm
    obtain ⟨a,ha⟩ := g.surjective l.val
    obtain ⟨b,hb⟩ := g.surjective r.val
    have fail := (all b).mpr ((all a).mp (ha ▸ l.property))
    exact r.property (hb ▸ fail)
  by_cases h : g l.val ∈ L
  · have h' : g r.val ∉ L := fun hr => sameImpossible (iff_of_true h hr)
    left
    intro x
    by_cases hx : x∈L
    · exact iff_of_true hx ((lc x hx).mpr h)
    · exact iff_of_false hx (fun hg => h' ((rc x hx).mp hg))
  · have h' : g r.val ∈ L := Classical.byContradiction (fun no => sameImpossible (iff_of_false h no))
    right
    intro x
    change x ∈ L ↔ g x ∉ L
    by_cases hx : x∈L
    · exact iff_of_true hx (fun hg => h ((lc x hx).mp hg))
    · exact iff_of_false hx (fun hg => hg ((rc x hx).mpr h'))

theorem fixed_of_distinct (cut : matchesCut False False H L) (lconn : Connected (restrict H L))
    (rconn : Connected (restrict H Lᶜ)) (rigid : Rigid (restrict H L))
    (different : ¬ Nonempty (restrict H L ≃r restrict H Lᶜ)) :
    ∀ i ∈ L, ∀ g : H ≃r H, g i = i := by
  intro i hi g
  rcases cut_action cut lconn rconn g with stable | swaps
  · let f : restrict H L ≃r restrict H L := ⟨g.toEquiv.subtypeEquiv stable,fun {_ _} => g.map_rel_iff⟩
    exact congrArg Subtype.val (rigid f ⟨i,hi⟩)
  · exact False.elim (different ⟨⟨g.toEquiv.subtypeEquiv swaps,fun {_ _} => g.map_rel_iff⟩⟩)

theorem distinct_quotient_components {n : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (deck : SameDeck r s 9) (budget : 9 ≤ n)
    (irr : ∀ x, ¬r x x) (trans : ∀ {x y z}, r x y → r y z → r x z)
    [Fintype I] (free : TwinFree H) (cr : Fin n → I) (onto : Function.Surjective cr)
    (pull : ∀ x y, r x y ↔ H (cr x) (cr y)) (cap : Fintype.card I ≤ 8)
    (cut : matchesCut False False H L) (lconn : Connected (restrict H L))
    (rconn : Connected (restrict H Lᶜ)) (small : Fintype.card L ≤ 4)
    (different : ¬Nonempty (restrict H L ≃r restrict H Lᶜ)) : Nonempty (r ≃r s) := by
  classical
  have hi (i : I) : ¬H i i := by obtain ⟨x,rfl⟩ := onto i; exact fun e => irr x ((pull x x).mpr e)
  have ht {i j k : I} (a : H i j) (b : H j k) : H i k := by
    obtain ⟨x,rfl⟩ := onto i
    obtain ⟨y,rfl⟩ := onto j
    obtain ⟨z,rfl⟩ := onto k
    exact (pull x z).mp (trans ((pull _ _).mpr a) ((pull _ _).mpr b))
  have rig := rigid_of_four (H := restrict H L) (fun x => hi x.val) (fun a b => ht a b)
    lconn (cut_free free cut) small
  have one : 0 < Fintype.card L := Fintype.card_pos_iff.mpr lconn.1
  apply fixed_cut deck budget irr trans free cr onto pull cap L cut
  · rw [Fintype.card_compl_set]
    omega
  · exact fixed_of_distinct cut lconn rconn rig different

#print axioms distinct_quotient_components

end DeckLocal.EightAtSeventeen.Separate
