import DeckLocal.RigidCoreLevels
import DeckLocal.RigidCorePairedRelation

namespace DeckLocal.RigidCore

open Finset

variable {I : Type*} [Fintype I]

/-- With exactly two predecessor-count levels of three, the twin-free
strict quotient is a matching or its bipartite complement. -/
theorem two_triples_shape (H : I → I → Prop) (free : TwinFree H) (irr : ∀ i, ¬ H i i)
    (tr : ∀ {i j z}, H i j → H j z → H i z) {a b : ℕ} (lt : a < b)
    (ca : Fintype.card {i // predNumber H i = a} = 3)
    (cb : Fintype.card {i // predNumber H i = b} = 3)
    (cover : ∀ i, predNumber H i = a ∨ predNumber H i = b) :
    ∃ off : Bool, Nonempty (@pairedRelation {i // predNumber H i = a} off ≃r H) := by
  classical
  let L := {i // predNumber H i = a}
  let U := {i // predNumber H i = b}
  have noIn (x : I) (y : L) : ¬ H x y.val := by
    intro h
    have less := pred_strict H irr tr h
    rw [y.property] at less
    rcases cover x with c|c <;> omega
  have noOut (x : U) (y : I) : ¬ H x.val y := by
    intro h
    have less := pred_strict H irr tr h
    rw [x.property] at less
    rcases cover y with c|c <;> omega
  let N := fun y : U => univ.filter fun x : L => H x.val y.val
  have mem (x : L) (y : U) : x ∈ N y ↔ H x.val y.val := by simp [N]
  have nc (y : U) : (N y).card = b := by
    have eq : (N y).card = (preds H y.val).card := by
      apply Finset.card_bij (fun (x : L) _ => x.val)
      · exact fun x h => Finset.mem_filter.mpr ⟨mem_univ _,(mem x y).mp h⟩
      · exact fun _ _ _ _ e => Subtype.ext e
      · intro z hz
        have h := (Finset.mem_filter.mp hz).2
        have low : predNumber H z = a := (cover z).resolve_right (fun high => noOut ⟨z,high⟩ y.val h)
        exact ⟨⟨z,low⟩,(mem _ y).mpr h,rfl⟩
    exact eq.trans y.property
  have inject : Function.Injective N := by
    intro x y eq
    apply Subtype.ext
    apply free
    funext z
    apply Prod.ext
    · exact propext (iff_of_false (noOut x z) (noOut y z))
    · apply propext
      rcases cover z with low|high
      · exact ((mem ⟨z,low⟩ x).symm.trans (by rw [eq])).trans (mem ⟨z,low⟩ y)
      · exact iff_of_false (noOut ⟨z,high⟩ x.val) (noOut ⟨z,high⟩ y.val)
  let : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by change 1 < Fintype.card {i // predNumber H i = b}; omega)
  obtain ⟨y,z,ne⟩ := exists_pair_ne U
  have small : b ≤ 3 := (nc y).ge.trans ((Finset.card_le_univ (N y)).trans ca.le)
  have less : b < 3 := by
    by_contra! high
    have univN (t : U) : N t = univ := Finset.eq_univ_of_card _ ((nc t).trans (by change b = Fintype.card {i // predNumber H i = a}; omega))
    exact ne (inject ((univN y).trans (univN z).symm))
  let D := fun t : U => if b = 1 then N t else (N t)ᶜ
  have cardD (t : U) : (D t).card = 1 := by
    by_cases one : b = 1
    · simpa only [D,ite_eq_left one] using (nc t).trans one
    · simp only [D,ite_eq_right one,card_compl,nc]
      change Fintype.card {i // predNumber H i = a} - b = 1
      omega
  choose matchPoint matchSet using fun t => Finset.card_eq_one.mp (cardD t)
  have row (x : L) (t : U) : H x.val t.val ↔ if b = 1 then x = matchPoint t else x ≠ matchPoint t := by
    rw [← mem]
    by_cases one : b = 1
    · have s : N t = {matchPoint t} := by simpa only [D,ite_eq_left one] using matchSet t
      rw [s,ite_eq_left one,Finset.mem_singleton]
    · have s : (N t)ᶜ = {matchPoint t} := by simpa only [D,ite_eq_right one] using matchSet t
      have sn : N t = ({matchPoint t} : Finset L)ᶜ := by rw [← s,compl_compl]
      rw [sn,ite_eq_right one,Finset.mem_compl,Finset.mem_singleton]
  have mi : Function.Injective matchPoint := by
    intro u v eq
    apply inject
    ext x
    rw [mem,mem,row,row,eq]
  let m : U ≃ L := Equiv.ofBijective matchPoint ((Fintype.bijective_iff_injective_and_card _).mpr ⟨mi,cb.trans ca.symm⟩)
  let forget : L ⊕ U → I := Sum.elim Subtype.val Subtype.val
  have fi : Function.Injective forget := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · have e := congrArg (predNumber H) h
      change predNumber H x.val = predNumber H y.val at e
      rw [x.property,y.property] at e
      omega
    · have e := congrArg (predNumber H) h
      change predNumber H x.val = predNumber H y.val at e
      rw [x.property,y.property] at e
      omega
    · exact congrArg Sum.inr (Subtype.ext h)
  have fs : Function.Surjective forget := by
    intro i
    rcases cover i with h|h
    · exact ⟨.inl ⟨i,h⟩,rfl⟩
    · exact ⟨.inr ⟨i,h⟩,rfl⟩
  let E : L ⊕ L ≃ I := (Equiv.sumCongr (Equiv.refl L) m.symm).trans (Equiv.ofBijective forget ⟨fi,fs⟩)
  let off := decide (b ≠ 1)
  refine ⟨off,⟨{toEquiv := E, map_rel_iff' := ?_}⟩⟩
  rintro (x|x) (y|y)
  · exact iff_of_false (noIn x.val y) id
  · change H x.val (m.symm y).val ↔ if off then x ≠ y else x = y
    rw [row,show matchPoint (m.symm y) = y from m.apply_symm_apply y]
    by_cases one : b = 1 <;> simp [off,one]
  · exact iff_of_false (noOut (m.symm x) y.val) id
  · exact iff_of_false (noOut (m.symm x) (m.symm y).val) id

#print axioms two_triples_shape

end DeckLocal.RigidCore
