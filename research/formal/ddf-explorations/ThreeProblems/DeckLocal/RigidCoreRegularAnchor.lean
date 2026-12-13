import DeckLocal.RigidCoreOutside

/-! A regular relation remains recognizable after adding one point if
every possible vertex deletion leaves two distinguishable degrees whose
corrections from the added point agree. -/

namespace DeckLocal.RigidCore

open Finset

variable {I J : Type*} [Fintype I]

noncomputable def adjScore (H : I → I → Prop) (i j : I) : ℕ := by
  classical exact if H i j ∨ H j i then 1 else 0

omit [Fintype I] in
theorem score_symm (H : I → I → Prop) (i j : I) : adjScore H i j = adjScore H j i := by
  classical simp only [adjScore,or_comm]

omit [Fintype I] in
theorem score_profile {H : I → I → Prop} {K : J → J → Prop} {i j : I} {x y : J}
    (same : profile H i j = profile K x y) : adjScore H i j = adjScore K x y := by
  classical
  have f := congrArg Prod.fst same
  have g := congrArg Prod.snd same
  change H i j = K x y at f
  change H j i = K y x at g
  simp only [adjScore,f,g]

theorem regular_extension_anchor {H : I → I → Prop} {K : Option I → Option I → Prop}
    (free : TwinFree H) (pull : ∀ i j, K (some i) (some j) ↔ H i j)
    (regular : ∀ i j, (∑ z, adjScore H i z) = ∑ z, adjScore H j z)
    (probes : ∀ t : I, ∃ x y, x ≠ t ∧ y ≠ t ∧ adjScore K (some x) none = adjScore K (some y) none ∧
      adjScore H x t ≠ adjScore H y t) : InternalAnchor H K oldClass := by
  classical
  have old (x y : I) : adjScore K (some x) (some y) = adjScore H x y :=
    score_profile (Prod.ext (propext (pull _ _)) (propext (pull _ _)))
  refine ⟨pull,?_,?_⟩
  · intro f i
    cases hit : f.val i with
    | some x => exact ⟨x,rfl⟩
    | none =>
      exfalso
      have inject := copy_injective free f.property
      let S := univ.image f.val
      have newPoint : none ∈ S := mem_image.mpr ⟨i,mem_univ _,hit⟩
      have cm : Sᶜ.card = 1 := by
        rw [card_compl,show S.card = Fintype.card I from (Finset.card_image_of_injective _ inject).trans card_univ,Fintype.card_option]
        omega
      obtain ⟨t,ht⟩ := card_eq_one.mp cm
      cases t with
      | none =>
        have no : none ∈ Sᶜ := by rw [ht]; simp
        exact (mem_compl.mp no) newPoint
      | some t =>
        have erase : S = univ.erase (some t) := by
          ext z
          have compl : z ∉ S ↔ z = some t := by rw [← mem_compl,ht,mem_singleton]
          simp only [mem_erase,mem_univ,and_true]
          by_cases h : z = some t
          · exact iff_of_false (compl.mpr h) (fun h' => h' h)
          · exact iff_of_true (by_contra fun bad => h (compl.mp bad)) h
        have row (x : I) : (∑ z ∈ S, adjScore K (f.val x) z) = ∑ z, adjScore H x z := by
          rw [show S = univ.image f.val by rfl,Finset.sum_image (fun _ _ _ _ h => inject h)]
          exact sum_congr rfl fun z _ => score_profile (profile_of_copy f.val f.property x z)
        have constant (x y : Option I) (hx : x ∈ S) (hy : y ∈ S) :
            (∑ z ∈ S, adjScore K x z) = ∑ z ∈ S, adjScore K y z := by
          obtain ⟨a,_,rfl⟩ := mem_image.mp hx
          obtain ⟨b,_,rfl⟩ := mem_image.mp hy
          exact (row a).trans ((regular _ _).trans (row b).symm)
        have restore (x : I) : (∑ z ∈ S, adjScore K (some x) z) + adjScore H x t =
            adjScore K (some x) none + ∑ z, adjScore H x z := by
          rw [erase,← old x t,Finset.sum_erase_add _ _ (mem_univ _),Fintype.sum_option]
          simp only [old]
        obtain ⟨x,y,xne,yne,equals,diff⟩ := probes t
        have inS (z : I) (h : z ≠ t) : some z ∈ S := by simp [erase,h]
        have db := constant _ _ (inS x xne) (inS y yne)
        have dx := restore x
        have dy := restore y
        have same := regular x y
        omega
  · intro z i h
    cases z with
    | some j =>
      apply congrArg some
      apply free
      funext t
      exact (profile_of_copy some pull j t).symm.trans (h t)
    | none =>
      obtain ⟨x,y,_,_,same,diff⟩ := probes i
      exfalso
      apply diff
      calc
        adjScore H x i = adjScore H i x := score_symm .. 
        _ = adjScore K none (some x) := (score_profile (h x)).symm
        _ = adjScore K (some x) none := score_symm ..
        _ = adjScore K (some y) none := same
        _ = adjScore K none (some y) := score_symm ..
        _ = adjScore H i y := score_profile (h y)
        _ = adjScore H y i := score_symm ..

#print axioms regular_extension_anchor

end DeckLocal.RigidCore

