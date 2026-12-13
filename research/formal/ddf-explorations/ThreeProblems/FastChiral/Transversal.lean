import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

namespace FastChiral

/-- Two decompositions into equally sized blocks admit a transversal that
meets every block on both sides exactly once. -/
theorem commonTransversal {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (f : Equiv.Perm (α × β)) :
    ∃ a b : α → β, ∀ i t, (f (i,t)).2=b (f (i,t)).1 ↔ t=a i := by
  classical
  let N (i : α) := Finset.univ.image (fun d : β => (f (i,d)).1)
  have hall (s : Finset α) : s.card ≤ (s.biUnion N).card := by
    have sub : (s ×ˢ (Finset.univ : Finset β)).map f.toEmbedding ⊆
        s.biUnion N ×ˢ (Finset.univ : Finset β) := by
      intro p hp
      obtain ⟨⟨i,t⟩,hm,rfl⟩ := Finset.mem_map.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨i,(Finset.mem_product.mp hm).1,
        Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩⟩,Finset.mem_univ _⟩
    have h := Finset.card_le_card sub
    simp only [Finset.card_map,Finset.card_product,Finset.card_univ] at h
    exact Nat.le_of_mul_le_mul_right h Fintype.card_pos
  obtain ⟨g,inj,hit⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have pre (i : α) : ∃ t : β, (f (i,t)).1=g i := by
    obtain ⟨t,_,e⟩ := Finset.mem_image.mp (hit i)
    exact ⟨t,e⟩
  choose a ha using pre
  let e := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
  let b := fun j => (f (e.symm j,a (e.symm j))).2
  have hit' (i : α) : f (i,a i)=(e i,b (e i)) := by
    apply Prod.ext
    · exact ha i
    · simp [b]
  refine ⟨a,b,fun i t => ⟨?_,?_⟩⟩
  · intro h
    let j := e.symm (f (i,t)).1
    have same : f (i,t)=f (j,a j) := by
      rw [hit']
      apply Prod.ext
      · simp [j]
      · simpa [j] using h
    have eq := f.injective same
    exact (congrArg Prod.snd eq).trans (congrArg a (congrArg Prod.fst eq).symm)
  · rintro rfl
    rw [hit']

#print axioms commonTransversal

end FastChiral
