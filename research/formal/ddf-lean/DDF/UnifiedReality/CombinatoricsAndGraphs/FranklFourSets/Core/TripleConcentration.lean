import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.CliqueCenters

/-! # Concentration of four-sets at triples

A family covered by b triple stars, with at most e exceptional blocks,
has at most b L + e blocks whose every triple occurs at most L times.
For a single pair of points the genuine non-FC condition gives eight
stars and at most thirty-two exceptions.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.TripleConcentration

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open FCDesign.Centers (assigned)
open FCAsym (link mem_link)

variable {α : Type*} [DecidableEq α]

def fiber (G : Finset (Finset α)) (t : Finset α) := G.filter (t ⊆ ·)

def light (G : Finset (Finset α)) (L : ℕ) :=
  G.filter fun g => ∀ t ∈ g.powersetCard 3, (fiber G t).card ≤ L

@[simp] theorem mem_light {G : Finset (Finset α)} {L : ℕ} {g : Finset α} :
    g ∈ light G L ↔ g ∈ G ∧ ∀ t ∈ g.powersetCard 3, (fiber G t).card ≤ L := mem_filter

def outside (H T : Finset (Finset α)) :=
  H.filter fun g => ∀ t ∈ T, ¬ t ⊆ g

@[simp] theorem mem_outside {H T : Finset (Finset α)} {g : Finset α} :
    g ∈ outside H T ↔ g ∈ H ∧ ∀ t ∈ T, ¬ t ⊆ g := mem_filter

theorem fiber_light (G : Finset (Finset α)) (L : ℕ) {t : Finset α} (ht : t.card = 3) :
    (fiber (light G L) t).card ≤ L := by
  by_cases small : (fiber G t).card ≤ L
  · apply le_trans _ small
    exact card_le_card fun g hg => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hg).1).1,
      (mem_filter.mp hg).2⟩
  · have hz : fiber (light G L) t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro g hg
      obtain ⟨hg,hsub⟩ := mem_filter.mp hg
      exact small ((mem_filter.mp hg).2 t (mem_powersetCard.mpr ⟨hsub,ht⟩))
    simp [hz]

theorem cover_with_error {H T : Finset (Finset α)} {bound extra : ℕ}
    (sizes : ∀ t ∈ T, (fiber H t).card ≤ bound)
    (exceptions : (outside H T).card ≤ extra) :
    H.card ≤ T.card * bound + extra := by
  classical
  let U := T.biUnion (fiber H)
  let V := outside H T
  have sub : H ⊆ U ∪ V := by
    intro g hg
    by_cases has : ∃ t ∈ T, t ⊆ g
    · obtain ⟨t,ht,inc⟩ := has
      exact mem_union_left _ (mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hg,inc⟩⟩)
    · exact mem_union_right _ (mem_outside.mpr ⟨hg,fun t ht inc => has ⟨t,ht,inc⟩⟩)
  have hU : U.card ≤ T.card * bound := calc
     U.card ≤ ∑ t ∈ T, (fiber H t).card := card_biUnion_le
     _ ≤ ∑ _ ∈ T, bound := sum_le_sum sizes
     _ = T.card * bound := by simp
  exact (card_le_card sub).trans ((card_union_le U V).trans (Nat.add_le_add hU exceptions))

theorem light_from_cover {G T : Finset (Finset α)} {extra L : ℕ}
    (tri : ∀ t ∈ T, t.card = 3)
    (exceptions : (outside G T).card ≤ extra) :
    (light G L).card ≤ T.card * L + extra := by
  apply cover_with_error (T := T) (fun t ht => fiber_light G L (tri t ht))
  exact (card_le_card fun _ h => mem_outside.mpr
    ⟨(mem_light.mp (mem_outside.mp h).1).1,(mem_outside.mp h).2⟩).trans exceptions

private theorem contained_pair {n : ℕ} (G : Family (Fin n)) {x y : Fin n} (xy : x ≠ y) :
    G.filter (fun g => x ∈ g ∧ y ∈ g) ⊆ assigned G {(x,y)} := by
  intro g hg
  obtain ⟨hg,hx,hy⟩ := mem_filter.mp hg
  have hy' : y ∈ g.erase x := mem_erase.mpr ⟨Ne.symm xy,hy⟩
  have h₁ : g.erase x ∈ link G x := mem_link.mpr ⟨notMem_erase _ _,by rwa [insert_erase hx]⟩
  have h₂ : (g.erase x).erase y ∈ link (link G x) y :=
    mem_link.mpr ⟨notMem_erase _ _,by rwa [insert_erase hy']⟩
  exact mem_biUnion.mpr ⟨(x,y),mem_singleton_self _,mem_image.mpr
    ⟨_,h₂,by simp only [insert_erase hy',insert_erase hx]⟩⟩

theorem light_pair_bound {n : ℕ} {G : Family (Fin n)} (hu : FourUniform G)
    (hn : PoonenNonFC G) (L : ℕ) {x y : Fin n} (xy : x ≠ y) :
    ((light G L).filter fun g => x ∈ g ∧ y ∈ g).card ≤ 8*L+32 := by
  let H := (light G L).filter fun g => x ∈ g ∧ y ∈ g
  obtain ⟨T,tri,cap,off⟩ := FCDesign.CliqueCenters.pool_thirty_two hu hn {(x,y)}
  have cent : T.card ≤ 8 := by simpa using cap
  have sub : H ⊆ assigned G {(x,y)} := by
    intro g hg
    exact contained_pair G xy (mem_filter.mpr
      ⟨(mem_light.mp (mem_filter.mp hg).1).1,(mem_filter.mp hg).2⟩)
  have each (t : Finset (Fin n)) (ht : t ∈ T) : (fiber H t).card ≤ L :=
    (card_le_card fun _ h => mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩).trans (fiber_light G L (tri t ht))
  have exc : (outside H T).card ≤ 32 := by
    apply le_trans (card_le_card fun _ h => mem_filter.mpr ⟨sub (mem_outside.mp h).1,(mem_outside.mp h).2⟩)
    simpa using off
  exact (cover_with_error each exc).trans (Nat.add_le_add_right (Nat.mul_le_mul_right L cent) _)

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.TripleConcentration
