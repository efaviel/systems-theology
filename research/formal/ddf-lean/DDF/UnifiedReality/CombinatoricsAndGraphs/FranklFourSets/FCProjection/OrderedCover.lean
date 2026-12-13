import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.EveryCore
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.Core.LightPeeling
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.FiberCounting

/-! The full singleton order gives an earlier set for each destination.
Counting ordered pairs directly permits tied weights without a tie-break. -/

namespace FCProjection

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.TripleConcentration
open FCAsym (leafSet)
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n : ℕ}

def earlier (l : Fin n → ℕ) (x : Fin n) : Finset (Fin n) :=
  univ.filter fun y => l x < l y

theorem earlier_sum (l : Fin n → ℕ) : 2*(∑ x, (earlier l x).card)+n ≤ n^2 := by
  let later := fun x : Fin n => univ.filter fun y => l y < l x
  have swap : (∑ x, (earlier l x).card) = ∑ x, (later x).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x y => l x < l y)
  have point (x : Fin n) : (earlier l x).card + (later x).card + 1 ≤ n := by
    have dis : Disjoint (earlier l x) (later x) :=
      disjoint_left.mpr fun _ h h' => lt_asymm (mem_filter.mp h).2 (mem_filter.mp h').2
    have out : x ∉ earlier l x ∪ later x := by simp [earlier,later]
    have h := card_le_univ (insert x (earlier l x ∪ later x))
    simpa only [Fintype.card_fin,card_insert_of_notMem out,card_union_of_disjoint dis] using h
  have h := sum_le_sum (s := univ) fun x _ => point x
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  rw [← swap] at h
  nlinarith only [h]

def orderedFiber (G H : Family (Fin n)) (l : Fin n → ℕ) (x : Fin n) : Family (Fin n) :=
  H.filter fun T => x ∈ leafSet G T ∧ T ⊆ earlier l x

def orderError (G H : Family (Fin n)) (l : Fin n → ℕ) : Family (Fin n) :=
  H.biUnion fun T => ((leafSet G T).filter fun x => ∃ y ∈ T, l y ≤ l x).image (fun x => insert x T)

theorem orderError_card (G H : Family (Fin n)) (l : Fin n → ℕ)
    (tri : ∀ T ∈ H, T.card=3)
    (bound : ∀ T : Finset (Fin n), T.card=3 →
      ((leafSet G T).filter fun x => ∃ y ∈ T, l y ≤ l x).card ≤ 48) :
    (orderError G H l).card ≤ H.card*48 := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _T ∈ H, 48 := sum_le_sum fun T hT => card_image_le.trans (bound T (tri T hT))
    _ = _ := by simp

theorem extra_point {G : Family (Fin n)} (hu : FourUniform G) {T g : Finset (Fin n)}
    (size : T.card=3) (inG : g ∈ G) (sub : T ⊆ g) :
    ∃ x ∈ leafSet G T, insert x T = g := by
  have one : (g \ T).card=1 := by rw [card_sdiff_of_subset sub, hu g inG, size]
  obtain ⟨x,eq⟩ := card_eq_one.mp one
  have mem : x ∈ g \ T := eq ▸ mem_singleton_self x
  have join := sdiff_union_of_subset sub
  rw [eq, singleton_union] at join
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp mem).2,join ▸ inG⟩,join⟩

theorem heavy_rich {G : Family (Fin n)} {L : ℕ} (hu : FourUniform G)
    {T : Finset (Fin n)} (ht : T ∈ heavy G L) : L+1 ≤ (leafSet G T).card := by
  obtain ⟨ts,rich⟩ := mem_heavy.mp ht
  have sub : fiber G T ⊆ (leafSet G T).image (fun x => insert x T) := by
    intro g hg
    obtain ⟨x,hx,eq⟩ := extra_point hu ts (mem_filter.mp hg).1 (mem_filter.mp hg).2
    exact mem_image.mpr ⟨x,hx,eq⟩
  exact rich.trans_le ((card_le_card sub).trans card_image_le)

theorem ordered_cover {G : Family (Fin n)} (hu : FourUniform G) (L : ℕ) (l : Fin n → ℕ) :
    G ⊆ (light G L ∪ orderError G (heavy G L) l) ∪
      univ.biUnion fun x => (orderedFiber G (heavy G L) l x).image (insert x) := by
  intro g hg
  by_cases small : g ∈ light G L
  · exact mem_union_left _ (mem_union_left _ small)
  have outside : g ∉ outside G (heavy G L) := by simpa only [outside_heavy] using small
  obtain ⟨T,hT,sub⟩ : ∃ T ∈ heavy G L, T ⊆ g := by
    by_contra! no
    exact outside (mem_outside.mpr ⟨hg,no⟩)
  obtain ⟨x,hx,rfl⟩ := extra_point hu (mem_heavy.mp hT).1 hg sub
  by_cases good : T ⊆ earlier l x
  · exact mem_union_right _ (mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr
      ⟨T,mem_filter.mpr ⟨hT,hx,good⟩,rfl⟩⟩)
  · obtain ⟨y,hy,miss⟩ := not_subset.mp good
    have cmp : l y ≤ l x := le_of_not_gt fun h => miss (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨T,hT,mem_image.mpr
      ⟨x,mem_filter.mpr ⟨hx,y,hy,cmp⟩,rfl⟩⟩))


end FCProjection
