import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.RootedDegree
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.ModelBridge

/-! A degree-three point of a rich triple family gives an actual embedded
five-point common-pair star or seven-point disjoint-petal star. -/

namespace FCDesign.Rooted

open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual FCProjection FCAsym Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option linter.unusedSimpArgs false

variable {α : Type} [DecidableEq α]

abbrev pairModel : SourceModel := ⟨5,[7,11,19]⟩

abbrev matchingModel : SourceModel := ⟨7,[7,25,97]⟩

private theorem occurs_on {H : Family α} (v : List α) (nd : v.Nodup) (A : List ℕ)
    (rows : ∀ m ∈ A, (maskSet v.length m).map (listEmb v nd) ∈ H) :
    (⟨v.length,A⟩ : SourceModel).Occurs H := by
  rw [SourceModel.occurs_iff_family]
  refine ⟨listEmb v nd,fun T hT => ?_⟩
  rw [family_eq_mask] at hT
  obtain ⟨m,hm,rfl⟩ := mem_maskFamily.mp hT
  exact rows m hm

private theorem pair_on {H : Family α} (x u a b c : α) (nd : [x,u,a,b,c].Nodup)
    (h0 : {x,u,a} ∈ H)
    (h1 : {x,u,b} ∈ H)
    (h2 : {x,u,c} ∈ H) : pairModel.Occurs H := by
  apply occurs_on [x,u,a,b,c] nd [7,11,19]
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · change (maskSet 5 7).map (listEmb [x,u,a,b,c] nd) ∈ H
    rw [show maskSet 5 7 = {0,1,2} by decide]
    simp only [map_insert,map_singleton]
    exact h0
  · change (maskSet 5 11).map (listEmb [x,u,a,b,c] nd) ∈ H
    rw [show maskSet 5 11 = {0,1,3} by decide]
    simp only [map_insert,map_singleton]
    exact h1
  · change (maskSet 5 19).map (listEmb [x,u,a,b,c] nd) ∈ H
    rw [show maskSet 5 19 = {0,1,4} by decide]
    simp only [map_insert,map_singleton]
    exact h2

private theorem match_on {H : Family α} (x a b c d e f : α) (nd : [x,a,b,c,d,e,f].Nodup)
    (h0 : {x,a,b} ∈ H)
    (h1 : {x,c,d} ∈ H)
    (h2 : {x,e,f} ∈ H) : matchingModel.Occurs H := by
  apply occurs_on [x,a,b,c,d,e,f] nd [7,25,97]
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · change (maskSet 7 7).map (listEmb [x,a,b,c,d,e,f] nd) ∈ H
    rw [show maskSet 7 7 = {0,1,2} by decide]
    simp only [map_insert,map_singleton]
    exact h0
  · change (maskSet 7 25).map (listEmb [x,a,b,c,d,e,f] nd) ∈ H
    rw [show maskSet 7 25 = {0,3,4} by decide]
    simp only [map_insert,map_singleton]
    exact h1
  · change (maskSet 7 97).map (listEmb [x,a,b,c,d,e,f] nd) ∈ H
    rw [show maskSet 7 97 = {0,5,6} by decide]
    simp only [map_insert,map_singleton]
    exact h2

theorem occurs_of_degree_three {H : Family α} (tri : ∀ T ∈ H, T.card=3) (x : α)
    (size : deg H x=3) (shape : Apart (link H x) ∨ ∃ y, ∀ p ∈ link H x, y ∈ p) :
    pairModel.Occurs (H.filter (x ∈ ·)) ∨ matchingModel.Occurs (H.filter (x ∈ ·)) := by
  classical
  obtain ⟨p,q,s,pq,ps,qs,eq⟩ := card_eq_three.mp ((card_link H x).trans size)
  have hp : p ∈ link H x := by rw [eq]; simp
  have hq : q ∈ link H x := by rw [eq]; simp
  have hs : s ∈ link H x := by rw [eq]; simp
  have sized := uniform_link (d:=2) tri x
  have row (t : Finset α) (ht : t ∈ link H x) : insert x t ∈ H.filter (x ∈ ·) :=
    mem_filter.mpr ⟨(mem_link.mp ht).2,mem_insert_self _ _⟩
  rcases shape with dis | ⟨u,star⟩
  · right
    obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp (sized _ hp)
    obtain ⟨c,d,cd,rfl⟩ := card_eq_two.mp (sized _ hq)
    obtain ⟨e,f,ef,rfl⟩ := card_eq_two.mp (sized _ hs)
    have d1 := dis _ hp _ hq pq
    have d2 := dis _ hp _ hs ps
    have d3 := dis _ hq _ hs qs
    have n1 := (mem_link.mp hp).1
    have n2 := (mem_link.mp hq).1
    have n3 := (mem_link.mp hs).1
    simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,not_or] at d1 d2 d3
    simp only [mem_insert,mem_singleton,not_or] at n1 n2 n3
    exact match_on x a b c d e f (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,
      or_false,List.nodup_nil,and_true]; grind) (row _ hp) (row _ hq) (row _ hs)
  · left
    obtain ⟨a,au,rfl⟩ := pair_with p (sized _ hp) (star _ hp)
    obtain ⟨b,bu,rfl⟩ := pair_with q (sized _ hq) (star _ hq)
    obtain ⟨c,cu,rfl⟩ := pair_with s (sized _ hs) (star _ hs)
    have ab : a ≠ b := by rintro rfl; exact pq rfl
    have ac : a ≠ c := by rintro rfl; exact ps rfl
    have bc : b ≠ c := by rintro rfl; exact qs rfl
    have n1 := (mem_link.mp hp).1
    have n2 := (mem_link.mp hq).1
    have n3 := (mem_link.mp hs).1
    simp only [mem_insert,mem_singleton,not_or] at n1 n2 n3
    exact pair_on x u a b c (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,
      or_false,List.nodup_nil,and_true]; grind) (row _ hp) (row _ hq) (row _ hs)

theorem heavy_degree_three_star [Fintype α] {G H : Family α} (nf : PoonenNonFC G)
    (tri : ∀ T ∈ H, T.card=3) (rich : ∀ T ∈ H, 235200 ≤ (leafSet G T).card)
    (x : α) (size : deg H x=3) :
    pairModel.Occurs (H.filter (x ∈ ·)) ∨ matchingModel.Occurs (H.filter (x ∈ ·)) := by
  obtain ⟨t,p,d⟩ := three_absent nf rich
  exact occurs_of_degree_three tri x size (link_shape tri t p d x)


end FCDesign.Rooted
