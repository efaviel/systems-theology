import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.CasePromotion
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.HeavyLink
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCHeavyAudit.HeavyTriples

/-! The three obstructed pair links have explicit embeddings on the original
vertices. The four-petal exclusions then bound every rich-triple degree. -/

namespace FCDesign.Rooted

set_option linter.unusedSimpArgs false

open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual FCAsym Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {α : Type} [DecidableEq α]

def listEmb (v : List α) (nd : v.Nodup) : Fin v.length ↪ α :=
  ⟨v.get, fun _ _ eq => nd.get_inj_iff.mp eq⟩

omit [DecidableEq α] in
private theorem rejects {H : Family α} (v : List α) (nd : v.Nodup) (A : List ℕ)
    (off : NoMask H v.length A)
    (rows : ∀ m ∈ A, (maskSet v.length m).map (listEmb v nd) ∈ H) : False := by
  apply off (listEmb v nd)
  intro T hT
  obtain ⟨m,hm,rfl⟩ := mem_maskFamily.mp hT
  exact rows m hm

private theorem triangle {H : Family α} (u a b r : α) (nd : [u,a,b,r].Nodup)
    (off : NoMask H 4 [11,13,14])
    (h0 : {r,u,a} ∈ H) (h1 : {r,u,b} ∈ H) (h2 : {r,a,b} ∈ H) : False := by
  apply rejects [u,a,b,r] nd [11,13,14] off
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · change (maskSet 4 11).map (listEmb [u,a,b,r] nd) ∈ H
    rw [show maskSet 4 11 = {0,1,3} by decide]
    simp only [map_insert, map_singleton]
    change {u,a,r} ∈ H
    rw [show ({u,a,r} : Finset α) = {r,u,a} by ext z; simp only [mem_insert,mem_singleton]; tauto]
    exact h0
  · change (maskSet 4 13).map (listEmb [u,a,b,r] nd) ∈ H
    rw [show maskSet 4 13 = {0,2,3} by decide]
    simp only [map_insert, map_singleton]
    change {u,b,r} ∈ H
    rw [show ({u,b,r} : Finset α) = {r,u,b} by ext z; simp only [mem_insert,mem_singleton]; tauto]
    exact h1
  · change (maskSet 4 14).map (listEmb [u,a,b,r] nd) ∈ H
    rw [show maskSet 4 14 = {1,2,3} by decide]
    simp only [map_insert, map_singleton]
    change {a,b,r} ∈ H
    rw [show ({a,b,r} : Finset α) = {r,a,b} by ext z; simp only [mem_insert,mem_singleton]; tauto]
    exact h2

private theorem path {H : Family α} (u a d b r : α) (nd : [u,a,d,b,r].Nodup)
    (off : NoMask H 5 [19,25,22])
    (h0 : {r,u,a} ∈ H) (h1 : {r,u,b} ∈ H) (h2 : {r,a,d} ∈ H) : False := by
  apply rejects [u,a,d,b,r] nd [19,25,22] off
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · change (maskSet 5 19).map (listEmb [u,a,d,b,r] nd) ∈ H
    rw [show maskSet 5 19 = {0,1,4} by decide]
    simp only [map_insert, map_singleton]
    change {u,a,r} ∈ H
    rw [show ({u,a,r} : Finset α) = {r,u,a} by ext z; simp only [mem_insert,mem_singleton]; tauto]
    exact h0
  · change (maskSet 5 25).map (listEmb [u,a,d,b,r] nd) ∈ H
    rw [show maskSet 5 25 = {0,3,4} by decide]
    simp only [map_insert, map_singleton]
    change {u,b,r} ∈ H
    rw [show ({u,b,r} : Finset α) = {r,u,b} by ext z; simp only [mem_insert,mem_singleton]; tauto]
    exact h1
  · change (maskSet 5 22).map (listEmb [u,a,d,b,r] nd) ∈ H
    rw [show maskSet 5 22 = {1,2,4} by decide]
    simp only [map_insert, map_singleton]
    change {a,d,r} ∈ H
    rw [show ({a,d,r} : Finset α) = {r,a,d} by ext z; simp only [mem_insert,mem_singleton]; tauto]
    exact h2

private theorem apartEdge {H : Family α} (a u b d e r : α) (nd : [a,u,b,d,e,r].Nodup)
    (off : NoMask H 6 [35,38,56])
    (h0 : {r,u,a} ∈ H) (h1 : {r,u,b} ∈ H) (h2 : {r,d,e} ∈ H) : False := by
  apply rejects [a,u,b,d,e,r] nd [35,38,56] off
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · change (maskSet 6 35).map (listEmb [a,u,b,d,e,r] nd) ∈ H
    rw [show maskSet 6 35 = {0,1,5} by decide]
    simp only [map_insert, map_singleton]
    change {a,u,r} ∈ H
    rw [show ({a,u,r} : Finset α) = {r,u,a} by ext z; simp only [mem_insert,mem_singleton]; tauto]
    exact h0
  · change (maskSet 6 38).map (listEmb [a,u,b,d,e,r] nd) ∈ H
    rw [show maskSet 6 38 = {1,2,5} by decide]
    simp only [map_insert, map_singleton]
    change {u,b,r} ∈ H
    rw [show ({u,b,r} : Finset α) = {r,u,b} by ext z; simp only [mem_insert,mem_singleton]; tauto]
    exact h1
  · change (maskSet 6 56).map (listEmb [a,u,b,d,e,r] nd) ∈ H
    rw [show maskSet 6 56 = {3,4,5} by decide]
    simp only [map_insert, map_singleton]
    change {d,e,r} ∈ H
    rw [show ({d,e,r} : Finset α) = {r,d,e} by ext z; simp only [mem_insert,mem_singleton]; tauto]
    exact h2

theorem pair_with (p : Finset α) (hp : p.card = 2) {u : α} (hu : u ∈ p) :
    ∃ a, a ≠ u ∧ p = {u,a} := by
  obtain ⟨a,h⟩ := card_eq_one.mp (show (p.erase u).card=1 by rw [card_erase_of_mem hu,hp])
  have ha : a ∈ p.erase u := by rw [h]; exact mem_singleton_self _
  exact ⟨a,(mem_erase.mp ha).1, (insert_erase hu).symm.trans (congrArg (insert u) h)⟩

theorem link_shape {H : Family α} (tri : ∀ T ∈ H, T.card=3)
    (offT : NoMask H 4 [11,13,14]) (offP : NoMask H 5 [19,25,22])
    (offE : NoMask H 6 [35,38,56]) (r : α) :
    Apart (link H r) ∨ ∃ u, ∀ p ∈ link H r, u ∈ p := by
  classical
  by_cases dis : Apart (link H r)
  · exact Or.inl dis
  right
  unfold Apart at dis
  push Not at dis
  obtain ⟨p,hp,q,hq,pq,touch⟩ := dis
  have common : ∃ u ∈ p, u ∈ q := by
    by_contra! empty
    exact touch (disjoint_left.mpr empty)
  obtain ⟨u,up,uq⟩ := common
  have sized := uniform_link (d:=2) tri r
  obtain ⟨a,au,rfl⟩ := pair_with p (sized _ hp) up
  obtain ⟨b,bu,rfl⟩ := pair_with q (sized _ hq) uq
  have ab : a ≠ b := by rintro rfl; exact pq rfl
  obtain ⟨ri,first⟩ := mem_link.mp hp
  obtain ⟨rj,second⟩ := mem_link.mp hq
  simp only [mem_insert, mem_singleton, not_or] at ri rj
  refine ⟨u,?_⟩
  intro c hc
  by_contra miss
  obtain ⟨rk,third⟩ := mem_link.mp hc
  by_cases ac : a ∈ c
  · obtain ⟨d,da,rfl⟩ := pair_with c (sized _ hc) ac
    simp only [mem_insert,mem_singleton,not_or] at rk miss
    by_cases db : d = b
    · subst d
      exact triangle u a b r (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,
        or_false,List.nodup_nil,and_true]; grind) offT first second third
    · exact path u a d b r (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,
        or_false,List.nodup_nil,and_true]; grind) offP first second third
  by_cases bc : b ∈ c
  · obtain ⟨d,db,rfl⟩ := pair_with c (sized _ hc) bc
    simp only [mem_insert,mem_singleton,not_or] at rk miss ac
    exact path u b d a r (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,
      or_false,List.nodup_nil,and_true]; grind) offP second first third
  obtain ⟨d,e,de,rfl⟩ := card_eq_two.mp (sized _ hc)
  simp only [mem_insert, mem_singleton,not_or] at rk miss ac bc
  exact apartEdge a u b d e r (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,
    or_false,List.nodup_nil,and_true]; grind) offE first second third

theorem degree_of_shape {H : Family α} (tri : ∀ T ∈ H, T.card=3)
    (fans : FCHeavyAudit.NoFans H) (x : α)
    (shape : Apart (link H x) ∨ ∃ y, ∀ p ∈ link H x, y ∈ p) : deg H x ≤ 3 := by
  rcases shape with dis | ⟨y,star⟩
  · rw [← card_link]
    by_contra! many
    obtain ⟨P,sub,size⟩ := exists_subset_card_eq (show 4 ≤ (link H x).card by omega)
    have inlink (p : Finset α) (hp : p ∈ P) := mem_link.mp (sub hp)
    exact fans {x} P size (fun p hp => by simpa using (inlink p hp).1)
      (fun p hp q hq => dis p (sub hp) q (sub hq)) (Or.inl (by simp))
      (fun p hp => by simpa using uniform_link (d:=2) tri x p (sub hp))
      (fun p hp => by simpa using (inlink p hp).2)
  · have eq : deg (link H x) y = deg H x := by
      rw [deg,filter_true_of_mem star,card_link]
    rw [← eq,← card_link]
    by_contra! many
    obtain ⟨P,sub,size⟩ := exists_subset_card_eq (show 4 ≤ (link (link H x) y).card by omega)
    have inlink (p : Finset α) (hp : p ∈ P) := mem_link.mp (sub hp)
    have orig (p : Finset α) (hp : p ∈ P) := mem_link.mp (inlink p hp).2
    obtain ⟨p0,h0⟩ := card_pos.mp (by omega : 0<P.card)
    have hxy : x ≠ y := fun eq => (orig p0 h0).1 (eq ▸ mem_insert_self y p0)
    have small (p : Finset α) (hp : p∈P) : p.card=1 :=
      uniform_link (d:=1) (uniform_link (d:=2) tri x) y p (sub hp)
    apply fans {x,y} P size (fun p hp => by
      have hy := (inlink p hp).1
      have hx : x ∉ p := fun h => (orig p hp).1 (mem_insert_of_mem h)
      simp [hx,hy]) (fun p hp q hq hn => by
        obtain ⟨a,rfl⟩ := card_eq_one.mp (small p hp)
        obtain ⟨b,rfl⟩ := card_eq_one.mp (small q hq)
        simpa using hn) (Or.inr (by simp [hxy])) (fun p hp => by simpa [hxy] using small p hp)
      (fun p hp => by simpa using (orig p hp).2)


end FCDesign.Rooted
