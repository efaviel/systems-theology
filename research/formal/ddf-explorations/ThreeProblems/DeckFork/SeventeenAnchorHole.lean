import DeckFork.SeventeenAnchorCells

/-! Matching anchored cells form a substitution. Once the other children are
known, the original unmarked deck recovers the last child's whole deck
through the original cutoff. -/

namespace DeckFork.SeventeenAnchor
open Finset DeckLocal.Overlaps
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

theorem population_pos {M : Type} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (a : M → Fin n) (t : Tag M) : 0 < population r a t ↔ ∃ x,signature r a x=t := by
  simp only [population,card_pos,Finset.Nonempty,mem_filter,mem_univ,true_and]

theorem size_cell {M : Type} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (a : M → Fin n) (t : Tag M) : Fintype.card (Cell r a t) = population r a t := by
  rw [Fintype.card_subtype,population]

theorem nat_size_cell {M : Type} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (a : M → Fin n) (t : Tag M) : Nat.card (Cell r a t) = population r a t := by
  rw [Nat.card_eq_fintype_card,size_cell]

private def makePort {M : Type} (r : Fin n → Fin n → Prop) [DecidableRel r] (a : M → Fin n)
    (C : Tag M → Prop) (realized : ∀ t,(∃ x,signature r a x=t) ↔ C t)
    (T : Tag M → Tag M → Bool) (cross : CrossRule r a T) :
    DeckLocal.Prime.Substitution (fun u v : Subtype C => T u.val v.val=true) r where
  port x := ⟨signature r a x,(realized _).1 ⟨x,rfl⟩⟩
  onto t := by
    obtain ⟨x,h⟩ := (realized t.val).2 t.property
    exact ⟨x,Subtype.ext h⟩
  cross := by
    intro x y ne
    have h := cross x y (fun eq => ne (Subtype.ext eq))
    exact decide_eq_true_iff.symm.trans (by rw [h])

private def portCell {M : Type} (r : Fin n → Fin n → Prop) [DecidableRel r] (a : M → Fin n)
    (C : Tag M → Prop) (realized : ∀ t,(∃ x,signature r a x=t) ↔ C t)
    (T : Tag M → Tag M → Bool) (cross : CrossRule r a T) (v : Subtype C) :
    DeckLocal.Prime.childRel (makePort r a C realized T cross) v ≃r cellRel r a v.val where
  toEquiv := Equiv.subtypeEquivRight (fun _ => Subtype.ext_iff)
  map_rel_iff' := Iff.rfl

/-- Cancellation applies even when the missing cell cannot be inspected in
one card together with the anchor. -/
theorem one_hole_iso {M : Type} [Fintype M] {a b : M → Fin n} {T : Tag M → Tag M → Bool}
    (old : CrossRule r a T) (other : CrossRule s b T) (pop : ∀ t,population r a t=population s b t)
    (missing : Tag M) (small : population r a missing ≤ k)
    (known : ∀ t, t ≠ missing → Nonempty (cellRel r a t ≃r cellRel s b t))
    (deck : SameDeck r s k) (size : k ≤ n) : Nonempty (r ≃r s) := by
  classical
  let C (t : Tag M) := ∃ x,signature r a x=t
  have rangeS (t : Tag M) : (∃ x,signature s b x=t) ↔ C t := by
    rw [← population_pos,← pop]
    exact population_pos r a t
  let P := makePort r a C (fun _ => Iff.rfl) T old
  let Q := makePort s b C rangeS T other
  let e (i : Subtype C) := portCell r a C (fun _ => Iff.rfl) T old i
  let f (i : Subtype C) := portCell s b C rangeS T other i
  have easy (i : Subtype C) (hi : i.val ≠ missing) :
      Nonempty (DeckLocal.Prime.childRel P i ≃r DeckLocal.Prime.childRel Q i) := by
    obtain ⟨g⟩ := known i.val hi
    exact ⟨(e i).trans (g.trans (f i).symm)⟩
  have child (i : Subtype C) : Nonempty (DeckLocal.Prime.childRel P i ≃r DeckLocal.Prime.childRel Q i) := by
    by_cases last : i.val = missing
    swap
    · exact easy i last
    have counts := DeckLocal.Prime.cancel_child P Q i k (fun j hj => easy j (fun eq => hj (Subtype.ext (eq.trans last.symm))))
      (fun B _ p room => DeckLocal.patternCount_eq deck size p room)
    have ps := (Nat.card_congr (e i).toEquiv).trans (nat_size_cell r a i.val)
    have qs := (Nat.card_congr (f i).toEquiv).trans (nat_size_cell s b i.val)
    rw [Nat.card_eq_fintype_card] at ps qs
    apply DeckLocal.Components.reconstruct_full counts
    · rw [ps,last]; exact small
    · exact ps.trans ((pop i.val).trans qs.symm)
  exact ⟨DeckLocal.Prime.assembleIso P Q (fun i => Classical.choice (child i))⟩

/-- A source alone supplies a signed recognizable anchor and a module
partition by signatures. Every small cell may have an arbitrary order, and
one larger cell is recovered using the original unmarked deck. -/
theorem pinned_one_large {M V : Type} [Fintype M] [Fintype V]
    (deck : SameDeck r s k) (size : k≤n) (G : Probe (M ⊕ V)) (a : M → Fin n)
    (source : Pins r G a) (markBudget : Fintype.card M + 2*Fintype.card V ≤ k)
    (budget : Fintype.card M + Fintype.card V + 2 ≤ k) {T : Tag M → Tag M → Bool}
    (cross : CrossRule r a T) (missing : Tag M) (last : population r a missing ≤ k)
    (others : ∀ t,t ≠ missing → Fintype.card M + Fintype.card V + population r a t ≤ k) :
    Nonempty (r ≃r s) := by
  obtain ⟨b,target⟩ := pin_transfer deck size G a source markBudget
  have pop := pinned_populations deck size source target (by omega)
  exact one_hole_iso cross (pinned_cross deck size source target budget cross) pop missing last
    (fun t ne => pinned_small_cell deck size source target t (pop t) (others t ne)) deck size

theorem population_bound {M : Type} [Fintype M] (r : Fin n → Fin n → Prop) [DecidableRel r]
    (a : M → Fin n) (inj : Function.Injective a) (t : Tag M) :
    population r a t ≤ 1 ∨ population r a t ≤ n - Fintype.card M := by
  classical
  have value : (univ.filter (fun x => signature r a x=t)).card = population r a t := by
    unfold population
    congr 1
    ext x
    simp
  by_cases named : ∃ i,(t i).1=true
  · obtain ⟨i,hi⟩ := named
    left
    have sub : univ.filter (fun x => signature r a x=t) ⊆ {a i} := by
      intro x hx
      have tag := congrArg Prod.fst (congrFun (mem_filter.mp hx).2 i)
      change decide (a i=x) = _ at tag
      exact mem_singleton.mpr (of_decide_eq_true (tag.trans hi)).symm
    simpa only [value,card_singleton] using card_le_card sub
  · right
    have sub : univ.filter (fun x => signature r a x=t) ⊆ (univ.image a)ᶜ := by
      intro x hx
      apply mem_compl.mpr
      rintro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      have tag := congrArg Prod.fst (congrFun (mem_filter.mp hx).2 i)
      exact named ⟨i,tag.symm.trans (decide_eq_true rfl)⟩
    simpa only [value,card_compl,card_image_of_injective _ inj,card_univ,Fintype.card_fin] using card_le_card sub

/-- On fifteen points a unique named anchor of six or seven fixes any module
partition with at most one cell larger than the number of spare card slots. -/
theorem nine_unique_one_large {d : ℕ} (six : 6≤d) (seven : d≤7)
    {r s : Fin 15 → Fin 15 → Prop} [DecidableRel r] [DecidableRel s] (deck : SameDeck r s 9)
    (H : Fin d → Fin d → Bool) (a : Fin d → Fin 15) (unique : ∀ z,IsCopy H r z ↔ z=a)
    {T : Tag (Fin d) → Tag (Fin d) → Bool} (cross : CrossRule r a T) (last : Tag (Fin d))
    (small : ∀ t,t ≠ last → population r a t ≤ 9-d) : Nonempty (r ≃r s) := by
  have bound := population_bound r a (((unique a).2 rfl).1) last
  apply pinned_one_large deck (by decide) (bareCopy H) a (unique_pins H a unique)
    (by simp; omega) (by simp; omega) cross last
  · simp only [Fintype.card_fin] at bound; omega
  · intro t ne
    have := small t ne
    simp; omega

#print axioms pinned_one_large
#print axioms nine_unique_one_large
end
end DeckFork.SeventeenAnchor
