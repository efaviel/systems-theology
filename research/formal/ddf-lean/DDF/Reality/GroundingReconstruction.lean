import DDF.Reality.GroundingIncidence

/-!
# Reconstruct a grounding order from small intersections

This is the minimum-volume bound for [k]-trades, applied to the intermediate
causes of a grounding order. See Ghorbani, Kamali, Khosrovshahi and Krotov,
*On the volumes and affine types of trades*, https://arxiv.org/abs/1810.02296.

An event is a yes/no test on a cause. Events are named, causes are anonymous.
Profiles may repeat. The last theorem only requires finite support per event.
-/

set_option autoImplicit false

namespace DDF.Reality.GroundingIncidence

open Finset
open scoped Classical
noncomputable section

variable {V W E : Type}

/-- How many members of the population support every event in T? -/
def common (p : V → E → Prop) (s : Finset V) (T : Finset E) : ℕ :=
  (s.filter fun x => ∀ e ∈ T, p x e).card

private theorem split (p : V → E → Prop) (s : Finset V) (e : E) (T : Finset E) :
    common p (s.filter fun x => p x e) T = common p s (insert e T) ∧
    common p (s.filter fun x => p x e) T + common p (s.filter fun x => ¬p x e) T =
      common p s T := by
  constructor
  · simp [common, filter_filter]
  · unfold common
    rw [filter_comm, filter_comm (fun x => ¬p x e)]
    exact card_filter_add_card_filter_not (fun x => p x e)

/-- A smaller half has size below 2^k. Its full counts determine the other
half by subtraction, one test set at a time. -/
theorem all_intersections (p : V → E → Prop) (q : W → E → Prop)
    (s : Finset V) (t : Finset W) (k : ℕ) (small : s.card < 2^k)
    (h : ∀ T : Finset E, T.card ≤ k → common p s T = common q t T) :
    ∀ T, common p s T = common q t T := by
  induction k generalizing s t with
  | zero =>
    have ht : s.card = t.card := by simpa [common] using h ∅ (by simp)
    have a : s = ∅ := card_eq_zero.mp (by omega)
    have b : t = ∅ := card_eq_zero.mp (by omega)
    simp [common, a, b]
  | succ k ih =>
    intro T
    induction T using Finset.induction_on with
    | empty => exact h _ (by simp)
    | @insert e T _ prev =>
      have yes (U : Finset E) (hu : U.card ≤ k) :
          common p (s.filter fun x => p x e) U = common q (t.filter fun x => q x e) U := by
        rw [(split p s e U).1, (split q t e U).1]
        exact h _ ((card_insert_le _ _).trans (Nat.succ_le_succ hu))
      have no (U : Finset E) (hu : U.card ≤ k) :
          common p (s.filter fun x => ¬p x e) U = common q (t.filter fun x => ¬q x e) U := by
        have a := (split p s e U).2
        rw [yes U hu, h U (by omega)] at a
        exact Nat.add_left_cancel (a.trans (split q t e U).2.symm)
      rw [← (split p s e T).1, ← (split q t e T).1]
      by_cases c : (s.filter fun x => p x e).card < 2^k
      · exact ih _ _ c yes T
      · have d : (s.filter fun x => ¬p x e).card < 2^k := by
          have ht := card_filter_add_card_filter_not (s := s) (fun x => p x e)
          rw [pow_succ] at small
          omega
        have a := (split p s e T).2
        rw [ih _ _ d no T, prev] at a
        exact Nat.add_right_cancel (a.trans (split q t e T).2.symm)

/-- Allow both required and forbidden events. -/
private theorem patterns (p : V → E → Prop) (q : W → E → Prop)
    (s : Finset V) (t : Finset W)
    (h : ∀ T, common p s T = common q t T) (B : Finset E) :
    ∀ A, common p (s.filter fun x => ∀ e ∈ B, ¬p x e) A =
      common q (t.filter fun x => ∀ e ∈ B, ¬q x e) A := by
  induction B using Finset.induction_on with
  | empty => simpa using h
  | @insert e B _ ih =>
    intro A
    let u := s.filter fun x => ∀ i ∈ B, ¬p x i
    let v := t.filter fun x => ∀ i ∈ B, ¬q x i
    have a := (split p u e A).2
    have b := (split q v e A).2
    rw [(split p u e A).1, ih, ih] at a
    rw [(split q v e A).1] at b
    simpa [u, v, filter_filter, and_comm] using Nat.add_left_cancel (a.trans b.symm)

/-- A finite set of candidates needs only finitely many tests to isolate
any one profile, even if the supply of tests is infinite. -/
theorem isolate (p : V → E → Prop) (s : Finset V) (a : E → Prop) :
    ∃ T : Finset E, ∀ x ∈ s, (∀ i ∈ T, p x i ↔ a i) → p x = a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨T,hT⟩ := ih
    by_cases h : p x = a
    · exact ⟨T, by simpa [h] using hT⟩
    · have ex : ∃ e, ¬(p x e ↔ a e) := by
        by_contra! he
        exact h (funext fun e => propext (he e))
      obtain ⟨e, he⟩ := ex
      refine ⟨insert e T, ?_⟩
      intro y hy z
      rcases mem_insert.mp hy with rfl | hy
      · exact (he (z e (mem_insert_self _ _))).elim
      · exact hT _ hy (fun i hi => z i (mem_insert_of_mem hi))

private theorem fiber_count (p : V → E → Prop) (s : Finset V) (a : E → Prop)
    (T : Finset E) (h : ∀ x ∈ s, (∀ i ∈ T, p x i ↔ a i) → p x = a) :
    (s.filter fun x => p x = a).card =
      common p (s.filter fun x => ∀ e ∈ T.filter (fun i => ¬a i), ¬p x e)
        (T.filter a) := by
  rw [common, filter_filter]
  apply congrArg Finset.card
  apply filter_congr
  intro x hxmem
  constructor
  · intro hx
    rw [hx]
    exact ⟨fun i hi => (mem_filter.mp hi).2, fun i hi => (mem_filter.mp hi).2⟩
  · rintro ⟨hn,hy⟩
    apply h x hxmem
    intro i hi
    exact ⟨fun hp => by_contra fun ha => hn i (mem_filter.mpr ⟨hi,ha⟩) hp,
      fun ha => hy i (mem_filter.mpr ⟨hi,ha⟩)⟩

/-- The empty intersection measures population size. The strict bound is
essential already at k = 2, by the star and triangle example. -/
theorem reconstruct [Fintype V] [Fintype W] (G : Incidence V E) (H : Incidence W E)
    (k : ℕ) (small : Fintype.card V < 2^k)
    (h : ∀ T : Finset E, T.card ≤ k → common G.onEdge univ T = common H.onEdge univ T) :
    SameOrder G H := by
  have all := all_intersections G.onEdge H.onEdge univ univ k (by simpa using small) h
  let eqv (a : E → Prop) : {x // G.onEdge x = a} ≃ {x // H.onEdge x = a} := by
    apply Fintype.equivOfCardEq
    obtain ⟨S, hs⟩ := isolate G.onEdge univ a
    obtain ⟨T, ht⟩ := isolate H.onEdge univ a
    rw [Fintype.card_subtype, Fintype.card_subtype, fiber_count G.onEdge univ a (S ∪ T) (fun x _ z =>
      hs x (mem_univ _) (fun i hi => z i (mem_union_left _ hi))),
      fiber_count H.onEdge univ a (S ∪ T) (fun x _ z =>
      ht x (mem_univ _) (fun i hi => z i (mem_union_right _ hi)))]
    exact patterns _ _ _ _ all _ _
  apply (recovery G H).mpr
  refine ⟨Equiv.ofFiberEquiv eqv, Equiv.refl E, ?_⟩
  intro x i
  rw [Equiv.ofFiberEquiv_map eqv]
  rfl

/-- No finite bound on the whole population is needed if every cause occurs
somewhere and each event has a finite list of supporters. An anchor event
with fewer than 2^k supporters needs intersections with at most k others. -/
theorem reconstruct_local (G : Incidence V E) (H : Incidence W E)
    (s : E → Finset V) (t : E → Finset W)
    (hs : ∀ x e, x ∈ s e ↔ G.onEdge x e) (ht : ∀ x e, x ∈ t e ↔ H.onEdge x e)
    (activeG : ∀ x, ∃ i, G.onEdge x i) (activeH : ∀ x, ∃ i, H.onEdge x i)
    (k : E → ℕ) (small : ∀ e, (s e).card < 2^(k e))
    (h : ∀ e (T : Finset E), T.card ≤ k e →
      common G.onEdge (s e) T = common H.onEdge (t e) T) :
    SameOrder G H := by
  have eqv : ∀ a : E → Prop, Nonempty ({x // G.onEdge x = a} ≃ {x // H.onEdge x = a}) := by
    intro a
    by_cases ha : ∃ i, a i
    · obtain ⟨e,he⟩ := ha
      have all := all_intersections G.onEdge H.onEdge (s e) (t e) (k e) (small e) (h e)
      obtain ⟨S, hS⟩ := isolate G.onEdge (s e) a
      obtain ⟨T, hT⟩ := isolate H.onEdge (t e) a
      let u := (s e).filter fun x => G.onEdge x = a
      let v := (t e).filter fun x => H.onEdge x = a
      have hu : ∀ x, G.onEdge x = a ↔ x ∈ u := fun x =>
        ⟨fun hx => mem_filter.mpr ⟨(hs x e).mpr (hx.symm ▸ he), hx⟩, fun hx => (mem_filter.mp hx).2⟩
      have hv : ∀ x, H.onEdge x = a ↔ x ∈ v := fun x =>
        ⟨fun hx => mem_filter.mpr ⟨(ht x e).mpr (hx.symm ▸ he), hx⟩, fun hx => (mem_filter.mp hx).2⟩
      have card : u.card = v.card := by
        rw [fiber_count G.onEdge (s e) a (S ∪ T) (fun x hx z =>
          hS x hx (fun i hi => z i (mem_union_left _ hi))),
          fiber_count H.onEdge (t e) a (S ∪ T) (fun x hx z =>
          hT x hx (fun i hi => z i (mem_union_right _ hi)))]
        exact patterns _ _ _ _ all _ _
      exact ⟨(Equiv.subtypeEquivRight hu).trans
        ((Fintype.equivOfCardEq (by simpa using card : Fintype.card ↥u = Fintype.card ↥v)).trans
          (Equiv.subtypeEquivRight hv).symm)⟩
    · have : IsEmpty {x // G.onEdge x = a} := ⟨fun x =>
        ha (x.property ▸ activeG x.val)⟩
      have : IsEmpty {x // H.onEdge x = a} := ⟨fun x =>
        ha (x.property ▸ activeH x.val)⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
  let f := fun a => Classical.choice (eqv a)
  apply (recovery G H).mpr
  refine ⟨Equiv.ofFiberEquiv f, Equiv.refl E, ?_⟩
  intro x i
  rw [Equiv.ofFiberEquiv_map f]
  rfl

end
end DDF.Reality.GroundingIncidence
