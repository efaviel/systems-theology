import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.SignedFaces

/-!
# Rigidity of the signed face graph with its singleton ports fixed

Only undirected ordinary links are assumed to be preserved. A putative
reversal of an edge towards an already fixed child would land at a smaller
fixed face and contradict injectivity. The children determine the parent.
-/

namespace DeckParity

open Finset

variable {α : Type*} [LinearOrder α]

theorem Down.card {x y : Face α} (h : Down x y) :
    y.1.card + 1 = x.1.card := by
  obtain ⟨i, hi, rfl⟩ := h
  exact card_erase_add_one hi

/-- Above rank one, containing all the given children forces both support and sign. -/
theorem face_eq_of_children {x z : Face α} (hn : 1 < x.1.card)
    (h : ∀ i ∈ x.1, Down z (eraseAt x i)) : x = z := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hn
  have hcard : z.1.card = x.1.card := (h a ha).card.symm.trans (card_erase_add_one ha)
  have hs : x.1 = z.1 := by
    apply eq_of_subset_of_card_le _ hcard.le
    intro k hk
    obtain ⟨i, hi, hki⟩ : ∃ i ∈ x.1, k ≠ i := by
      by_cases hka : k = a
      · exact ⟨b, hb, hka.symm ▸ hab⟩
      · exact ⟨a, ha, hka⟩
    have hmem : k ∈ (eraseAt x i).1 := mem_erase.mpr ⟨hki, hk⟩
    obtain ⟨j, _, he⟩ := h i hi
    rw [he] at hmem
    exact (mem_erase.mp hmem).2
  obtain ⟨j, _, he⟩ := h a ha
  have haj : a = j := by
    by_contra hne
    have hmem : a ∈ (eraseAt z j).1 := mem_erase.mpr ⟨hne, hs ▸ ha⟩
    rw [← he] at hmem
    exact notMem_erase _ _ hmem
  have hbit := congrArg Prod.snd he
  change x.2 + rankBit x.1 a = z.2 + rankBit z.1 j at hbit
  rw [hs, haj] at hbit
  exact Prod.ext hs (add_right_cancel hbit)

/-- The distinguished singleton-pair link, represented by a longer path. -/
def Pair (x y : Face α) : Prop :=
  x.1.card = 1 ∧ x.1 = y.1 ∧ y.2 = x.2 + 1

omit [LinearOrder α] in
theorem Pair.symm {x y : Face α} (h : Pair x y) : Pair y x := by
  refine ⟨h.2.1 ▸ h.1, h.2.1.symm, ?_⟩
  rw [h.2.2, CharTwo.add_cancel_right]

@[simp] theorem pair_relabel (π : Equiv.Perm α) (x y : Face α) :
    Pair (relabel π x) (relabel π y) ↔ Pair x y := by
  simp only [Pair, relabel, card_image_of_injective _ π.injective,
    (image_injective π.injective).eq_iff]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hs
  rw [hs, add_right_comm x.2, add_left_inj]

variable [Fintype α] {ε δ : Bit}

omit [LinearOrder α] in
private theorem core_of_smaller {x y : Face α} (hy : y.1.Nonempty)
    (hlt : y.1.card < x.1.card) : Core ε y := by
  refine ⟨hy, fun h => ?_⟩
  rw [h] at hlt
  exact (hlt.not_ge (card_le_card (subset_univ _))).elim

/-- Fixing the singleton ports rigidifies the entire undirected ordinary core.
No assumption on the action on higher ranks is needed. -/
theorem core_rigidity (f : {x : Face α // Core ε x} → {x : Face α // Core δ x})
    (hf : Function.Injective f)
    (hlink : ∀ x y : {x : Face α // Core ε x}, Link x.val y.val → Link (f x).val (f y).val)
    (hports : ∀ x : {x : Face α // Core ε x}, x.val.1.card = 1 → (f x).val = x.val)
    (x : {x : Face α // Core ε x}) : (f x).val = x.val := by
  generalize heq : x.val.1.card = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    have hpos := card_pos.mpr x.property.1
    by_cases h₁ : x.val.1.card = 1
    · exact hports _ h₁
    have hn : 1 < x.val.1.card := by omega
    symm
    apply face_eq_of_children hn
    intro i hi
    have hlt : (eraseAt x.val i).1.card < x.val.1.card := card_erase_lt_of_mem hi
    have hne : (eraseAt x.val i).1.Nonempty := by
      apply card_pos.mp
      change 0 < (x.val.1.erase i).card
      rw [card_erase_of_mem hi]
      omega
    let y : {y : Face α // Core ε y} := ⟨eraseAt x.val i, core_of_smaller (x := x.val) hne hlt⟩
    have hy : (f y).val = y.val := ih _ (hlt.trans_eq heq) y rfl
    have h := hlink x y (.inl ⟨i, hi, rfl⟩)
    rw [hy] at h
    rcases h with h | h
    · exact h
    · have hdown := h.card
      have hylt : y.val.1.card < x.val.1.card := hlt
      have hzlt : (f x).val.1.card < x.val.1.card := by omega
      let z : {z : Face α // Core ε z} :=
        ⟨(f x).val, core_of_smaller (x := x.val) (f x).property.1 hzlt⟩
      have hz : (f z).val = z.val := ih _ (hzlt.trans_eq heq) z rfl
      have hzx : z = x := hf (Subtype.ext hz)
      have hz' : z.val.1.card < x.val.1.card := hzlt
      rw [hzx] at hz'
      exact (lt_irrefl _ hz').elim

/-- A port-preserving injection between the two different top signs cannot exist. -/
theorem no_opposite_core [Nonempty α] (ε : Bit)
    (f : {x : Face α // Core ε x} → {x : Face α // Core (ε + 1) x})
    (hf : Function.Injective f)
    (hlink : ∀ x y : {x : Face α // Core ε x}, Link x.val y.val → Link (f x).val (f y).val)
    (hports : ∀ x : {x : Face α // Core ε x}, x.val.1.card = 1 → (f x).val = x.val) : False := by
  let top : {x : Face α // Core ε x} := ⟨(univ, ε), univ_nonempty, fun _ => rfl⟩
  have h := (f top).property
  rw [core_rigidity f hf hlink hports top] at h
  have he : ε = ε + 1 := h.2 rfl
  exact one_ne_zero (add_left_cancel (he.symm.trans (add_zero ε).symm))

/-- It suffices to pin the positive port of each pair, as the distinct tails do. -/
theorem no_marked_core_swap [Nonempty α] (ε : Bit) (ht : 1 < (univ : Finset α).card)
    (f : {x : Face α // Core ε x} → {x : Face α // Core (ε + 1) x})
    (hf : Function.Injective f)
    (hlink : ∀ x y : {x : Face α // Core ε x}, Link x.val y.val → Link (f x).val (f y).val)
    (hpair : ∀ x y : {x : Face α // Core ε x}, Pair x.val y.val → Pair (f x).val (f y).val)
    (hplus : ∀ x : {x : Face α // Core ε x}, x.val.1.card = 1 → x.val.2 = 0 →
      (f x).val = x.val) : False := by
  apply no_opposite_core ε f hf hlink
  intro x hx
  have bits : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
  rcases bits x.val.2 with hzero | hone
  · exact hplus x hx hzero
  have hp : Core ε (x.val.1, 0) := by
    refine ⟨x.property.1, fun h => ?_⟩
    change x.val.1 = univ at h
    rw [h] at hx
    exact (ht.ne hx.symm).elim
  let y : {x : Face α // Core ε x} := ⟨(x.val.1, 0), hp⟩
  have hxy : Pair y.val x.val := ⟨hx, rfl, hone.trans (zero_add 1).symm⟩
  have h := hpair y x hxy
  rw [hplus y hx rfl] at h
  exact Prod.ext h.2.1.symm (h.2.2.trans hxy.2.2.symm)

end DeckParity
