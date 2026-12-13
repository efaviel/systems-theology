import DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-!
# A prefix transposition for many-arm directed decks

A permutation chosen from a card can move the ambient vertices quite freely. It suffices
that the image card selects the same permutation. The first level with two vacant ports
gives such a rule, since each level has invariant occupancy and the gap itself is fixed.
-/

namespace DeckAlgebra

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n j t L : ℕ}

private theorem cardFacts {l : List (Fin n)} (hl : l ∈ eventCards n j) :
    l.Pairwise (· < ·) ∧ l.toFinset.card = j := by
  obtain ⟨hs, hj⟩ := List.mem_sublistsLen.mp hl
  have h := (List.pairwise_lt_finRange n).sublist hs
  exact ⟨h, (List.toFinset_card_of_nodup h.nodup).trans hj⟩

private theorem sortCard (S : Finset (Fin n)) (hS : S.card = j) :
    S.sort (· ≤ ·) ∈ eventCards n j := by
  apply List.mem_sublistsLen.mpr
  refine ⟨List.sublist_of_subperm_of_pairwise ?_ (S.pairwise_sort (· ≤ ·))
    ((List.pairwise_lt_finRange n).imp le_of_lt), by simpa using hS⟩
  exact (S.sort_nodup _).subperm (fun x _ => List.mem_finRange x)

/-- Transport a card by a permutation chosen from that card. Stability of the choice
makes the induced map injective on the finite deck. Relabeling the source card by the
pullback of the target's sorted order then matches the full directed matrices. -/
theorem sameDeck_of_stable_perms
    (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (φ : Finset (Fin n) → Equiv.Perm (Fin n))
    (hstable : ∀ S, S.card = j → φ (S.image (φ S)) = φ S)
    (hrel : ∀ S, S.card = j → ∀ x ∈ S, ∀ y ∈ S, s (φ S x) (φ S y) ↔ r x y) :
    SameDeck r s j := by
  let F := fun l : List (Fin n) => (l.toFinset.image (φ l.toFinset)).sort (· ≤ ·)
  have hF (l : List (Fin n)) : (F l).toFinset = l.toFinset.image (φ l.toFinset) :=
    Finset.sort_toFinset _ _
  have hmem : ∀ l ∈ eventCards n j, F l ∈ eventCards n j := by
    intro l hl
    apply sortCard
    rw [Finset.card_image_of_injective _ (φ _).injective, (cardFacts hl).2]
  have hinj : Set.InjOn F {l | l ∈ eventCards n j} := by
    intro l hl m hm heq
    have hl' := cardFacts hl
    have hm' := cardFacts hm
    have him := congrArg List.toFinset heq
    rw [hF, hF] at him
    have hp : φ l.toFinset = φ m.toFinset := by
      rw [← hstable _ hl'.2, him, hstable _ hm'.2]
    rw [hp] at him
    have he := Finset.image_injective (φ _).injective him
    exact hl'.1.eq_of_mem_iff hm'.1 (by simp [← List.mem_toFinset, he])
  have hnd : (eventCards n j).Nodup :=
    List.nodup_sublistsLen j (List.nodup_finRange n)
  have hnd' := (List.nodup_map_iff_inj_on hnd).mpr hinj
  have hperm : ((eventCards n j).map F).Perm (eventCards n j) := by
    apply List.perm_of_nodup_nodup_toFinset_eq hnd' hnd
    apply Finset.eq_of_subset_of_card_le
    · intro m hm
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact List.mem_toFinset.mpr (hmem l hl)
    · rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hnd',
        List.length_map]
  let f := fun l => if l ∈ eventCards n j then (F l).map (φ l.toFinset).symm else l
  refine ⟨f, id, ?_, fun _ => .refl _, ?_⟩
  · intro l
    dsimp only [f]
    split_ifs with hl
    · have hndF := (cardFacts (hmem l hl)).1.nodup
      refine (List.perm_ext_iff_of_nodup (hndF.map (φ _).symm.injective)
        (cardFacts hl).1.nodup).mpr ?_
      intro x
      simp only [List.mem_map, F, Finset.mem_sort, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        simpa using hy
      · exact fun hx => ⟨_, ⟨x, List.mem_toFinset.mpr hx, rfl⟩, Equiv.symm_apply_apply _ _⟩
    · exact .refl _
  · have hmap := hperm.map (cardMatrix s)
    rw [List.map_map] at hmap
    apply List.Perm.trans _ hmap
    apply List.Perm.of_eq
    apply List.map_congr_left
    intro l hl
    dsimp only [f, Function.comp_apply]
    rw [ite_eq_left hl]
    unfold cardMatrix
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    dsimp only [Function.comp_apply]
    rw [List.map_map]
    apply List.map_congr_left
    intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_sort _ |>.mp hx)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_sort _ |>.mp hy)
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact (decide_eq_decide.mpr (hrel _ (cardFacts hl).2 _ hu _ hv)).symm

section Levels

variable (slot : Fin L × Fin t ↪ Fin n)

private def row (S : Finset (Fin n)) (i : Fin L) : Finset (Fin t) :=
  Finset.univ.filter fun u => slot (i, u) ∈ S

private def gaps (S : Finset (Fin n)) : Finset (Fin L) :=
  Finset.univ.filter fun i => 1 < (row slot S i)ᶜ.card

private theorem gaps_nonempty (S : Finset (Fin n)) (h : S.card < (t - 1) * L) :
    (gaps slot S).Nonempty := by
  by_contra hn
  have hrow (i : Fin L) : t - 1 ≤ (row slot S i).card := by
    have hsmall : ¬ 1 < (row slot S i)ᶜ.card :=
      fun hi => hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    rw [Finset.card_compl, Fintype.card_fin] at hsmall
    omega
  apply h.not_ge
  calc
    (t - 1) * L = ∑ _ : Fin L, (t - 1) := by simp [Nat.mul_comm]
    _ ≤ ∑ i : Fin L, (row slot S i).card :=
      Finset.sum_le_sum (fun i _ => hrow i)
    _ = (Finset.univ.sigma (row slot S)).card := (Finset.card_sigma _ _).symm
    _ ≤ S.card := by
      apply Finset.card_le_card_of_injOn (fun p => slot (p.1, p.2))
      · intro p hp
        exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      · rintro ⟨i, u⟩ _ ⟨k, v⟩ _ he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (slot.injective he)
        rfl

private theorem row_image (S : Finset (Fin n)) (E : Equiv.Perm (Fin n))
    (i : Fin L) (π : Equiv.Perm (Fin t))
    (hs : ∀ u, E (slot (i, u)) = slot (i, π u)) :
    row slot (S.image E) i = (row slot S i).image π := by
  ext v
  obtain ⟨u, rfl⟩ := π.surjective v
  simp only [row, Finset.mem_filter, Finset.mem_univ, true_and, ← hs,
    Finset.mem_image, E.injective.eq_iff, π.injective.eq_iff, exists_eq_right]

variable (σ : Fin L → Fin t → Fin t → Equiv.Perm (Fin n))

/-- Select the two least absent colors at the chosen level. -/
private def atLevel (g : Fin L) (M : Finset (Fin t)) : Equiv.Perm (Fin n) :=
  if h : 1 < M.card then
    let a := M.min' (Finset.card_pos.mp (by omega))
    let b := (M.erase a).min' (Finset.one_lt_card_iff_nontrivial.mp h).erase_nonempty
    σ g a b
  else Equiv.refl _

private theorem atLevel_spec (g : Fin L) (M : Finset (Fin t)) (h : 1 < M.card) :
    ∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ atLevel σ g M = σ g a b := by
  let a := M.min' (Finset.card_pos.mp (by omega))
  have hn : (M.erase a).Nonempty := (Finset.one_lt_card_iff_nontrivial.mp h).erase_nonempty
  have hb := Finset.mem_erase.mp ((M.erase a).min'_mem hn)
  exact ⟨a, M.min'_mem _, _, hb.2, hb.1.symm, by rw [atLevel, dite_eq_left h]⟩

private def choosePerm (G : Finset (Fin L)) (A : Fin L → Finset (Fin t)) :
    Equiv.Perm (Fin n) :=
  if h : G.Nonempty then atLevel σ (G.min' h) (A (G.min' h))ᶜ else Equiv.refl _

private theorem gapSwapOnFin
    (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (hslot : ∀ g a b i u, σ g a b (slot (i, u)) =
      slot (i, if i < g then Equiv.swap a b u else u))
    (hrel : ∀ g a b, a ≠ b → ∀ x y,
      x ≠ slot (g, a) → x ≠ slot (g, b) → y ≠ slot (g, a) → y ≠ slot (g, b) →
      (s (σ g a b x) (σ g a b y) ↔ r x y))
    (hj : j < (t - 1) * L) : SameDeck r s j := by
  let φ := fun S => choosePerm σ (gaps slot S) (row slot S)
  have spec (S : Finset (Fin n)) (hS : S.card = j) :
      φ (S.image (φ S)) = φ S ∧
      ∀ x ∈ S, ∀ y ∈ S, s (φ S x) (φ S y) ↔ r x y := by
    have hG := gaps_nonempty slot S (hS.trans_lt hj)
    let g := (gaps slot S).min' hG
    have hg : 1 < (row slot S g)ᶜ.card :=
      (Finset.mem_filter.mp ((gaps slot S).min'_mem hG)).2
    obtain ⟨a, ha, b, hb, hab, he⟩ := atLevel_spec σ g _ hg
    have hφ : φ S = σ g a b := by
      dsimp only [φ, choosePerm]
      rw [dite_eq_left hG]
      exact he
    constructor
    · let π : Fin L → Equiv.Perm (Fin t) :=
        fun i => if i < g then Equiv.swap a b else Equiv.refl _
      have hrow (i : Fin L) : row slot (S.image (φ S)) i =
          (row slot S i).image (π i) := by
        apply row_image
        intro u
        rw [hφ, hslot]
        dsimp only [π]
        split <;> rfl
      have hcard (i : Fin L) :
          (row slot (S.image (φ S)) i).card = (row slot S i).card := by
        rw [hrow]
        exact Finset.card_image_of_injective _ (π i).injective
      have hG' : gaps slot (S.image (φ S)) = gaps slot S := by
        ext i
        simp only [gaps, Finset.mem_filter, Finset.card_compl, hcard]
      have hfix : row slot (S.image (φ S)) g = row slot S g := by
        simpa [π] using hrow g
      change choosePerm σ (gaps slot (S.image (φ S))) _ = choosePerm σ (gaps slot S) _
      rw [hG', choosePerm, choosePerm, dite_eq_left hG, dite_eq_left hG]
      exact congrArg (fun M : Finset (Fin t) => atLevel σ g Mᶜ) hfix
    · simp only [Finset.mem_compl, row, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rw [hφ]
      intro x hx y hy
      exact hrel g a b hab x y (fun h => ha (h ▸ hx)) (fun h => hb (h ▸ hx))
        (fun h => ha (h ▸ hy)) (fun h => hb (h ▸ hy))
  exact sameDeck_of_stable_perms r s φ (fun S hS => (spec S hS).1) (fun S hS => (spec S hS).2)

end Levels

section AbstractCarrier

variable {α : Type*} (e : α ≃ Fin n) (slot : Fin L × Fin t ↪ α)
  (σ : Fin L → Fin t → Fin t → Equiv.Perm α)
  (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
  (hslot : ∀ g a b i u, σ g a b (slot (i, u)) =
    slot (i, if i < g then Equiv.swap a b u else u))
  (hrel : ∀ g a b, a ≠ b → ∀ x y,
    x ≠ slot (g, a) → x ≠ slot (g, b) → y ≠ slot (g, a) → y ≠ slot (g, b) →
    (s (e (σ g a b x)) (e (σ g a b y)) ↔ r (e x) (e y)))

include hslot hrel

/-- The grid of arm vertices may be a proper subset of the carrier. At level `g` a
prefix transposition needs to preserve the directed relation only away from its two
vacant slots. Its action on vertices outside the grid is otherwise unrestricted. -/
theorem sameDeck_of_gapSwap (hj : j < (t - 1) * L) : SameDeck r s j := by
  refine gapSwapOnFin (slot.trans e.toEmbedding)
    (fun g a b => (e.symm.trans (σ g a b)).trans e) r s ?_ ?_ hj
  · intro g a b i u
    simp [hslot]
  · intro g a b hab x y hxa hxb hya hyb
    obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v, rfl⟩ := e.surjective y
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply] using
      hrel g a b hab u v (fun h => hxa (congrArg e h)) (fun h => hxb (congrArg e h))
        (fun h => hya (congrArg e h)) (fun h => hyb (congrArg e h))

/-- Simultaneous agreement of every directed deck up to a given order. -/
theorem sameDeck_of_gapSwap_all {k : ℕ} (hk : k < (t - 1) * L) :
    ∀ j ≤ k, SameDeck r s j :=
  fun _ hj => sameDeck_of_gapSwap e slot σ r s hslot hrel (hj.trans_lt hk)

end AbstractCarrier

end DeckAlgebra
