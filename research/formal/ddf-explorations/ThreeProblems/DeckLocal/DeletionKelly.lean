import DeckLocal.DeletionBounds

/-! Double counting every occurrence of an induced type in all its larger
cards gives the full directed subdeck, including its multiplicities. -/

namespace DeckLocal.Deletion

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem induced_subtype {α : Type} (r : α → α → Prop) (S : Finset α) (j : ℕ) :
    induced (restrict r S) univ j = induced r S j := by
  let e : S ↪ α := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : univ.map e = S := by
    ext x
    constructor
    · intro h
      obtain ⟨y,_,rfl⟩ := mem_map.mp h
      exact y.property
    · exact fun h => mem_map.mpr ⟨⟨x,h⟩,mem_univ _,rfl⟩
  exact (induced_map (restrict r S) r e (fun _ _ => Iff.rfl) univ j).symm.trans
    (congrArg (fun U => induced r U j) eq)

private theorem occurrences {α : Type} (r : α → α → Prop) (S : Finset α)
    (j : ℕ) (p : Shape) [DecidableEq Shape] :
    (induced r S j).count p = ((S.powersetCard j).filter (fun t => p = shape (restrict r t))).card := by
  rw [induced,Multiset.count_map]
  rfl

/-- The multiplicity across all k-cards is the original multiplicity times
the number of extensions of any one j-card. -/
theorem inclusion_count {α : Type} (r : α → α → Prop) (S : Finset α)
    {j k : ℕ} (hj : j ≤ k) (p : Shape) [DecidableEq Shape] :
    ∑ U ∈ S.powersetCard k, (induced r U j).count p =
      (induced r S j).count p * (S.card-j).choose (k-j) := by
  classical
  let V := (S.powersetCard j).filter fun t => p = shape (restrict r t)
  have single (U : Finset α) (hU : U ∈ S.powersetCard k) :
      (induced r U j).count p = (V.filter fun t => t ⊆ U).card := by
    rw [occurrences]
    congr 1
    ext t
    simp only [V,mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨sub,eq⟩,type⟩
      exact ⟨⟨⟨sub.trans (mem_powersetCard.mp hU).1,eq⟩,type⟩,sub⟩
    · rintro ⟨⟨⟨_,eq⟩,type⟩,sub⟩
      exact ⟨⟨sub,eq⟩,type⟩
  rw [sum_congr rfl single]
  simp only [card_filter]
  rw [sum_comm]
  have many (t : Finset α) (ht : t ∈ V) :
      (∑ U ∈ S.powersetCard k, if t ⊆ U then 1 else 0) = (S.card-j).choose (k-j) := by
    obtain ⟨sub,card⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
    rw [← card_filter,card_filter_powersetCard_subset t S k sub (card ▸ hj),card]
  rw [sum_congr rfl many,sum_const,nsmul_eq_mul,occurrences]
  simp [V]

theorem induced_mono {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    {S : Finset α} {T : Finset β} {j k : ℕ} (h : induced r S k = induced s T k)
    (size : S.card = T.card) (hk : k ≤ S.card) (hj : j ≤ k) :
    induced r S j = induced s T j := by
  classical
  obtain ⟨E,hE⟩ := matching h
  apply Multiset.ext.mpr
  intro p
  have eq : (∑ U ∈ S.powersetCard k, (induced r U j).count p) =
      ∑ V ∈ T.powersetCard k, (induced s V j).count p := by
    rw [← sum_coe_sort (S.powersetCard k) (fun U => (induced r U j).count p),
      ← sum_coe_sort (T.powersetCard k) (fun U => (induced s U j).count p)]
    apply Fintype.sum_equiv E
    intro U
    obtain ⟨iso⟩ := hE U
    rw [← induced_subtype r U.val,← induced_subtype s (E U).val,induced_iso iso]
  rw [inclusion_count r S hj,inclusion_count s T hj,size] at eq
  have pos : 0 < (T.card-j).choose (k-j) := Nat.choose_pos (by omega)
  exact Nat.eq_of_mul_eq_mul_right pos eq

/-- A single Wave 14 k-deck determines the complete directed j-deck for
every j ≤ k, provided at least one k-card can exist. -/
theorem sameDeck_mono {n k j : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (h : SameDeck r s k) (hk : k ≤ n) (hj : j ≤ k) :
    SameDeck r s j :=
  sameDeck_of_induced (induced_mono (induced_of_sameDeck h) rfl (by simpa using hk) hj)

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants in
theorem single_deck_addBounds_iff {m k : ℕ} (R S : Fin m → Fin m → Prop)
    [DecidableRel R] [DecidableRel S] (hk : k ≤ m) :
    SameDeck (addBoundsRel R) (addBoundsRel S) k ↔ SameDeck R S k := by
  constructor
  · intro h
    exact (sameDeck_addBounds_iff R S k).mp (fun _ hj => sameDeck_mono h (by omega) hj) k (le_refl _)
  · intro h
    exact (sameDeck_addBounds_iff R S k).mpr (fun _ hj => sameDeck_mono h hk hj) k (le_refl _)

#print axioms inclusion_count
#print axioms sameDeck_mono
#print axioms single_deck_addBounds_iff

end DeckLocal.Deletion
