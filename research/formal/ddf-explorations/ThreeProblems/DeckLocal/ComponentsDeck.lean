import DeckLocal.ComponentsReconstruct
import DeckLocal.ComponentsUnique
import DeckLocal.ComponentsClasses
import DeckLocal.CardCount

/-! Reconstruction from the raw directed deck against an arbitrary competitor. -/

namespace DeckLocal.Components

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

variable {A B : Type}

/-- When the entire host is smaller than two cards, the component size
bound includes equality. Only the source requires this condition. -/
theorem reconstruct_half [Finite A] [Finite B] {r : A → A → Prop} {s : B → B → Prop}
    {k : ℕ} (h : CountsThrough k r s) (size : Nat.card A=Nat.card B)
    (budget : Nat.card A<2*k) (bound : ∀ S : Set A, IsComponent r S → S.ncard ≤ k) :
    Nonempty (r ≃r s) := by
  classical
  by_cases small : SmallComponents r k
  · exact reconstruct_small_components h size small
  have inhabited : Nonempty A := by
    by_contra empty
    exact small (fun S conn => (empty (conn.1.map Subtype.val)).elim)
  let : Nonempty A := inhabited
  obtain ⟨S,conn,largest⟩ := exists_largest r
  have cut := largest_cut conn largest
  have le := bound S ⟨conn,cut⟩
  have eq : S.ncard=k := by
    by_contra ne
    exact small (fun U cu => (largest U cu).trans_lt (by omega))
  have sum := S.ncard_add_ncard_compl
  have less : Sᶜ.ncard<S.ncard := by omega
  obtain ⟨T,tc,⟨e⟩⟩ := majority_match h conn cut eq less
  exact reconstruct_with_common cut tc e h size (less.le.trans le)

variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

theorem counts_of_raw_deck (deck : SameDeck r s k) (cap : k ≤ n) : CountsThrough k r s :=
  fun _ _ p hp => DeckLocal.patternCount_eq deck cap p hp

/-- With no condition on the host size, components strictly smaller
than the card size force an isomorphism. -/
theorem iso_of_small_components (deck : SameDeck r s k) (cap : k ≤ n)
    (bound : ∀ S : Set (Fin n), IsComponent r S → S.ncard < k) : Nonempty (r ≃r s) :=
  reconstruct_small_components (counts_of_raw_deck deck cap) rfl (small_of_components bound)

theorem iso_of_half_components (deck : SameDeck r s k) (cap : k ≤ n) (size : n < 2*k)
    (bound : ∀ S : Set (Fin n), IsComponent r S → S.ncard ≤ k) : Nonempty (r ≃r s) :=
  reconstruct_half (counts_of_raw_deck deck cap) rfl (by simpa only [Nat.card_fin] using size) bound

/-- Fourteen- and fifteen-point interiors with no component exceeding nine
are reconstructed by their nine-deck even without the five profiles. -/
theorem nine_components (deck : SameDeck r s 9) (range : n=14 ∨ n=15)
    (bound : ∀ S : Set (Fin n), IsComponent r S → S.ncard ≤ 9) : Nonempty (r ≃r s) :=
  iso_of_half_components deck (by omega) (by omega) bound

/-- A raw deck suffices to glue back a common ordinal or parallel factor
whose complement fits on a card, regardless of the size of that factor. -/
theorem iso_with_shared_factor (deck : SameDeck r s k) (cap : k ≤ n)
    {S T : Set (Fin n)} {lr rl : Prop} (hs : matchesCut lr rl r S) (ht : matchesCut lr rl s T)
    (e : restrict r S ≃r restrict s T) (remaining : Sᶜ.ncard ≤ k) : Nonempty (r ≃r s) :=
  reconstruct_with_common hs ht e (counts_of_raw_deck deck cap) rfl remaining

/-- Removing a common factor preserves every raw directed subdeck, under
arbitrary new numberings of the remaining vertices. -/
theorem raw_after_shared_factor (deck : SameDeck r s k) (cap : k ≤ n)
    {S T : Set (Fin n)} {lr rl : Prop} (hs : matchesCut lr rl r S) (ht : matchesCut lr rl s T)
    (e : restrict r S ≃r restrict s T) {m j : ℕ} (x : Fin m ≃ ↥(Sᶜ : Set (Fin n)))
    (y : Fin m ≃ ↥(Tᶜ : Set (Fin n))) (budget : j ≤ k) :
    SameDeck (fun i l => r (x i).val (x l).val) (fun i l => s (y i).val (y l).val) j := by
  let a : (fun i l => r (x i).val (x l).val) ≃r restrict r Sᶜ := ⟨x,Iff.rfl⟩
  let b : (fun i l => s (y i).val (y l).val) ≃r restrict s Tᶜ := ⟨y,Iff.rfl⟩
  exact raw_deck_of_counts (counts_congr a.symm b.symm
    (strip_common hs ht e (counts_of_raw_deck deck cap))) budget

#print axioms nine_components
#print axioms iso_with_shared_factor
#print axioms raw_after_shared_factor

end DeckLocal.Components
