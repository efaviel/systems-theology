import DeckLocal.Transfer
import DeckLocal.RigidCoreWeights

/-! Recognition and reconstruction from the single ordinary directed k-deck.
All arguments apply to finite binary relations, so in particular to strict posets. -/

namespace DeckLocal.RigidCore

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

theorem class_threshold (deck : SameDeck r s k) (hkn : k ≤ n) (d : ℕ) (small : d ≤ k) :
    d ≤ Fintype.card (Classes r) ↔ d ≤ Fintype.card (Classes s) := by
  classical
  have forward {p q : Fin n → Fin n → Prop} [DecidableRel p] [DecidableRel q]
      (h : SameDeck p q k) (known : d ≤ Fintype.card (Classes p)) :
      d ≤ Fintype.card (Classes q) := by
    obtain ⟨e,free⟩ := free_subcopy (quotientRel p) (quotient_twinFree p) d known
    let u : Fin d ↪ Fin n := e.trans (representatives p).toEmbedding
    let H := fun i j => quotientRel p (e i) (e j)
    obtain ⟨f,hf⟩ := (DeckLocal.local_transfer_iff h hkn (by simpa using small) H).mp
      ⟨u,fun _ _ => Iff.rfl⟩
    simpa using Fintype.card_le_of_injective (classOf q ∘ f) (class_copy_injective free hf)
  exact ⟨forward deck,forward (DeckLocal.sameDeck_symm deck)⟩

/-- The k-deck determines the number of two-sided twin classes up to the cutoff k. -/
theorem class_count_min (deck : SameDeck r s k) (hkn : k ≤ n) :
    min k (Fintype.card (Classes r)) = min k (Fintype.card (Classes s)) := by
  apply le_antisymm
  · apply le_min (min_le_left ..)
    exact (class_threshold deck hkn _ (min_le_left ..)).mp (min_le_right ..)
  · apply le_min (min_le_left ..)
    exact (class_threshold deck hkn _ (min_le_left ..)).mpr (min_le_right ..)

theorem quotient_of_small (deck : SameDeck r s k) (hkn : k ≤ n)
    (small : Fintype.card (Classes r) < k) : Nonempty (quotientRel r ≃r quotientRel s) := by
  classical
  have minimum := class_count_min deck hkn
  have number : Fintype.card (Classes r) = Fintype.card (Classes s) := by omega
  obtain ⟨e,he⟩ := (DeckLocal.local_transfer_iff deck hkn small.le (quotientRel r)).mp
    ⟨(representatives r).toEmbedding,fun _ _ => Iff.rfl⟩
  let f := classOf s ∘ e
  have bi : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨class_copy_injective (quotient_twinFree r) he,number⟩
  exact ⟨{ toEquiv := Equiv.ofBijective f bi, map_rel_iff' := @fun i j =>
    (quotient_pull s (e i) (e j)).trans (he i j) }⟩

/-- If the twin quotient fits with one spare card vertex and is rigid,
the ordinary k-deck determines the entire directed relation. The competitor
may have any quotient or multiplicities. -/
theorem reconstruct (deck : SameDeck r s k) (hkn : k ≤ n)
    (small : Fintype.card (Classes r) < k) (rigid : Rigid (quotientRel r)) : Nonempty (r ≃r s) := by
  obtain ⟨e⟩ := quotient_of_small deck hkn small
  let cs := e.toEquiv.symm ∘ classOf s
  have pr := fun x y => (quotient_pull r x y).symm
  have ps (x y : Fin n) : s x y ↔ quotientRel r (cs x) (cs y) :=
    (quotient_pull s x y).symm.trans e.symm.map_rel_iff.symm
  have sizes := fiber_counts deck hkn (quotient_twinFree r) rigid small
    (classOf r) cs (class_onto r) pr ps
  exact isomorphic_of_fibers (classOf r) cs pr ps sizes

theorem reconstruct_nine (deck : SameDeck r s 9) (large : 9 ≤ n)
    (size : Fintype.card (Classes r) ≤ 8) (rigid : Rigid (quotientRel r)) :
    Nonempty (r ≃r s) :=
  reconstruct deck large (by omega) rigid

#print axioms class_count_min
#print axioms quotient_of_small
#print axioms reconstruct
#print axioms reconstruct_nine

end DeckLocal.RigidCore
