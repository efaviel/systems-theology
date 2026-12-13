import DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

/-!
# Two numerical invariants for the directed four-deck problem

For each four-card take the sum of squared out-degrees in the card, then
cube this number and sum over the deck. The first score uses the full
degree profile. Neither score is assumed injective.
-/

namespace DeckFour

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

def degreeMoment (r : Fin n → Fin n → Prop) [DecidableRel r] : ℕ :=
  ((degreeProfile r).map fun d => (d.1 + 9*d.2)^4).sum

def cardMoment (r : Fin n → Fin n → Prop) [DecidableRel r] (l : Multiset (Fin n)) : ℕ :=
  ((l.map fun i => (l.countP (r i))^2).sum)^3

def deckMoment (r : Fin n → Fin n → Prop) [DecidableRel r] : ℕ :=
  (((Finset.univ : Finset (Fin n)).val.powersetCard 4).map (cardMoment r)).sum

def matrixMoment (l : List (List Bool)) : ℕ :=
  ((l.map fun xs => (xs.countP id)^2).sum)^3

theorem matrixMoment_eq (r : Fin n → Fin n → Prop) [DecidableRel r] (l : List (Fin n)) :
    matrixMoment (cardMatrix r l) = cardMoment r l := by
  simp only [matrixMoment, cardMatrix, List.map_map, List.countP_map, cardMoment,
    Multiset.map_coe, Multiset.sum_coe, Function.comp_def, id_eq]
  rfl

theorem deckMoment_eq (r : Fin n → Fin n → Prop) [DecidableRel r] :
    deckMoment r = ((eventCards n 4).map fun l : List (Fin n) => cardMoment r (l : Multiset (Fin n))).sum := by
  simp only [deckMoment, Finset.val_univ_fin, Multiset.powersetCard_coe, Multiset.map_coe,
    Multiset.sum_coe, List.map_map, Function.comp_def, eventCards]

theorem deckMoment_of_sameDeck (h : SameDeck r s 4) : deckMoment r = deckMoment s := by
  obtain ⟨f,g,hf,hg,hfg⟩ := h
  have h' := (hfg.map matrixMoment).sum_eq
  simp only [List.map_map, Function.comp_def, matrixMoment_eq,
    Multiset.coe_eq_coe.mpr (hf _), Multiset.coe_eq_coe.mpr (hg _)] at h'
  rwa [deckMoment_eq, deckMoment_eq]

theorem deckMoment_congr (e : r ≃r s) : deckMoment r = deckMoment s := by
  let u := (Finset.univ : Finset (Fin n)).val
  have he : u.map e = u := by
    have hu : (Finset.univ : Finset (Fin n)).map e.toEquiv.toEmbedding = Finset.univ := by
      ext i
      exact iff_of_true (Finset.mem_map.mpr ⟨e.symm i, Finset.mem_univ _, e.apply_symm_apply i⟩)
        (Finset.mem_univ i)
    exact congrArg Finset.val hu
  have hc (l : Multiset (Fin n)) : cardMoment s (l.map e) = cardMoment r l := by
    unfold cardMoment
    rw [Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro i _
    simp only [Function.comp_def]
    rw [Multiset.countP_map, Multiset.countP_eq_card_filter]
    exact congrArg (fun t : Multiset (Fin n) => t.card ^ 2)
      (Multiset.filter_congr (fun _ _ => e.map_rel_iff))
  change ((u.powersetCard 4).map (cardMoment r)).sum = ((u.powersetCard 4).map (cardMoment s)).sum
  conv_rhs => rw [← he, Multiset.powersetCard_map, Multiset.map_map]
  simp only [Function.comp_def, hc]

end DeckFour
