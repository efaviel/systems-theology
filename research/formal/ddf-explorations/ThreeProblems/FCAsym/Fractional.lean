import FCAsym.Packing
import FCUpper.PairPrices

/-!
# Consequences of fractional packing for non-FC four-families

The packing lives on the original blocks. Capacities are indexed by triples.
The ambient-set corollary applies, for example, to partial Steiner quadruple
systems, where each triple occurs in at most one block.
-/

namespace FCAsym
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

variable {n : ℕ} {G : Family (Fin n)}

/-- Every fractional triple packing in a nonempty non-FC family uses strictly
less than half the size of the two-shadow. -/
theorem nonfc_fractional_packing (hu : FourUniform G) (hne : G.Nonempty)
    (hn : PoonenNonFC G) {w : Finset (Fin n) → ℝ} (hw : TriplePacking G w) :
    2 * (∑ g ∈ G, w g) < (pairShadow G).card := by
  obtain ⟨L,p,hL,hp,hs,hc⟩ := Sunflower.nonfc_prices hn
  exact packing_from_prices hu hne hw L p hL hp hs hc

/-- If every triple belongs to at most d blocks, the shadow carries enough
capacity for the whole family at unit cost divided by d. -/
theorem nonfc_bounded_triples (hu : FourUniform G) (hne : G.Nonempty)
    (hn : PoonenNonFC G) {d : ℕ} (hd : 0 < d)
    (bounded : ∀ t : Finset (Fin n), t.card = 3 → (G.filter (t ⊆ ·)).card ≤ d) :
    2 * G.card < d * (pairShadow G).card := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hw : TriplePacking G (fun _ => (1:ℝ)/d) := by
    refine ⟨fun _ _ => by positivity,?_⟩
    intro t ht
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ hd',one_mul]
    exact_mod_cast bounded t ht
  have h := nonfc_fractional_packing hu hne hn hw
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,← mul_div_assoc,
    div_lt_iff₀ hd',mul_comm ((pairShadow G).card : ℝ)] at h
  exact_mod_cast h

theorem nonfc_no_repeated_triples (hu : FourUniform G) (hne : G.Nonempty)
    (hn : PoonenNonFC G)
    (single : ∀ t : Finset (Fin n), t.card = 3 → (G.filter (t ⊆ ·)).card ≤ 1) :
    2 * G.card < n.choose 2 := by
  have h := nonfc_bounded_triples hu hne hn (by decide : 0 < 1) single
  rw [one_mul] at h
  have bound := pairShadow_le G
  rw [Fintype.card_fin] at bound
  exact h.trans_le bound

/-- A semantic forcing certificate on the original support, allowing any
number of additional points in the union-closed extension. -/
theorem packing_forces (hu : FourUniform G) (hne : G.Nonempty)
    {w : Finset (Fin n) → ℝ} (hw : TriplePacking G w)
    (large : ((pairShadow G).card : ℝ) ≤ 2 * ∑ g ∈ G, w g) :
    ¬ HasDeficientExtension G := by
  intro hd
  have hn := (poonen_nonFC_iff_strict_separator G).2
    ((deficient_extension_iff_strict_separator G).1 hd)
  exact (nonfc_fractional_packing hu hne hn hw).not_ge large

/-- The excess number of incidences at repeated triples. -/
def repeatedTripleExcess (G : Family (Fin n)) : ℕ :=
  ∑ t ∈ (univ : Finset (Fin n)).powersetCard 3, ((G.filter (t ⊆ ·)).card - 1)

/-- A family above the one-quarter leading coefficient must have a
proportionate number of incidences at repeated triples. -/
theorem nonfc_triple_excess (hu : FourUniform G) (hne : G.Nonempty) (hn : PoonenNonFC G) :
    2 * G.card < n.choose 2 + 2 * repeatedTripleExcess G := by
  classical
  let T := (univ : Finset (Fin n)).powersetCard 3
  let F (t : Finset (Fin n)) := G.filter (t ⊆ ·)
  have pick (t : Finset (Fin n)) : ∃ g, (F t).Nonempty → g ∈ F t := by
    by_cases h : (F t).Nonempty
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨∅,fun a => (h a).elim⟩
  choose keep hk using pick
  let D := T.biUnion fun t => (F t).erase (keep t)
  have cost : D.card ≤ repeatedTripleExcess G := by
    apply le_trans (card_biUnion_le (s := T) (t := fun t => (F t).erase (keep t)))
    apply sum_le_sum
    intro t _
    change ((F t).erase (keep t)).card ≤ (F t).card - 1
    by_cases h : (F t).Nonempty
    · rw [card_erase_of_mem (hk t h)]
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp
  let w (g : Finset (Fin n)) : ℝ := if g ∉ D then 1 else 0
  have pack : TriplePacking G w := by
    refine ⟨fun g _ => by unfold w; split <;> norm_num,?_⟩
    intro t ht
    have hT : t ∈ T := mem_powersetCard.mpr ⟨subset_univ _,ht⟩
    have left (g : Finset (Fin n)) (hg : g ∈ (F t).filter (· ∉ D)) : g = keep t := by
      obtain ⟨hg,hnD⟩ := mem_filter.mp hg
      by_contra h
      exact hnD (mem_biUnion.mpr ⟨t,hT,mem_erase.mpr ⟨h,hg⟩⟩)
    have small : ((F t).filter (· ∉ D)).card ≤ 1 := card_le_one.mpr
      fun g hg g' hg' => (left g hg).trans (left g' hg').symm
    unfold w
    rw [sum_boole]
    exact_mod_cast small
  have h := nonfc_fractional_packing hu hne hn pack
  unfold w at h
  rw [sum_boole] at h
  have h' : 2 * (G.filter (· ∉ D)).card < (pairShadow G).card := by exact_mod_cast h
  have kept := G.card_filter_add_card_filter_not (· ∈ D)
  have removed : (G.filter (· ∈ D)).card ≤ D.card :=
    card_le_card fun _ hg => (mem_filter.mp hg).2
  have bound := pairShadow_le G
  rw [Fintype.card_fin] at bound
  omega

end FCAsym

