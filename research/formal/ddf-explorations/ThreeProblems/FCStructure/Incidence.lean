import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

/-!
# The graph of pairs that meet every block

In a four-uniform family on seven points, six blocks avoiding each vertex
exclude the possibility that the graph of pairs meeting every block has no
isolated vertices.
-/

namespace ThreeProblems.FCStructure

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

abbrev V := Fin 7
abbrev Hyper := Finset (Finset V)

def avoid (H : Hyper) (v : V) := H.filter (v ∉ ·)

def partners (H : Hyper) (v : V) :=
  Finset.univ.filter fun w => w ≠ v ∧ ∀ g ∈ H, v ∈ g ∨ w ∈ g

theorem partner_symm {H : Hyper} {v w : V} :
    w ∈ partners H v ↔ v ∈ partners H w := by
  simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨h,h'⟩ <;> exact ⟨h.symm, fun g hg => (h' g hg).symm⟩

theorem not_own_partner (H : Hyper) (v : V) : v ∉ partners H v := by simp [partners]

def pool (v : V) (A : Finset V) : Hyper :=
  ((Finset.univ \ insert v A).powersetCard (4-A.card)).image (fun s => s ∪ A)

theorem avoid_in_pool {H : Hyper} (hu : ∀ g ∈ H, g.card = 4) {v : V} {A : Finset V}
    (ha : A ⊆ partners H v) : avoid H v ⊆ pool v A := by
  intro g hg
  obtain ⟨hG,hv⟩ := Finset.mem_filter.mp hg
  have hsub : A ⊆ g := fun i hi => ((Finset.mem_filter.mp (ha hi)).2.2 g hG).resolve_left hv
  refine Finset.mem_image.mpr ⟨g \ A, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
    Finset.sdiff_union_of_subset hsub⟩
  · intro j hj
    obtain ⟨hjg,hja⟩ := Finset.mem_sdiff.mp hj
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hv (h ▸ hjg), hja⟩⟩
  · rw [Finset.card_sdiff_of_subset hsub, hu g hG]

theorem rest_size {H : Hyper} {v : V} {A : Finset V} (ha : A ⊆ partners H v) :
    (Finset.univ \ insert v A).card = 7 - (A.card + 1) := by
  have hv : v ∉ A := fun h => not_own_partner H v (ha h)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_insert_of_notMem hv]
  simp [V]

theorem pool_bound {H : Hyper} {v : V} {A : Finset V} (ha : A ⊆ partners H v) :
    (pool v A).card ≤ (7 - (A.card + 1)).choose (4-A.card) := by
  unfold pool
  refine Finset.card_image_le.trans_eq ?_
  rw [Finset.card_powersetCard, rest_size ha]

theorem partners_le_two {H : Hyper} (hu : ∀ g ∈ H, g.card = 4)
    (six : ∀ v, (avoid H v).card = 6) (v : V) : (partners H v).card ≤ 2 := by
  by_contra! big
  obtain ⟨A, ha, he⟩ := Finset.exists_subset_card_eq (show 3 ≤ (partners H v).card by omega)
  have bound := (Finset.card_le_card (avoid_in_pool hu ha)).trans (pool_bound ha)
  rw [six, he] at bound
  exact (by decide : ¬ 6 ≤ (7-(3+1) : ℕ).choose (4-3)) bound

theorem partners_le_one {H : Hyper} (hu : ∀ g ∈ H, g.card = 4)
    (six : ∀ v, (avoid H v).card = 6)
    (somePartner : ∀ v, (partners H v).Nonempty) (v : V) :
    (partners H v).card ≤ 1 := by
  by_contra! big
  obtain ⟨A,ha,he⟩ := Finset.exists_subset_card_eq (show 2 ≤ (partners H v).card by omega)
  have full : avoid H v = pool v A := by
    apply Finset.eq_of_subset_of_card_le (avoid_in_pool hu ha)
    rw [six]
    have h := pool_bound ha
    rw [he] at h
    exact h
  have cover : (Finset.univ : Finset V) ⊆ A ∪ A.biUnion (partners H) := by
    intro u _
    by_cases hua : u ∈ A
    · exact Finset.mem_union_left _ hua
    obtain ⟨w,hw⟩ := somePartner u
    by_cases hwa : w ∈ A
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w,hwa,partner_symm.mp hw⟩)
    let R := (Finset.univ : Finset V) \ insert v A
    have hr : R.card = 4 := by rw [show R.card = _ from rest_size ha, he]
    have hpair : ({u,w} : Finset V).card ≤ 2 := by
      simpa using (Finset.card_insert_le u ({w} : Finset V))
    have hmany : 2 ≤ (R \ {u,w}).card := by
      have h := Finset.le_card_sdiff ({u,w} : Finset V) R
      omega
    obtain ⟨B,hB,h2⟩ := Finset.exists_subset_card_eq hmany
    have hba : B ∪ A ∈ avoid H v := by
      rw [full]
      exact Finset.mem_image.mpr ⟨B, Finset.mem_powersetCard.mpr
        ⟨hB.trans Finset.sdiff_subset, by rw [he, h2]⟩, rfl⟩
    have hut : u ∉ B := fun h => (Finset.mem_sdiff.mp (hB h)).2 (by simp)
    have hwt : w ∉ B := fun h => (Finset.mem_sdiff.mp (hB h)).2 (by simp)
    have need := (Finset.mem_filter.mp hw).2.2 (B ∪ A) (Finset.mem_filter.mp hba).1
    simp [hut, hwt, hua, hwa] at need
  have abi : (A.biUnion (partners H)).card ≤ 4 := by
    calc _ ≤ ∑ i ∈ A, (partners H i).card := Finset.card_biUnion_le
         _ ≤ ∑ _i ∈ A, 2 := Finset.sum_le_sum fun i _ => partners_le_two hu six i
         _ = 4 := by simp [he]
  have h := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ, Fintype.card_fin, he] at h
  omega

theorem partners_even (H : Hyper) : Even (∑ v, (partners H v).card) := by
  let less (v : V) := ((partners H v).filter (· < v)).card
  let more (v : V) := ((partners H v).filter (v < ·)).card
  have split (v : V) : (partners H v).card = less v + more v := by
    have eq : (partners H v).filter (fun i => ¬ i < v) = (partners H v).filter (v < ·) := by
      ext i
      by_cases hi : i = v
      · subst i
        simp [not_own_partner]
      · simp only [Finset.mem_filter]
        exact and_congr_right fun _ => ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hi),
          fun h => not_lt.mpr h.le⟩
    unfold less more
    rw [← eq, Finset.card_filter_add_card_filter_not]
  have count : ∑ v, more v = ∑ v, less v := by
    have expand (v : V) (p : V → Prop) [DecidablePred p] :
        ((partners H v).filter p).card =
          ∑ i : V, if i ∈ partners H v ∧ p i then 1 else 0 := by
      rw [← Finset.card_filter]
      congr 1
      ext i
      simp
    unfold more less
    simp_rw [expand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [partner_symm (H := H) (v := j) (w := i)]
  refine ⟨∑ v, less v, ?_⟩
  simp_rw [split]
  rw [Finset.sum_add_distrib, count]

theorem impossible_partners {H : Hyper} (hu : ∀ g ∈ H, g.card = 4)
    (h : ∀ v, (avoid H v).card = 6 ∧ (partners H v).Nonempty) : False := by
  have eq (v : V) : (partners H v).card = 1 := by
    have h1 := partners_le_one hu (fun w => (h w).1) (fun w => (h w).2) v
    have h2 := Finset.card_pos.mpr (h v).2
    omega
  obtain ⟨k,hk⟩ := partners_even H
  simp only [eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hk
  omega

end ThreeProblems.FCStructure


