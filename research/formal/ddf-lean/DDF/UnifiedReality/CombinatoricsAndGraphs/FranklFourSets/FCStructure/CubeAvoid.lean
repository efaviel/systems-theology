import DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-! Counting cube sets that avoid every member of a disjoint family of triples. -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.LinkAudit

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {α : Type} [DecidableEq α]

def avoid (V : Finset α) (P : Family α) : Family α :=
  V.powerset.filter fun w => ∀ t ∈ P, ¬t ⊆ w

@[simp] theorem mem_avoid {V w : Finset α} {P : Family α} :
    w ∈ avoid V P ↔ w ⊆ V ∧ ∀ t ∈ P, ¬t ⊆ w := by simp [avoid]

private theorem split_count (V T : Finset α) (P K : Family α) (hT : T ⊆ V)
    (separate : ∀ p ∈ P, Disjoint p T) (hK : ∀ k ∈ K, k ⊆ T) :
    ((avoid V P).filter fun w => w ∩ T ∈ K).card = (avoid (V \ T) P).card*K.card := by
  rw [← card_product]
  refine card_bij' (fun w _ => (w \ T,w ∩ T)) (fun b _ => b.1 ∪ b.2) ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨ha,hk⟩ := mem_filter.mp hw
    obtain ⟨hv,hp⟩ := mem_avoid.mp ha
    exact mem_product.mpr ⟨mem_avoid.mpr ⟨sdiff_subset_sdiff_left T hv,
      fun p pp h => hp p pp (h.trans sdiff_subset)⟩, hk⟩
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hav,haP⟩ := mem_avoid.mp ha
    have hbT := hK b hb
    have haT : Disjoint a T := disjoint_left.mpr fun x hx => (mem_sdiff.mp (hav hx)).2
    apply mem_filter.mpr
    refine ⟨mem_avoid.mpr ⟨union_subset (hav.trans sdiff_subset) (hbT.trans hT),?_⟩,?_⟩
    · intro p hp h
      apply haP p hp
      intro x hx
      exact (mem_union.mp (h hx)).resolve_right fun xb =>
        disjoint_left.mp (separate p hp) hx (hbT xb)
    · have eq : (a ∪ b) ∩ T = b := by
        ext x
        simp only [mem_inter,mem_union]
        exact ⟨fun h => h.1.resolve_left fun ha => disjoint_left.mp haT ha h.2,
          fun h => ⟨Or.inr h,hbT h⟩⟩
      simpa only [eq] using hb
  · intro w _
    exact sdiff_union_inter w T
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hav,_⟩ := mem_avoid.mp ha
    have hbT := hK b hb
    have haT : Disjoint a T := disjoint_left.mpr fun x hx => (mem_sdiff.mp (hav hx)).2
    apply Prod.ext
    · change (a ∪ b) \ T = a
      ext x
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_right fun hb => h.2 (hbT hb),
        fun h => ⟨Or.inl h,disjoint_left.mp haT h⟩⟩
    · change (a ∪ b) ∩ T = b
      ext x
      simp only [mem_inter,mem_union]
      exact ⟨fun h => h.1.resolve_left fun ha => disjoint_left.mp haT ha h.2,
        fun h => ⟨Or.inr h,hbT h⟩⟩

theorem avoid_count (V : Finset α) (P : Family α)
    (triple : ∀ p ∈ P, p.card = 3) (inside : ∀ p ∈ P, p ⊆ V)
    (separate : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q) :
    (avoid V P).card * 8^P.card = 2^V.card * 7^P.card := by
  induction P using Finset.induction_on generalizing V with
  | empty =>
    have eq : avoid V ∅ = V.powerset := by ext; simp
    simp [eq]
  | @insert T P notin ih =>
    have hT := inside T (mem_insert_self _ _)
    have ct := triple T (mem_insert_self _ _)
    have dis (p) (hp : p ∈ P) : Disjoint p T :=
      separate p (mem_insert_of_mem hp) T (mem_insert_self _ _) (ne_of_mem_of_not_mem hp notin)
    have prev := ih V (fun p hp => triple p (mem_insert_of_mem hp))
      (fun p hp => inside p (mem_insert_of_mem hp))
      (fun p hp q hq => separate p (mem_insert_of_mem hp) q (mem_insert_of_mem hq))
    have all := split_count V T P T.powerset hT dis (fun _ h => mem_powerset.mp h)
    have good := split_count V T P (T.powerset.erase T) hT dis
      (fun _ h => mem_powerset.mp (mem_of_mem_erase h))
    have eqall : (avoid V P).filter (fun w => w ∩ T ∈ T.powerset) = avoid V P := by
      exact filter_eq_self.mpr (fun _ _ => mem_powerset.mpr inter_subset_right)
    have eqgood : (avoid V P).filter (fun w => w ∩ T ∈ T.powerset.erase T) =
        avoid V (insert T P) := by
      ext w
      simp only [mem_filter,mem_avoid,mem_erase,mem_powerset,inter_subset_right,and_true,
        forall_mem_insert]
      have eq : w ∩ T = T ↔ T ⊆ w := inter_eq_right
      tauto
    rw [eqall,card_powerset,ct] at all
    rw [eqgood,card_erase_of_mem (mem_powerset.mpr (Subset.refl T)),card_powerset,ct] at good
    norm_num at all good
    rw [all] at prev
    rw [card_insert_of_notMem notin,good,pow_succ,pow_succ]
    calc
      _ = ((avoid (V \ T) P).card*8*8^P.card)*7 := by ring
      _ = _ := by rw [prev]; ring

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.LinkAudit


