import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.FiberFlow

/-!
# A singleton ordering for deficient extensions

The same strictly positive vertex weights control all triple links.
A missing singleton extension determines its direction uniquely among
the leaves of a triple by union closure. A three-cube flow counts all
possible missing extensions against the singleton upper boundary.
-/

namespace FCAsym
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

variable {α : Type} [Fintype α] [DecidableEq α]

def leafSet (G : Family α) (T : Finset α) : Finset α :=
  univ.filter fun x => x ∉ T ∧ insert x T ∈ G

private theorem low_charge {G B : Family α} (st : StableTest G B) (T : Finset α) :
    (∑ x ∈ leafSet G T, (singletonLow B x).card) ≤ (topPresent B T).card := by
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun (z : Σ _ : α, Finset α) => insert z.1 z.2)
  · rintro ⟨x,u⟩ h
    obtain ⟨hx,hu⟩ := mem_sigma.mp h
    obtain ⟨hub,hxu,hmiss⟩ := mem_filter.mp hu
    have hg := (mem_filter.mp hx).2.2
    apply mem_filter.mpr
    refine ⟨mem_univ _,hmiss,?_⟩
    have h := st.2 _ hub _ hg
    simpa only [union_insert,insert_union] using h
  · rintro ⟨x,u⟩ hu ⟨y,v⟩ hv e
    obtain ⟨hub,hxu,hmiss⟩ := mem_filter.mp (mem_sigma.mp hu).2
    obtain ⟨hvb,hyv,_⟩ := mem_filter.mp (mem_sigma.mp hv).2
    change insert x u = insert y v at e
    have he : x = y := by
      by_contra hxy
      have hvx : x ∈ v := (mem_insert.mp (e ▸ mem_insert_self x u)).resolve_left hxy
      have huv : u ∪ v = insert x u := by
        apply Subset.antisymm
        · exact union_subset (subset_insert _ _) (e ▸ subset_insert y v)
        · exact insert_subset (mem_union_right _ hvx) subset_union_left
      exact hmiss (huv ▸ st.1 u hub v hvb)
    subst y
    have euv := congrArg (fun s : Finset α => s.erase x) e
    have : u = v := by simpa [hxu,hyv] using euv
    subst v
    rfl

theorem singleton_row (B : Family α) (x : α) :
    frequencyRow B x = ((singletonHigh B x).card : ℤ) - (singletonLow B x).card := by
  let A : Family α := univ.filter fun u => x ∉ u ∧ insert x u ∈ B
  let D := B.filter fun u => x ∉ u
  have up : (B.filter fun u => x ∈ u).card = A.card := by
    apply card_bij' (fun u _ => u.erase x) (fun u _ => insert x u)
    · intro u hu
      exact insert_erase (mem_filter.mp hu).2
    · intro u hu
      exact erase_insert (mem_filter.mp hu).2.1
    · intro u hu
      obtain ⟨hB,hx⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_univ _,notMem_erase _ _,by rwa [insert_erase hx]⟩
    · intro u hu
      exact mem_filter.mpr ⟨(mem_filter.mp hu).2.2,mem_insert_self _ _⟩
  have matched : A.filter (· ∈ B) = D.filter (fun u => insert x u ∈ B) := by
    ext u
    simp [A,D]
    tauto
  have high_eq : A.filter (· ∉ B) = singletonHigh B x := by
    ext u
    simp [A,singletonHigh]
    tauto
  have low_eq : D.filter (fun u => insert x u ∉ B) = singletonLow B x := by
    ext u
    simp [D,singletonLow]
    tauto
  have hA := A.card_filter_add_card_filter_not (· ∈ B)
  have hD := D.card_filter_add_card_filter_not (fun u => insert x u ∈ B)
  rw [matched, high_eq] at hA
  rw [low_eq] at hD
  have row : frequencyRow B x = ((B.filter fun u => x ∈ u).card : ℤ) - D.card := by
    change (∑ u ∈ B, if x ∈ u then (1:ℤ) else -1) = _
    unfold D
    rw [card_filter,card_filter]
    push_cast
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    by_cases hu : x ∈ u <;> simp [hu]
  rw [row,up]
  omega

/-- All triples obey a strict weighted bound with the same singleton weights. -/
theorem singleton_ordering {n : ℕ} {G : Family (Fin n)} (hn : PoonenNonFC G) :
    ∃ l : Fin n → ℕ, (∀ x, 0 < l x) ∧
      ∀ T : Finset (Fin n), T.card = 3 →
        3 * (∑ x ∈ leafSet G T, l x) < 7 * ∑ x ∈ T, l x := by
  obtain ⟨t,B,m,st,neg⟩ := (poonen_nonFC_iff_strict_separator G).mp hn
  let L (x : Fin n) := ∑ i, m i * (singletonLow (B i) x).card
  let H (x : Fin n) := ∑ i, m i * (singletonHigh (B i) x).card
  have gap (x : Fin n) : H x < L x := by
    have h := neg x
    simp_rw [singleton_row,mul_sub,Finset.sum_sub_distrib] at h
    change (∑ i, m i * _) < ∑ i, m i * _
    exact_mod_cast (sub_neg.mp h)
  refine ⟨L,fun x => (Nat.zero_le (H x)).trans_lt (gap x),?_⟩
  intro T hT
  have localSum (i : Fin t) : 3 * (∑ x ∈ leafSet G T, (singletonLow (B i) x).card) ≤
      7 * ∑ x ∈ T, (singletonHigh (B i) x).card :=
    (Nat.mul_le_mul_left 3 (low_charge (st i) T)).trans (triple_boundary _ _ hT)
  have total : 3 * (∑ x ∈ leafSet G T, L x) ≤ 7 * ∑ x ∈ T, H x := by
    unfold L H
    rw [sum_comm (s := leafSet G T),sum_comm (s := T),mul_sum,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum,← mul_sum,mul_left_comm,mul_left_comm 7]
    exact Nat.mul_le_mul_left (m i) (localSum i)
  have delta : (∑ x ∈ T, H x) < ∑ x ∈ T, L x :=
    sum_lt_sum_of_nonempty (card_pos.mp (by omega)) (fun x _ => gap x)
  omega

/-- At most six leaves can weigh at least as much as each of the three core points. -/
theorem at_most_six_heavier {G : Family α} {l : α → ℕ}
    {T : Finset α} (hT : T.card = 3)
    (h : 3 * (∑ x ∈ leafSet G T, l x) < 7 * ∑ x ∈ T, l x) :
    ((leafSet G T).filter fun x => ∀ y ∈ T, l y ≤ l x).card ≤ 6 := by
  let D := (leafSet G T).filter fun x => ∀ y ∈ T, l y ≤ l x
  obtain ⟨a,ha,mx⟩ := exists_max_image T l (card_pos.mp (by omega))
  have lower : D.card * l a ≤ ∑ x ∈ leafSet G T, l x := by
    calc
      _ = ∑ _x ∈ D, l a := by simp
      _ ≤ ∑ x ∈ D, l x := sum_le_sum fun x hx => (mem_filter.mp hx).2 a ha
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have upper : (∑ x ∈ T, l x) ≤ 3*l a := by
    simpa [hT] using sum_le_sum (s := T) (g := fun _ => l a) (fun x hx => mx x hx)
  change D.card ≤ 6
  by_contra! hc
  have hh : 7 * l a ≤ D.card * l a := Nat.mul_le_mul_right (l a) hc
  omega

end FCAsym
