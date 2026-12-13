import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCHeavyAudit.HeavyTriples

/-! A common vertex ordering which puts all three core points before almost every leaf. -/

namespace FCAsym
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open FCHeavyAudit Sunflower Finset

variable {α : Type} [DecidableEq α]

private theorem exchange_pair {G B : Family α} {p q : Finset α}
    (st : StableTest G B) (hd : Disjoint p q) (hq : q.card = 2) (hg : q ∪ p ∈ G) :
    (low B p).card ≤ 3 * (high B q).card := by
  have ed : defect B (q ∪ p) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hub,miss⟩ := mem_filter.mp hu
    exact miss (st.2 u hub _ hg)
  have h := @perturbed α _ B {p} q st.1 (by simpa using hd) (by simp)
  simpa [hq,ed,Nat.mul_comm] using h

/-- The weights are the pooled singleton low endpoints in a strict separator.
At most 48 leaves of any triple reach the weight of even one of its points. -/
theorem exists_all_core_order {n : ℕ} {G : Family (Fin n)} (hn : PoonenNonFC G) :
    ∃ l : Fin n → ℕ, (∀ x, 0 < l x) ∧ ∀ T : Finset (Fin n), T.card = 3 →
      ((leafSet G T).filter fun x => ∃ y ∈ T, l y ≤ l x).card ≤ 48 := by
  classical
  obtain ⟨t,B,m,st,neg⟩ := (poonen_nonFC_iff_strict_separator G).mp hn
  let L (c : Finset (Fin n)) := ∑ i, m i * (low (B i) c).card
  let X (c : Finset (Fin n)) := ∑ i, m i * (high (B i) c).card
  let l (x : Fin n) := L {x}
  have single (x : Fin n) : X {x} < l x := by
    have h := neg x
    simp_rw [single_row,mul_sub,Finset.sum_sub_distrib] at h
    change (∑ i, m i * _) < ∑ i, m i * _
    exact_mod_cast (sub_neg.mp h)
  have pair (p : Finset (Fin n)) (hp : p.card = 2) : X p < L p := by
    have h : (∑ x ∈ p, ∑ i, (m i : ℤ) * frequencyRow (B i) x) < 0 :=
      sum_neg (fun x _ => neg x) (card_pos.mp (by omega))
    rw [sum_comm] at h
    have eq : (∑ i, ∑ x ∈ p, (m i : ℤ) * frequencyRow (B i) x) =
        2 * ((X p : ℤ) - L p) := by
      unfold X L
      push_cast
      rw [← sum_sub_distrib,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum,pair_total (B i) hp]
      ring
    omega
  have unite (p q : Finset (Fin n)) (hd : Disjoint p q) : X (p∪q) ≤ X p + X q := by
    have h := sum_le_sum (s := univ) fun i _ =>
      Nat.mul_le_mul_left (m i) (high_union (B i) hd.symm)
    simpa [X,Nat.mul_add,sum_add_distrib] using h
  have exchange (p q : Finset (Fin n)) (hp : p.card = 2) (hq : q.card = 2)
      (hd : Disjoint p q) (hg : q ∪ p ∈ G) : X p < 3 * X q := by
    apply lt_of_lt_of_le (pair p hp)
    have h := sum_le_sum (s := univ) fun i _ =>
      Nat.mul_le_mul_left (m i) (exchange_pair (st i) hd hq hg)
    simpa only [X,L,mul_sum,Nat.mul_left_comm 3] using h
  have leaf_bound (T : Finset (Fin n)) (hT : T.card = 3) (s : Finset (Fin n))
      (hs : s ⊆ leafSet G T) : (∑ x ∈ s, l x) ≤ 7 * X T := by
    have h := sum_le_sum (s := univ) fun i _ =>
      Nat.mul_le_mul_left (m i) (leaf_low (st i) T hT s (fun x hx => (mem_filter.mp (hs hx)).2))
    dsimp only [l,L,X]
    rw [sum_comm,mul_sum]
    simpa only [mul_sum,Nat.mul_right_comm (m _),Nat.mul_left_comm 7,Nat.mul_comm _ 7] using h
  refine ⟨l,fun x => (Nat.zero_le _).trans_lt (single x),?_⟩
  intro T hT
  let D := (leafSet G T).filter fun x => ∃ y ∈ T, l y ≤ l x
  change D.card ≤ 48
  by_contra! many
  obtain ⟨s,hs,ns⟩ := exists_subset_card_eq (show 49 ≤ D.card by omega)
  obtain ⟨c,hc,least⟩ := exists_min_image T l (card_pos.mp (by omega))
  let p := T.erase c
  have hp : p.card = 2 := by simp [p,card_erase_of_mem hc,hT]
  have pc : p ∪ {c} = T := by simp [p,union_singleton,insert_erase hc]
  have upper : X T ≤ X p + X {c} := pc ▸ unite p {c} (by simp [p])
  have belongs (x : Fin n) (hx : x ∈ s) := (mem_filter.mp (hs hx)).1
  have all_leaves : s ⊆ leafSet G T := fun x hx => belongs x hx
  have upper_sum := leaf_bound T hT s all_leaves
  have lower_sum := sum_le_sum (s := s) (f := fun _ => l c) (g := l)
    (fun x hx => by
      obtain ⟨y,hy,hyx⟩ := (mem_filter.mp (hs hx)).2
      exact (least y hy).trans hyx)
  simp only [sum_const,nsmul_eq_mul,ns] at lower_sum
  have each (x : Fin n) (hx : x ∈ s) : X p < 3 * (l c + l x) := by
    obtain ⟨nx,block⟩ := (mem_filter.mp (belongs x hx)).2
    have ne : c ≠ x := fun eq => nx (eq ▸ hc)
    have apart : Disjoint p {c,x} := by
      simp [p,nx]
    have eg : {c,x} ∪ p ∈ G := by
      have eq : {c,x} ∪ p = insert x (p ∪ {c}) := by
        ext z
        simp only [mem_union,mem_insert,mem_singleton]
        tauto
      simpa [eq,pc] using block
    have h := exchange p {c,x} hp (by simp [ne]) apart eg
    have ub := unite {c} {x} (by simp [ne])
    have u : X {c,x} ≤ X {c} + X {x} := by simpa using ub
    have := single c
    have := single x
    omega
  have total := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < s.card by omega)) each
  simp only [sum_const,nsmul_eq_mul,ns,← mul_sum,sum_add_distrib] at total
  have := single c
  omega

end FCAsym
