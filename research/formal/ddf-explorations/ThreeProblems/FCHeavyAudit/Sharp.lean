import FCHeavyAudit.Trace
import FCHeavyAudit.HeavyTriples

namespace FCHeavyAudit
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Sunflower Finset

private def pw (k : ℕ) : ℕ := if k=1 then 16 else 8
private def cw (k : ℕ) : ℕ := if k=1 then 5 else 7

set_option maxHeartbeats 2000000 in
private theorem any_trace : ∀ (c p : Finset (Fin 3)), c.card=1 ∨ c.card=2 →
    (∀ j ∈ p, j ∉ c) → c∪p=univ → ∀ B : Family (Fin 3), (∀ u∈B, ∀ v∈B, u∪v∈B) → (univ : Finset (Fin 3)) ∉ B →
    pw c.card*(low B p).card+cw c.card*(low B c).card ≤ 32 := by
  intro c p hc hp he
  have dis : p ∩ c = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr hp)
  have cls : ∀ (i j : Finset (Fin 3)), (i.card=1 ∨ i.card=2) →
      j∩i=∅ → i∪j=univ → (i={0} ∧ j={1,2}) ∨ (i={1} ∧ j={0,2}) ∨
      (i={2} ∧ j={0,1}) ∨ (i={1,2} ∧ j={0}) ∨ (i={0,2} ∧ j={1}) ∨ (i={0,1} ∧ j={2}) := by
    decide +kernel
  rcases cls c p hc dis he with hh | hh | hh | hh | hh | hh <;> obtain ⟨rfl,rfl⟩ := hh <;>
    decide +kernel

variable {α : Type} [Fintype α] [LinearOrder α]

private def pre (e : Fin 3 ↪ α) (u : Finset α) : Finset (Fin 3) := univ.filter fun x => e x ∈u

omit [Fintype α] in
private theorem map_pre (e : Fin 3 ↪ α) (u : Finset α) :
    (pre e u).map e = u ∩ univ.map e := by
  ext v
  simp only [pre,mem_map,mem_filter,mem_univ,true_and,mem_inter]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨hj,j,rfl⟩
  · rintro ⟨h,j,rfl⟩
    exact ⟨j,h,rfl⟩

omit [Fintype α] in
private theorem one_leaf_weight {G B : Family α} (st : StableTest G B)
    (c p : Finset α) (hp : Disjoint p c) (hc : c.card=1 ∨ c.card=2) (h₃ : (c∪p).card=3)
    (z : α) (hz : z ∉ c∪p) (hg : insert z (c∪p) ∈ G) :
    pw c.card*(missed B c p).card+cw c.card*(missed B p c).card ≤ 32*(high B {z}).card := by
  let E := c∪p
  let e := (E.orderEmbOfFin h₃).toEmbedding
  have allE : univ.map e=E := map_orderEmbOfFin_univ _ _
  have premap (u : Finset α) (hu : u⊆E) : (pre e u).map e=u := by
    rw [map_pre,allE,inter_eq_left.mpr hu]
  have mc := premap c (show c⊆E from subset_union_left)
  have mp := premap p (show p⊆E from subset_union_right)
  have csize : (pre e c).card=c.card := by rw [← card_map (f:=e),mc]
  have pc : Disjoint (pre e p) (pre e c) := disjoint_left.mpr fun i hi hi' =>
    disjoint_left.mp hp (mem_filter.mp hi).2 (mem_filter.mp hi').2
  have full : pre e c ∪ pre e p = univ := by
    apply Finset.map_injective e
    rw [map_union,mc,mp,allE]
  let g (u : Finset α) := insert z (u∪E)
  have valid {a b : Finset α} (ab : a∪b=E) {u : Finset α} (hm : u∈missed B a b) :
      z∉u ∧ g u ∈ high B {z} := by
    obtain ⟨hl,hn⟩ := mem_filter.mp hm
    rw [ab] at hn
    have hub := (mem_filter.mp (mem_filter.mp hl).1).1
    have hg' : g u∈B := by simpa [g,union_insert] using st.2 u hub _ hg
    have hzu : z ∉ u := fun h => hn ((insert_eq_of_mem (mem_union_left E h)) ▸ hg')
    have hz' : z ∉ u∪E := fun h => (mem_union.mp h).elim hzu hz
    exact ⟨hzu,mem_filter.mpr ⟨mem_filter.mpr ⟨hg',by simp [g]⟩,by simpa [g,sdiff_singleton_eq_erase,hz'] using hn⟩⟩
  have rev : p∪c=E := union_comm p c
  have sep (a b : Finset α) (h : a∪b=E) :
      (missed B a b).card = ∑ v ∈ high B {z}, ((missed B a b).filter fun u => g u=v).card :=
    card_eq_sum_card_fiberwise (f:=g) fun _ h' => (valid h h').2
  rw [sep c p rfl,sep p c rev,mul_sum,mul_sum,← sum_add_distrib]
  calc
    _ ≤ ∑ _v ∈ high B {z}, 32 := by
      apply sum_le_sum
      intro v hv
      by_cases ev : E⊆v
      · let o := v \ insert z E
        let F : Family (Fin 3) := univ.filter fun s => o ∪ s.map e ∈B
        have uF : UC F := by
          intro s hs t ht
          apply mem_filter.mpr
          refine ⟨mem_univ _,?_⟩
          have b := st.1 _ (mem_filter.mp hs).2 _ (mem_filter.mp ht).2
          simpa [map_union,union_assoc,union_left_comm,union_comm] using b
        have notop : (univ : Finset (Fin 3))∉F := by
          intro h
          have g' := (mem_filter.mp h).2
          rw [allE] at g'
          apply (mem_filter.mp hv).2
          have eq : o∪E=v\{z} := by
            ext x
            have hb : x ∈ E → x ∈v := fun h => ev h
            have hz' : x∈E → x≠z := fun h ex => hz (ex ▸ h)
            simp only [o,mem_union,mem_sdiff,mem_insert,mem_singleton]
            tauto
          exact eq ▸ g'
        have compare (a b : Finset α) (h : a∪b=E) :
            ((missed B a b).filter fun u => g u=v).card ≤ (low F (pre e b)).card := by
          have restore {u : Finset α} (hu : u∈missed B a b) (eq : g u=v) :
              o ∪ (pre e u).map e=u := by
            have no := (valid h hu).1
            rw [map_pre,allE]
            change (v\insert z E)∪u∩E=u
            rw [← eq]
            ext x
            have xz : x∈u → x ≠ z := fun hx ee => no (ee ▸ hx)
            simp only [g,mem_union,mem_sdiff,mem_insert,mem_inter]
            tauto
          apply card_le_card_of_injOn (pre e)
          · intro u hu
            obtain ⟨hmis,eq⟩ := mem_filter.mp hu
            obtain ⟨hl,_⟩ := mem_filter.mp hmis
            obtain ⟨h1,hn⟩ := mem_filter.mp hl
            obtain ⟨hub,hdis⟩ := mem_filter.mp h1
            have key := restore hmis eq
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, key.symm ▸ hub⟩,?_⟩,?_⟩
            · exact disjoint_left.mpr fun j hj hj' => disjoint_left.mp hdis
                (mem_filter.mp hj).2 (mem_filter.mp hj').2
            · intro bad
              have g' := (mem_filter.mp bad).2
              have hb : b⊆E := h ▸ subset_union_right
              rw [map_union,premap b hb, ← union_assoc,key] at g'
              exact hn g'
          · intro u hu w hw eq
            rw [← restore (mem_filter.mp hu).1 (mem_filter.mp hu).2,
                ← restore (mem_filter.mp hw).1 (mem_filter.mp hw).2,eq]
        have num := any_trace (pre e c) (pre e p) (by omega) (fun _ h => disjoint_left.mp pc h) full F uF notop
        rw [csize] at num
        exact (Nat.add_le_add (Nat.mul_le_mul_left _ (compare c p rfl))
          (Nat.mul_le_mul_left _ (compare p c rev))).trans num
      · have empty (a b : Finset α) : ((missed B a b).filter fun u => g u=v)=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro u hu
          apply ev
          rw [← (mem_filter.mp hu).2]
          exact subset_union_right.trans (subset_insert _ _)
        simp [empty]
    _ = _ := by simp [Nat.mul_comm]

private def D (B : Family α) (c p : Finset α) :=
  pw c.card*(missed B c p).card+cw c.card*(missed B p c).card

private theorem fine_inner {B P : Family α} {c : Finset α} (uc : UC B)
    (np : P.card=4) (hs : ∀ p ∈ P, Disjoint p c)
    (hd : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q) (hc : c.card=1 ∨ c.card=2)
    (hsize : ∀ p ∈ P, p.card = 3-c.card) :
    (∑ p ∈ P, ((high B (c∪p)).card : ℤ)) ≤ (if c.card=1 then 4*patternRow 5 2 B c P
      else 2*patternRow 7 4 B c P) + ∑ p ∈ P, (D B c p : ℤ) := by
  have left := perturbed_exact uc hs hd
  have right_aux (p : Finset α) (hp : p∈P) :
      (low B c).card ≤ (high B p).card*(2^(3-c.card)-1)+(missed B p c).card := by
    have h := @perturbed_exact α _ B {c} p uc (by simpa using (hs p hp).symm) (by simp)
    simpa [hsize p hp] using h
  have right := sum_le_sum (s:=P) right_aux
  simp [np,sum_add_distrib,← sum_mul] at right
  have one : (∑ p ∈ P, ((low B p).card : ℤ)) ≤ (high B c).card*((2^c.card-1 : ℕ) : ℤ) +
      ∑ p ∈ P, ((missed B c p).card : ℤ) := by exact_mod_cast left
  have two : 4*((low B c).card : ℤ) ≤ (∑ p ∈ P, ((high B p).card : ℤ))*
      ((2^(3-c.card)-1 : ℕ) : ℤ) + ∑ p ∈ P, ((missed B p c).card : ℤ) := by exact_mod_cast right
  have hi := sum_le_sum (s:=P) (fun p hp => high_union B (hs p hp))
  simp [np,sum_add_distrib] at hi
  have three : (∑ p ∈ P, ((high B (c∪p)).card : ℤ)) ≤ 4*(high B c).card +
      ∑ p ∈ P, ((high B p).card : ℤ) := by exact_mod_cast hi
  have small (s : Finset α) (h : s.card=1 ∨ s.card=2) :
      (∑ x ∈ s, frequencyRow B x)=s.card*(((high B s).card : ℤ)-(low B s).card) := by
    rcases h with h | h
    · obtain ⟨x,rfl⟩ := card_eq_one.mp h
      simp [single_row]
    · simpa [h] using pair_total B h
  have petals : (∑ p ∈ P, ∑ x ∈ p, frequencyRow B x) =
      ((3-c.card : ℕ) : ℤ) * ((∑ p ∈ P, ((high B p).card : ℤ))-
       ∑ p ∈ P, ((low B p).card : ℤ)) := by
    rw [mul_sub,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    have h := hsize p hp
    rw [small p (by omega),h,mul_sub]
  simp only [patternRow,small c hc,petals,D,Nat.cast_add,Nat.cast_mul,sum_add_distrib,← mul_sum]
  rcases hc with h | h <;> norm_num [h,pw,cw] at one two ⊢ <;> omega

private theorem fine_outer {G B : Family α} (st : StableTest G B)
    (c p : Finset α) (hp : Disjoint p c) (hc : c.card=1 ∨ c.card=2) (h₃ : (c∪p).card=3)
    (hdeg : 224 ≤ (FCAsym.leafSet G (c∪p)).card) :
    224*(D B c p : ℤ) ≤ 224*(high B (c∪p)).card +
      32*∑ z ∈ FCAsym.leafSet G (c∪p), frequencyRow B z := by
  let s := FCAsym.leafSet G (c∪p)
  have ok (z : α) (hz : z∈s) : z∉c∪p ∧ insert z (c∪p)∈G := (mem_filter.mp hz).2
  have costs := sum_le_sum (s:=s) (fun z hz => one_leaf_weight st c p hp hc h₃ z (ok z hz).1 (ok z hz).2)
  have num : 224*D B c p ≤ 32*∑ z ∈ s, (high B {z}).card :=
    (Nat.mul_le_mul_right _ hdeg).trans (by simpa [D,← mul_sum] using costs)
  have low_cap := leaf_low st (c∪p) h₃ s ok
  have one : 224*(D B c p : ℤ) ≤ 32*∑ z ∈ s, ((high B {z}).card : ℤ) := by exact_mod_cast num
  have two : (∑ z ∈ s, ((low B {z}).card : ℤ)) ≤ (high B (c∪p)).card*7 := by exact_mod_cast low_cap
  change _ ≤ _ + 32*∑ z ∈ s, frequencyRow B z
  simp_rw [single_row,sum_sub_distrib]
  omega

/-- Either four-petal triple pattern is Frankl-complete after lifting
each of its four triples to at least 224 distinct four-set generators. -/
theorem heavy_fan_224 {G P : Family α} {c : Finset α}
    (np : P.card=4) (hs : ∀ p ∈ P, Disjoint p c)
    (hd : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q) (hc : c.card=1 ∨ c.card=2)
    (hsize : ∀ p ∈ P, p.card = 3-c.card)
    (hdeg : ∀ p ∈ P, 224 ≤ (FCAsym.leafSet G (c∪p)).card) :
    ¬PoonenNonFC G := by
  apply certify_fan hc
  intro B st
  have i := fine_inner st.1 np hs hd hc hsize
  have o := sum_le_sum (s:=P) fun p hp => fine_outer st c p (hs p hp) hc (by
    rw [card_union_of_disjoint (hs p hp).symm,hsize p hp]
    omega) (hdeg p hp)
  simp only [sum_add_distrib,← mul_sum] at o
  rcases hc with h | h <;> norm_num [h] at i ⊢ <;> linarith

theorem no_heavy_fans_224 {G H : Family α} (nonfc : PoonenNonFC G)
    (rich : ∀ e ∈ H, 224 ≤ (FCAsym.leafSet G e).card) : NoFans H := by
  intro c P np hs hd hc hsize sub
  exact (heavy_fan_224 np hs hd hc hsize (fun p hp => rich _ (sub p hp))) nonfc

theorem heavy_degree_twelve_224 {G H : Family α} (nonfc : PoonenNonFC G)
    (ht : ∀ e ∈ H, e.card=3) (rich : ∀ e ∈ H, 224 ≤ (FCAsym.leafSet G e).card) (x : α) :
    FCAsym.deg H x ≤ 12 := degree_of_no_fans ht (no_heavy_fans_224 nonfc rich) x

/-- Every non-FC family has at most four times the ground size triples
with at least 224 extensions. -/
theorem linear_heavy_224 {G H : Family α} (nonfc : PoonenNonFC G)
    (ht : ∀ e ∈ H, e.card=3) (rich : ∀ e ∈ H, 224 ≤ (FCAsym.leafSet G e).card) :
    H.card ≤ 4*Fintype.card α :=
  linear_of_no_fans ht (no_heavy_fans_224 nonfc rich)

end FCHeavyAudit

#print axioms FCHeavyAudit.linear_heavy_224
