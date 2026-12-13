import FCSearch.RootReduction

/-! A second point of degree at most seven in every classified low branch. -/

namespace ThreeProblems.FCSearch.TwoLow

open ThreeProblems.FCDual ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def heavyTwins (degree : Nat) (r : List Nat) : Bool :=
  decide (degree ≤ vertexDegree (maskFamily 9 r) 7 ∧ degree ≤ vertexDegree (maskFamily 9 r) 8) &&
    r.all (fun a => a.testBit 7 == a.testBit 8)

theorem four_have_twins : Six.bases.all (heavyTwins 10) = true := by decide +kernel
theorem eighteen_have_twins : Seven.bases.all (heavyTwins 9) = true := by decide +kernel

private theorem rename_degree {n : Nat} (p : Equiv.Perm (Fin n)) (H : Blocks n) (x : Fin n) :
    vertexDegree (rename p H) (p x) = vertexDegree H x := by
  simp only [rename,vertexDegree,Finset.filter_map,Finset.card_map]
  congr 1
  ext a
  simp [Function.comp_apply,Equiv.finsetCongr_apply]

theorem two_heavy {H : Blocks 10} {x : Fin 10} {rows : List (List Nat)} {h : Nat}
    (covered : Covered (deleteVertexFamily x H) rows) (data : rows.all (heavyTwins h) = true) :
    ∃ a b : Fin 10, a ≠ x ∧ b ≠ x ∧ a ≠ b ∧ h ≤ vertexDegree H a ∧ h ≤ vertexDegree H b := by
  obtain ⟨r,mem,e,eq⟩ := covered
  have checked := List.all_eq_true.mp data r mem
  have hd := of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1
  change h ≤ vertexDegree (maskFamily 9 r) 7 ∧ h ≤ vertexDegree (maskFamily 9 r) 8 at hd
  have lower (i : Fin 9) (hi : h ≤ vertexDegree (maskFamily 9 r) i) :
      h ≤ vertexDegree H (x.succAbove (e.symm i)) := by
    have tr := rename_degree e (deleteVertexFamily x H) (e.symm i)
    rw [eq,e.apply_symm_apply] at tr
    have hd' := degree_delete_add_codegree H x (e.symm i)
    change vertexDegree (maskFamily 9 r) i = _ at tr
    omega
  refine ⟨_,_,Fin.succAbove_ne x _,Fin.succAbove_ne x _,?_,lower 7 hd.1,lower 8 hd.2⟩
  intro eq'
  have := e.symm.injective (x.succAbove_right_injective eq')
  exact (by decide : (7 : Fin 9) ≠ 8) this

theorem exists_another {H : Blocks 10} (hu : FourUniform H) (hc : H.card = 20)
    {x a b : Fin 10} {d h : Nat} (hx : vertexDegree H x = d)
    (ax : a ≠ x) (bx : b ≠ x) (ab : a ≠ b)
    (ha : h ≤ vertexDegree H a) (hb : h ≤ vertexDegree H b)
    (big : 80 < d + h + h + 56) :
    ∃ y : Fin 10, y ≠ x ∧ vertexDegree H y ≤ 7 := by
  by_contra! none
  let one := (Finset.univ : Finset (Fin 10)).erase x
  let two := one.erase a
  let s := two.erase b
  have ax' : a ∈ one := by simp [one,ax]
  have bx' : b ∈ two := by simp [two,one,bx,Ne.symm ab]
  have count : s.card = 7 := by
    simp [s,two,one,Finset.card_erase_of_mem,bx,ax,Ne.symm ab]
  have lower : (∑ _ ∈ s, 8 : Nat) ≤ ∑ i ∈ s, vertexDegree H i := by
    apply Finset.sum_le_sum
    intro i hi
    have hx' : i ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))).1
    exact none i hx'
  simp only [Finset.sum_const, smul_eq_mul, count] at lower
  have j1 := Finset.sum_erase_add Finset.univ (vertexDegree H) (Finset.mem_univ x)
  have j2 := Finset.sum_erase_add one (vertexDegree H) ax'
  have j3 := Finset.sum_erase_add two (vertexDegree H) bx'
  change (∑ i ∈ one, _) + _ = _ at j1
  change (∑ i ∈ two, _) + _ = _ at j2
  change (∑ i ∈ s, _) + _ = _ at j3
  have total := (fourUniform_degree_sum_and_min_degree H hu).1
  omega

theorem six_or_seven_has_partner {H : Blocks 10} (u : FourUniform H) (hc : H.card = 20)
    (x : Fin 10)
    (cover : (vertexDegree H x = 6 ∧ Covered (deleteVertexFamily x H) Six.bases) ∨
      (vertexDegree H x = 7 ∧ Covered (deleteVertexFamily x H) Seven.bases)) :
    ∃ y : Fin 10, y ≠ x ∧ vertexDegree H y ≤ 7 := by
  rcases cover with ⟨hd,cov⟩ | ⟨hd,cov⟩
  · obtain ⟨a,b,ax,bx,ab,ha,hb⟩ := two_heavy cov four_have_twins
    exact exists_another u hc hd ax bx ab ha hb (by decide)
  · obtain ⟨a,b,ax,bx,ab,ha,hb⟩ := two_heavy cov eighteen_have_twins
    exact exists_another u hc hd ax bx ab ha hb (by decide)

#print axioms six_or_seven_has_partner
end ThreeProblems.FCSearch.TwoLow
