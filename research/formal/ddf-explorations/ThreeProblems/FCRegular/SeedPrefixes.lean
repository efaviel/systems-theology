import FCRegular.SeedHash

/-! Degree and codegree pruning for partial minimum-degree augmentations. -/

namespace ThreeProblems.FCRegular.Seed

open ThreeProblems.FCSearch ThreeProblems.FCSearch.Augment
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

private theorem old_mem (b : Finset (Fin 8)) (v : Fin 8) : v.castSucc ∈ oldBlock b ↔ v∈b := by
  change Fin.castSuccEmb v ∈ b.map Fin.castSuccEmb ↔ v∈b
  rw [Finset.mem_map']

private theorem new_mem (b : Finset (Fin 8)) (v : Fin 8) : v.castSucc ∈ markedBlock b ↔ v∈b := by
  simp only [markedBlock,Finset.mem_insert,Fin.castSucc_ne_last,false_or,old_mem]

private theorem restore_sum (B T : Blocks 8) (f : Finset (Fin 9) → ℕ) :
    ∑ a ∈ restore B T,f a = (∑ b ∈ B,f (oldBlock b)) + ∑ t ∈ T,f (markedBlock t) := by
  have no (b : Finset (Fin 8)) : Fin.last 8 ∉ oldBlock b := by
    intro h
    obtain ⟨x,_,hx⟩ := Finset.mem_map.mp h
    exact Fin.castSucc_ne_last x hx
  have disj : Disjoint (B.image oldBlock) (T.image markedBlock) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t,_,eq⟩ := Finset.mem_image.mp hb
    exact no b (eq ▸ (by simp [markedBlock] : Fin.last 8 ∈ markedBlock t))
  have oi : Function.Injective (@oldBlock 8) := by
    intro a b h
    exact Finset.map_injective _ h
  have mi : Function.Injective (@markedBlock 8) := by
    intro a b h
    ext v
    have eq := congrArg (fun s : Finset (Fin 9) => v.castSucc ∈ s) h
    simpa only [new_mem] using Iff.of_eq eq
  rw [restore,Finset.sum_union disj,Finset.sum_image oi.injOn,Finset.sum_image mi.injOn]

theorem restore_old_degree (B T : Blocks 8) (v : Fin 8) :
    vertexDegree (restore B T) v.castSucc = vertexDegree B v + vertexDegree T v := by
  simp only [vertexDegree,Finset.card_filter,restore_sum,old_mem,new_mem]

theorem restore_new_pair (B T : Blocks 8) (v : Fin 8) :
    codegree (restore B T) (Fin.last 8) v.castSucc = vertexDegree T v := by
  have no (b : Finset (Fin 8)) : Fin.last 8 ∉ oldBlock b := by
    intro h
    obtain ⟨x,_,hx⟩ := Finset.mem_map.mp h
    exact Fin.castSucc_ne_last x hx
  have yes (b : Finset (Fin 8)) : Fin.last 8 ∈ markedBlock b := Finset.mem_insert_self _ _
  simp only [codegree,vertexDegree,Finset.filter_filter,Finset.card_filter,restore_sum]
  simp only [no,yes,old_mem,new_mem]
  simp

private theorem remainder_degree {P T : Blocks 8} (sub : P ⊆ T) (v : Fin 8) :
    vertexDegree (T\P) v + vertexDegree P v = vertexDegree T v := by
  have inc : P.filter (v ∈ ·) ⊆ T.filter (v ∈ ·) := Finset.filter_subset_filter _ sub
  have eq : (T\P).filter (v ∈ ·) = T.filter (v ∈ ·) \ P.filter (v ∈ ·) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    tauto
  unfold vertexDegree
  rw [eq,Finset.card_sdiff_add_card_eq_card inc]

private theorem triple_incidence {T : Blocks 8} (uniform : ∀ t ∈ T,t.card=3) :
    (∑ v : Fin 8,vertexDegree T v) = 3*T.card := by
  calc
    _ = ∑ v : Fin 8,∑ t ∈ T, if v ∈ t then 1 else 0 := by simp only [vertexDegree,Finset.card_filter]
    _ = ∑ t ∈ T,∑ v : Fin 8, if v ∈ t then 1 else 0 := Finset.sum_comm
    _ = ∑ t ∈ T,t.card := by simp
    _ = 3*T.card := by
      rw [Finset.sum_congr rfl (fun t ht => uniform t ht)]
      simp [Nat.mul_comm]

/-- Every prefix of a valid completion passes the three degree pruning tests in the generator. -/
theorem prefix_bounds (B T P : Blocks 8) (d c : ℕ) (sub : P ⊆ T) (size : T.card=d)
    (triples : ∀ t ∈ T,t.card=3) (low : ∀ v,d ≤ vertexDegree (restore B T) v)
    (cap : Capped c (restore B T)) :
    (∀ v : Fin 8,d-c ≤ vertexDegree B v) ∧
    (∀ v : Fin 8,d ≤ vertexDegree (restore B P) v.castSucc + (d-P.card)) ∧
    (∑ v : Fin 8,(d-vertexDegree (restore B P) (Fin.castSucc v))) ≤ 3*(d-P.card) := by
  have rem := Finset.card_sdiff_add_card_eq_card sub
  rw [size] at rem
  have need (v : Fin 8) : d-vertexDegree (restore B P) v.castSucc ≤ vertexDegree (T\P) v := by
    have hv := low v.castSucc
    rw [restore_old_degree] at hv ⊢
    have eq := remainder_degree sub v
    omega
  refine ⟨?_,?_,?_⟩
  · intro v
    have h := cap (Fin.last 8) v.castSucc (Fin.castSucc_ne_last v).symm
    rw [restore_new_pair] at h
    have l := low v.castSucc
    rw [restore_old_degree] at l
    omega
  · intro v
    have h := need v
    have le : vertexDegree (T\P) v ≤ (T\P).card := Finset.card_filter_le _ _
    omega
  · have sum := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => need v)
    have tri := triple_incidence (T:=T\P) (fun t ht => triples t (Finset.mem_sdiff.mp ht).1)
    rw [tri] at sum
    omega

#print axioms prefix_bounds

end ThreeProblems.FCRegular.Seed
