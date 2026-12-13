import FCNineCover.Seed

/-! The two marked deletions of a deficient sixteen-block family lie in the indicated rows. -/

namespace ThreeProblems.FCDeletePair

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCExact.Catalogue

private theorem deletion_facts (upper : Covers 8 12 []) (F : Family (Fin 9))
    (uniform : FourUniform F) (bad : HasDeficientExtension F) (v : Fin 9) :
    FourUniform (deleteVertexFamily v F) ∧ HasDeficientExtension (deleteVertexFamily v F) ∧
      (deleteVertexFamily v F).card ≤ 11 := by
  obtain ⟨_,hu,hs⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 v F
  have bd := (deficient_extension_iff_strict_separator _).2
    (hs ((deficient_extension_iff_strict_separator _).1 bad))
  refine ⟨hu uniform,bd,?_⟩
  by_contra! h
  obtain ⟨K,sub,count⟩ := Finset.exists_subset_card_eq
    (show 12 ≤ (deleteVertexFamily v F).card by omega)
  obtain ⟨row,mem,_⟩ := upper K (fun b hb => hu uniform b (sub hb)) count (deficient_subset sub bd)
  exact List.not_mem_nil mem

theorem paired_deletions (rows : ℕ → List (List Nat)) (upper : Covers 8 12 [])
    (covers : ∀ k, 9 ≤ k → k ≤ 11 → Covers 8 k (rows k))
    (F : Family (Fin 9)) (uniform : FourUniform F) (size : F.card=16)
    (bad : HasDeficientExtension F)
    (first : vertexDegree F (Fin.last 8) ≤ vertexDegree F (Fin.last 7).castSucc)
    (rest : ∀ i : Fin 7, vertexDegree F (Fin.last 7).castSucc ≤ vertexDegree F i.castSucc.castSucc) :
    let K := deleteVertexFamily (Fin.last 8) F
    let L := deleteVertexFamily (Fin.last 7).castSucc F
    9 ≤ L.card ∧ L.card ≤ K.card ∧ K.card ≤ 11 ∧
    (∀ i : Fin 7, 16-L.card ≤ vertexDegree F i.castSucc.castSucc) ∧
    Covered K (rows K.card) ∧ Covered L (rows L.card) := by
  let K := deleteVertexFamily (Fin.last 8) F
  let L := deleteVertexFamily (Fin.last 7).castSucc F
  have lastFacts := deletion_facts upper F uniform bad (Fin.last 8)
  have prevFacts := deletion_facts upper F uniform bad (Fin.last 7).castSucc
  have eqk := (subfamily_and_vertex_deletion_preserve_nonFC.2 (Fin.last 8) F).1
  have eql := (subfamily_and_vertex_deletion_preserve_nonFC.2 (Fin.last 7).castSucc F).1
  rw [size] at eqk eql
  change K.card = 16-vertexDegree F (Fin.last 8) at eqk
  change L.card = 16-vertexDegree F (Fin.last 7).castSucc at eql
  have k11 : K.card ≤ 11 := lastFacts.2.2
  have ordered : L.card ≤ K.card := by omega
  have total := (fourUniform_degree_sum_and_min_degree F uniform).1
  rw [size,Fin.sum_univ_castSucc (fun v : Fin 9 => vertexDegree F v),
    Fin.sum_univ_castSucc (fun v : Fin 8 => vertexDegree F v.castSucc)] at total
  have bound : 7*vertexDegree F (Fin.last 7).castSucc ≤
      ∑ i : Fin 7, vertexDegree F i.castSucc.castSucc := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 7))) (fun i _ => rest i)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using h
  have l9 : 9 ≤ L.card := by omega
  refine ⟨l9,ordered,k11,?_,covers _ (by omega) k11 _ lastFacts.1 rfl lastFacts.2.1,
    covers _ l9 (by omega) _ prevFacts.1 rfl prevFacts.2.1⟩
  intro i
  have old := rest i
  change 16-L.card ≤ vertexDegree F i.castSucc.castSucc
  omega

end ThreeProblems.FCDeletePair
