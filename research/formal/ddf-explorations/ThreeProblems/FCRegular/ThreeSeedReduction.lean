import FCRegular.Regular

/-! Minimum-degree augmentation of nine-point deletions with pair codegree at most three. -/

namespace ThreeProblems.FCRegular.SeedThreeReduction

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCSearch ThreeProblems.FCSearch.Augment ThreeProblems.FCExact.Catalogue

set_option maxHeartbeats 1800000

def EightCoverage (bases : List (List ℕ)) : Prop :=
  ∀ B : Blocks 8, FourUniform B → B.card = 7 → HasDeficientExtension B →
    (∀ v, 2 ≤ vertexDegree B v) → Capped 3 B → Covered B bases

def NineCoverage (rows : List (List ℕ)) : Prop :=
  ∀ H : Blocks 9, FourUniform H → H.card = 12 → HasDeficientExtension H →
    (∀ v, 5 ≤ vertexDegree H v ∧ vertexDegree H v ≤ 8) → Capped 3 H → Covered H rows

def Augmentations (bases rows : List (List ℕ)) : Prop :=
  ∀ r ∈ bases, ∀ T : Blocks 8, T.card = 5 → (∀ t ∈ T, t.card = 3) →
    let H := restore (unpack 8 r) T
    (∀ v, 5 ≤ vertexDegree H v ∧ vertexDegree H v ≤ 8) → Capped 3 H →
    (∀ v, vertexDegree H v = 5 → Covered (deleteVertexFamily v H) bases) → Covered H rows

private theorem delete_five {bases : List (List ℕ)} (base : EightCoverage bases) (H : Blocks 9)
    (hu : FourUniform H) (hc : H.card = 12) (bad : HasDeficientExtension H)
    (hd : ∀ v, 5 ≤ vertexDegree H v ∧ vertexDegree H v ≤ 8) (cap : Capped 3 H)
    (v : Fin 9) (hv : vertexDegree H v = 5) : Covered (deleteVertexFamily v H) bases := by
  obtain ⟨hz,hzu,hzb⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 v H
  rw [hc,hv] at hz
  refine base _ (hzu hu) hz ((deficient_extension_iff_strict_separator _).mpr
    (hzb ((deficient_extension_iff_strict_separator H).mp bad))) ?_ (capped_delete cap v)
  intro j
  have sum := degree_delete_add_codegree H v j
  have pair := cap v (v.succAbove j) (Fin.succAbove_ne v j).symm
  have lower := (hd (v.succAbove j)).1
  omega

private theorem degree_map (e : Equiv.Perm (Fin 9)) (H : Blocks 9) (v : Fin 9) :
    vertexDegree (rename e H) (e v) = vertexDegree H v := by
  simp only [rename,vertexDegree,Finset.filter_map,Finset.card_map]
  congr 1
  ext a
  simp [Function.comp_apply,Equiv.finsetCongr_apply]

theorem cover {bases rows : List (List ℕ)} (base : EightCoverage bases)
    (work : Augmentations bases rows) : NineCoverage rows := by
  intro H hu hc bad hd cap
  obtain ⟨x,_,hx⟩ := (fourUniform_degree_sum_and_min_degree H hu).2 (by decide)
  have dd := (hd x).1
  rw [hc] at hx
  have five : vertexDegree H x = 5 := by omega
  obtain ⟨r,hr,e,he⟩ := delete_five base H hu hc bad hd cap x five
  obtain ⟨T,hT,ht,hh⟩ := normalized_augmentation x H hu (unpack 8 r) e he
  let p := liftLabels x e
  change rename p H = restore (unpack 8 r) T at hh
  have hu' : FourUniform (rename p H) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    simpa using hu b hb
  have hc' : (rename p H).card = 12 := by simpa [rename] using hc
  have hd' : ∀ v, 5 ≤ vertexDegree (rename p H) v ∧ vertexDegree (rename p H) v ≤ 8 := by
    intro v
    obtain ⟨u,rfl⟩ := p.surjective v
    rw [degree_map]
    exact hd u
  have cc := capped_rename cap p
  have dels := delete_five base (rename p H) hu' hc' (deficient_rename p bad) hd' cc
  obtain ⟨s,hs,f,hf⟩ := work r hr T (hT.trans five) ht (hh ▸ hd') (hh ▸ cc) (hh ▸ dels)
  exact ⟨s,hs,p.trans f,by rw [←rename_trans,hh,hf]⟩

theorem excludes {rows : List (List ℕ)} (coverage : NineCoverage rows) (ch : TriangleChart)
    (removed : ∀ r ∈ rows, (¬ HasDeficientExtension (unpack 9 r)) ∨
      ∃ k, ch.Admitted (unpack 9 r) k)
    (H : Blocks 10) (hu : FourUniform H) (h20 : H.card = 20) (bad : HasDeficientExtension H)
    (reg : ∀ v, vertexDegree H v = 8) (cap : Capped 3 H) : False := by
  apply ch.excludes_of_deletions H
  intro x
  obtain ⟨hc,hu',hs⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 x H
  rw [h20,reg] at hc
  have db := (deficient_extension_iff_strict_separator _).mpr
    (hs ((deficient_extension_iff_strict_separator H).mp bad))
  obtain ⟨r,hr,e,he⟩ := coverage _ (hu' hu) hc db (by
    intro v
    have hz := degree_delete_add_codegree H x v
    rw [reg] at hz
    have hpair := cap x (x.succAbove v) (Fin.succAbove_ne x v).symm
    omega) (capped_delete cap x)
  rcases removed r hr with red | ⟨k,hk⟩
  · exact (red (he ▸ deficient_rename e db)).elim
  · exact ⟨e,k,he ▸ hk⟩

#print axioms cover
#print axioms excludes

end ThreeProblems.FCRegular.SeedThreeReduction
