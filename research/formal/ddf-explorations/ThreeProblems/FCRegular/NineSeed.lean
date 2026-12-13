import FCRegular.Fingerprint

/-!
# Eight-point bases for the restricted nine-point catalogue

The twelve blocks have 48 incidences. A minimum-degree point of degree at
least four has degree four or five. Its deletion therefore has eight or
seven blocks, respectively.
-/

namespace ThreeProblems.FCRegular.Seed

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCSearch ThreeProblems.FCSearch.Augment ThreeProblems.FCExact.Catalogue
open ThreeProblems.FCRegular.Fingerprint

def Augmentations (base7 base8 rows : List (List ℕ)) : Prop :=
  ∀ (d : ℕ) (r : List ℕ),
    ((d = 4 ∧ r ∈ base8) ∨ (d = 5 ∧ r ∈ base7)) →
    ∀ T : Blocks 8, T.card = d → (∀ t ∈ T, t.card = 3) →
    let B := restore (unpack 8 r) T
    (∀ v, d ≤ vertexDegree B v) →
    (∀ v, 4 ≤ vertexDegree B v ∧ vertexDegree B v ≤ 8) →
    Capped 4 B →
    (∀ v, (vertexDegree B v = 4 → Covered (deleteVertexFamily v B) base8) ∧
      (vertexDegree B v = 5 → Covered (deleteVertexFamily v B) base7)) → Covered B rows

private theorem degree_rename {n : ℕ} (p : Equiv.Perm (Fin n)) (B : Blocks n) (x : Fin n) :
    vertexDegree (rename p B) (p x) = vertexDegree B x := by
  simp only [rename,vertexDegree,Finset.filter_map,Finset.card_map]
  congr 1
  ext a
  simp [Function.comp_apply,Equiv.finsetCongr_apply]

theorem cover_from_augmentations (base7 base8 rows : List (List ℕ))
    (h7 : Covers 8 7 base7) (h8 : Covers 8 8 base8)
    (work : Augmentations base7 base8 rows) : DegreeRestrictedCover rows := by
  intro H hu hc bad hd hcapped
  obtain ⟨x,least,hx⟩ := (fourUniform_degree_sum_and_min_degree H hu).2 (by decide)
  rw [hc] at hx
  have lower := (hd x).1
  obtain ⟨hz,hzu,hzb⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 x H
  rw [hc] at hz
  have bz := (deficient_extension_iff_strict_separator _).mpr
    (hzb ((deficient_extension_iff_strict_separator H).mp bad))
  have base : ∃ (r : List ℕ) (e : Equiv.Perm (Fin 8)),
      rename e (deleteVertexFamily x H) = unpack 8 r ∧
      ((vertexDegree H x = 4 ∧ r ∈ base8) ∨ (vertexDegree H x = 5 ∧ r ∈ base7)) := by
    by_cases hfour : vertexDegree H x = 4
    · obtain ⟨r,hr,e,he⟩ := h8 _ (hzu hu) (by omega) bz
      exact ⟨r,e,he,Or.inl ⟨hfour,hr⟩⟩
    · obtain ⟨r,hr,e,he⟩ := h7 _ (hzu hu) (by omega) bz
      exact ⟨r,e,he,Or.inr ⟨by omega,hr⟩⟩
  obtain ⟨r,e,he,hm⟩ := base
  obtain ⟨T,hT,ht,hh⟩ := normalized_augmentation x H hu (unpack 8 r) e he
  let p := liftLabels x e
  change rename p H = restore (unpack 8 r) T at hh
  have hdeg : ∀ v, 4 ≤ vertexDegree (rename p H) v ∧ vertexDegree (rename p H) v ≤ 8 := by
    intro v
    obtain ⟨u,rfl⟩ := p.surjective v
    simpa only [degree_rename] using hd u
  have hmin : ∀ v, vertexDegree H x ≤ vertexDegree (rename p H) v := by
    intro v
    obtain ⟨u,rfl⟩ := p.surjective v
    simpa only [degree_rename] using least u
  have unif : FourUniform (rename p H) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    simpa using hu b hb
  have card : (rename p H).card = 12 := by simpa [rename] using hc
  have del (v : Fin 9) :
      (vertexDegree (rename p H) v = 4 → Covered (deleteVertexFamily v (rename p H)) base8) ∧
      (vertexDegree (rename p H) v = 5 → Covered (deleteVertexFamily v (rename p H)) base7) := by
    obtain ⟨hz,hu',hb⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 v (rename p H)
    rw [card] at hz
    have deficient := (deficient_extension_iff_strict_separator _).mpr
      (hb ((deficient_extension_iff_strict_separator _).mp (deficient_rename p bad)))
    exact ⟨fun h => h8 _ (hu' unif) (by omega) deficient,
      fun h => h7 _ (hu' unif) (by omega) deficient⟩
  obtain ⟨s,hs,f,hf⟩ := work _ r hm T hT ht (hh ▸ hmin) (hh ▸ hdeg)
    (hh ▸ capped_rename hcapped p) (hh ▸ del)
  refine ⟨s,hs,p.trans f,?_⟩
  rw [← rename_trans,hh,hf]

#print axioms cover_from_augmentations

end ThreeProblems.FCRegular.Seed
