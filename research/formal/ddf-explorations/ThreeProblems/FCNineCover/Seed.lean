import FCSearch.IndexPool
import FCNineCover.Invariant

/-!
# Minimum-degree reduction of the thirteen-block seed

On nine vertices the degree sum of thirteen four-sets is 52. If the eight-
point twelve-block row is empty, a minimum-degree deletion leaves between
eight and eleven blocks. Augmentation therefore needs only those four base
layers and at most five incident triples.
-/

namespace ThreeProblems.FCNineCover

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCSearch.Augment

theorem degree_at_image {n : Nat} (e : Equiv.Perm (Fin n)) (H : Family (Fin n)) (i : Fin n) :
    vertexDegree (rename e H) (e i) = vertexDegree H i := by
  have hm (a : Finset (Fin n)) : e i ∈ e.finsetCongr a ↔ i ∈ a := by simp
  rw [vertexDegree, vertexDegree, Finset.card_filter, Finset.card_filter]
  simp only [rename, Finset.sum_map, Equiv.coe_toEmbedding, hm]

def Augment13 (base : List ℕ) (d : ℕ) (target : List (List ℕ)) : Prop :=
  ∀ T : Family (Fin 8), T.card = d → (∀ t ∈ T, t.card = 3) →
    let F := restore (unpack 8 base) T
    F.card = 13 → (∀ v : Fin 9, d ≤ vertexDegree F v) → HasDeficientExtension F → Covered F target

theorem seed13 (rows : ℕ → List (List ℕ)) (target : List (List ℕ))
    (no12 : Covers 8 12 [])
    (bases : ∀ m : ℕ, 8 ≤ m → m ≤ 11 → Covers 8 m (rows m))
    (checks : ∀ m : ℕ, 8 ≤ m → m ≤ 11 → ∀ B ∈ rows m, Augment13 B (13-m) target) :
    Covers 9 13 target := by
  intro H hu size bad
  obtain ⟨x,hx,hs⟩ := (fourUniform_degree_sum_and_min_degree H hu).2 (by decide)
  obtain ⟨del,ud,sd⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 x H
  have bd := (deficient_extension_iff_strict_separator _).2
    (sd ((deficient_extension_iff_strict_separator H).1 bad))
  let B := deleteVertexFamily x H
  have hi : B.card ≤ 11 := by
    by_contra! h
    obtain ⟨K,sk,ck⟩ := Finset.exists_subset_card_eq (show 12 ≤ B.card by omega)
    obtain ⟨_,mem,_⟩ := no12 K (fun a ha => ud hu a (sk ha)) ck (deficient_subset sk bd)
    exact List.not_mem_nil mem
  have lo : 8 ≤ B.card := by
    change 8 ≤ (deleteVertexFamily x H).card
    rw [del, size]
    omega
  obtain ⟨row,hr,e,he⟩ := bases B.card lo hi B (ud hu) rfl bd
  obtain ⟨T,ht,tp,hf⟩ := normalized_augmentation x H hu (unpack 8 row) e he
  let f := liftLabels x e
  change rename f H = restore (unpack 8 row) T at hf
  have hd : 13-B.card = vertexDegree H x := by
    dsimp only [B]
    rw [del, size]
    omega
  obtain ⟨r,mem,g,hg⟩ := checks B.card lo hi row hr T (by simpa [hd] using ht) tp (by rw [← hf]; simpa [rename] using size) (by
    intro u
    obtain ⟨v,rfl⟩ := f.surjective u
    rw [← hf, degree_at_image, hd]
    exact hx v) (hf ▸ deficient_rename f bad)
  refine ⟨r,mem,f.trans g,?_⟩
  rw [← rename_trans, hf, hg]

end ThreeProblems.FCNineCover
