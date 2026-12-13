import FCRegular.Triangle
import FCExact.Consequences

/-!
# Rooted deletion colors and the three-point consistency equation

Each color counts vertex degrees and pairs through a distinguished point.
The code of a nine-point deletion uses the same labeling after appending
an isolated point. The two points deleted from the original family each
contribute one to the digit of degree zero, which explains the subtraction.
-/

namespace ThreeProblems.FCRegular.Triangle

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCSearch ThreeProblems.FCSearch.Augment ThreeProblems.FCExact.Catalogue
open ThreeProblems.FCDual

set_option maxHeartbeats 2500000

def trim (B : Blocks 10) (x : V) := B.filter (x ∉ ·)

def name (B : Blocks 10) (z : V) : ℕ :=
  vertexDegree B z * 2^180 +
    ∑ u : V, if u = z then 0 else 2 ^ (4*(4*vertexDegree B u+codegree B u z))

def colorsOf (enc : ℕ → ℕ) (H : Blocks 10) (x y z : V) : ℕ :=
  enc (name (trim (trim H x) y) z - 2)

theorem colors_symm (enc : ℕ → ℕ) (H : Blocks 10) (x y z : V) :
    colorsOf enc H x y z = colorsOf enc H y x z := by
  simp only [colorsOf,trim,Finset.filter_filter,and_comm]

private theorem trim_map (e : Equiv.Perm V) (H : Blocks 10) (x : V) :
    rename e (trim H x) = trim (rename e H) (e x) := by
  simp only [rename,trim,Finset.filter_map]
  congr 1
  ext a
  simp [Function.comp_apply,Equiv.finsetCongr_apply]

private theorem degree_map (e : Equiv.Perm V) (H : Blocks 10) (x : V) :
    vertexDegree (rename e H) (e x) = vertexDegree H x := by
  simp only [rename,vertexDegree,Finset.filter_map,Finset.card_map]
  congr 1
  ext a
  simp [Function.comp_apply,Equiv.finsetCongr_apply]

theorem name_map (e : Equiv.Perm V) (H : Blocks 10) (z : V) :
    name (rename e H) (e z) = name H z := by
  unfold name
  rw [degree_map]
  congr 1
  symm
  apply Fintype.sum_equiv e
  intro u
  simp [degree_map,codegree_rename]

theorem old_rows (s : List ℕ) (h : ∀ m ∈ s, m < 512) :
    (unpack 9 s).image oldBlock = unpack 10 s := by
  ext a
  constructor
  · intro ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨m,hm,rfl⟩ := mem_maskFamily.mp hb
    exact mem_maskFamily.mpr ⟨m,hm,(small_mask_map (h m hm)).symm⟩
  · intro ha
    obtain ⟨m,hm,rfl⟩ := mem_maskFamily.mp ha
    exact Finset.mem_image.mpr ⟨maskSet 9 m,mem_maskFamily.mpr ⟨m,hm,rfl⟩,small_mask_map (h m hm)⟩

theorem trim_normalized (x : V) (H : Blocks 10) (e : Equiv.Perm (Fin 9)) (s : List ℕ)
    (h : ∀ m ∈ s, m < 512) (he : rename e (deleteVertexFamily x H) = unpack 9 s) :
    rename (liftLabels x e) (trim H x) = unpack 10 s := by
  have hd : deleteVertexFamily x (trim H x) = deleteVertexFamily x H := by
    simp [trim,deleteVertexFamily,Finset.filter_filter]
  have hi : incident x (trim H x) = ∅ := by
    simp [incident,trim,Finset.filter_filter]
  change (trim H x).map _ = _
  rw [restore_family,hd,hi,show (deleteVertexFamily x H).map e.finsetCongr.toEmbedding = unpack 9 s from he]
  simpa [restore] using old_rows s h

theorem realizes_normalized (enc : ℕ → ℕ) (x : V) (H : Blocks 10) (r : Row)
    (e : Equiv.Perm V) (hx : e x = Fin.last 9) (he : rename e (trim H x) = unpack 10 r.blocks)
    (hcell : ∀ i j : Fin 9, i ≠ j →
      enc (name (trim (unpack 10 r.blocks) i.castSucc) j.castSucc - 2) = cell r i j) :
    Realizes (colorsOf enc H) x r := by
  have frame (y z : V) (i j : Fin 9) (hij : i ≠ j) (hy : e y = i.castSucc) (hz : e z = j.castSucc) :
      colorsOf enc H x y z = cell r i j := by
    unfold colorsOf
    rw [← name_map e,trim_map,he,hy,hz]
    exact hcell i j hij
  intro a b
  constructor
  · rintro ⟨y,z,hxy,hxz,hyz,rfl,rfl⟩
    obtain ⟨i,hi⟩ := Fin.eq_castSucc_of_ne_last (x := e y) (fun h => hxy (e.injective (hx.trans h.symm)))
    obtain ⟨j,hj⟩ := Fin.eq_castSucc_of_ne_last (x := e z) (fun h => hxz (e.injective (hx.trans h.symm)))
    have hij : i ≠ j := fun h => hyz (e.injective (by rw [← hi,← hj,h]))
    exact ⟨i,j,hij,(frame y z i j hij hi.symm hj.symm).symm,
      (frame z y j i hij.symm hj.symm hi.symm).symm⟩
  · rintro ⟨i,j,hij,rfl,rfl⟩
    let y := e.symm i.castSucc
    let z := e.symm j.castSucc
    have hy : e y = i.castSucc := e.apply_symm_apply _
    have hz : e z = j.castSucc := e.apply_symm_apply _
    refine ⟨y,z,?_,?_,?_,frame y z i j hij hy hz,frame z y j i hij.symm hz hy⟩
    · intro h
      exact Fin.castSucc_ne_last i (by rw [← hy,← h,hx])
    · intro h
      exact Fin.castSucc_ne_last j (by rw [← hz,← h,hx])
    · intro h
      exact hij (Fin.castSucc_injective _ (by rw [← hy,← hz,h]))

end ThreeProblems.FCRegular.Triangle
