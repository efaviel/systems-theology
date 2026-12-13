import FCPositive.PairTypes
import FCRegular.Normalize
import FCSearch.FastReplay

/-! Finite enumeration of relabelings between the eight-point cores of two deletions. -/

namespace FCPositive

open ThreeProblems.FCSearch ThreeProblems.FCSearch.Augment ThreeProblems.FCExact.Catalogue
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

namespace Paired

abbrev word := ThreeProblems.FCSearch.Hyper.Fast.pack
abbrev word_bit := ThreeProblems.FCSearch.Hyper.Fast.pack_bit

def actual (r : Mark) := maskFamily 9 r.base

def color (B : Family Point) (v : Point) : ℕ :=
  vertexDegree B v + 32 * ∑ u : Point, 16^(16*vertexDegree B u + codegree B u v)

private theorem degree_map (e : Equiv.Perm Point) (B : Family Point) (v : Point) :
    vertexDegree (rename e B) (e v) = vertexDegree B v := by
  simp only [rename,vertexDegree,Finset.filter_map,Finset.card_map]
  congr 1
  ext a
  simp [Function.comp_apply,Equiv.finsetCongr_apply]

theorem color_map (e : Equiv.Perm Point) (B : Family Point) (v : Point) :
    color (rename e B) (e v) = color B v := by
  unfold color
  rw [degree_map]
  congr 2
  symm
  apply Fintype.sum_equiv e
  intro u
  rw [degree_map,ThreeProblems.FCRegular.codegree_rename]

def lookup (a : Array ℕ) (i : Point) := a[i.val]?.getD 0

def candidates (L R : Array ℕ) : List Point → List (List Point)
  | [] => [[]]
  | i::xs => (candidates L R xs).flatMap fun p =>
    ((List.finRange 8).filter fun j => lookup L i == lookup R j && !p.contains j).map (·::p)

theorem candidates_complete (L R : Array ℕ) (e : Equiv.Perm Point)
    (ok : ∀ i, lookup L i = lookup R (e i)) {xs : List Point} (nd : xs.Nodup) :
    xs.map e ∈ candidates L R xs := by
  induction xs with
  | nil => simp [candidates]
  | cons i xs ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp nd
    apply List.mem_flatMap.mpr
    refine ⟨xs.map e,ih hn,List.mem_map.mpr ⟨e i,?_,rfl⟩⟩
    simp [ok,hi]

def rawPull (p : List Point) (a : ℕ) : ℕ :=
  ThreeProblems.FCStructure.pack (fun j => a.testBit ((p[j]?.getD 0).val)) 8

def forPerm (e : Equiv.Perm Point) := (List.finRange 8).map e.symm

theorem decoded_pull (e : Equiv.Perm Point) (a : ℕ) :
    maskSet 8 (rawPull (forPerm e) a) = e.finsetCongr (maskSet 8 a) := by
  ext i
  obtain ⟨j,rfl⟩ := e.surjective i
  simp [rawPull,forPerm,ThreeProblems.FCStructure.pack_bit,Equiv.finsetCongr_apply]

theorem renamed_rows (e : Equiv.Perm Point) (A : List ℕ) :
    maskFamily 8 (A.map (rawPull (forPerm e))) = rename e (maskFamily 8 A) := by
  ext s
  constructor
  · intro hs
    obtain ⟨v,hv,eq⟩ := mem_maskFamily.mp hs
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact Finset.mem_map.mpr ⟨_,mem_maskFamily.mpr ⟨a,ha,rfl⟩,(decoded_pull e a).symm.trans eq⟩
  · intro hs
    obtain ⟨v,hv,eq⟩ := Finset.mem_map.mp hs
    obtain ⟨a,ha,rfl⟩ := mem_maskFamily.mp hv
    exact mem_maskFamily.mpr ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,(decoded_pull e a).trans eq⟩

theorem eq_of_word {n : ℕ} {A B : List ℕ} (h : word A = word B) :
    maskFamily n A = maskFamily n B := by
  change ThreeProblems.FCSearch.Hyper.Fast.pack A = ThreeProblems.FCSearch.Hyper.Fast.pack B at h
  have same (a : ℕ) : a ∈ A ↔ a ∈ B := by rw [←word_bit,←word_bit,h]
  ext s
  simp only [mem_maskFamily,same]

def checkOne (a b : Mark) (p : List Point) : Bool :=
  let images := word (b.tail.map (rawPull p))
  a.options.any (fun o => o.degree == b.degree && o.bits == images) ||
    !(b.core.all fun s => (word a.core).testBit (rawPull p s))

def checkPair (a b : Mark) : Bool :=
  (a.degree > b.degree || a.count > b.degree || a.degree+a.count != b.degree+b.count ||
   a.stamp != b.stamp) ||
    (candidates a.colors b.colors (List.finRange 8)).all (checkOne a b)

structure Genuine (r : Mark) : Prop where
  degree : vertexDegree (actual r) r.marker = r.count
  core : deleteVertexFamily r.marker (actual r) = maskFamily 8 r.core
  tail : incident r.marker (actual r) = maskFamily 8 r.tail
  bounded : ∀ a ∈ r.core, a < 256
  color_eq : ∀ i, lookup r.colors i = color (maskFamily 8 r.core) i
  stamp_eq : r.stamp = ∑ i : Point, (lookup r.colors i)^2
  options : ∀ o ∈ r.options, o.bits = word o.blocks ∧ ∀ a ∈ o.blocks, a < 256

private theorem expand_mask : ∀ y : Fin 9, ∀ a : Fin 256,
    maskSet 10 (expand y a.val) = markedBlock ((maskSet 8 a.val).map y.succAboveEmb) := by
  decide +kernel

theorem expand_rows (y : Fin 9) (A : List ℕ) (bound : ∀ a ∈ A, a < 256) :
    maskFamily 10 (A.map (expand y)) =
      (maskFamily 8 A).image (fun s : Finset Point => markedBlock (s.map y.succAboveEmb)) := by
  ext s
  constructor
  · intro hs
    obtain ⟨k,hk,eq⟩ := mem_maskFamily.mp hs
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
    exact Finset.mem_image.mpr ⟨_,mem_maskFamily.mpr ⟨a,ha,rfl⟩,
      (expand_mask y ⟨a,bound a ha⟩).symm.trans eq⟩
  · intro hs
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a,ha,rfl⟩ := mem_maskFamily.mp hv
    exact mem_maskFamily.mpr ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,expand_mask y ⟨a,bound a ha⟩⟩

end Paired

end FCPositive

