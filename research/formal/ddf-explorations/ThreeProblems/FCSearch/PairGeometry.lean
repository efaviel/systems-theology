import FCSearch.TwoLow

/-! The common eight-point restriction of two marked nine-point deletions. -/

namespace ThreeProblems.FCSearch.PairGeometry

open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open ThreeProblems.FCSearch.Augment
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

set_option maxHeartbeats 1500000

theorem restrict_perm {n : Nat} (f : Equiv.Perm (Fin (n+1))) (a b : Fin (n+1)) (atPoint : f a = b) :
    ∃ e : Equiv.Perm (Fin n), ∀ j : Fin n, f (a.succAbove j) = b.succAbove (e j) := by
  have avoids (j : Fin n) : f (a.succAbove j) ≠ b := by
    rw [← atPoint]
    exact fun h => Fin.succAbove_ne a j (f.injective h)
  choose g hg using fun j : Fin n => Fin.exists_succAbove_eq (avoids j)
  have inj : Function.Injective g := by
    intro i j eq
    apply a.succAbove_right_injective
    apply f.injective
    rw [← hg i,← hg j,eq]
  exact ⟨Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩,fun j => (hg j).symm⟩

theorem pull_relabel {n : Nat} {f : Equiv.Perm (Fin (n+1))} {e : Equiv.Perm (Fin n)}
    {a b : Fin (n+1)} (other : ∀ j, f (a.succAbove j) = b.succAbove (e j))
    (s : Finset (Fin (n+1))) :
    e.finsetCongr (pullbackSet a s) = pullbackSet b (f.finsetCongr s) := by
  ext v
  obtain ⟨j,rfl⟩ := e.surjective v
  simp [pullbackSet,← other]

def fiber {n : Nat} (x : Fin (n+1)) (H : Blocks (n+1)) (incident : Bool) : Blocks n :=
  (H.filter (fun s => decide (x ∈ s) = incident)).image (pullbackSet x)

@[simp] theorem absent_fiber {n : Nat} (x : Fin (n+1)) (H : Blocks (n+1)) :
    fiber x H false = deleteVertexFamily x H := by simp [fiber,deleteVertexFamily]

@[simp] theorem present_fiber {n : Nat} (x : Fin (n+1)) (H : Blocks (n+1)) :
    fiber x H true = incident x H := by simp [fiber,incident]

theorem relabel_fiber {n : Nat} (f : Equiv.Perm (Fin (n+1))) (e : Equiv.Perm (Fin n))
    (a b : Fin (n+1)) (atPoint : f a = b)
    (other : ∀ i, f (a.succAbove i) = b.succAbove (e i)) (H : Blocks (n+1)) (p : Bool) :
    rename e (fiber a H p) = fiber b (rename f H) p := by
  have agree (s : Finset (Fin (n+1))) : b ∈ f.finsetCongr s ↔ a ∈ s := by rw [← atPoint]; simp
  ext t
  constructor
  · intro ht
    obtain ⟨_,hh,rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨hs,inc⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_image.mpr ⟨f.finsetCongr s,Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨s,hs,rfl⟩,?_⟩,?_⟩
    · simpa only [agree] using inc
    · exact (pull_relabel other s).symm
  · intro ht
    obtain ⟨g,hf,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hg,inc⟩ := Finset.mem_filter.mp hf
    change g ∈ H.map f.finsetCongr.toEmbedding at hg
    obtain ⟨s,hs,eq⟩ := Finset.mem_map.mp hg
    subst g
    refine Finset.mem_map.mpr ⟨pullbackSet a s,Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,?_⟩,rfl⟩,?_⟩
    · simpa only [Equiv.coe_toEmbedding,agree] using inc
    · exact pull_relabel other s

private theorem coordinates (y : Fin 9) :
    y.castSucc.succAbove (Fin.last 8) = Fin.last 9 ∧
    (Fin.last 9).succAbove y = y.castSucc ∧
    ∀ i : Fin 8, y.castSucc.succAbove ((Fin.last 8).succAbove i) =
      (Fin.last 9).succAbove (y.succAbove i) := by
  fin_cases y <;> decide +kernel

theorem swap_fibers (H : Blocks 10) (y : Fin 9) (p : Bool) :
    fiber (Fin.last 8) (deleteVertexFamily y.castSucc H) p =
      deleteVertexFamily y (fiber (Fin.last 9) H p) := by
  obtain ⟨mark,below,nested⟩ := coordinates y
  have point (s : Finset (Fin 10)) : Fin.last 8 ∈ pullbackSet y.castSucc s ↔ Fin.last 9 ∈ s := by
    simp only [pullbackSet,Finset.mem_filter,Finset.mem_univ,true_and,mark]
  have avoid (s : Finset (Fin 10)) : y ∉ pullbackSet (Fin.last 9) s ↔ y.castSucc ∉ s := by
    simp only [pullbackSet,Finset.mem_filter,Finset.mem_univ,true_and,below]
  have sets (s : Finset (Fin 10)) :
      pullbackSet (Fin.last 8) (pullbackSet y.castSucc s) = pullbackSet y (pullbackSet (Fin.last 9) s) := by
    ext i
    simp only [pullbackSet,Finset.mem_filter,Finset.mem_univ,true_and,nested]
  ext s
  constructor
  · intro mem
    obtain ⟨_,hm,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨hh,hp⟩ := Finset.mem_filter.mp hm
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨hq,ha⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨q,Finset.mem_filter.mpr ⟨hq,by simpa only [point] using hp⟩,rfl⟩,(avoid _).mpr ha⟩,(sets _).symm⟩
  · intro mem
    obtain ⟨_,hm,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨hh,ha⟩ := Finset.mem_filter.mp hm
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨hq,hp⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨q,Finset.mem_filter.mpr ⟨hq,(avoid _).mp ha⟩,rfl⟩,by simpa only [point] using hp⟩,sets _⟩

theorem paired_data {H : Blocks 10} {A B : List Nat} (y : Fin 9)
    (old : deleteVertexFamily (Fin.last 9) H = maskFamily 9 A)
    (second : UpTo (deleteVertexFamily y.castSucc H) B) :
    ∃ (b : Fin 9) (e : Equiv.Perm (Fin 8)),
      rename e (deleteVertexFamily b (maskFamily 9 B)) = deleteVertexFamily y (maskFamily 9 A) ∧
      rename e (incident b (maskFamily 9 B)) = deleteVertexFamily y (incident (Fin.last 9) H) ∧
      vertexDegree (maskFamily 9 A) y ≤ vertexDegree H y.castSucc ∧
      vertexDegree H (Fin.last 9) + vertexDegree (maskFamily 9 A) y =
        vertexDegree H y.castSucc + vertexDegree (maskFamily 9 B) b := by
  obtain ⟨f,hf⟩ := second
  let b := f (Fin.last 8)
  obtain ⟨e,he⟩ := restrict_perm f.symm b (Fin.last 8) (f.symm_apply_apply _)
  have undo : rename f.symm (maskFamily 9 B) = deleteVertexFamily y.castSucc H := by
    change rename f (deleteVertexFamily y.castSucc H) = maskFamily 9 B at hf
    rw [← hf,rename_trans]
    simp [rename]
  have resp (p : Bool) := relabel_fiber f.symm e b (Fin.last 8) (f.symm_apply_apply _) he (maskFamily 9 B) p
  refine ⟨b,e,?_,?_,?_⟩
  · have eq := (resp false).trans (by rw [undo,swap_fibers])
    simpa only [absent_fiber,old] using eq
  · have eq := (resp true).trans (by rw [undo,swap_fibers])
    simpa only [present_fiber] using eq
  · have dh : vertexDegree (rename f (deleteVertexFamily y.castSucc H)) b =
        vertexDegree (deleteVertexFamily y.castSucc H) (Fin.last 8) := by
      simp only [b,rename,vertexDegree,Finset.filter_map,Finset.card_map]
      congr 1
      ext a
      simp [Function.comp_apply,Equiv.finsetCongr_apply]
    rw [hf] at dh
    have u := degree_delete_add_codegree H (Fin.last 9) y
    have v := degree_delete_add_codegree H y.castSucc (Fin.last 8)
    have ⟨point,below,_⟩ := coordinates y
    rw [old,below] at u
    rw [point,← dh] at v
    have symm : codegree H y.castSucc (Fin.last 9) = codegree H (Fin.last 9) y.castSucc := by
      simp only [codegree,Finset.filter_filter,and_comm]
    rw [symm] at v
    change vertexDegree (maskFamily 9 A) y + _ = _ at u
    change vertexDegree (maskFamily 9 B) b + _ = _ at v
    omega

theorem paired_cores {H : Blocks 10} {A B : List Nat} (y : Fin 9)
    (old : deleteVertexFamily (Fin.last 9) H = maskFamily 9 A)
    (second : UpTo (deleteVertexFamily y.castSucc H) B) :
    ∃ (b : Fin 9) (e : Equiv.Perm (Fin 8)),
      rename e (deleteVertexFamily b (maskFamily 9 B)) = deleteVertexFamily y (maskFamily 9 A) ∧
      rename e (incident b (maskFamily 9 B)) = deleteVertexFamily y (incident (Fin.last 9) H) := by
  obtain ⟨b,e,h,i,_,_⟩ := paired_data y old second
  exact ⟨b,e,h,i⟩

#print axioms paired_cores
end ThreeProblems.FCSearch.PairGeometry
