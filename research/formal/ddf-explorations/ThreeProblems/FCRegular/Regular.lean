import FCRegular.High
import FCRegular.TriGeometry
import FCPositive.Subjects

/-!
# A nine-point certificate for the regular ten-point branch

A chart assigns an invariant to a rooted family and an undirected graph of
permitted color pairs to each elimination round. Only nine-point families
occur in the catalogue boundary. At a point of least removal rank, the other
two deletions supply a triangle through the certified triangle-free edge.
-/

namespace ThreeProblems.FCRegular

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCSearch ThreeProblems.FCSearch.Augment ThreeProblems.FCExact.Catalogue

set_option maxHeartbeats 2600000

structure TriangleChart where
  key : Blocks 10 → Fin 10 → ℕ
  invariant : ∀ (e : Equiv.Perm (Fin 10)) B z, key (rename e B) (e z) = key B z
  arc : ℕ → ℕ → ℕ → Prop

namespace TriangleChart

def rooted (ch : TriangleChart) (B : Blocks 9) (i j : Fin 9) :=
  ch.key (Triangle.trim (B.image oldBlock) i.castSucc) j.castSucc

/-- All row edges are present at earlier rounds. At its last round one
row edge has endpoints with disjoint neighborhoods. -/
def Admitted (ch : TriangleChart) (B : Blocks 9) (k : ℕ) : Prop :=
  (∀ l ≤ k, ∀ i j : Fin 9, i ≠ j → ch.arc l (ch.rooted B i j) (ch.rooted B j i)) ∧
  ∃ i j : Fin 9, i ≠ j ∧ ∀ t, ch.arc k (ch.rooted B i j) t → ¬ch.arc k (ch.rooted B j i) t

/-- The computed boundary only requires nine-point, twelve-block rows with
the degree and codegree bounds of a deletion of a regular family. -/
def NineBoundary (ch : TriangleChart) : Prop :=
  ∀ B : Blocks 9, FourUniform B → B.card = 12 → HasDeficientExtension B →
    (∀ v, 4 ≤ vertexDegree B v ∧ vertexDegree B v ≤ 8) → Capped 4 B →
    ∃ (e : Equiv.Perm (Fin 9)) (k : ℕ), ch.Admitted (rename e B) k

def color (ch : TriangleChart) (H : Blocks 10) (x y z : Fin 10) :=
  ch.key (Triangle.trim (Triangle.trim H x) y) z

theorem color_comm (ch : TriangleChart) (H : Blocks 10) (x y z : Fin 10) :
    ch.color H x y z = ch.color H y x z := by
  simp only [color,Triangle.trim,Finset.filter_filter,and_comm]

private theorem rooted_frame (ch : TriangleChart) (H : Blocks 10) (x : Fin 10)
    (e : Equiv.Perm (Fin 9)) (i j : Fin 9) :
    ch.color H x (x.succAbove i) (x.succAbove j) =
      ch.rooted (rename e (deleteVertexFamily x H)) (e i) (e j) := by
  let p := liftLabels x e
  have hdel : deleteVertexFamily x (Triangle.trim H x) = deleteVertexFamily x H := by
    simp [Triangle.trim,deleteVertexFamily,Finset.filter_filter]
  have hinc : incident x (Triangle.trim H x) = ∅ := by
    simp [incident,Triangle.trim,Finset.filter_filter]
  have hframe : rename p (Triangle.trim H x) =
      (rename e (deleteVertexFamily x H)).image oldBlock := by
    change (Triangle.trim H x).map _ = _
    rw [restore_family,hdel,hinc]
    simp [restore,rename]
  have hmap (B : Blocks 10) (v : Fin 10) :
      rename p (Triangle.trim B v) = Triangle.trim (rename p B) (p v) := by
    simp only [rename,Triangle.trim,Finset.filter_map]
    congr 1
    ext a
    simp [Function.comp_apply,Equiv.finsetCongr_apply]
  unfold color rooted
  rw [← ch.invariant p,hmap,hframe]
  simp [p]

private theorem realized (ch : TriangleChart) (H : Blocks 10) (x : Fin 10)
    (e : Equiv.Perm (Fin 9)) (k : ℕ) (h : ch.Admitted (rename e (deleteVertexFamily x H)) k) :
    (∀ l ≤ k, ∀ y z, x ≠ y → x ≠ z → y ≠ z →
      ch.arc l (ch.color H x y z) (ch.color H x z y)) ∧
    ∃ y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∀ t, ch.arc k (ch.color H x y z) t → ¬ch.arc k (ch.color H x z y) t := by
  constructor
  · intro l hl y z hxy hxz hyz
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hxy.symm
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hxz.symm
    rw [ch.rooted_frame H x e,ch.rooted_frame H x e]
    exact h.1 l hl _ _ (fun he => hyz (congrArg _ (e.injective he)))
  · obtain ⟨i,j,hij,hh⟩ := h.2
    refine ⟨x.succAbove (e.symm i), x.succAbove (e.symm j),
      (Fin.succAbove_ne _ _).symm,(Fin.succAbove_ne _ _).symm,?_,?_⟩
    · intro eq
      exact hij (e.symm.injective (Fin.succAbove_right_injective eq))
    · simpa only [ch.rooted_frame H x e,Equiv.apply_symm_apply] using hh

theorem excludes_of_deletions (ch : TriangleChart) (H : Blocks 10)
    (witness : ∀ x : Fin 10, ∃ (e : Equiv.Perm (Fin 9)) (k : ℕ),
      ch.Admitted (rename e (deleteVertexFamily x H)) k) : False := by
  classical
  choose e k hk using witness
  obtain ⟨x,_,hmin⟩ := Finset.exists_min_image Finset.univ k Finset.univ_nonempty
  have hr := fun x => ch.realized H x (e x) (k x) (hk x)
  obtain ⟨y,z,hxy,hxz,hyz,ht⟩ := (hr x).2
  have ha := (hr y).1 (k x) (hmin y (Finset.mem_univ _)) x z hxy.symm hyz hxz
  have hb := (hr z).1 (k x) (hmin z (Finset.mem_univ _)) x y hxz.symm hyz.symm hxy
  rw [ch.color_comm H y x z] at ha
  rw [ch.color_comm H z x y,ch.color_comm H z y x] at hb
  exact ht _ ha hb

theorem excludes (ch : TriangleChart) (boundary : ch.NineBoundary) (H : Blocks 10)
    (hU : FourUniform H) (h20 : H.card = 20) (bad : HasDeficientExtension H)
    (regular : ∀ z, vertexDegree H z = 8) (cap : Capped 4 H) : False := by
  classical
  have witness (x : Fin 10) : ∃ (e : Equiv.Perm (Fin 9)) (k : ℕ),
      ch.Admitted (rename e (deleteVertexFamily x H)) k := by
    obtain ⟨hc,hu,hbad⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 x H
    rw [h20,regular] at hc
    refine boundary _ (hu hU) hc
      ((deficient_extension_iff_strict_separator _).mpr
        (hbad ((deficient_extension_iff_strict_separator H).mp bad))) ?_ (capped_delete cap x)
    intro j
    have hd := degree_delete_add_codegree H x j
    rw [regular] at hd
    have hm := cap x (x.succAbove j) (Fin.succAbove_ne x j).symm
    omega
  exact ch.excludes_of_deletions H witness

end TriangleChart

/-- Regularity, the eight-point cuts, and the nine-point triangle chart
exclude a deficient ten-point family. -/
theorem regular_impossible (upper : fcFour 8 ≤ 12) (high : HighBoundary)
    (ch : TriangleChart) (nine : ch.NineBoundary)
    (H : Blocks 10) (hu : FourUniform H) (h20 : H.card = 20)
    (bad : HasDeficientExtension H) (reg : ∀ z, vertexDegree H z = 8) : False := by
  have sep := (deficient_extension_iff_strict_separator H).mp bad
  obtain ⟨x,j,c,hp⟩ := regular_pair H hu h20 reg (by
    intro x j
    obtain ⟨_,hu1,hs1⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 x H
    obtain ⟨_,hu2,hs2⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 j (deleteVertexFamily x H)
    refine Nat.le_of_lt_succ (Nat.lt_of_not_ge ?_)
    intro hcard
    exact (fc_four_forcing_threshold 8 12).mp upper _ (hu2 (hu1 hu)) hcard
      ((deficient_extension_iff_strict_separator _).mpr (hs2 (hs1 sep))))
  exact ch.excludes nine H hu h20 bad reg
    (fun u v huv => (hp.maximal u v huv).trans (profile_at_most_four high H hu h20 bad x j c hp))

theorem regular_covered (upper : fcFour 8 ≤ 12) (high : HighBoundary)
    (ch : TriangleChart) (nine : ch.NineBoundary)
    (H : Blocks 10) (hu : FourUniform H) (h20 : H.card = 20)
    (bad : HasDeficientExtension H) (reg : ∀ z, vertexDegree H z = 8) :
    Covered H FCPositive.survivors :=
  (regular_impossible upper high ch nine H hu h20 bad reg).elim

#print axioms regular_covered

end ThreeProblems.FCRegular
