import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

/-!
# Reconstructing a family from a marked vertex deletion

An arbitrary permutation taking the deletion to a catalogue representative
extends to the full ground set. Its new last vertex marks the incident triples.
-/

namespace ThreeProblems.FCSearch.Augment

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

variable {n : ℕ}

/-- Coordinates for a marked point and a chosen labeling of its complement. -/
def liftLabels (x : Fin (n+1)) (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  ((finSuccEquiv' x).trans e.optionCongr).trans finSuccEquivLast.symm

@[simp] theorem liftLabels_point (x : Fin (n+1)) (e : Equiv.Perm (Fin n)) :
    liftLabels x e x = Fin.last n := by simp [liftLabels]

@[simp] theorem liftLabels_other (x : Fin (n+1)) (e : Equiv.Perm (Fin n)) (j : Fin n) :
    liftLabels x e (x.succAbove j) = (e j).castSucc := by simp [liftLabels]

def incident (x : Fin (n+1)) (H : Family (Fin (n+1))) : Family (Fin n) :=
  (H.filter (x ∈ ·)).image (pullbackSet x)

private theorem block_congr (x : Fin (n+1)) {a b : Finset (Fin (n+1))}
    (hx : x ∈ a ↔ x ∈ b) (h : pullbackSet x a = pullbackSet x b) : a = b := by
  ext u
  by_cases hu : u = x
  · simpa [hu] using hx
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hu
    have hj := congrArg (fun s : Finset (Fin n) => j ∈ s) h
    simpa [pullbackSet] using hj

theorem card_incident (x : Fin (n+1)) (H : Family (Fin (n+1))) :
    (incident x H).card = vertexDegree H x := by
  unfold incident vertexDegree
  apply Finset.card_image_of_injOn
  intro a ha b hb h
  have hx := (Finset.mem_filter.mp ha).2
  have hy := (Finset.mem_filter.mp hb).2
  exact block_congr x (by simp [hx, hy]) h

def oldBlock (s : Finset (Fin n)) : Finset (Fin (n+1)) := s.map Fin.castSuccEmb

def markedBlock (s : Finset (Fin n)) : Finset (Fin (n+1)) := insert (Fin.last n) (oldBlock s)

def restore (B T : Family (Fin n)) : Family (Fin (n+1)) :=
  B.image oldBlock ∪ T.image markedBlock

private theorem block_formula (x : Fin (n+1)) (e : Equiv.Perm (Fin n)) (a : Finset (Fin (n+1))) :
    a.map (liftLabels x e).toEmbedding =
      (if x ∈ a then markedBlock else oldBlock) ((pullbackSet x a).map e.toEmbedding) := by
  let v := liftLabels x e
  ext z
  obtain ⟨u, rfl⟩ := v.surjective z
  change v u ∈ a.map v.toEmbedding ↔ _
  change v.toEmbedding u ∈ a.map v.toEmbedding ↔ _
  rw [Finset.mem_map']
  by_cases hx : u = x
  · subst u
    by_cases ha : x ∈ a
    · simp [ha, v, markedBlock]
    · simp [ha, v, oldBlock, Fin.castSucc_ne_last]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx
    simp only [v, liftLabels_other]
    by_cases ha : x ∈ a
    · simp [ha, markedBlock, oldBlock, pullbackSet]
    · simp [ha, oldBlock, pullbackSet]

theorem restore_family (x : Fin (n+1)) (e : Equiv.Perm (Fin n)) (H : Family (Fin (n+1))) :
    H.map (liftLabels x e).finsetCongr.toEmbedding =
      restore ((deleteVertexFamily x H).map e.finsetCongr.toEmbedding)
        ((incident x H).map e.finsetCongr.toEmbedding) := by
  ext t
  constructor
  · intro ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp ht
    change a.map (liftLabels x e).toEmbedding ∈ _
    rw [block_formula]
    by_cases hx : x ∈ a
    · rw [ite_eq_left hx]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_map.mpr
        ⟨_, Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨ha,hx⟩,rfl⟩,rfl⟩,rfl⟩)
    · rw [ite_eq_right hx]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_map.mpr
        ⟨_, Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨ha,hx⟩,rfl⟩,rfl⟩,rfl⟩)
  · intro ht
    rcases Finset.mem_union.mp ht with hb | ht
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hs
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ha
      refine Finset.mem_map.mpr ⟨g,(Finset.mem_filter.mp hg).1,?_⟩
      simpa [(Finset.mem_filter.mp hg).2] using block_formula x e g
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hs
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ha
      refine Finset.mem_map.mpr ⟨g,(Finset.mem_filter.mp hg).1,?_⟩
      simpa [(Finset.mem_filter.mp hg).2] using block_formula x e g

theorem incident_uniform (x : Fin (n+1)) (H : Family (Fin (n+1))) (h : FourUniform H) :
    ∀ t ∈ incident x H, t.card = 3 := by
  intro t ht
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hg,hx⟩ := Finset.mem_filter.mp ha
  have hc := congrArg Finset.card (block_formula x (Equiv.refl _) a)
  simp [hx, markedBlock, oldBlock, Fin.castSucc_ne_last, h a hg] at hc
  omega

/-- Every labeled deletion representative occurs as the old part of an
augmentation by precisely the degree's worth of distinct triples. -/
theorem normalized_augmentation (x : Fin (n+1)) (H : Family (Fin (n+1))) (h : FourUniform H)
    (B : Family (Fin n)) (e : Equiv.Perm (Fin n))
    (base : (deleteVertexFamily x H).map e.finsetCongr.toEmbedding = B) :
    ∃ T : Family (Fin n), T.card = vertexDegree H x ∧ (∀ t ∈ T, t.card = 3) ∧
      H.map (liftLabels x e).finsetCongr.toEmbedding = restore B T := by
  let T := (incident x H).map e.finsetCongr.toEmbedding
  refine ⟨T, by simp [T, card_incident], ?_, ?_⟩
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp ht
    simpa using incident_uniform x H h s hs
  · simpa [base,T] using restore_family x e H

#print axioms normalized_augmentation

end ThreeProblems.FCSearch.Augment
