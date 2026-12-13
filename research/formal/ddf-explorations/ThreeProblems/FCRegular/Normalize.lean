import FCSearch.Twenty
import FCSearch.Augment
import FCExact.Catalogue

/-!
# A regular family with two marked vertices

The two markings give a four-uniform core, two triple systems and a simple
graph on eight points. The four parts use the same labeling of the core.
Their cardinalities and the inherited codegree bound survive relabeling.
-/

namespace ThreeProblems.FCRegular

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCSearch ThreeProblems.FCSearch.Augment ThreeProblems.FCExact.Catalogue

set_option maxHeartbeats 1400000

def Uniform {n : ℕ} (k : ℕ) (B : Blocks n) : Prop := ∀ a ∈ B, a.card = k

def Capped {n : ℕ} (c : ℕ) (B : Blocks n) : Prop := ∀ u v, u ≠ v → codegree B u v ≤ c

theorem capped_delete {n : ℕ} {H : Blocks (n+1)} {c : ℕ} (hc : Capped c H) (x : Fin (n+1)) :
    Capped c (deleteVertexFamily x H) := by
  intro u v hne
  refine le_trans ?_ (hc (x.succAbove u) (x.succAbove v)
    (fun he => hne (Fin.succAbove_right_injective he)))
  unfold codegree deleteVertexFamily
  simp only [Finset.filter_image]
  refine Finset.card_image_le.trans (Finset.card_le_card ?_)
  intro a ha
  simpa only [Finset.mem_filter,pullbackSet,Finset.mem_univ,true_and] using
    (show (((a ∈ H ∧ x ∉ a) ∧ x.succAbove u ∈ a) ∧ x.succAbove v ∈ a) →
      (a ∈ H ∧ x.succAbove u ∈ a) ∧ x.succAbove v ∈ a from
        fun h => ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩) (by simpa [pullbackSet] using ha)

theorem codegree_rename {n : ℕ} (H : Blocks n) (e : Equiv.Perm (Fin n)) (u v : Fin n) :
    codegree (rename e H) (e u) (e v) = codegree H u v := by
  simp only [codegree,rename,Finset.filter_map,Finset.card_map]
  congr 1
  ext a
  simp [Function.comp_apply,Equiv.finsetCongr_apply]

theorem capped_rename {n : ℕ} {H : Blocks n} {c : ℕ} (hc : Capped c H) (e : Equiv.Perm (Fin n)) :
    Capped c (rename e H) := by
  intro u v hne
  obtain ⟨i,rfl⟩ := e.surjective u
  obtain ⟨j,rfl⟩ := e.surjective v
  rw [codegree_rename]
  exact hc i j (fun h => hne (congrArg e h))

private theorem pullback_map {n : ℕ} (x : Fin (n+1)) (a : Finset (Fin (n+1))) :
    (pullbackSet x a).map x.succAboveEmb = a.erase x := by
  ext v
  by_cases he : v = x
  · subst v
    simp [Finset.mem_map,Fin.succAbove_ne]
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq he
    change x.succAboveEmb i ∈ _ ↔ _
    rw [Finset.mem_map']
    simp [pullbackSet, Fin.succAbove_ne]

theorem embed_deleted {n : ℕ} (x : Fin (n+1)) {H : Blocks (n+1)} {s : Finset (Fin n)}
    (hs : s ∈ deleteVertexFamily x H) : s.map x.succAboveEmb ∈ H := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨hm,hn⟩ := Finset.mem_filter.mp ha
  rwa [pullback_map,Finset.erase_eq_of_notMem hn]

private theorem incident_rank {n k : ℕ} {H : Blocks (n+1)} (h : Uniform (k+1) H)
    (x : Fin (n+1)) : Uniform k (incident x H) := by
  intro s hs
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨hh,hx⟩ := Finset.mem_filter.mp ha
  have hc := congrArg Finset.card (pullback_map x a)
  simpa [Finset.card_erase_of_mem hx,h a hh] using hc

private theorem deleted_rank {n k : ℕ} {H : Blocks (n+1)} (h : Uniform k H)
    (x : Fin (n+1)) : Uniform k (deleteVertexFamily x H) := by
  intro s hs
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨hh,hx⟩ := Finset.mem_filter.mp ha
  have hc := congrArg Finset.card (pullback_map x a)
  simpa [Finset.erase_eq_of_notMem hx,h a hh] using hc

private theorem rename_rank {n k : ℕ} {H : Blocks n} (h : Uniform k H)
    (e : Equiv.Perm (Fin n)) : Uniform k (rename e H) := by
  intro s hs
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hs
  simpa using h a ha

private theorem incident_degree {n : ℕ} (H : Blocks (n+1)) (x : Fin (n+1)) (j : Fin n) :
    vertexDegree (incident x H) j = codegree H x (x.succAbove j) := by
  have he : (incident x H).filter (j ∈ ·) = incident x (H.filter (x.succAbove j ∈ ·)) := by
    unfold incident
    rw [Finset.filter_image]
    congr 1
    ext a
    simp [pullbackSet,and_comm,and_left_comm]
  rw [vertexDegree,he,card_incident,codegree_comm]
  rfl

/-- The marked pair forms the last two points in the restored family. -/
def join (B L R E : Blocks 8) : Blocks 10 := restore (restore B L) (restore R E)

structure Parts (B L R E : Blocks 8) (c : ℕ) : Prop where
  coreCard : B.card = 4+c
  leftCard : L.card = 8-c
  rightCard : R.card = 8-c
  edgeCard : E.card = c
  coreRank : Uniform 4 B
  leftRank : Uniform 3 L
  rightRank : Uniform 3 R
  edgeRank : Uniform 2 E
  coreCap : Capped c B

theorem normalized_pair (H : Blocks 10) (hU : FourUniform H) (x : Fin 10) (j : Fin 9) (c : ℕ)
    (hp : PairProfile H x j c) (e : Equiv.Perm (Fin 8)) :
    let B := rename e (deleteVertexFamily j (deleteVertexFamily x H))
    ∃ L R E : Blocks 8, Parts B L R E c ∧
      rename (liftLabels x (liftLabels j e)) H = join B L R E := by
  let U := deleteVertexFamily x H
  let T := incident x H
  let L := incident j U
  let R := deleteVertexFamily j T
  let E := incident j T
  have huc : Uniform 4 U := deleted_rank hU x
  have htc : Uniform 3 T := incident_rank hU x
  have hj := degree_delete_add_codegree H x j
  rw [hp.regular,hp.exact] at hj
  have ht : vertexDegree T j = c := (incident_degree H x j).trans hp.exact
  refine ⟨rename e L,rename e R,rename e E,?_,?_⟩
  · refine ⟨by simpa [rename] using hp.core,?_,?_,?_,rename_rank (deleted_rank huc j) e,
      rename_rank (incident_rank huc j) e,rename_rank (deleted_rank htc j) e,
      rename_rank (incident_rank htc j) e,
      capped_rename (capped_delete (capped_delete hp.maximal x) j) e⟩
    · simp only [rename,Finset.card_map,L,card_incident]
      change vertexDegree (deleteVertexFamily x H) j = 8-c
      omega
    · simp only [rename,Finset.card_map,R,(subfamily_and_vertex_deletion_preserve_nonFC.2 j T).1,
        ht,T,card_incident,hp.regular]
    · simp only [rename,Finset.card_map,E,card_incident,ht]
  · dsimp only [join,rename]
    rw [restore_family x (liftLabels j e) H,restore_family j e U,restore_family j e T]

end ThreeProblems.FCRegular
