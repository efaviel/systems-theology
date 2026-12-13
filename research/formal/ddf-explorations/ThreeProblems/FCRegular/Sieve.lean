import FCRegular.Fingerprint

/-!
# Reconstructing the nine-point chart from its catalogue

Each layer is computed only from the nine-point families that remain.
A representative removed at the next layer has a row edge with no common
neighbor. An empty final layer supplies every removal rank and witness.
-/

namespace ThreeProblems.FCRegular.Sieve

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCSearch ThreeProblems.FCRegular.Fingerprint

set_option maxHeartbeats 2400000

abbrev Edge := ℕ × ℕ
abbrev Pairs := Finset Edge
abbrev Candidates := Finset (Blocks 9)

def rowEdges (ch : TriangleChart) (B : Blocks 9) : Pairs :=
  (Finset.univ.filter (fun p : Fin 9 × Fin 9 => p.1 ≠ p.2)).image
    (fun p => (ch.rooted B p.1 p.2,ch.rooted B p.2 p.1))

def graph (ch : TriangleChart) (s : Candidates) : Pairs := s.biUnion (rowEdges ch)

def hasTriangle (g : Pairs) (p : Edge) : Prop :=
  ∃ q ∈ g, q.1 = p.1 ∧ (p.2,q.2) ∈ g

instance (g : Pairs) (p : Edge) : Decidable (hasTriangle g p) := by
  unfold hasTriangle
  infer_instance

def step (ch : TriangleChart) (s : Candidates) : Candidates :=
  let g := graph ch s
  s.filter (fun B => ∀ p ∈ rowEdges ch B, hasTriangle g p)

def layer (ch : TriangleChart) (s : Candidates) : ℕ → Candidates
  | 0 => s
  | n+1 => step ch (layer ch s n)

def chart (ch : TriangleChart) (s : Candidates) : TriangleChart :=
  { ch with arc := fun n a b => (a,b) ∈ graph ch (layer ch s n) }

private theorem back {ch : TriangleChart} {s : Candidates} {n m : ℕ} (h : n ≤ m) :
    layer ch s m ⊆ layer ch s n := by
  induction m, h using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ m _ ih =>
    intro B hB
    exact ih (Finset.mem_filter.mp hB).1

private theorem removal {ch : TriangleChart} {s : Candidates} {B : Blocks 9}
    (hB : B ∈ s) {N : ℕ} (out : B ∉ layer ch s N) :
    ∃ k, B ∈ layer ch s k ∧ B ∉ layer ch s (k+1) := by
  induction N with
  | zero => exact (out hB).elim
  | succ n ih =>
    by_cases h : B ∈ layer ch s n
    · exact ⟨n,h,out⟩
    · exact ih h

theorem certificate {ch : TriangleChart} {s : Candidates} {B : Blocks 9} (hB : B ∈ s)
    {N : ℕ} (exhausted : layer ch s N = ∅) : ∃ k, (chart ch s).Admitted B k := by
  obtain ⟨k,hin,hout⟩ := removal hB (by rw [exhausted]; simp)
  have bad : ¬∀ p ∈ rowEdges ch B, hasTriangle (graph ch (layer ch s k)) p := by
    intro h
    exact hout (Finset.mem_filter.mpr ⟨hin,h⟩)
  push Not at bad
  obtain ⟨p,hp,ht⟩ := bad
  obtain ⟨⟨i,j⟩,hb,rfl⟩ := Finset.mem_image.mp hp
  have hij : i ≠ j := (Finset.mem_filter.mp hb).2
  refine ⟨k,?_,i,j,hij,?_⟩
  · intro l hl u v huv
    apply Finset.mem_biUnion.mpr
    exact ⟨B,back hl hin,Finset.mem_image.mpr ⟨(u,v),by simp [huv],rfl⟩⟩
  · intro t h1 h2
    exact ht ⟨(_,t),h1,rfl,h2⟩

/-- The full ten-point regular conclusion follows from the empty eight-round
nine-point sieve, even when the input cover also lists positive families. -/
theorem regular_covered_of_empty (upper : fcFour 8 ≤ 12) (high : HighBoundary)
    (rows red : List (List ℕ)) (cover : DegreeRestrictedCover (rows++red))
    (positive : ∀ r ∈ red, ¬ HasDeficientExtension (unpack 9 r))
    (ch : TriangleChart) (N : ℕ)
    (exhausted : layer ch ((rows.map (unpack 9)).toFinset) N = ∅)
    (H : Blocks 10) (hu : FourUniform H) (h20 : H.card = 20)
    (bad : HasDeficientExtension H) (reg : ∀ z, vertexDegree H z = 8) :
    Covered H FCPositive.survivors := by
  let s := (rows.map (unpack 9)).toFinset
  apply regular_covered upper high (chart ch s) _ H hu h20 bad reg
  apply boundary_of_rows _ (rows++red) cover
  intro r hr
  rcases List.mem_append.mp hr with hs | hs
  · right
    exact certificate (B := unpack 9 r)
      (List.mem_toFinset.mpr (List.mem_map_of_mem (f := unpack 9) hs)) exhausted
  · exact Or.inl (positive r hs)

#print axioms regular_covered_of_empty

end ThreeProblems.FCRegular.Sieve
