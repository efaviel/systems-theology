import FCExact.WeakSeed

/-! Assemble marked-row evidence without the individual nine-block positive tests. -/

namespace ThreeProblems.FCExact.Weak

open ThreeProblems.FCExact ThreeProblems.FCExact.Catalogue ThreeProblems.FCSeedEight
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

structure Entry (d : Nat) where
  base : List Nat
  verified : Bad7 → LowPositive → SmallCoverage.Row 9 d codes base

theorem group {k : Nat} (old : Array (List Nat)) (data : List (Entry (9-k)))
    (same : old.toList = data.map Entry.base)
    (bounds : old.toList.all (fun r => r.all (fun a => decide (a<128))))
    (b7 : Bad7) (b8 : LowPositive) : SmallCoverage.Good 9 k codes old := by
  intro b hb
  have h := (show b∈old.toList by simpa using hb)
  rw [same] at h
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
  exact ⟨SmallCoverage.widths bounds _ hb,r.verified b7 b8⟩

theorem reduce
    (c5 : Covers 7 5 Seven.keep5.toList) (c6 : Covers 7 6 Seven.keep6.toList)
    (c7 : Covers 7 7 Seven.keep7.toList) (c8 : Covers 7 8 Seven.keep8.toList)
    (c9 : Covers 7 9 Seven.keep9.toList)
    (g5 : SmallCoverage.Good 9 5 codes Seven.keep5) (g6 : SmallCoverage.Good 9 6 codes Seven.keep6)
    (g7 : SmallCoverage.Good 9 7 codes Seven.keep7) (g8 : SmallCoverage.Good 9 8 codes Seven.keep8)
    (g9 : SmallCoverage.Good 9 9 codes Seven.keep9) : Covers 8 9 rows := by
  rw [←packed_eq]
  intro H hu size bad
  obtain ⟨x,least,small⟩ := (fourUniform_degree_sum_and_min_degree H hu).2 (by decide)
  rw [size] at small
  rcases (show vertexDegree H x=4 ∨ vertexDegree H x=3 ∨ vertexDegree H x=2 ∨
      vertexDegree H x=1 ∨ vertexDegree H x=0 by omega) with h|h|h|h|h
  · exact SmallCoverage.reduce_degree Seven.keep5 c5 g5 H hu size bad x least (by omega)
  · exact SmallCoverage.reduce_degree Seven.keep6 c6 g6 H hu size bad x least (by omega)
  · exact SmallCoverage.reduce_degree Seven.keep7 c7 g7 H hu size bad x least (by omega)
  · exact SmallCoverage.reduce_degree Seven.keep8 c8 g8 H hu size bad x least (by omega)
  · exact SmallCoverage.reduce_degree Seven.keep9 c9 g9 H hu size bad x least (by omega)

#print axioms reduce

end ThreeProblems.FCExact.Weak
