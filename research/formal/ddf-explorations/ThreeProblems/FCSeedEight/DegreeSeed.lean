import FCExact.SmallCoverage

/-! # Minimum-degree reduction for the nine-block seed -/

namespace ThreeProblems.FCSeedEight.Bounded

open ThreeProblems.FCExact
open ThreeProblems.FCExact.Catalogue
open ThreeProblems.FCExact.SmallCoverage
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

set_option maxRecDepth 65536

def codes9 : Packed.Pages := #[#[0xf0e4e2e1d8d2d1cc0f,0xe8e4e2e1d8d4d2d10f,0xf0e8e4e2e1d8d4d20f,0xf0e8e4e2e1d8c91e17,0xf0e8e2e1d8ccc93617,0xf0e8e4e2e1c61e1d1b,0xf0e8e4e2e1d4cc1e1b,0xf0e8e4e2d4ccc6391b,0xf0e8e2e1d4ccc53a1b,0xf0e8e4e2d4ccc53a1b,0xf0e8e4e1d4ccc63a1b,0xf0e8e4e1d2cac63c1d,0xf0e8e4e2d2cac63c1d,0xf0e8e4e2e1d2ca3c1d,0xf0e8e4e2e1d4d2ca1d,0xf0e8e4e2e1d1c33c1e,0xf0e8e4e2e1d1c9c61e,0xf0e8e2d8d4d1ccca27,0xf0e8e1d8d4d2ccca27,0xf0e4d8d4d2d12e2d2b,0xf0e2e1d8d4d2d12e2d,0xf0e8e2d8d4d2d12e2d,0xf0e4e2e1d8d2d12e2d,0xe8e4e2e1d8d4d2d12e,0xf0e8e4e1d8d4d2d12e,0xf0e8e4e2d8d4d2d12e,0xf0e8e4e2e1d8d4d12e,0xf0e8e4e2e1d8d4d22e,0xf0e8d8cccac9363533,0xf0e8e4e2d8ccca3533,0xe8e4d8d4c9c6c53a33,0xf0e8e4d8d4cccac633,0xe4e2d4d2cccac33c39,0xe4d8b89c9a99666563,0xf08e8d8b8778747271,0xf0e8e4e2e18b877874,0xf0e8d8cccac9b4b2b1,0xf0e8e4e2e1d8d4ccc3,0xf0e8e4e1d8d4d1cac6,0xe4e2e1d4d2d1cccac9,0xe8e4e2e1d4d2d1ccca,0xf0e4e2e1d8d4d1ccca,0xf0e8e2e1d8d4d1ccca,0xf0e8e4e2e1d4d1ccca,0xf0e4e2e1d8d4d2ccca,0xf0e8e4e1d8d4d2ccca,0xf0e8e4e2d8d4d2ccca,0xf0e8e4e2e1d4d2ccca,0xe8e4e2e1d8d4d2d1cc,0xf0e8e4e2e1d8d2d1cc,0xf0e8e4e2e1d8d4d2cc,0xf0e8e4e2e1d8d4d2d1]]

theorem codes9_rows : (Packed.rows 9 codes9).toList = Eight.keep9.toList := by decide +kernel

theorem fromAll {k : Nat} {old : Array (List Nat)} (h : GoodLayer k old) :
    Good 9 k codes9 old := by
  intro b hb
  obtain ⟨bounds,cover⟩ := h b hb
  refine ⟨bounds,?_⟩
  intro H size bad _lo _hi base L sort count present
  simpa only [codes9_rows] using cover H size bad base L sort count present

theorem reduce_min
    (c5 : Covers 7 5 Seven.keep5.toList) (c6 : Covers 7 6 Seven.keep6.toList)
    (c7 : Covers 7 7 Seven.keep7.toList) (c8 : Covers 7 8 Seven.keep8.toList)
    (c9 : Covers 7 9 Seven.keep9.toList)
    (h5 : Good 9 5 codes9 Seven.keep5) (h6 : Good 9 6 codes9 Seven.keep6)
    (h7 : Good 9 7 codes9 Seven.keep7) (h8 : Good 9 8 codes9 Seven.keep8)
    (h9 : Good 9 9 codes9 Seven.keep9) : Covers 8 9 Eight.keep9.toList := by
  rw [←codes9_rows]
  intro H hu size bad
  obtain ⟨x,hm,hd⟩ := (fourUniform_degree_sum_and_min_degree H hu).2 (by decide)
  rw [size] at hd
  rcases (show vertexDegree H x = 4 ∨ vertexDegree H x = 3 ∨ vertexDegree H x = 2 ∨
      vertexDegree H x = 1 ∨ vertexDegree H x = 0 by omega) with hd | hd | hd | hd | hd
  · exact SmallCoverage.reduce_degree Seven.keep5 c5 h5 H hu size bad x hm (by omega)
  · exact SmallCoverage.reduce_degree Seven.keep6 c6 h6 H hu size bad x hm (by omega)
  · exact SmallCoverage.reduce_degree Seven.keep7 c7 h7 H hu size bad x hm (by omega)
  · exact SmallCoverage.reduce_degree Seven.keep8 c8 h8 H hu size bad x hm (by omega)
  · exact SmallCoverage.reduce_degree Seven.keep9 c9 h9 H hu size bad x hm (by omega)

#print axioms reduce_min

end ThreeProblems.FCSeedEight.Bounded
