import FCSeedEight.Sieve

/-! # Reduction of the eight-point seed to the checked rows -/

namespace ThreeProblems.FCSeedEight

open ThreeProblems.FCExact
open ThreeProblems.FCExact.Catalogue
open ThreeProblems.FCSearch.Augment
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

def GoodLayer (k : Nat) (rows : Array (List Nat)) : Prop :=
  ∀ b ∈ rows, (∀ a ∈ b, a<128) ∧ RowCovered b (9-k)

private theorem reduce_degree (k : Nat) (rows : Array (List Nat)) (old : Covers 7 k rows.toList)
    (ext : GoodLayer k rows) (H : Family (Fin 8)) (hu : FourUniform H) (hs : H.card = 9)
    (bad : HasDeficientExtension H) (x : Fin 8) (hdeg : k + vertexDegree H x = 9) :
    Covered H Eight.keep9.toList := by
  obtain ⟨count,uniform,deficient⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 x H
  have hcount : (deleteVertexFamily x H).card = k := by omega
  obtain ⟨b,hb,e,he⟩ := old _ (uniform hu) hcount
    ((deficient_extension_iff_strict_separator _).mpr
      (deficient ((deficient_extension_iff_strict_separator _).mp bad)))
  obtain ⟨T,hcard,triples,hrestore⟩ := normalized_augmentation x H hu (unpack 7 b) e he
  obtain ⟨L,hL,hl,hm⟩ := choose_indices pool pool_full triples (B:=unpack 7 b)
  obtain ⟨bounds,covers⟩ := ext b (by simpa using hb)
  let f := liftLabels x e
  have hn : rename f H = restore (unpack 7 b) T := hrestore
  have sz : (restore (unpack 7 b) T).card = 9 := by rw [← hn,rename,Finset.card_map,hs]
  obtain ⟨row,hr,g,hg⟩ := covers _ sz (hn ▸ deficient_rename f bad)
    (fun _ hg => old_in_restore bounds _ hg) L hL (by omega) hm
  exact ⟨row,hr,f.trans g,by rw [← rename_trans, hn,hg]⟩

theorem reduce_seed
    (c5 : Covers 7 5 Seven.keep5.toList) (c6 : Covers 7 6 Seven.keep6.toList)
    (c7 : Covers 7 7 Seven.keep7.toList) (c8 : Covers 7 8 Seven.keep8.toList)
    (c9 : Covers 7 9 Seven.keep9.toList)
    (h5 : GoodLayer 5 Seven.keep5) (h6 : GoodLayer 6 Seven.keep6)
    (h7 : GoodLayer 7 Seven.keep7) (h8 : GoodLayer 8 Seven.keep8)
    (h9 : GoodLayer 9 Seven.keep9) : Covers 8 9 Eight.keep9.toList := by
  intro H hu hs bad
  obtain ⟨x,_,h⟩ := (fourUniform_degree_sum_and_min_degree H hu).2 (by decide)
  rw [hs] at h
  rcases (show vertexDegree H x = 4 ∨ vertexDegree H x = 3 ∨ vertexDegree H x = 2 ∨
      vertexDegree H x = 1 ∨ vertexDegree H x = 0 by omega) with h | h | h | h | h
  · exact reduce_degree 5 _ c5 h5 H hu hs bad x (by omega)
  · exact reduce_degree 6 _ c6 h6 H hu hs bad x (by omega)
  · exact reduce_degree 7 _ c7 h7 H hu hs bad x (by omega)
  · exact reduce_degree 8 _ c8 h8 H hu hs bad x (by omega)
  · exact reduce_degree 9 _ c9 h9 H hu hs bad x (by omega)

#print axioms reduce_seed

end ThreeProblems.FCSeedEight
