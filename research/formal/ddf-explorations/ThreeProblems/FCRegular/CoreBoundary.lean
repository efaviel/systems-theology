import FCRegular.Normalize
import FCExact.EightData

/-!
# The eight-point boundary at maximum codegree at least five

Among the 52 nine-block representatives, precisely two have maximum codegree
at most five. In both representatives a triple extends to a block with every
one of the other five vertices. Every ten- or eleven-block representative
already exceeds the corresponding maximum codegree.
-/

namespace ThreeProblems.FCRegular

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCSearch ThreeProblems.FCExact.Catalogue ThreeProblems.FCExact.Eight
open ThreeProblems.FCDual

set_option maxHeartbeats 5000000
set_option maxRecDepth 16384

def CompleteTriple {n : ℕ} (B : Blocks n) (T : Finset (Fin n)) : Prop :=
  T.card = 3 ∧ ∀ v, v ∉ T → insert v T ∈ B

private instance {n : ℕ} (B : Blocks n) (T : Finset (Fin n)) : Decidable (CompleteTriple B T) :=
  inferInstanceAs (Decidable (T.card = 3 ∧ ∀ v, v ∉ T → insert v T ∈ B))

private def nineOK (s : List ℕ) : Bool :=
  decide ((∀ i j : Fin 8, i ≠ j → codegree (unpack 8 s) i j ≤ 5) →
    (CompleteTriple (unpack 8 s) (maskSet 8 152) ∨ CompleteTriple (unpack 8 s) (maskSet 8 112)))

private def reject (c : ℕ) (s : List ℕ) : Bool :=
  decide (¬ ∀ i j : Fin 8, i ≠ j → codegree (unpack 8 s) i j ≤ c)

private theorem nine_test : keep9.toList.all nineOK = true := by decide +kernel
private theorem ten_test : keep10.toList.all (reject 6) = true := by decide +kernel
private theorem eleven_test : keep11.toList.all (reject 7) = true := by decide +kernel

private theorem lem_unrename {B : Blocks 8} {e : Equiv.Perm (Fin 8)} {T : Finset (Fin 8)}
    (h : CompleteTriple (rename e B) T) :
    CompleteTriple B (T.map e.symm.toEmbedding) := by
  refine ⟨by simpa using h.1,?_⟩
  intro v hv
  have hne : e v ∉ T := by
    intro hm
    exact hv (Finset.mem_map.mpr ⟨e v,hm,e.symm_apply_apply v⟩)
  obtain ⟨a,ha,he⟩ := Finset.mem_map.mp (h.2 (e v) hne)
  have hmap := congrArg (fun b : Finset (Fin 8) => b.map e.symm.toEmbedding) he
  change (a.map e.toEmbedding).map e.symm.toEmbedding = _ at hmap
  rw [Finset.map_map,Finset.map_insert] at hmap
  have hr : e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl _ := by
    ext i
    simp
  rw [hr] at hmap
  have hfinal : a = insert v (T.map e.symm.toEmbedding) := by simpa using hmap
  exact hfinal ▸ ha

theorem core_nine_triple {B : Blocks 8} (hb : Covered B keep9.toList) (hc : Capped 5 B) :
    ∃ T, CompleteTriple B T := by
  obtain ⟨s,hs,e,he⟩ := hb
  have hn := List.all_eq_true.mp nine_test s hs
  have hd := of_decide_eq_true hn
  have hu := capped_rename hc e
  rw [he] at hu
  rcases hd hu with ht|ht <;> rw [← he] at ht <;> exact ⟨_,lem_unrename ht⟩

theorem core_ten_forbidden {B : Blocks 8} (hb : Covered B keep10.toList) (hc : Capped 6 B) : False := by
  obtain ⟨s,hs,e,he⟩ := hb
  have hn := of_decide_eq_true (List.all_eq_true.mp ten_test s hs)
  exact hn (he ▸ capped_rename hc e)

theorem core_eleven_forbidden {B : Blocks 8} (hb : Covered B keep11.toList) (hc : Capped 7 B) : False := by
  obtain ⟨s,hs,e,he⟩ := hb
  have hn := of_decide_eq_true (List.all_eq_true.mp eleven_test s hs)
  exact hn (he ▸ capped_rename hc e)

end ThreeProblems.FCRegular
