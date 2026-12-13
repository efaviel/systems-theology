import FCRegular.TenData
import FCRegular.TwinPrune

/-! The size-nine catalogue on eight points suffices for every high-codegree pair core. -/

namespace ThreeProblems.FCRegular

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCSearch ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual

namespace Ten

private theorem certified {s : List ℕ} (hs : s ∈ FCExact.Eight.keep9.toList) :
    ∃ r ∈ rows,r.blocks=s := by
  rw [←matches_seeds] at hs
  exact List.mem_map.mp hs

private theorem known {H : Blocks 8} (h : Covered H FCExact.Eight.keep9.toList) :
    palette.testBit (score H)=true := by
  obtain ⟨s,hs,e,he⟩ := h
  obtain ⟨r,hr,rfl⟩ := certified hs
  rw [←score_rename e H,he]
  have ok := List.all_eq_true.mp verified r hr
  simp only [closed,Bool.and_eq_true] at ok
  exact ok.1.2

theorem ten_from_nine (nine : Covers 8 9 FCExact.Eight.keep9.toList) : TenObstruction := by
  intro H uniform size degree cap bad
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (by omega : 0<H.card)
  let K := H.erase b
  have eraseSize : K.card=9 := by simp [K,Finset.card_erase_of_mem hb,size]
  obtain ⟨s,hs,e,he⟩ := nine K (fun a ha => uniform a (Finset.mem_of_mem_erase ha))
    eraseSize (deficient_subset (Finset.erase_subset _ _) bad)
  obtain ⟨r,hr,rfl⟩ := certified hs
  obtain ⟨a,ha,amask⟩ := FCExact.Eight.all_four (e.finsetCongr b) (by simpa using uniform b hb)
  have same : rename e H = insert (maskSet 8 a) (unpack 8 r.blocks) := by
    rw [amask,←he,←rename_insert,show insert b K=H from Finset.insert_erase hb]
  have fresh : maskSet 8 a ∉ unpack 8 r.blocks := by
    rw [amask,←he]
    intro hm
    change e.finsetCongr.toEmbedding b ∈ K.map e.finsetCongr.toEmbedding at hm
    obtain ⟨z,hz,eq⟩ := Finset.mem_map.mp hm
    exact Finset.notMem_erase b H (Eq.mp (congrArg (fun t => t∈K) (e.finsetCongr.injective eq)) hz)
  apply rejects (List.all_eq_true.mp verified r hr) ha fresh
  · dsimp only
    intro i j
    rw [←same]
    obtain ⟨u,rfl⟩ := e.surjective i
    obtain ⟨v,rfl⟩ := e.surjective j
    rw [codegree_rename]
    by_cases eq : u=v
    · subst v
      simpa [codegree,vertexDegree,Finset.filter_filter] using degree u
    · simpa [eq] using cap u v eq
  · dsimp only
    intro b' hb'
    rw [←same] at hb' ⊢
    apply known
    apply nine
    · intro t ht
      obtain ⟨g,hg,rfl⟩ := Finset.mem_map.mp (Finset.mem_of_mem_erase ht)
      simpa using uniform g hg
    · rw [Finset.card_erase_of_mem hb',rename,Finset.card_map,size]
    · exact deficient_subset (Finset.erase_subset _ _) (deficient_rename e bad)

end Ten

theorem regular_impossible_from_seed (nine : Covers 8 9 FCExact.Eight.keep9.toList)
    (ch : TriangleChart) (boundary : ch.NineBoundary) (H : Blocks 10)
    (hu : FourUniform H) (hc : H.card=20) (bad : HasDeficientExtension H)
    (reg : ∀ z,vertexDegree H z=8) : False :=
  regular_impossible_from_ten nine (Ten.ten_from_nine nine) ch boundary H hu hc bad reg

#print axioms Ten.ten_from_nine
#print axioms regular_impossible_from_seed

end ThreeProblems.FCRegular
