import FCAnchors.SymmetricSix
import FCAnchors.Reduction
import FCNineCover.Data13

/-! A spanning FC family of six four-sets on nine points and its catalogue images. -/

namespace ThreeProblems.FCAnchors

open ThreeProblems.FCNineCover
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem spanning_six_fc : ∃ G : Family (Fin 9),
    FourUniform G ∧ G.card = 6 ∧ (∀ x : Fin 9, ∃ s ∈ G, x ∈ s) ∧ ¬HasDeficientExtension G := by
  refine ⟨maskFamily 9 SymmetricSix.generators, ?_, ?_, ?_, SymmetricSix.positive⟩
  · unfold FourUniform
    decide +kernel
  · decide +kernel
  · decide +kernel

def symmetricSixIds : List ℕ := [
    199,495,794,1138,1199,1201,1233,1625,1631,1834,1866,2107,
    2289,2338,2339,2340,2366,2417,2461,2496,2497,2564,2591,2673,
    2720,2742,2852,3122,3237,3305,3349,3423,3443,3445,3506,3523,
    3560,3562,3565,3567]

private def symmetricSixCodes : List ℕ := [
    0x234876510,0x874310265,0x63187524,0x873261054,0x63187542,0x287365104,0x268731054,0x268713054,0x867312054,0x813427650,0x876315024,0x867312054,
    0x831675024,0x631875204,0x631875204,0x631875204,0x687310542,0x813764052,0x86312754,0x837106542,0x837106542,0x138764502,0x138476502,0x871432065,
    0x86743125,0x84312765,0x871430652,0x86413752,0x184372650,0x386147052,0x836175420,0x268713054,0x268713054,0x86732154,0x863175024,0x87431652,
    0x681320754,0x638724150,0x86734152,0x368715042]

private theorem images_checked :
    checkRows #[SymmetricSix.generators] []
      (symmetricSixIds.map fun i => keep13[i-1]!) symmetricSixCodes = true := by decide +kernel

theorem symmetric_six_positive (i : ℕ) (h : i ∈ symmetricSixIds) :
    ¬HasDeficientExtension (maskFamily 9 (keep13[i-1]!)) := by
  apply reduce_checked images_checked _ _ (List.mem_map_of_mem h) (by simp)
  intro f hf
  have hx : f = SymmetricSix.generators := by simpa using hf
  simpa [hx] using SymmetricSix.positive

theorem symmetric_six_count : symmetricSixIds.length = 40 ∧ symmetricSixIds.Nodup := by decide +kernel

#print axioms spanning_six_fc
#print axioms symmetric_six_positive

end ThreeProblems.FCAnchors
