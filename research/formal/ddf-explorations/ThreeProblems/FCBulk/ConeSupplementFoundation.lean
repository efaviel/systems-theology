import FCBulk.ConeBits
import FCBulk.ConeSeeds
import FCBulk.ConePriorProofs
import FCBulk.ConeFive00
import FCBulk.ConeFivePack00
import FCBulk.ConeFivePack01
import FCBulk.ConeOtherPack00
import FCBulk.ConeOtherPack01
import FCBulk.ConeSupplementVolume00
import FCBulk.ConeSupplementVolume01
import FCBulk.ConeSupplementVolume02
import FCBulk.ConeSupplementVolume03

namespace ThreeProblems.FCBulk.ConeSupplementFoundation
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def available : List Nat := (ConeSeeds.ids ++ (ConePriorProofs.ids ++ (ConeFive00.ids ++ (ConeFive01.ids ++ (ConeFive02.ids ++ (ConeFive03.ids ++ (ConeFive04.ids ++ (ConeFive05.ids ++ (ConeOther00.ids ++ (ConeOther01.ids ++ (ConeOther02.ids ++ (ConeOther03.ids ++ (ConeOther04.ids ++ (ConeSupplement00.ids ++ (ConeSupplement01.ids ++ (ConeSupplement02.ids ++ (ConeSupplement03.ids ++ (ConeSupplement04.ids ++ (ConeSupplement05.ids ++ (ConeSupplement06.ids ++ (ConeSupplement07.ids ++ (ConeSupplement08.ids ++ (ConeSupplement09.ids ++ (ConeSupplement10.ids ++ (ConeSupplement11.ids ++ (ConeSupplement12.ids ++ (ConeSupplement13.ids ++ (ConeSupplement14.ids ++ (ConeSupplement15.ids ++ (ConeSupplement16.ids ++ (ConeSupplement17.ids ++ (ConeSupplement18.ids ++ (ConeSupplement19.ids ++ (ConeSupplement20.ids ++ (ConeSupplement21.ids ++ (ConeSupplement22.ids ++ (ConeSupplement23.ids ++ (ConeSupplement24.ids ++ (ConeSupplement25.ids ++ (ConeSupplement26.ids ++ (ConeSupplement27.ids ++ (ConeSupplement28.ids ++ (ConeSupplement29.ids ++ (ConeSupplement30.ids ++ (ConeSupplement31.ids ++ (ConeSupplement32.ids ++ (ConeSupplement33.ids ++ (ConeSupplement34.ids ++ (ConeSupplement35.ids ++ (ConeSupplement36.ids ++ (ConeSupplement37.ids ++ (ConeSupplement38.ids ++ (ConeSupplement39.ids ++ (ConeSupplement40.ids ++ (ConeSupplement41.ids ++ (ConeSupplement42.ids ++ (ConeSupplement43.ids ++ (ConeSupplement44.ids ++ (ConeSupplement45.ids ++ (ConeSupplement46.ids ++ (ConeSupplement47.ids ++ (ConeSupplement48.ids ++ ConeSupplement49.ids))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem available_checked : goodSources available :=
  joinSources ConeSeeds.checked (joinSources ConePriorProofs.checked (joinSources ConeFive00.checked (joinSources ConeFive01.checked (joinSources ConeFive02.checked (joinSources ConeFive03.checked (joinSources ConeFive04.checked (joinSources ConeFive05.checked (joinSources ConeOther00.checked (joinSources ConeOther01.checked (joinSources ConeOther02.checked (joinSources ConeOther03.checked (joinSources ConeOther04.checked (joinSources ConeSupplement00.checked (joinSources ConeSupplement01.checked (joinSources ConeSupplement02.checked (joinSources ConeSupplement03.checked (joinSources ConeSupplement04.checked (joinSources ConeSupplement05.checked (joinSources ConeSupplement06.checked (joinSources ConeSupplement07.checked (joinSources ConeSupplement08.checked (joinSources ConeSupplement09.checked (joinSources ConeSupplement10.checked (joinSources ConeSupplement11.checked (joinSources ConeSupplement12.checked (joinSources ConeSupplement13.checked (joinSources ConeSupplement14.checked (joinSources ConeSupplement15.checked (joinSources ConeSupplement16.checked (joinSources ConeSupplement17.checked (joinSources ConeSupplement18.checked (joinSources ConeSupplement19.checked (joinSources ConeSupplement20.checked (joinSources ConeSupplement21.checked (joinSources ConeSupplement22.checked (joinSources ConeSupplement23.checked (joinSources ConeSupplement24.checked (joinSources ConeSupplement25.checked (joinSources ConeSupplement26.checked (joinSources ConeSupplement27.checked (joinSources ConeSupplement28.checked (joinSources ConeSupplement29.checked (joinSources ConeSupplement30.checked (joinSources ConeSupplement31.checked (joinSources ConeSupplement32.checked (joinSources ConeSupplement33.checked (joinSources ConeSupplement34.checked (joinSources ConeSupplement35.checked (joinSources ConeSupplement36.checked (joinSources ConeSupplement37.checked (joinSources ConeSupplement38.checked (joinSources ConeSupplement39.checked (joinSources ConeSupplement40.checked (joinSources ConeSupplement41.checked (joinSources ConeSupplement42.checked (joinSources ConeSupplement43.checked (joinSources ConeSupplement44.checked (joinSources ConeSupplement45.checked (joinSources ConeSupplement46.checked (joinSources ConeSupplement47.checked (joinSources ConeSupplement48.checked (ConeSupplement49.checked))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem included : rowsIncluded (List.range' 1284 1416) available = true := by decide +kernel
theorem indexed : goodSources (List.range' 1284 1416) := maskedSources available_checked included
theorem checked (A : List Nat) (hm : A ∈ supplement) :
    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension
      (ThreeProblems.FCDual.maskFamily 8 A) := by
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hm
  have ie : i < 1416 := hi
  have h := sourceOnEight (i := 1284+i) (by omega)
    (indexed _ (List.mem_range'.mpr ⟨i,ie,by simp⟩))
  simpa [smallEightRow,show ¬1284+i<1284 by omega,Array.getElem?_eq_getElem hi] using h

#print axioms checked
end ThreeProblems.FCBulk.ConeSupplementFoundation
