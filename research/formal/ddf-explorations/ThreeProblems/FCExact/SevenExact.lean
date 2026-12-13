import FCExact.Seven
import FCBulk.ConeSevenFoundation

/-! The sharp threshold and the unique deficient nine-block class on seven points. -/

namespace ThreeProblems.FCExact.Seven

open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem exact_seven : fcFour 7 = 10 :=
  exact_value ThreeProblems.FCBulk.ConeSevenFoundation.checked

def extremal9 : List Nat := [101,102,105,106,108,113,114,116,120]

theorem extremal_deficient : HasDeficientExtension (unpack 7 extremal9) := by
  let G := unpack 7 extremal9
  apply deficient_of_basis G (fun i => G.filter (i ∈ ·))
    (fun i => ([104,104,174,174,174,771,771] : List Nat)[i.val]?.getD 0)
  · decide +kernel
  · decide +kernel

theorem extremal_iff {H : Family (Fin 7)} (uniform : FourUniform H) (size : H.card=9) :
    HasDeficientExtension H ↔ UpTo H extremal9 := by
  constructor
  · intro bad
    obtain ⟨r,hr,iso⟩ := covers9 ThreeProblems.FCBulk.ConeSevenFoundation.checked H uniform size bad
    have singleton : keep9.toList=[extremal9] := by decide +kernel
    exact (List.mem_singleton.mp (singleton ▸ hr)) ▸ iso
  · rintro ⟨e,he⟩
    have bad : HasDeficientExtension (rename e H) := he.symm ▸ extremal_deficient
    simpa [rename_trans] using deficient_rename e.symm bad

#print axioms exact_seven
#print axioms extremal_iff

end ThreeProblems.FCExact.Seven
