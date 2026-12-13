import FCExact.NineLower
import FCNineCover.Data15
import FCAnchors.ConeBatch00
import FCProjection.ThreeInputExceptionsAll
import FCPositive.Survivors

/-! The unique deficient fifteen-block representative on nine points. -/

namespace ThreeProblems.FCExact.Nine

open ThreeProblems.FCExact.Catalogue ThreeProblems.FCNineCover ThreeProblems.FCAnchors
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def extremal15 : List Nat := [71,75,77,78,401,402,404,408,417,418,420,424,432,464,480]

private def row (i : Nat) := (keep15[i]?).getD []

private theorem positive_of {a f : List Nat} (p : Nat)
    (pos : ¬HasDeficientExtension (unpack 9 f)) (valid : Catalogue.valid 9 p)
    (subset : matchesRow 9 p a f false) : ¬HasDeficientExtension (unpack 9 a) := by
  intro h
  exact pos (deficient_subset (matches_subset valid subset) (deficient_rename (permutation valid) h))

private theorem only_index (i : Fin 14) :
    HasDeficientExtension (unpack 9 (row i.val)) → row i.val = extremal15 := by
  fin_cases i
  · intro bad
    apply False.elim
    exact positive_of 36291298566 ConeCertificate.source000 (by decide +kernel) (by decide +kernel) bad
  · intro bad
    apply False.elim
    exact positive_of 36344709921 (_root_.FCPositive.ninePatterns_positive 2) (by decide +kernel) (by decide +kernel) bad
  · intro bad
    apply False.elim
    exact positive_of 36344959776 (_root_.FCPositive.ninePatterns_positive 7) (by decide +kernel) (by decide +kernel) bad
  · intro bad
    apply False.elim
    exact positive_of 36295558401 ConeCertificate.source000 (by decide +kernel) (by decide +kernel) bad
  · intro bad
    apply False.elim
    exact positive_of 36295545936 ConeCertificate.source000 (by decide +kernel) (by decide +kernel) bad
  · intro bad
    apply False.elim
    exact positive_of 36344967696 (_root_.FCPositive.ninePatterns_positive 9) (by decide +kernel) (by decide +kernel) bad
  · intro bad
    apply False.elim
    exact positive_of 36344967696 (_root_.FCPositive.ninePatterns_positive 8) (by decide +kernel) (by decide +kernel) bad
  · intro bad
    apply False.elim
    exact positive_of 36311544336 ConeCertificate.source000 (by decide +kernel) (by decide +kernel) bad
  · intro bad
    apply False.elim
    exact positive_of 36344967696 (_root_.FCPositive.ninePatterns_positive 11) (by decide +kernel) (by decide +kernel) bad
  · intro _
    rfl
  · intro bad
    apply False.elim
    exact positive_of 36343849221 ConeCertificate.source000 (by decide +kernel) (by decide +kernel) bad
  · intro bad
    apply False.elim
    exact positive_of 36342744336 ConeCertificate.source000 (by decide +kernel) (by decide +kernel) bad
  · intro bad
    apply False.elim
    exact positive_of 36342744321 ConeCertificate.source000 (by decide +kernel) (by decide +kernel) bad
  · intro bad
    apply False.elim
    exact positive_of 36343861776 ConeCertificate.exception088 (by decide +kernel) (by decide +kernel) bad

theorem fifteen_classified {r : List Nat} (h : r ∈ keep15.toList) :
    HasDeficientExtension (unpack 9 r) ↔ r = extremal15 := by
  refine ⟨?_, fun eq => eq.symm ▸ nine_deficient⟩
  intro bad
  have hr : r ∈ keep15 := by simpa using h
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hr
  have size : keep15.size = 14 := by decide +kernel
  have eq : row i = keep15[i] := by simp [row,hi]
  exact eq ▸ only_index ⟨i, size ▸ hi⟩ (eq.symm ▸ bad)

theorem singleton15 (cover : Covers 9 15 keep15.toList) : Covers 9 15 [extremal15] := by
  intro H hu hc bad
  obtain ⟨r,hr,e,he⟩ := cover H hu hc bad
  have hrbad : HasDeficientExtension (unpack 9 r) := he ▸ deficient_rename e bad
  exact ⟨extremal15,by simp,e,he.trans (congrArg (unpack 9) ((fifteen_classified hr).mp hrbad))⟩

theorem fifteen_iff (cover : Covers 9 15 keep15.toList) {H : Family (Fin 9)}
    (uniform : FourUniform H) (size : H.card = 15) :
    HasDeficientExtension H ↔ UpTo H extremal15 := by
  constructor
  · intro bad
    obtain ⟨r,mem,iso⟩ := singleton15 cover H uniform size bad
    exact (List.mem_singleton.mp mem) ▸ iso
  · rintro ⟨e,he⟩
    have bad : HasDeficientExtension (rename e H) := he.symm ▸ nine_deficient
    simpa [rename_trans] using deficient_rename e.symm bad

#print axioms fifteen_classified
#print axioms fifteen_iff

end ThreeProblems.FCExact.Nine

