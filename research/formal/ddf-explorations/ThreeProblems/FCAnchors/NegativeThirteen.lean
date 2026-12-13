import FCExact.NineLower
import FCDual.SingleCoordinate

/-! The eighteen deficient thirteen-block anchor families. -/

namespace ThreeProblems.FCAnchors

open ThreeProblems.FCDual
open ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def oldFamily : List ℕ := [71,75,77,78,401,402,404,408,417,418,420,424,432,464,480]

private theorem inside_old (g : List ℕ) (p : ℕ) (hv : valid 9 p)
    (hm : matchesRow 9 p oldFamily g false) : HasDeficientExtension (maskFamily 9 g) :=
  deficient_subset (matches_subset hv hm)
    (deficient_rename (permutation hv) ThreeProblems.FCExact.nine_deficient)

private def anchorTests (g : List ℕ) (extra : List (List ℕ)) (i : Fin 9) : Family (Fin 9) :=
  canonical (maskFamily 9 g ∪ maskFamily 9 (extra[i.val]?.getD [])) i

private theorem from_anchor_tests (g : List ℕ) (extra : List (List ℕ)) (m : List ℕ)
    (h : ∀ j : Fin 9, ∑ i : Fin 9, ((m[i.val]?.getD 0 : ℕ) : ℤ) * frequencyRow (anchorTests g extra i) j < 0) :
    HasDeficientExtension (maskFamily 9 g) := by
  rw [deficient_extension_iff_strict_separator, ← poonen_nonFC_iff_strict_separator]
  apply strict_multiplier_excludes_poonen_weight _ _ _ _ h
  intro i
  have ht := stable_canonical (maskFamily 9 g ∪ maskFamily 9 (extra[i.val]?.getD [])) i
  exact ⟨ht.1, fun b hb a ha => ht.2 b hb a (Finset.mem_union_left _ ha)⟩

def bad13row593 : List ℕ := [29,30,417,418,420,424,432,449,450,452,456,464,480]

theorem bad13_593 : HasDeficientExtension (maskFamily 9 bad13row593) :=
  inside_old _ 0x874651032 (by decide +kernel) (by decide +kernel)

def bad13row918 : List ℕ := [30,46,54,60,393,401,417,449,450,452,456,464,480]

theorem bad13_918 : HasDeficientExtension (maskFamily 9 bad13row918) :=
  inside_old _ 0x872061543 (by decide +kernel) (by decide +kernel)

def bad13row1204 : List ℕ := [30,89,417,418,420,424,432,449,450,452,456,464,480]

private def aux13_1204 : List (List ℕ) := [[],[],[],[],[],[416],[448],[416,448],[416,448]]
theorem bad13_1204 : HasDeficientExtension (maskFamily 9 bad13row1204) :=
  from_anchor_tests _ aux13_1204 [46,18,18,67,67,198,247,543,543] (by decide +kernel)

def bad13row1226 : List ℕ := [30,92,417,418,420,424,432,449,450,452,456,464,480]

private def aux13_1226 : List (List ℕ) := [[],[],[],[],[],[416],[448],[416,448],[416,448]]
theorem bad13_1226 : HasDeficientExtension (maskFamily 9 bad13row1226) :=
  from_anchor_tests _ aux13_1226 [5,104,426,426,426,1244,1513,3413,3413] (by decide +kernel)

def bad13row1283 : List ℕ := [30,401,417,418,420,424,432,449,450,452,456,464,480]

private def aux13_1283 : List (List ℕ) := [[],[],[],[],[],[416],[448],[416,448],[416,448]]
theorem bad13_1283 : HasDeficientExtension (maskFamily 9 bad13row1283) :=
  from_anchor_tests _ aux13_1283 [16,5,5,5,20,49,49,184,184] (by decide +kernel)

def bad13row1284 : List ℕ := [39,43,45,402,404,408,432,449,450,452,456,464,480]

theorem bad13_1284 : HasDeficientExtension (maskFamily 9 bad13row1284) :=
  inside_old _ 0x870463215 (by decide +kernel) (by decide +kernel)

def bad13row1844 : List ℕ := [51,53,54,394,396,408,424,449,450,452,456,464,480]

theorem bad13_1844 : HasDeficientExtension (maskFamily 9 bad13row1844) :=
  inside_old _ 0x875360214 (by decide +kernel) (by decide +kernel)

def bad13row2297 : List ℕ := [57,89,105,113,390,394,396,402,404,418,420,450,452]

theorem bad13_2297 : HasDeficientExtension (maskFamily 9 bad13row2297) :=
  inside_old _ 0x870216543 (by decide +kernel) (by decide +kernel)

def bad13row2299 : List ℕ := [57,89,105,120,389,390,394,402,404,418,420,450,452]

theorem bad13_2299 : HasDeficientExtension (maskFamily 9 bad13row2299) :=
  inside_old _ 0x873210654 (by decide +kernel) (by decide +kernel)

def bad13row2563 : List ℕ := [60,92,108,116,390,393,394,401,402,417,418,449,450]

theorem bad13_2563 : HasDeficientExtension (maskFamily 9 bad13row2563) :=
  inside_old _ 0x872016543 (by decide +kernel) (by decide +kernel)

def bad13row2978 : List ℕ := [78,86,90,92,393,401,417,418,420,424,432,449,480]

theorem bad13_2978 : HasDeficientExtension (maskFamily 9 bad13row2978) :=
  inside_old _ 0x876052143 (by decide +kernel) (by decide +kernel)

def bad13row3118 : List ℕ := [83,99,113,114,389,394,396,404,408,420,424,452,456]

theorem bad13_3118 : HasDeficientExtension (maskFamily 9 bad13row3118) :=
  inside_old _ 0x876321054 (by decide +kernel) (by decide +kernel)

def bad13row3265 : List ℕ := [89,105,113,120,390,394,396,402,404,418,420,450,452]

theorem bad13_3265 : HasDeficientExtension (maskFamily 9 bad13row3265) :=
  inside_old _ 0x876210543 (by decide +kernel) (by decide +kernel)

def bad13row3311 : List ℕ := [90,106,114,120,390,393,396,401,404,417,420,449,452]

theorem bad13_3311 : HasDeficientExtension (maskFamily 9 bad13row3311) :=
  inside_old _ 0x876021543 (by decide +kernel) (by decide +kernel)

def bad13row3389 : List ℕ := [99,101,102,393,394,396,401,402,404,424,432,456,464]

theorem bad13_3389 : HasDeficientExtension (maskFamily 9 bad13row3389) :=
  inside_old _ 0x876432105 (by decide +kernel) (by decide +kernel)

def bad13row3799 : List ℕ := [401,402,404,408,417,418,420,424,449,450,452,456,480]

private def aux13_3799 : List (List ℕ) := [[],[],[],[],[],[416],[448],[400,416,448],[400,416,448]]
theorem bad13_3799 : HasDeficientExtension (maskFamily 9 bad13row3799) :=
  from_anchor_tests _ aux13_3799 [31,31,31,31,1537,1570,1570,9383,9383] (by decide +kernel)

def bad13row3802 : List ℕ := [402,404,408,417,418,420,424,449,450,452,456,464,480]

private def aux13_3802 : List (List ℕ) := [[],[],[],[],[],[416],[448],[400,416,448],[400,416,448]]
theorem bad13_3802 : HasDeficientExtension (maskFamily 9 bad13row3802) :=
  from_anchor_tests _ aux13_3802 [5,410,410,410,20263,20685,21108,123771,123771] (by decide +kernel)

def bad13row3803 : List ℕ := [404,408,417,418,420,424,432,449,450,452,456,464,480]

private def aux13_3803 : List (List ℕ) := [[],[],[],[],[],[416],[448],[416,448],[416,448]]
theorem bad13_3803 : HasDeficientExtension (maskFamily 9 bad13row3803) :=
  from_anchor_tests _ aux13_3803 [5,5,606,606,1784,3037,3037,14127,14127] (by decide +kernel)

def signed13Rows : List (List ℕ) := [bad13row593,bad13row918,bad13row1204,bad13row1226,bad13row1283,bad13row1284,bad13row1844,bad13row2297,bad13row2299,bad13row2563,bad13row2978,bad13row3118,bad13row3265,bad13row3311,bad13row3389,bad13row3799,bad13row3802,bad13row3803]

theorem signed13_deficient (a : List ℕ) (h : a ∈ signed13Rows) : HasDeficientExtension (maskFamily 9 a) := by
  simp only [signed13Rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bad13_593
  · exact bad13_918
  · exact bad13_1204
  · exact bad13_1226
  · exact bad13_1283
  · exact bad13_1284
  · exact bad13_1844
  · exact bad13_2297
  · exact bad13_2299
  · exact bad13_2563
  · exact bad13_2978
  · exact bad13_3118
  · exact bad13_3265
  · exact bad13_3311
  · exact bad13_3389
  · exact bad13_3799
  · exact bad13_3802
  · exact bad13_3803

#print axioms signed13_deficient

end ThreeProblems.FCAnchors
