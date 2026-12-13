import FCExact.SmallCoverage

/-! Positive containments in residual eight- and nine-point families. -/

namespace ThreeProblems.FCExact.Weak

open ThreeProblems.FCExact ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

structure Hit where
  source : List Nat
  index : Nat
  labels : Nat

def Selected (indices : List Nat) : Prop := ∀ j∈indices, ∀ r, Eight.positive[j]?=some r →
  ¬ HasDeficientExtension (unpack 8 r)

def hitOK (n : Nat) (ids : List Nat) (w : Hit) : Bool :=
  ids.contains w.index && valid n w.labels &&
    Eight.positive[w.index]?.any (fun r => matchesRow n w.labels w.source r false)

private theorem positive {n : Nat} {ids : List Nat} {w : Hit}
    (good : ∀ j∈ids, ∀ r, Eight.positive[j]?=some r → ¬HasDeficientExtension (unpack n r))
    (check : hitOK n ids w) : ¬HasDeficientExtension (unpack n w.source) := by
  obtain ⟨pair,choice⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨member,labs⟩ := Bool.and_eq_true_iff.mp pair
  cases hr : Eight.positive[w.index]? with
  | none => simp [hr] at choice
  | some r =>
    have hm : matchesRow n w.labels w.source r false := by simpa [hr] using choice
    exact fun h => good _ (by simpa using member) r hr (deficient_subset (matches_subset labs hm)
      (deficient_rename (permutation labs) h))

private theorem general {n : Nat} {ids : List Nat} {hits : List Hit}
    (good : ∀ j∈ids, ∀ r, Eight.positive[j]?=some r → ¬HasDeficientExtension (unpack n r))
    (check : hits.all (hitOK n ids)) :
    ∀ r∈hits.map Hit.source, ¬HasDeficientExtension (unpack n r) := by
  intro r hr
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
  exact positive good (List.all_eq_true.mp check w hw)

theorem eight_hits {ids : List Nat} {hits : List Hit} (good : Selected ids)
    (check : hits.all (hitOK 8 ids)) : ∀ r∈hits.map Hit.source, ¬HasDeficientExtension (unpack 8 r) :=
  general good check

theorem nine_hits {ids : List Nat} {hits : List Hit} (good : Selected ids)
    (check : hits.all (hitOK 9 ids)) : ∀ r∈hits.map Hit.source, ¬HasDeficientExtension (unpack 9 r) := by
  have bounds : ∀ r∈Eight.positive, ∀ a∈r, a<256 := SmallCoverage.widths (by decide +kernel)
  apply general _ check
  intro j hj r hr
  exact lift_positive (bounds r (Array.mem_of_getElem? hr)) (good j hj r hr)

theorem limit {n k : Nat} {rows : List (List Nat)}
    (base : Covers n k rows) (red : ∀ r∈rows, ¬HasDeficientExtension (unpack n r)) :
    fcFour n ≤ k := by
  apply empty_covers_upper
  intro H u size bad
  obtain ⟨r,hr,e,eq⟩ := base H u size bad
  exact False.elim (red r hr (eq ▸ deficient_rename e bad))

#print axioms eight_hits
#print axioms nine_hits

end ThreeProblems.FCExact.Weak
