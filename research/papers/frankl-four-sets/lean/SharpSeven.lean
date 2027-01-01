import TripleData

namespace PaperSeven

def forest : List Table := [FM1, FM2, FM3, FM4, FM5, FT1, FT2, FX, FD,
  FE, F4, FE1, FE2, FP, FZ, FY, FC]

def Triangle.weight (t : Triangle) (w : Weight) := w t.i + (w t.j + w t.k)

theorem Triangle.weight_eq {t : Triangle} {ls : List Nat} {w : Weight} {q : Nat}
    (h : t.good ls w q) : t.weight w = ∑ j ∈ t.points, w j := by
  obtain ⟨hij,hjk,_⟩ := h
  have h₁ : t.i ∉ ({t.j,t.k} : Finset Nat) := by
    simp [ne_of_lt hij, ne_of_lt (lt_trans hij hjk)]
  have h₂ : t.j ∉ ({t.k} : Finset Nat) := by simp [ne_of_lt hjk]
  simp [Triangle.points, weight, h₁, h₂]

def Table.sevenCheck (d : Table) : Bool :=
  decide (d.anchor = 0) && d.ts.all (fun t =>
    t.check d.labels d.w (t.weight d.w) &&
    d.labels.all (fun v => decide (2 * t.weight d.w ≤ 13 * d.w v)))

def Table.sharp (d : Table) : Prop :=
  d.anchor = 0 ∧ ∀ t ∈ d.ts,
    (∀ J : Finset Nat, J ⊆ t.points →
      (2 ^ J.card - 1) * (∑ j ∈ t.points, d.w j) ≤ 7 * ∑ j ∈ J, d.w j) ∧
    (∀ v ∈ d.labels, (∑ j ∈ t.points, d.w j) ≤ 7 * d.w v ∧
      2 * (∑ j ∈ t.points, d.w j) ≤ 13 * d.w v)

theorem Table.sevenSound {d : Table} (ok : d.sevenCheck = true) : d.sharp := by
  simp only [sevenCheck, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨ok.1,?_⟩
  intro t ht
  obtain ⟨hs,hv⟩ := ok.2 t ht
  have h := Triangle.sound hs
  rw [← Triangle.weight_eq h]
  constructor
  · intro J hJ
    rw [Nat.mul_comm]
    exact h.2.2.2.2.2 J hJ
  · intro v hmem
    have := hv v hmem
    exact ⟨by omega,this⟩

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem sevenChecks : forest.all Table.sevenCheck = true := by decide +kernel

theorem sharpSeven : ∀ d ∈ forest, d.sharp := by
  intro d hd
  exact Table.sevenSound (List.all_eq_true.mp sevenChecks d hd)

theorem forestCertified : ∀ d ∈ forest, d.sharp ∧ ∃ lo hi cap, d.certified lo hi cap := by
  intro d hd
  refine ⟨sharpSeven _ hd,allCertified d ?_⟩
  change d ∈ [D2_1,D2_2,D2_3,D2_4,D3_1,D3_2,D3_3,D3_4,D3_5,D3_6,
    D4_1,D4_2,D4_3,D4_4,D4_5,D4_6,D4_7,D4_8] ++ forest
  exact List.mem_append_right _ hd

#print axioms sharpSeven
#print axioms forestCertified

end PaperSeven
