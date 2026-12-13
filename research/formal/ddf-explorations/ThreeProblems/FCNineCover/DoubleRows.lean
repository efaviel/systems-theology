import FCNineCover.DoubleCharts

namespace ThreeProblems.FCNineCover.Double

open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDeletePair

theorem restoreList_small {n : Nat} {C Y : List Nat}
    (hc : ∀ a∈C, a<2^n) (hy : ∀ a∈Y, a<2^n) : ∀ a ∈ restoreList n C Y, a<2^(n+1) := by
  intro a ha
  have p : 2^n < 2^(n+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  rcases List.mem_append.mp ha with h | h
  · exact (hc a h).trans p
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact Nat.or_lt_two_pow p ((hy b hb).trans p)

def pairRow (C Y X W : List Nat) : List Nat :=
  restoreList 8 (restoreList 7 C Y) (restoreList 7 X W)

theorem pairRow_small {C Y X W : List Nat} (hc : ∀ a∈C, a<128) (hy : ∀ a∈Y, a<128)
    (hx : ∀ a∈X, a<128) (hw : ∀ a∈W, a<128) : ∀ a∈pairRow C Y X W, a<512 :=
  restoreList_small (restoreList_small (n:=7) hc hy) (restoreList_small (n:=7) hx hw)

theorem unpack_pairRow {C Y X W : List Nat} (hc : ∀ a∈C, a<128) (hy : ∀ a∈Y, a<128)
    (hx : ∀ a∈X, a<128) (hw : ∀ a∈W, a<128) :
    unpack 9 (pairRow C Y X W) =
      pairFamily (unpack 7 C) (unpack 7 Y) (unpack 7 X) (unpack 7 W) := by
  unfold pairRow pairFamily
  rw [unpack_restoreList _ _ (restoreList_small (n:=7) hc hy) (restoreList_small (n:=7) hx hw),
    unpack_restoreList _ _ hc hy,unpack_restoreList _ _ hx hw]

end ThreeProblems.FCNineCover.Double
