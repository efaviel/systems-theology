import Mathlib

namespace ThreeProblems.DeckDegrees

private def points : Array (ℕ × ℕ) := #[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(2,12),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5),(5,6),(5,7),(5,8),(5,9),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(6,7),(6,8),(7,0),(7,1),(7,2),(7,3),(7,4),(7,5),(7,6),(7,7),(8,0),(8,1),(8,2),(8,3),(8,4),(8,5),(8,6),(9,0),(9,1),(9,2),(9,3),(9,4),(9,5),(10,0),(10,1),(10,2),(10,3),(10,4),(11,0),(11,1),(11,2),(11,3),(12,0),(12,1),(12,2),(13,0),(13,1),(14,0)]

def cell (z : Fin 120) : ℕ × ℕ := points[z.val]?.getD (0,0)

def binomialRow (a b : ℕ) (z : Fin 120) : ℤ :=
  ((cell z).1.choose a : ℤ) * ((cell z).2.choose b : ℤ)

theorem cell_bound : ∀ z : Fin 120, (cell z).1 + (cell z).2 ≤ 14 := by decide +kernel

theorem cell_injective : Function.Injective cell := by
  change ∀ i j : Fin 120, cell i = cell j → i = j
  decide +kernel

private theorem finite_covered : ∀ i j : Fin 15, i.val + j.val ≤ 14 →
    ∃ z : Fin 120, cell z = (i.val,j.val) := by decide +kernel

theorem cell_exists (i j : ℕ) (h : i+j ≤ 14) : ∃ z : Fin 120, cell z = (i,j) :=
  finite_covered ⟨i,by omega⟩ ⟨j,by omega⟩ h

theorem cell_exists_unique (i j : ℕ) (h : i+j ≤ 14) : ∃! z : Fin 120, cell z = (i,j) := by
  obtain ⟨z,hz⟩ := cell_exists i j h
  exact ⟨z,hz,fun z' hz' => cell_injective (hz'.trans hz.symm)⟩

def residue (s : Fin 8) (z : Fin 120) : Fin 7 :=
  ⟨(if s.val = 0 then (cell z).2 else (cell z).1 + (s.val-1)*(cell z).2) % 7,
    Nat.mod_lt _ (by decide)⟩

def indicator (s : Fin 8) (r : Fin 7) (z : Fin 120) : ℤ := if residue s z = r then 1 else 0

end ThreeProblems.DeckDegrees
