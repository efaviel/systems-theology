import FCNineCover.Invariant

/-! # A relabeling invariant from the codegrees of three pairs of vertices -/

namespace ThreeProblems.FCSeedEight.TriangleMoment

open ThreeProblems.FCDual
open ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-- Off the diagonal, the number of blocks containing both vertices. -/
def edge {n : Nat} (H : Family (Fin n)) (i j : Fin n) : Nat :=
  if i=j then 0 else (H.filter (fun b => i∈b ∧ j∈b)).card

/-- Each triangle contributes its cubed product once in each of six orders. -/
def moment {n : Nat} (c : Fin n → Fin n → Nat) : Nat :=
  ∑ i, ∑ j, ∑ k, (c i j * c i k * c j k)^3

def score {n : Nat} (H : Family (Fin n)) : Nat := moment (edge H)

theorem edge_rename {n : Nat} (e : Equiv.Perm (Fin n)) (H : Family (Fin n)) (i j : Fin n) :
    edge (rename e H) i j = edge H (e.symm i) (e.symm j) := by
  simp [edge,rename,Finset.filter_map]

theorem invariant {n : Nat} (e : Equiv.Perm (Fin n)) (H : Family (Fin n)) :
    score (rename e H) = score H := by
  unfold score moment
  apply Fintype.sum_equiv e.symm _ _
  intro i
  apply Fintype.sum_equiv e.symm _ _
  intro j
  apply Fintype.sum_equiv e.symm _ _
  intro k
  simp only [edge_rename]

def maskEdge (row : List Nat) (i j : Nat) : Nat :=
  if i=j then 0 else row.countP (fun b => b.testBit i && b.testBit j)

theorem edge_unpack {n : Nat} (row : List Nat) (nd : row.Nodup)
    (bounded : ∀ b ∈ row, b < 2^n) (i j : Fin n) :
    edge (unpack n row) i j = maskEdge row i.val j.val := by
  by_cases eq : i=j
  · subst j
    simp [edge,maskEdge]
  have ne : i.val ≠ j.val := fun h => eq (Fin.ext h)
  simp only [edge,ite_eq_right eq,maskEdge,ite_eq_right ne,unpack,maskFamily,Finset.filter_image]
  rw [Finset.card_image_of_injOn]
  · rw [nd.card_eq_countP]
    simp
  · intro a ha b hb same
    have ha' : a ∈ row := List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
    have hb' : b ∈ row := List.mem_toFinset.mp (Finset.mem_filter.mp hb).1
    have res : (⟨a,bounded a ha'⟩ : Fin (2^n)) = ⟨b,bounded b hb'⟩ :=
      (maskSet_bijective n).injective same
    exact congrArg Fin.val res

def rowScore (n : Nat) (row : List Nat) := moment (fun i j : Fin n => maskEdge row i.val j.val)

theorem score_unpack {n : Nat} (row : List Nat) (nd : row.Nodup)
    (bounded : ∀ b ∈ row, b<2^n) : score (unpack n row) = rowScore n row := by
  unfold score rowScore
  apply congrArg moment
  funext i j
  exact edge_unpack row nd bounded i j

theorem eq_of_upTo {n : Nat} {A B : List Nat} (h : UpTo (unpack n A) B)
    (ndA : A.Nodup) (hA : ∀ a ∈ A, a<2^n) (ndB : B.Nodup) (hB : ∀ b ∈ B, b<2^n) :
    rowScore n A = rowScore n B := by
  obtain ⟨e,he⟩ := h
  rw [←score_unpack A ndA hA,←score_unpack B ndB hB,←he,invariant]

def rowInvariant (n : Nat) : ThreeProblems.FCNineCover.Invariant n where
  value := rowScore n
  agrees := fun ha hb h => eq_of_upTo h ha.1 ha.2 hb.1 hb.2

#print axioms rowInvariant

end ThreeProblems.FCSeedEight.TriangleMoment

