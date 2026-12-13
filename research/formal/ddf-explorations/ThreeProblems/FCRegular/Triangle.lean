import FCRegular.Normalize

/-!
# A triangle constraint on vertex deletions

Removing x then y from H leaves the same family as removing y then x.
Distinguish a third point z in this family and assign an isomorphism-invariant
color. Each nine-point deletion then records 36 unordered color pairs. Each
such pair must lie on a triangle formed by three actual vertex deletions.
-/

namespace ThreeProblems.FCRegular.Triangle

abbrev V := Fin 10
abbrev Color := V → V → V → ℕ

structure Row where
  blocks : List ℕ
  cells : ℕ
  level : ℕ
  u : Fin 9
  v : Fin 9

/-- The 81 rooted colors use eleven bits per entry. -/
def cell (r : Row) (i j : Fin 9) : ℕ := (r.cells >>> (11*(9*i.val+j.val))) % 2048

def RealizedEdge (C : Color) (x : V) (a b : ℕ) : Prop :=
  ∃ y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ C x y z = a ∧ C x z y = b

def RowEdge (r : Row) (a b : ℕ) : Prop :=
  ∃ i j : Fin 9, i ≠ j ∧ cell r i j = a ∧ cell r j i = b

def Realizes (C : Color) (x : V) (r : Row) : Prop :=
  ∀ a b, RealizedEdge C x a b ↔ RowEdge r a b

def CoversAt (rs : List Row) (k : ℕ) (C : Color) : Prop :=
  ∀ x : V, ∃ r ∈ rs, k ≤ r.level ∧ Realizes C x r

def points : List (Fin 9) := [0,1,2,3,4,5,6,7,8]

private theorem mem_points (x : Fin 9) : x ∈ points := by fin_cases x <;> decide

def rowCheck (k : ℕ) (g : ℕ → ℕ) (r : Row) : Bool :=
  (decide (r.level < k) || points.all fun i => points.all fun j =>
    decide (i = j) || (g (cell r i j)).testBit (cell r j i)) &&
  (decide (k ≠ r.level) || (decide (r.u ≠ r.v) &&
    decide (g (cell r r.u r.v) &&& g (cell r r.v r.u) = 0)))

theorem rowCheck_spec {k : ℕ} {g : ℕ → ℕ} {r : Row} (h : rowCheck k g r = true) :
    (k ≤ r.level → ∀ i j : Fin 9, i ≠ j → (g (cell r i j)).testBit (cell r j i) = true) ∧
    (k = r.level → r.u ≠ r.v ∧ g (cell r r.u r.v) &&& g (cell r r.v r.u) = 0) := by
  simp only [rowCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  constructor
  · intro hk i j hij
    exact (((h.1.resolve_left (by omega)) i (mem_points i)) j (mem_points j)).resolve_left hij
  · intro hk
    exact h.2.resolve_left (not_not_intro hk)

private theorem arc {rs : List Row} {k : ℕ} {g : ℕ → ℕ} {C : Color}
    (checks : rs.all (rowCheck k g) = true) (active : CoversAt rs k C)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (g (C x y z)).testBit (C x z y) = true := by
  obtain ⟨r,hr,hk,hreal⟩ := active x
  obtain ⟨i,j,hij,hi,hj⟩ := (hreal _ _).1 ⟨y,z,hxy,hxz,hyz,rfl,rfl⟩
  have checked := rowCheck_spec (List.all_eq_true.mp checks r hr)
  rw [← hi,← hj]
  exact checked.1 hk i j hij

theorem raise_level {rs : List Row} {k : ℕ} {g : ℕ → ℕ} {C : Color}
    (checks : rs.all (rowCheck k g) = true) (active : CoversAt rs k C)
    (hsym : ∀ x y z, C x y z = C y x z) : CoversAt rs (k+1) C := by
  intro x
  obtain ⟨r,hr,hk,hreal⟩ := active x
  refine ⟨r,hr,?_,hreal⟩
  by_contra! hn
  have he : k = r.level := by omega
  have checked := rowCheck_spec (List.all_eq_true.mp checks r hr)
  obtain ⟨huv,hnone⟩ := checked.2 he
  obtain ⟨y,z,hxy,hxz,hyz,ha,hb⟩ := (hreal _ _).2 ⟨r.u,r.v,huv,rfl,rfl⟩
  have h1 := arc checks active hxy.symm hyz hxz
  have h2 := arc checks active hxz.symm hyz.symm hxy
  rw [← hsym x y z, ha] at h1
  rw [← hsym x z y, hb, hsym z y x] at h2
  have hd := congrArg (fun s : ℕ => s.testBit (C y z x)) hnone
  simp [Nat.testBit_and,h1,h2] at hd

end ThreeProblems.FCRegular.Triangle
