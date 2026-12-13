import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.UnitInterval

/-!
# Sperner parity and two-action games

A row-by-row incidence count relates the number of trichromatic faces to the
three boundary paths. In a bimatrix game, affine deviation gains give an
explicit choice of equilibrium and, for opposite payoffs, a minimax value.
-/

namespace DDF.FrontierDiscovery.NonCooperativeNashExistenceSpernerBrouwer

open Finset

/-- Sum an edge weight over the first `n` edges of a vertex path. -/
def pathCount {α : Type*} (w : α → α → ℕ) (f : ℕ → α) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, w (f i) (f (i + 1))

private theorem pathCount_succ {α : Type*} (w : α → α → ℕ) (f : ℕ → α) (n : ℕ) :
    pathCount w f (n + 1) = pathCount w f n + w (f n) (f (n + 1)) :=
  sum_range_succ _ _

/-- Consecutive endpoint contributions cancel modulo two along a path. -/
private theorem path_parity {α : Type*} (w : α → α → ℕ) (b : α → ℕ) (f : ℕ → α)
    (n : ℕ) (localParity : ∀ i < n,
      (b (f i) + w (f i) (f (i + 1))) % 2 = b (f (i + 1)) % 2) :
    (b (f 0) + pathCount w f n) % 2 = b (f n) % 2 := by
  induction n with
  | zero => simp [pathCount]
  | succ n ih =>
    have prev := ih (fun i hi => localParity i (by omega))
    have last := localParity n (by omega)
    rw [pathCount_succ]
    omega

/-- Edge indices at which a binary labeling changes color. -/
def rainbowEdges {n : ℕ} (c : Fin (n + 1) → Fin 2) : Finset (Fin n) :=
  univ.filter fun i => c i.castSucc ≠ c i.succ

/-- Oppositely labeled endpoints force an odd number of rainbow edges. -/
theorem sperner_1d_odd_rainbow {n : ℕ} (c : Fin (n + 1) → Fin 2)
    (left : c 0 = 0) (right : c (Fin.last n) = 1) : Odd (rainbowEdges c).card := by
  let f (i : ℕ) := c ⟨min i n, by omega⟩
  let w (a b : Fin 2) : ℕ := if a ≠ b then 1 else 0
  have localRule : ∀ a b : Fin 2, (a.val + w a b) % 2 = b.val % 2 := by decide
  have h := path_parity w Fin.val f n (fun i _ => localRule _ _)
  have first : f 0 = 0 := by simpa [f] using left
  have last : f n = 1 := by simpa [f, Fin.last] using right
  have count : (rainbowEdges c).card = pathCount w f n := by
    rw [rainbowEdges, Finset.card_filter, pathCount, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    simp [w, f, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]
  rw [Nat.odd_iff, count]
  simpa [first, last] using h

/-- Extract a rainbow edge index from the parity count. -/
theorem exists_rainbow_edge {n : ℕ} (c : Fin (n + 1) → Fin 2)
    (left : c 0 = 0) (right : c (Fin.last n) = 1) :
    ∃ i : Fin n, c i.castSucc ≠ c i.succ := by
  have h := Nat.odd_iff.mp (sperner_1d_odd_rainbow c left right)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (rainbowEdges c).card by omega)
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- Barycentric lattice vertices with denominator `N`. -/
structure GridVertex (N : ℕ) where
  x : ℕ
  y : ℕ
  z : ℕ
  total : x + y + z = N
  deriving DecidableEq

/-- Entry `i` of row `r`, measured from the vertex of color two. -/
def gridPoint (N r i : ℕ) (hi : i ≤ r) (hr : r ≤ N) : GridVertex N :=
  ⟨r - i, i, N - r, by omega⟩

/-- A vertex on a coordinate face excludes the color of the opposite corner. -/
def IsSperner {N : ℕ} (c : GridVertex N → Fin 3) : Prop :=
  ∀ v, (v.x = 0 → c v ≠ 0) ∧ (v.y = 0 → c v ≠ 1) ∧ (v.z = 0 → c v ≠ 2)

/-- Total row indexing for finite sums. All face and perimeter indices are in range. -/
def rowColor {N : ℕ} (c : GridVertex N → Fin 3) (r i : ℕ) : Fin 3 :=
  if h : i ≤ r ∧ r ≤ N then c (gridPoint N r i h.1 h.2) else 0

private theorem rowColor_eq {N r i : ℕ} (c : GridVertex N → Fin 3)
    (hi : i ≤ r) (hr : r ≤ N) : rowColor c r i = c (gridPoint N r i hi hr) := by
  simp [rowColor, hi, hr]

/-- Indicator of an unoriented edge carrying exactly colors zero and one. -/
def edge01 (a b : Fin 3) : ℕ := if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1 else 0

/-- Indicator of a face carrying all three colors. -/
def rainbow (a b c : Fin 3) : ℕ := if a ≠ b ∧ b ≠ c ∧ a ≠ c then 1 else 0

private theorem face_parity : ∀ a b c : Fin 3,
    rainbow a b c % 2 = (edge01 a b + edge01 b c + edge01 a c) % 2 := by decide

/-- Each elementary quadrilateral contributes two faces along its rising diagonal. -/
private def pairedFaces (u v : ℕ → Fin 3) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, (rainbow (u i) (v i) (v (i + 1)) + rainbow (u i) (u (i + 1)) (v (i + 1)))

private theorem paired_parity (u v : ℕ → Fin 3) (n : ℕ) :
    pairedFaces u v n % 2 =
      (pathCount edge01 u n + pathCount edge01 v n + edge01 (u 0) (v 0) +
        edge01 (u n) (v n)) % 2 := by
  induction n with
  | zero => simp [pairedFaces, pathCount, ← two_mul]
  | succ n ih =>
    have lower := face_parity (u n) (v n) (v (n + 1))
    have upper := face_parity (u n) (u (n + 1)) (v (n + 1))
    rw [pairedFaces, sum_range_succ, ← pairedFaces, pathCount_succ, pathCount_succ]
    omega

/-- Row `r` contains `r` pairs and one unpaired face at its right end. -/
def stripRainbowCount (f : ℕ → ℕ → Fin 3) (r : ℕ) : ℕ :=
  pairedFaces (f r) (f (r + 1)) r +
    rainbow (f r r) (f (r + 1) r) (f (r + 1) (r + 1))

private theorem strip_parity (f : ℕ → ℕ → Fin 3) (r : ℕ) :
    stripRainbowCount f r % 2 = (pathCount edge01 (f r) r +
      pathCount edge01 (f (r + 1)) (r + 1) + edge01 (f r 0) (f (r + 1) 0) +
      edge01 (f r r) (f (r + 1) (r + 1))) % 2 := by
  have paired := paired_parity (f r) (f (r + 1)) r
  have tip := face_parity (f r r) (f (r + 1) r) (f (r + 1) (r + 1))
  rw [stripRainbowCount, pathCount_succ]
  omega

/-- A face index consists of a strip number, an orientation, and a position.
Strip `r` has `r + 1` faces with a base below and `r` with a base above. -/
abbrev GridTriangle (N : ℕ) := Σ r : Fin N, Fin (r.val + 1) ⊕ Fin r.val

/-- The three vertices of an actual elementary simplex in barycentric coordinates. -/
def GridTriangle.vertices {N : ℕ} (t : GridTriangle N) :
    GridVertex N × GridVertex N × GridVertex N :=
  match t with
  | ⟨r, Sum.inl i⟩ =>
    (gridPoint N r i (by omega) (by omega),
     gridPoint N (r + 1) i (by omega) (by omega),
     gridPoint N (r + 1) (i + 1) (by omega) (by omega))
  | ⟨r, Sum.inr i⟩ =>
    (gridPoint N r i (by omega) (by omega),
     gridPoint N r (i + 1) (by omega) (by omega),
     gridPoint N (r + 1) (i + 1) (by omega) (by omega))

/-- The elementary faces whose three vertices have pairwise distinct colors. -/
def trichromaticTriangles {N : ℕ} (c : GridVertex N → Fin 3) : Finset (GridTriangle N) :=
  univ.filter fun t => rainbow (c t.vertices.1) (c t.vertices.2.1) (c t.vertices.2.2) = 1

private theorem rainbow_indicator (a b d : Fin 3) :
    (if rainbow a b d = 1 then 1 else 0) = rainbow a b d := by
  unfold rainbow
  split <;> decide

/-- Summing the two face orientations computes the cardinality of the geometric set. -/
private theorem trichromatic_card {N : ℕ} (c : GridVertex N → Fin 3) :
    (trichromaticTriangles c).card = ∑ r ∈ range N, stripRainbowCount (rowColor c) r := by
  rw [trichromaticTriangles, Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
  simp only [rainbow_indicator, GridTriangle, Fintype.sum_sigma, Fintype.sum_sum_type]
  apply sum_congr rfl
  intro r _
  let up (i : ℕ) := rainbow (rowColor c r i) (rowColor c (r + 1) i) (rowColor c (r + 1) (i + 1))
  let down (i : ℕ) := rainbow (rowColor c r i) (rowColor c r (i + 1)) (rowColor c (r + 1) (i + 1))
  simp only [GridTriangle.vertices, ← rowColor_eq]
  change (∑ i : Fin (r.val + 1), up i) + (∑ i : Fin r.val, down i) =
    (∑ i ∈ range r.val, (up i + down i)) + up r.val
  rw [Fin.sum_univ_eq_sum_range up, Fin.sum_univ_eq_sum_range down, sum_range_succ, sum_add_distrib]
  omega

/-- Count trichromatic faces of both orientations, once per elementary triangle. -/
def rainbowTriangleCount {N : ℕ} (c : GridVertex N → Fin 3) : ℕ :=
  (trichromaticTriangles c).card

/-- Count color-01 edges along all three sides of the simplex. -/
def boundary01Count {N : ℕ} (c : GridVertex N → Fin 3) : ℕ :=
  pathCount edge01 (rowColor c N) N + pathCount edge01 (fun r => rowColor c r 0) N +
    pathCount edge01 (fun r => rowColor c r r) N

private theorem grid_parity (f : ℕ → ℕ → Fin 3) (n : ℕ) :
    (∑ r ∈ range n, stripRainbowCount f r) % 2 =
      (pathCount edge01 (f n) n + pathCount edge01 (fun r => f r 0) n +
        pathCount edge01 (fun r => f r r) n) % 2 := by
  induction n with
  | zero => simp [pathCount]
  | succ n ih =>
    have strip := strip_parity f n
    rw [sum_range_succ, pathCount_succ edge01 (fun r => f r 0),
      pathCount_succ edge01 (fun r => f r r)]
    omega

/-- Incidence parity holds for every coloring, before imposing face restrictions. -/
theorem rainbow_boundary_parity {N : ℕ} (c : GridVertex N → Fin 3) :
    rainbowTriangleCount c % 2 = boundary01Count c % 2 := by
  rw [rainbowTriangleCount, trichromatic_card]
  exact grid_parity (rowColor c) N

/-- Only the side opposite corner two contributes. Its endpoint labels differ. -/
theorem sperner_boundary_odd {N : ℕ} (c : GridVertex N → Fin 3) (hc : IsSperner c) :
    Odd (boundary01Count c) := by
  have left (r : ℕ) (hr : r ≤ N) : rowColor c r 0 ≠ 1 := by
    rw [rowColor_eq c (Nat.zero_le r) hr]
    exact (hc _).2.1 rfl
  have right (r : ℕ) (hr : r ≤ N) : rowColor c r r ≠ 0 := by
    rw [rowColor_eq c le_rfl hr]
    exact (hc _).1 (Nat.sub_self _)
  have base (i : ℕ) (hi : i ≤ N) : rowColor c N i ≠ 2 := by
    rw [rowColor_eq c hi le_rfl]
    exact (hc _).2.2 (Nat.sub_self _)
  have lzero : pathCount edge01 (fun r => rowColor c r 0) N = 0 := by
    apply sum_eq_zero
    intro i hi
    have lt := mem_range.mp hi
    simp [edge01, left i (by omega), left (i + 1) (by omega)]
  have rzero : pathCount edge01 (fun r => rowColor c r r) N = 0 := by
    apply sum_eq_zero
    intro i hi
    have lt := mem_range.mp hi
    simp [edge01, right i (by omega), right (i + 1) (by omega)]
  have localRule : ∀ a b : Fin 3, a ≠ 2 → b ≠ 2 →
      (a.val + edge01 a b) % 2 = b.val % 2 := by decide
  have h := path_parity edge01 Fin.val (rowColor c N) N
    (fun i hi => localRule _ _ (base i (by omega)) (base (i + 1) (by omega)))
  have start : rowColor c N 0 = 0 := by
    have h₁ := left N le_rfl
    have h₂ := base 0 (Nat.zero_le N)
    omega
  have finish : rowColor c N N = 1 := by
    have h₀ := right N le_rfl
    have h₂ := base N le_rfl
    omega
  simpa [Nat.odd_iff, boundary01Count, lzero, rzero, start, finish] using h

/-- Every Sperner labeling of the triangular simplex grid has odd rainbow count. -/
theorem sperner_2d_odd_rainbow_triangles {N : ℕ} (c : GridVertex N → Fin 3)
    (hc : IsSperner c) : Odd (rainbowTriangleCount c) := by
  rw [Nat.odd_iff, rainbow_boundary_parity]
  exact Nat.odd_iff.mp (sperner_boundary_odd c hc)

theorem sperner_2d_rainbow_triangle_count_pos {N : ℕ} (c : GridVertex N → Fin 3)
    (hc : IsSperner c) : 0 < rainbowTriangleCount c := by
  have h := Nat.odd_iff.mp (sperner_2d_odd_rainbow_triangles c hc)
  omega

/-- A Sperner labeling supplies an elementary face with three distinct labels. -/
theorem exists_trichromatic_triangle {N : ℕ} (c : GridVertex N → Fin 3) (hc : IsSperner c) :
    ∃ t : GridTriangle N, c t.vertices.1 ≠ c t.vertices.2.1 ∧
      c t.vertices.2.1 ≠ c t.vertices.2.2 ∧ c t.vertices.1 ≠ c t.vertices.2.2 := by
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (sperner_2d_rainbow_triangle_count_pos c hc)
  exact ⟨t, by simpa [trichromaticTriangles, rainbow] using ht⟩

/-- Four real payoffs, indexed by the row action and then the column action. -/
structure Payoff where
  a00 : ℝ
  a01 : ℝ
  a10 : ℝ
  a11 : ℝ

noncomputable section

/-- Affine interpolation when the second endpoint has probability `t`. -/
def mix (t x y : ℝ) : ℝ := (1 - t) * x + t * y

/-- Expected payoff under independent mixtures. Each player gives action one
the indicated probability and action zero the complementary probability. -/
def Payoff.expected (A : Payoff) (p q : unitInterval) : ℝ :=
  mix p (mix q A.a00 A.a01) (mix q A.a10 A.a11)

/-- Both best-response inequalities quantify over the entire interval of deviations. -/
def IsMixedNash (A B : Payoff) (p q : unitInterval) : Prop :=
  (∀ r : unitInterval, A.expected r q ≤ A.expected p q) ∧
  (∀ s : unitInterval, B.expected p s ≤ B.expected p q)

private theorem nash_of_gains (A B : Payoff) (p q : unitInterval)
    (hr : ∀ r : unitInterval, ((r : ℝ) - p) *
      mix q (A.a10 - A.a00) (A.a11 - A.a01) ≤ 0)
    (hc : ∀ s : unitInterval, ((s : ℝ) - q) *
      mix p (B.a01 - B.a00) (B.a11 - B.a10) ≤ 0) : IsMixedNash A B p q := by
  constructor
  · intro r
    have h := hr r
    dsimp [Payoff.expected, mix] at h ⊢
    linarith only [h]
  · intro s
    have h := hc s
    dsimp [Payoff.expected, mix] at h ⊢
    linarith only [h]

/-- Opposite signs of the endpoint gains give a unique interior root. -/
def CrossesZero (x y : ℝ) : Prop := (x < 0 ∧ 0 < y) ∨ (0 < x ∧ y < 0)

theorem indifference_interior {x y : ℝ} (h : CrossesZero x y) :
    0 < x / (x - y) ∧ x / (x - y) < 1 := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hd : x - y < 0 := by linarith
    exact ⟨div_pos_of_neg_of_neg hx hd, (div_lt_one_of_neg hd).2 (by linarith)⟩
  · have hd : 0 < x - y := by linarith
    exact ⟨div_pos hx hd, (div_lt_one₀ hd).2 (by linarith)⟩

/-- Probability that makes an opponent with endpoint gains `x,y` indifferent. -/
def indifferenceMix (x y : ℝ) (h : CrossesZero x y) : unitInterval :=
  ⟨x / (x - y), (indifference_interior h).1.le, (indifference_interior h).2.le⟩

theorem mix_indifference (x y : ℝ) (h : CrossesZero x y) :
    mix (indifferenceMix x y h) x y = 0 := by
  have hd : x - y ≠ 0 := by rcases h with h | h <;> obtain ⟨_, _⟩ := h <;> linarith
  dsimp [indifferenceMix, mix]
  field_simp [hd]
  ring

/-- Each player uses the other player's indifference probability. -/
theorem indifference_nash (A B : Payoff)
    (hr : CrossesZero (A.a10 - A.a00) (A.a11 - A.a01))
    (hc : CrossesZero (B.a01 - B.a00) (B.a11 - B.a10)) :
    IsMixedNash A B (indifferenceMix _ _ hc) (indifferenceMix _ _ hr) := by
  apply nash_of_gains <;> simp [mix_indifference]

private theorem crossing_of_no_corner {u v w z : ℝ}
    (h00 : ¬ (u ≤ 0 ∧ w ≤ 0)) (h01 : ¬ (v ≤ 0 ∧ 0 ≤ w))
    (h10 : ¬ (0 ≤ u ∧ z ≤ 0)) (h11 : ¬ (0 ≤ v ∧ 0 ≤ z)) :
    CrossesZero u v ∧ CrossesZero w z := by
  unfold CrossesZero
  grind

private theorem best_zero {g : ℝ} (h : g ≤ 0) (t : unitInterval) : (t : ℝ) * g ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos t.2.1 h

private theorem best_one {g : ℝ} (h : 0 ≤ g) (t : unitInterval) : ((t : ℝ) - 1) * g ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr t.2.2) h

/-- A closed-form equilibrium selector. Weak comparisons at the corners handle
ties. If all four tests fail, both payoff differences strictly cross zero. -/
def equilibrium2x2 (A B : Payoff) :
    {s : unitInterval × unitInterval // IsMixedNash A B s.1 s.2} := by
  classical
  by_cases h00 : A.a10 - A.a00 ≤ 0 ∧ B.a01 - B.a00 ≤ 0
  · refine ⟨(0, 0), nash_of_gains A B 0 0 ?_ ?_⟩
    · simpa [mix] using best_zero h00.1
    · simpa [mix] using best_zero h00.2
  by_cases h01 : A.a11 - A.a01 ≤ 0 ∧ 0 ≤ B.a01 - B.a00
  · refine ⟨(0, 1), nash_of_gains A B 0 1 ?_ ?_⟩
    · simpa [mix] using best_zero h01.1
    · simpa [mix] using best_one h01.2
  by_cases h10 : 0 ≤ A.a10 - A.a00 ∧ B.a11 - B.a10 ≤ 0
  · refine ⟨(1, 0), nash_of_gains A B 1 0 ?_ ?_⟩
    · simpa [mix] using best_one h10.1
    · simpa [mix] using best_zero h10.2
  by_cases h11 : 0 ≤ A.a11 - A.a01 ∧ 0 ≤ B.a11 - B.a10
  · refine ⟨(1, 1), nash_of_gains A B 1 1 ?_ ?_⟩
    · simpa [mix] using best_one h11.1
    · simpa [mix] using best_one h11.2
  have h := crossing_of_no_corner h00 h01 h10 h11
  exact ⟨(indifferenceMix _ _ h.2, indifferenceMix _ _ h.1), indifference_nash A B h.1 h.2⟩

/-- Every real two-by-two bimatrix game has an exact mixed-strategy equilibrium. -/
theorem exists_mixed_nash_2x2 (A B : Payoff) : ∃ p q, IsMixedNash A B p q :=
  let e := equilibrium2x2 A B
  ⟨e.val.1, e.val.2, e.property⟩

/-- The other player's matrix in a zero-sum game. -/
def Payoff.opposite (A : Payoff) : Payoff := ⟨-A.a00, -A.a01, -A.a10, -A.a11⟩

theorem Payoff.expected_opposite (A : Payoff) (p q : unitInterval) :
    A.opposite.expected p q = -A.expected p q := by
  dsimp [Payoff.expected, Payoff.opposite, mix]
  ring

/-- The selected zero-sum equilibrium attains a saddle against every mixed deviation. -/
theorem zero_sum_saddle (A : Payoff) :
    let e := (equilibrium2x2 A A.opposite).val
    (∀ r, A.expected r e.2 ≤ A.expected e.1 e.2) ∧
    (∀ s, A.expected e.1 e.2 ≤ A.expected e.1 s) := by
  have h := (equilibrium2x2 A A.opposite).property
  exact ⟨h.1, fun s => by simpa only [Payoff.expected_opposite, neg_le_neg_iff] using h.2 s⟩

/-- Both orders of optimization equal the payoff at the explicit saddle point. -/
theorem minimax_attained_2x2 (A : Payoff) :
    let e := (equilibrium2x2 A A.opposite).val
    let v := A.expected e.1 e.2
    (⨆ p : unitInterval, ⨅ q : unitInterval, A.expected p q) = v ∧
    (⨅ q : unitInterval, ⨆ p : unitInterval, A.expected p q) = v := by
  let e := (equilibrium2x2 A A.opposite).val
  obtain ⟨row, col⟩ := zero_sum_saddle A
  have lower (p : unitInterval) : BddBelow (Set.range (A.expected p)) := by
    apply IsCompact.bddBelow
    apply isCompact_range
    unfold Payoff.expected mix
    fun_prop
  have upper (q : unitInterval) : BddAbove (Set.range (fun p => A.expected p q)) := by
    apply IsCompact.bddAbove
    apply isCompact_range
    unfold Payoff.expected mix
    fun_prop
  constructor
  · apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt
    · intro p
      exact (ciInf_le (lower p) e.2).trans (row p)
    · intro w hw
      exact ⟨e.1, hw.trans_le (le_ciInf col)⟩
  · apply ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
    · intro q
      exact (col q).trans (le_ciSup (upper q) e.1)
    · intro w hw
      exact ⟨e.2, lt_of_le_of_lt (ciSup_le row) hw⟩

/-- Von Neumann minimax equality for every real two-by-two zero-sum game. -/
theorem minimax_2x2 (A : Payoff) :
    (⨆ p : unitInterval, ⨅ q : unitInterval, A.expected p q) =
      (⨅ q : unitInterval, ⨆ p : unitInterval, A.expected p q) :=
  (minimax_attained_2x2 A).1.trans (minimax_attained_2x2 A).2.symm

/-- In the interior zero-sum regime the common value is the determinant
divided by the difference of the two row payoff differences. -/
theorem minimax_interior_value_2x2 (A : Payoff)
    (hr : CrossesZero (A.a10 - A.a00) (A.a11 - A.a01))
    (hc : CrossesZero (A.a01 - A.a00) (A.a11 - A.a10)) :
    (⨆ p : unitInterval, ⨅ q : unitInterval, A.expected p q) =
      (A.a00 * A.a11 - A.a01 * A.a10) / (A.a00 - A.a01 - A.a10 + A.a11) := by
  let d := A.a00 - A.a01 - A.a10 + A.a11
  let v := (A.a00 * A.a11 - A.a01 * A.a10) / d
  have hd : d ≠ 0 := by
    dsimp [d]
    rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have rowDen : A.a10 - A.a00 - (A.a11 - A.a01) = -d := by dsimp [d]; ring
  have colDen : A.a01 - A.a00 - (A.a11 - A.a10) = -d := by dsimp [d]; ring
  have rowEq (p : unitInterval) : A.expected p (indifferenceMix _ _ hr) = v := by
    dsimp only [Payoff.expected, indifferenceMix, mix, v]
    rw [rowDen]
    field_simp [hd]
    dsimp [d]
    ring
  have colEq (q : unitInterval) : A.expected (indifferenceMix _ _ hc) q = v := by
    dsimp only [Payoff.expected, indifferenceMix, mix, v]
    rw [colDen]
    field_simp [hd]
    dsimp [d]
    ring
  obtain ⟨row, col⟩ := zero_sum_saddle A
  have lo := row (indifferenceMix _ _ hc)
  have hi := col (indifferenceMix _ _ hr)
  rw [colEq] at lo
  rw [rowEq] at hi
  exact (minimax_attained_2x2 A).1.trans (hi.antisymm lo)

end

end DDF.FrontierDiscovery.NonCooperativeNashExistenceSpernerBrouwer
