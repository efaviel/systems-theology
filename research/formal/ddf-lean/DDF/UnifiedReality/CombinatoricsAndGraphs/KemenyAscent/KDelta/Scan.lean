import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.WeightedDeletion

/-!
# Affine bounds through a threshold-code suffix

An assumed upper bound on every deletion is carried through a suffix by two
rational parameters L and M. At a deletion of position x, its value is L+Mx.
These parameters account exactly for all preceding steps. The final duplicate
weight is encoded by the coefficient S-P-1 when the suffix ends in two ones.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def rank (xs : List Bool) : ℚ := xs.count true

@[simp] theorem rank_nil : rank [] = 0 := rfl
@[simp] theorem rank_false (xs : List Bool) : rank (false :: xs) = rank xs := by
  simp [rank]
@[simp] theorem rank_true (xs : List Bool) : rank (true :: xs) = rank xs + 1 := by
  simp [rank]

theorem rank_nonneg (xs : List Bool) : 0 ≤ rank xs := by unfold rank; positivity

def mass (j : ℚ) : List Bool → ℚ
  | [] => 0
  | false :: xs => mass (j + 1) xs
  | true :: xs => j + mass (j + 1) xs

def scan (S j P : ℚ) : List Bool → ℚ
  | [] => 0
  | false :: xs => scaled S P 0 (tri j) (rank xs) + scan S (j + 1) P xs
  | true :: xs =>
    scaled S (P - j * (j - 1) / 2) 1 (tri j) (j + (rank xs + 1)) +
      scan S (j + 1) (P + j) xs

/-- Effect on the untouched suffix per unit of mass deleted earlier. -/
def prior (S j P : ℚ) : List Bool → ℚ
  | [] => 0
  | false :: xs => earlier S P (tri j) (rank xs) 1 + prior S (j + 1) P xs
  | true :: xs =>
    earlier S (P - j * (j - 1) / 2) (tri j) (j + (rank xs + 1)) 1 +
      prior S (j + 1) (P + j) xs

theorem earlier_mul (S t C y x : ℚ) :
    earlier S t C y x = x * earlier S t C y 1 := by
  unfold earlier
  ring

theorem later_linear (S t b C y n x : ℚ) :
    later S t b C y n x = n * later S t b C y 1 0 + x * later S t b C y 0 1 := by
  unfold later
  ring

theorem prior_shift (S j P x : ℚ) (xs : List Bool) (hS : 0 < S) (hj : 0 < j) :
    scan (S - x) j (P - x) xs - (S - x) / S * scan S j P xs = x * prior S j P xs := by
  induction xs generalizing j P with
  | nil => simp [scan, prior]
  | cons b xs ih =>
    have hC : 0 < tri j := by unfold tri; positivity
    have hr := rank_nonneg xs
    cases b with
    | false =>
      rw [scan, scan, prior]
      have hs :
          scaled (S - x) (P - x) 0 (tri j) (rank xs) -
            (S - x) / S * scaled S P 0 (tri j) (rank xs) =
              earlier S P (tri j) (rank xs) x := by
        rcases hr.eq_or_lt with h | h
        · simp [← h, scaled, earlier]
        · exact earlier_single _ _ _ _ _ _ hS hC h
      rw [earlier_mul] at hs
      linear_combination hs + ih (j + 1) P (by positivity)
    | true =>
      rw [scan, scan, prior, show P - x + j = P + j - x by ring,
        show P - x - j * (j - 1) / 2 = P - j * (j - 1) / 2 - x by ring]
      have hs := earlier_single S (P - j * (j - 1) / 2) 1 (tri j) (j + (rank xs + 1)) x
        hS hC (by positivity)
      rw [earlier_mul] at hs
      linear_combination hs + ih (j + 1) (P + j) (by positivity)

/-- There is no strictly improving deletion after accounting for an affine prefix. -/
def Blocked (S j P L M : ℚ) (xs : List Bool) : Prop :=
  ∀ u v : List Bool, v ≠ [] → xs = u ++ true :: v →
    let x := j + u.length
    scan (S - x) j P (u ++ false :: v) - (S - x) / S * scan S j P xs +
      L + M * x ≤ 0

theorem rank_delete (xs u v : List Bool) (h : xs = u ++ true :: v) :
    rank (u ++ false :: v) = rank xs - 1 := by
  subst xs
  simp [rank, List.count_append]
  ring

theorem blocked_zero (S j P L M : ℚ) (xs : List Bool)
    (hS : 0 < S) (hj : 0 < j) (hr : 1 < rank xs)
    (h : Blocked S j P L M (false :: xs)) :
    Blocked S (j + 1) P
      (L + later S P 0 (tri j) (rank xs) 1 0)
      (M + later S P 0 (tri j) (rank xs) 0 1) xs := by
  intro u v hv he
  have h' := h (false :: u) v hv (by rw [List.cons_append, ← he])
  simp only [List.cons_append, List.length_cons, Nat.cast_add, Nat.cast_one] at h'
  dsimp only
  rw [show j + (u.length + (1 : ℚ)) = j + 1 + u.length by ring,
    scan, scan, rank_delete xs u v he] at h'
  have hs := later_single S P 0 (tri j) (rank xs) (j + 1 + u.length)
    hS (by unfold tri; positivity) hr
  rw [later_linear] at hs
  linear_combination h' - hs

theorem blocked_one (S j P L M : ℚ) (xs : List Bool)
    (hS : 0 < S) (hj : 0 < j)
    (h : Blocked S j P L M (true :: xs)) :
    let t := P - j * (j - 1) / 2
    let y := j + (rank xs + 1)
    Blocked S (j + 1) (P + j)
      (L + later S t 1 (tri j) y 1 0)
      (M + later S t 1 (tri j) y 0 1) xs := by
  intro t y u v hv he
  have h' := h (true :: u) v hv (by rw [List.cons_append, ← he])
  simp only [List.cons_append, List.length_cons, Nat.cast_add, Nat.cast_one] at h'
  dsimp only
  rw [show j + (u.length + (1 : ℚ)) = j + 1 + u.length by ring,
    scan, scan, rank_delete xs u v he,
    show j + (rank xs - 1 + 1) = j + (rank xs + 1) - 1 by ring] at h'
  have hs := later_single S t 1 (tri j) y (j + 1 + u.length) hS
    (by unfold tri; positivity) (by dsimp [y]; linarith [rank_nonneg xs])
  rw [later_linear] at hs
  dsimp only [t, y] at hs ⊢
  linear_combination h' - hs

theorem blocked_here (S j P L M : ℚ) (xs : List Bool)
    (hS : 0 < S) (hj : 0 < j) (hne : xs ≠ [])
    (h : Blocked S j P L M (true :: xs)) :
    own S P j (rank xs + 1) + j * prior S (j + 1) (P + j) xs + L + M * j ≤ 0 := by
  have h' := h [] xs hne rfl
  simp only [List.nil_append, List.length_nil, Nat.cast_zero, add_zero, scan] at h'
  have he := prior_shift S (j + 1) (P + j) j xs hS (by positivity)
  rw [add_sub_cancel_right] at he
  unfold own
  rw [add_sub_cancel_right]
  linear_combination h' - he

theorem mass_min (j : ℚ) (xs : List Bool) :
    rank xs * j + rank xs * (rank xs - 1) / 2 ≤ mass j xs := by
  induction xs generalizing j with
  | nil => simp [mass]
  | cons b xs ih =>
    have h := ih (j + 1)
    cases b <;> simp only [rank_false, rank_true, mass]
    · linarith [rank_nonneg xs]
    · linarith

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta


