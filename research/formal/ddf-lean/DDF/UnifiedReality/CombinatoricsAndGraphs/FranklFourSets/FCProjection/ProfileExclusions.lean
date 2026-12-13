import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.Profiles

namespace FCProjection

open Finset

section

variable {α : Type*} [Fintype α] [DecidableEq α] (w : α → α → ℕ)
  (symm : ∀ a b, w a b = w b a) (diag : ∀ a, w a a = 0)
  (cap : ∀ a, (∑ b, w a b) ≤ 3) (avoid : AvoidsProfiles w)

include cap in
private theorem localBudget (a : α) (l : List α) (hd : l.Nodup) :
    (l.map (w a)).sum ≤ 3 := by
  rw [← List.sum_toFinset _ hd]
  exact (sum_le_sum_of_subset (subset_univ _)).trans (cap a)

set_option maxHeartbeats 10000000

include symm diag cap avoid in
theorem no_fork (a b c d : α) (nd : [a, b, c, d].Nodup)
    (e01 : w a b = 1)
    (e02 : w a c = 1)
    (e03 : w a d = 1)
    : False := by
  have cap0 := localBudget w cap a [a, b, c, d] nd
  change w a a + (w a b + (w a c + (w a d + 0))) ≤ 3 at cap0
  rw [diag a] at cap0
  have cap1 := localBudget w cap b [a, b, c, d] nd
  change w b a + (w b b + (w b c + (w b d + 0))) ≤ 3 at cap1
  rw [diag b, symm b a] at cap1
  have cap2 := localBudget w cap c [a, b, c, d] nd
  change w c a + (w c b + (w c c + (w c d + 0))) ≤ 3 at cap2
  rw [diag c, symm c a, symm c b] at cap2
  have cap3 := localBudget w cap d [a, b, c, d] nd
  change w d a + (w d b + (w d c + (w d d + 0))) ≤ 3 at cap3
  rw [diag d, symm d a, symm d b, symm d c] at cap3
  simp [List.nodup_cons] at nd
  have choices :
      (w b c = 0 ∧ w b d = 0 ∧ w c d = 0) ∨
      (w b c = 0 ∧ w b d = 0 ∧ w c d = 1) ∨
      (w b c = 0 ∧ w b d = 0 ∧ w c d = 2) ∨
      (w b c = 0 ∧ w b d = 1 ∧ w c d = 0) ∨
      (w b c = 0 ∧ w b d = 1 ∧ w c d = 1) ∨
      (w b c = 0 ∧ w b d = 2 ∧ w c d = 0) ∨
      (w b c = 1 ∧ w b d = 0 ∧ w c d = 0) ∨
      (w b c = 1 ∧ w b d = 0 ∧ w c d = 1) ∨
      (w b c = 1 ∧ w b d = 1 ∧ w c d = 0) ∨
      (w b c = 1 ∧ w b d = 1 ∧ w c d = 1) ∨
      (w b c = 2 ∧ w b d = 0 ∧ w c d = 0) := by omega
  rcases choices with ⟨h12, h13, h23⟩ | ⟨h12, h13, h23⟩ | ⟨h12, h13, h23⟩ | ⟨h12, h13, h23⟩ | ⟨h12, h13, h23⟩ | ⟨h12, h13, h23⟩ | ⟨h12, h13, h23⟩ | ⟨h12, h13, h23⟩ | ⟨h12, h13, h23⟩ | ⟨h12, h13, h23⟩ | ⟨h12, h13, h23⟩
  · apply avoid ⟨9, [7, 25, 98, 388]⟩ (by decide) [a, b, c, d] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w a b, w a c, w a d, w b c, w b d, w c d] = [1, 1, 1, 0, 0, 0]
    rw [e01, e02, e03, h12, h13, h23]
  · apply avoid ⟨8, [7, 25, 50, 196]⟩ (by decide) [a, c, d, b] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w a c, w a d, w a b, w c d, w c b, w d b] = [1, 1, 1, 1, 0, 0]
    rw [symm c b]
    rw [symm d b]
    rw [e02, e03, e01, h23, h12, h13]
  · apply avoid ⟨5, [7, 11, 28]⟩ (by decide) [c, d, a] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w c d, w c a, w d a] = [2, 1, 1]
    rw [symm c a]
    rw [symm d a]
    rw [h23, e02, e03]
  · apply avoid ⟨8, [7, 25, 50, 196]⟩ (by decide) [a, b, d, c] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w a b, w a d, w a c, w b d, w b c, w d c] = [1, 1, 1, 1, 0, 0]
    rw [symm d c]
    rw [e01, e03, e02, h13, h12, h23]
  · apply avoid ⟨7, [7, 25, 50, 100]⟩ (by decide) [a, b, d, c] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w a b, w a d, w a c, w b d, w b c, w d c] = [1, 1, 1, 1, 0, 1]
    rw [symm d c]
    rw [e01, e03, e02, h13, h12, h23]
  · apply avoid ⟨5, [7, 11, 28]⟩ (by decide) [b, d, a] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w b d, w b a, w d a] = [2, 1, 1]
    rw [symm b a]
    rw [symm d a]
    rw [h13, e01, e03]
  · apply avoid ⟨8, [7, 25, 50, 196]⟩ (by decide) [a, b, c, d] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w a b, w a c, w a d, w b c, w b d, w c d] = [1, 1, 1, 1, 0, 0]
    rw [e01, e02, e03, h12, h13, h23]
  · apply avoid ⟨7, [7, 25, 50, 100]⟩ (by decide) [a, b, c, d] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w a b, w a c, w a d, w b c, w b d, w c d] = [1, 1, 1, 1, 0, 1]
    rw [e01, e02, e03, h12, h13, h23]
  · apply avoid ⟨7, [7, 25, 50, 100]⟩ (by decide) [a, c, b, d] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w a c, w a b, w a d, w c b, w c d, w b d] = [1, 1, 1, 1, 0, 1]
    rw [symm c b]
    rw [e02, e01, e03, h12, h23, h13]
  · apply avoid ⟨6, [7, 25, 44, 50]⟩ (by decide) [a, b, c, d] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w a b, w a c, w a d, w b c, w b d, w c d] = [1, 1, 1, 1, 1, 1]
    rw [e01, e02, e03, h12, h13, h23]
  · apply avoid ⟨5, [7, 11, 28]⟩ (by decide) [b, c, a] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w b c, w b a, w c a] = [2, 1, 1]
    rw [symm b a]
    rw [symm c a]
    rw [h12, e01, e02]

include symm diag cap avoid in
theorem no_touch (a b c d : α) (nd : [a, b, c, d].Nodup)
    (e01 : w a b = 2)
    (e12 : w b c = 1)
    (e23 : w c d = 2)
    : False := by
  have cap0 := localBudget w cap a [a, b, c, d] nd
  change w a a + (w a b + (w a c + (w a d + 0))) ≤ 3 at cap0
  rw [diag a] at cap0
  have cap1 := localBudget w cap b [a, b, c, d] nd
  change w b a + (w b b + (w b c + (w b d + 0))) ≤ 3 at cap1
  rw [diag b, symm b a] at cap1
  have cap2 := localBudget w cap c [a, b, c, d] nd
  change w c a + (w c b + (w c c + (w c d + 0))) ≤ 3 at cap2
  rw [diag c, symm c a, symm c b] at cap2
  have cap3 := localBudget w cap d [a, b, c, d] nd
  change w d a + (w d b + (w d c + (w d d + 0))) ≤ 3 at cap3
  rw [diag d, symm d a, symm d b, symm d c] at cap3
  simp [List.nodup_cons] at nd
  have choices :
      (w a c = 0 ∧ w a d = 0 ∧ w b d = 0) ∨
      (w a c = 0 ∧ w a d = 1 ∧ w b d = 0) := by omega
  rcases choices with ⟨h02, h03, h13⟩ | ⟨h02, h03, h13⟩
  · apply avoid ⟨7, [7, 28, 35, 88]⟩ (by decide) [b, c, a, d] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w b c, w b a, w b d, w c a, w c d, w a d] = [1, 2, 0, 0, 2, 0]
    rw [symm b a]
    rw [symm c a]
    rw [e12, e01, h13, h02, e23, h03]
  · apply avoid ⟨6, [7, 11, 52, 56]⟩ (by decide) [a, b, d, c] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w a b, w a d, w a c, w b d, w b c, w d c] = [2, 1, 0, 0, 1, 2]
    rw [symm d c]
    rw [e01, h03, h02, h13, e12, e23]

include symm diag cap avoid in
theorem no_twoStep (a b c d e : α) (nd : [a, b, c, d, e].Nodup)
    (e01 : w a b = 2)
    (e12 : w b c = 1)
    (e23 : w c d = 1)
    (e34 : w d e = 2)
    : False := by
  have cap0 := localBudget w cap a [a, b, c, d, e] nd
  change w a a + (w a b + (w a c + (w a d + (w a e + 0)))) ≤ 3 at cap0
  rw [diag a] at cap0
  have cap1 := localBudget w cap b [a, b, c, d, e] nd
  change w b a + (w b b + (w b c + (w b d + (w b e + 0)))) ≤ 3 at cap1
  rw [diag b, symm b a] at cap1
  have cap2 := localBudget w cap c [a, b, c, d, e] nd
  change w c a + (w c b + (w c c + (w c d + (w c e + 0)))) ≤ 3 at cap2
  rw [diag c, symm c a, symm c b] at cap2
  have cap3 := localBudget w cap d [a, b, c, d, e] nd
  change w d a + (w d b + (w d c + (w d d + (w d e + 0)))) ≤ 3 at cap3
  rw [diag d, symm d a, symm d b, symm d c] at cap3
  have cap4 := localBudget w cap e [a, b, c, d, e] nd
  change w e a + (w e b + (w e c + (w e d + (w e e + 0)))) ≤ 3 at cap4
  rw [diag e, symm e a, symm e b, symm e c, symm e d] at cap4
  simp [List.nodup_cons] at nd
  have choices :
      (w a c = 0 ∧ w a d = 0 ∧ w a e = 0 ∧ w b d = 0 ∧ w b e = 0 ∧ w c e = 0) ∨
      (w a c = 0 ∧ w a d = 0 ∧ w a e = 0 ∧ w b d = 0 ∧ w b e = 0 ∧ w c e = 1) ∨
      (w a c = 0 ∧ w a d = 0 ∧ w a e = 1 ∧ w b d = 0 ∧ w b e = 0 ∧ w c e = 0) ∨
      (w a c = 1 ∧ w a d = 0 ∧ w a e = 0 ∧ w b d = 0 ∧ w b e = 0 ∧ w c e = 0) := by omega
  rcases choices with ⟨h02, h03, h04, h13, h14, h24⟩ | ⟨h02, h03, h04, h13, h14, h24⟩ | ⟨h02, h03, h04, h13, h14, h24⟩ | ⟨h02, h03, h04, h13, h14, h24⟩
  · apply avoid ⟨9, [7, 56, 67, 140, 304]⟩ (by decide) [b, d, a, c, e] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w b d, w b a, w b c, w b e, w d a, w d c, w d e, w a c, w a e, w c e] = [0, 2, 1, 0, 0, 1, 2, 0, 0, 0]
    rw [symm b a]
    rw [symm d a]
    rw [symm d c]
    rw [h13, e01, e12, h14, h03, e23, e34, h02, h04, h24]
  · apply avoid ⟨5, [7, 11, 28]⟩ (by decide) [d, e, c] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w d e, w d c, w e c] = [2, 1, 1]
    rw [symm d c]
    rw [symm e c]
    rw [e34, e23, h24]
  · apply avoid ⟨7, [7, 28, 35, 88]⟩ (by decide) [a, e, b, d] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w a e, w a b, w a d, w e b, w e d, w b d] = [1, 2, 0, 0, 2, 0]
    rw [symm e b]
    rw [symm e d]
    rw [h04, e01, h03, h14, e34, h13]
  · apply avoid ⟨5, [7, 11, 28]⟩ (by decide) [a, b, c] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w a b, w a c, w b c] = [2, 1, 1]
    rw [e01, h02, e12]

include symm diag cap avoid in
theorem no_long (a b c d e : α) (nd : [a, b, c, d, e].Nodup)
    (e01 : w a b = 2)
    (e12 : w b c = 1)
    (e23 : w c d = 1)
    (e34 : w d e = 1)
    : False := by
  have cap0 := localBudget w cap a [a, b, c, d, e] nd
  change w a a + (w a b + (w a c + (w a d + (w a e + 0)))) ≤ 3 at cap0
  rw [diag a] at cap0
  have cap1 := localBudget w cap b [a, b, c, d, e] nd
  change w b a + (w b b + (w b c + (w b d + (w b e + 0)))) ≤ 3 at cap1
  rw [diag b, symm b a] at cap1
  have cap2 := localBudget w cap c [a, b, c, d, e] nd
  change w c a + (w c b + (w c c + (w c d + (w c e + 0)))) ≤ 3 at cap2
  rw [diag c, symm c a, symm c b] at cap2
  have cap3 := localBudget w cap d [a, b, c, d, e] nd
  change w d a + (w d b + (w d c + (w d d + (w d e + 0)))) ≤ 3 at cap3
  rw [diag d, symm d a, symm d b, symm d c] at cap3
  have cap4 := localBudget w cap e [a, b, c, d, e] nd
  change w e a + (w e b + (w e c + (w e d + (w e e + 0)))) ≤ 3 at cap4
  rw [diag e, symm e a, symm e b, symm e c, symm e d] at cap4
  simp [List.nodup_cons] at nd
  have choices :
      (w a c = 0 ∧ w a d = 0 ∧ w a e = 0 ∧ w b d = 0 ∧ w b e = 0 ∧ w c e = 0) ∨
      (w a c = 0 ∧ w a d = 0 ∧ w a e = 0 ∧ w b d = 0 ∧ w b e = 0 ∧ w c e = 1) ∨
      (w a c = 0 ∧ w a d = 0 ∧ w a e = 1 ∧ w b d = 0 ∧ w b e = 0 ∧ w c e = 0) ∨
      (w a c = 0 ∧ w a d = 0 ∧ w a e = 1 ∧ w b d = 0 ∧ w b e = 0 ∧ w c e = 1) ∨
      (w a c = 0 ∧ w a d = 1 ∧ w a e = 0 ∧ w b d = 0 ∧ w b e = 0 ∧ w c e = 0) ∨
      (w a c = 0 ∧ w a d = 1 ∧ w a e = 0 ∧ w b d = 0 ∧ w b e = 0 ∧ w c e = 1) ∨
      (w a c = 1 ∧ w a d = 0 ∧ w a e = 0 ∧ w b d = 0 ∧ w b e = 0 ∧ w c e = 0) := by omega
  rcases choices with ⟨h02, h03, h04, h13, h14, h24⟩ | ⟨h02, h03, h04, h13, h14, h24⟩ | ⟨h02, h03, h04, h13, h14, h24⟩ | ⟨h02, h03, h04, h13, h14, h24⟩ | ⟨h02, h03, h04, h13, h14, h24⟩ | ⟨h02, h03, h04, h13, h14, h24⟩ | ⟨h02, h03, h04, h13, h14, h24⟩
  · apply avoid ⟨10, [7, 35, 76, 152, 784]⟩ (by decide) [b, a, c, d, e] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w b a, w b c, w b d, w b e, w a c, w a d, w a e, w c d, w c e, w d e] = [2, 1, 0, 0, 0, 0, 0, 1, 0, 1]
    rw [symm b a]
    rw [e01, e12, h13, h14, h02, h03, h04, e23, h24, e34]
  · apply avoid ⟨8, [7, 25, 50, 196]⟩ (by decide) [c, d, e, b] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w c d, w c e, w c b, w d e, w d b, w e b] = [1, 1, 1, 1, 0, 0]
    rw [symm c b]
    rw [symm d b]
    rw [symm e b]
    rw [e23, h24, e12, e34, h13, h14]
  · apply avoid ⟨9, [7, 35, 76, 152, 304]⟩ (by decide) [a, b, e, d, c] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w a b, w a e, w a d, w a c, w b e, w b d, w b c, w e d, w e c, w d c] = [2, 1, 0, 0, 0, 0, 1, 1, 0, 1]
    rw [symm e d]
    rw [symm e c]
    rw [symm d c]
    rw [e01, h04, h03, h02, h14, h13, e12, e34, h24, e23]
  · apply avoid ⟨8, [7, 25, 50, 196]⟩ (by decide) [c, d, e, b] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w c d, w c e, w c b, w d e, w d b, w e b] = [1, 1, 1, 1, 0, 0]
    rw [symm c b]
    rw [symm d b]
    rw [symm e b]
    rw [e23, h24, e12, e34, h13, h14]
  · apply avoid ⟨7, [7, 11, 52, 88]⟩ (by decide) [a, b, d, c] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w a b, w a d, w a c, w b d, w b c, w d c] = [2, 1, 0, 0, 1, 1]
    rw [symm d c]
    rw [e01, h03, h02, h13, e12, e23]
  · apply avoid ⟨8, [7, 25, 50, 196]⟩ (by decide) [c, d, e, b] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w c d, w c e, w c b, w d e, w d b, w e b] = [1, 1, 1, 1, 0, 0]
    rw [symm c b]
    rw [symm d b]
    rw [symm e b]
    rw [e23, h24, e12, e34, h13, h14]
  · apply avoid ⟨5, [7, 11, 28]⟩ (by decide) [a, b, c] (by
      simp [List.nodup_cons]
      grind) rfl
    change [w a b, w a c, w b c] = [2, 1, 1]
    rw [e01, h02, e12]

omit [Fintype α] [DecidableEq α] in
include avoid in
theorem no_triangle (a b c : α) (nd : [a, b, c].Nodup)
    (e01 : w a b = 2)
    (e12 : w b c = 1)
    (e02 : w a c = 1)
    : False := by
  simp [List.nodup_cons] at nd
  apply avoid ⟨5, [7, 11, 28]⟩ (by decide) [a, b, c] (by
    simp [List.nodup_cons]
    grind) rfl
  change [w a b, w a c, w b c] = [2, 1, 1]
  rw [e01, e02, e12]

include symm diag cap avoid in
theorem no_square (a b c d : α) (nd : [a, b, c, d].Nodup)
    (e01 : w a b = 2)
    (e12 : w b c = 1)
    (e23 : w c d = 1)
    (e03 : w a d = 1)
    : False := by
  have cap0 := localBudget w cap a [a, b, c, d] nd
  change w a a + (w a b + (w a c + (w a d + 0))) ≤ 3 at cap0
  rw [diag a] at cap0
  have cap1 := localBudget w cap b [a, b, c, d] nd
  change w b a + (w b b + (w b c + (w b d + 0))) ≤ 3 at cap1
  rw [diag b, symm b a] at cap1
  have cap2 := localBudget w cap c [a, b, c, d] nd
  change w c a + (w c b + (w c c + (w c d + 0))) ≤ 3 at cap2
  rw [diag c, symm c a, symm c b] at cap2
  have cap3 := localBudget w cap d [a, b, c, d] nd
  change w d a + (w d b + (w d c + (w d d + 0))) ≤ 3 at cap3
  rw [diag d, symm d a, symm d b, symm d c] at cap3
  simp [List.nodup_cons] at nd
  have choices :
      (w a c = 0 ∧ w b d = 0) := by omega
  obtain ⟨h02, h13⟩ := choices
  apply avoid ⟨7, [7, 11, 52, 88]⟩ (by decide) [a, b, d, c] (by
    simp [List.nodup_cons]
    grind) rfl
  change [w a b, w a d, w a c, w b d, w b c, w d c] = [2, 1, 0, 0, 1, 1]
  rw [symm d c]
  rw [e01, e03, h02, h13, e12, e23]

end

end FCProjection
