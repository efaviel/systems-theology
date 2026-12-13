import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCHeavyAudit.HeavyTriples

/-!
# Local robustness in an arbitrary ambient cube

A stable family on the support obeys the robust inequality by hypothesis.
A failed generator extension pays for the entire support cube in its slice.
Splitting the ambient family by its outside trace preserves all three quantities.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.RobustLift

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Sunflower FCHeavyAudit Finset

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- Full frequency rows and unmatched upper endpoints on the original support. -/
def Robust (A : Family ι) (w : ι → ℝ) (margin : ℝ) : Prop :=
  ∀ B, StableTest A B → margin * (∑ E ∈ A, ((high B E).card : ℝ)) ≤
    ∑ i, w i * (frequencyRow B i : ℝ)

/-- Maximum charge in one slice that fails stability. -/
def penalty (A : Family ι) (w : ι → ℝ) (margin : ℝ) : ℝ :=
  2 ^ Fintype.card ι * (A.card * margin + ∑ i, w i)

private theorem row_lower (B : Family ι) (i : ι) :
    -(2 ^ Fintype.card ι : ℝ) ≤ (frequencyRow B i : ℝ) := by
  have cap : B.card ≤ 2 ^ Fintype.card ι := by simpa using card_le_univ B
  have low : -(B.card : ℤ) ≤ frequencyRow B i := by
    change _ ≤ ∑ u ∈ B, if i ∈ u then (1 : ℤ) else -1
    calc
      _ = ∑ _u ∈ B, (-1 : ℤ) := by simp
      _ ≤ _ := sum_le_sum fun u _ => by split <;> decide
  calc
    _ ≤ -(B.card : ℝ) := neg_le_neg (by exact_mod_cast cap)
    _ ≤ _ := by exact_mod_cast low

/-- A single defect pays for every lost boundary term and every negative row. -/
theorem finite_defect {A : Family ι} {w : ι → ℝ} {margin : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hd : 0 ≤ margin) (rob : Robust A w margin)
    (B : Family ι) (uc : UC B) :
    margin * (∑ E ∈ A, ((high B E).card : ℝ)) ≤
      (∑ i, w i * (frequencyRow B i : ℝ)) +
      penalty A w margin * ∑ E ∈ A, ((defect B E).card : ℝ) := by
  classical
  by_cases stable : ∀ u ∈ B, ∀ E ∈ A, u ∪ E ∈ B
  · have zero (E : Finset ι) (hE : E ∈ A) : defect B E = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u h
      obtain ⟨hu,hn⟩ := mem_filter.mp h
      exact hn (stable u hu E hE)
    have allzero : (∑ E ∈ A, ((defect B E).card : ℝ)) = 0 :=
      sum_eq_zero fun E hE => by simp [zero E hE]
    rw [allzero,mul_zero,add_zero]
    exact rob B ⟨uc,stable⟩
  · push Not at stable
    obtain ⟨u,hu,E,hE,miss⟩ := stable
    have positive : 0 < (defect B E).card := card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,miss⟩⟩
    have one : (1 : ℝ) ≤ ∑ E ∈ A, ((defect B E).card : ℝ) :=
      (show (1 : ℝ) ≤ (defect B E).card by exact_mod_cast positive).trans
        (single_le_sum (f := fun T => ((defect B T).card : ℝ)) (fun T _ => Nat.cast_nonneg _) hE)
    have hn : 0 ≤ penalty A w margin := by
      unfold penalty
      exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) (sum_nonneg fun i _ => hw i))
    have allowance := mul_le_mul_of_nonneg_left one hn
    have budget : (∑ T ∈ A, ((high B T).card : ℝ)) ≤ A.card * (2 ^ Fintype.card ι : ℝ) := by
      calc
        _ ≤ ∑ _T ∈ A, (2 ^ Fintype.card ι : ℝ) := sum_le_sum fun T _ => by
          exact_mod_cast (show (high B T).card ≤ 2 ^ Fintype.card ι by simpa using card_le_univ (high B T))
        _ = _ := by simp
    have score : (∑ i, w i) * -(2 ^ Fintype.card ι : ℝ) ≤ ∑ i, w i * (frequencyRow B i : ℝ) := by
      rw [sum_mul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row_lower B i) (hw i)
    unfold penalty at allowance ⊢
    linarith only [allowance,score,mul_le_mul_of_nonneg_left budget hd]

/-- Outside traces avoid every embedded support point. -/
abbrev Outside (e : ι ↪ α) := {q : Finset α // ∀ i, e i ∉ q}

private def paste (e : ι ↪ α) (p : Finset ι) (q : Outside e) : Finset α :=
  p.map e ∪ q.val

omit [Fintype ι] [DecidableEq ι] [Fintype α] in
private theorem mem_paste (e : ι ↪ α) (p : Finset ι) (q : Outside e) (i : ι) :
    e i ∈ paste e p q ↔ i ∈ p := by
  simp [paste,q.property i]

omit [Fintype ι] [DecidableEq ι] [Fintype α] in
private theorem mem_paste_out (e : ι ↪ α) (p : Finset ι) (q : Outside e) {x : α}
    (hx : ∀ i, e i ≠ x) : x ∈ paste e p q ↔ x ∈ q.val := by
  have hn : x ∉ p.map e := by
    rintro h
    obtain ⟨i,_,eq⟩ := mem_map.mp h
    exact hx i eq
  simp [paste,hn]

omit [DecidableEq ι] [Fintype α] in
private theorem paste_bijective (e : ι ↪ α) :
    Function.Bijective (fun t : Finset ι × Outside e => paste e t.1 t.2) := by
  classical
  constructor
  · rintro ⟨p,q⟩ ⟨r,s⟩ he
    change paste e p q = paste e r s at he
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext i
      rw [← mem_paste e p q i,he,mem_paste]
    · ext x
      by_cases hh : ∃ i, e i = x
      · obtain ⟨i,rfl⟩ := hh
        simp [q.property i,s.property i]
      · have ho : ∀ i, e i ≠ x := not_exists.mp hh
        rw [← mem_paste_out e p q ho,he,mem_paste_out e r s ho]
  · intro u
    let p : Finset ι := univ.filter fun i => e i ∈ u
    let q : Outside e := ⟨u.filter (fun x => ∀ i, e i ≠ x),
      fun i hi => (mem_filter.mp hi).2 i rfl⟩
    refine ⟨(p,q),?_⟩
    change paste e p q = u
    ext x
    by_cases hh : ∃ i, e i = x
    · obtain ⟨i,rfl⟩ := hh
      simp [mem_paste,p]
    · have ho : ∀ i, e i ≠ x := not_exists.mp hh
      simp [mem_paste_out e p q ho,q,ho]

private noncomputable def cubeEquiv (e : ι ↪ α) : (Finset ι × Outside e) ≃ Finset α :=
  Equiv.ofBijective _ (paste_bijective e)

omit [Fintype ι] [Fintype α] in
private theorem paste_union (e : ι ↪ α) (p r : Finset ι) (q : Outside e) :
    paste e (p ∪ r) q = paste e p q ∪ paste e r q := by
  simp [paste,map_union,union_left_comm,union_comm]

omit [Fintype ι] [Fintype α] in
private theorem paste_add (e : ι ↪ α) (p E : Finset ι) (q : Outside e) :
    paste e p q ∪ E.map e = paste e (p ∪ E) q := by
  simp [paste,map_union,union_left_comm,union_comm]

omit [Fintype ι] [Fintype α] in
private theorem paste_del (e : ι ↪ α) (p E : Finset ι) (q : Outside e) :
    paste e p q \ E.map e = paste e (p \ E) q := by
  have dh : Disjoint q.val (E.map e) := by
    rw [disjoint_left]
    intro x hx he
    obtain ⟨i,_,rfl⟩ := mem_map.mp he
    exact q.property i hx
  simp only [paste,union_sdiff_distrib,Finset.map_sdiff,sdiff_eq_self_of_disjoint dh]

omit [Fintype ι] [DecidableEq ι] [Fintype α] in
private theorem subset_paste (e : ι ↪ α) (p E : Finset ι) (q : Outside e) :
    E.map e ⊆ paste e p q ↔ E ⊆ p := by
  constructor
  · intro h i hi
    exact (mem_paste e p q i).mp (h (mem_map_of_mem e hi))
  · intro h x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact (mem_paste e p q i).mpr (h hi)

private def slice (e : ι ↪ α) (B : Family α) (q : Outside e) : Family ι :=
  univ.filter fun p => paste e p q ∈ B

omit [DecidableEq ι] [Fintype α] in
@[simp] private theorem mem_slice {e : ι ↪ α} {B : Family α} {q : Outside e} {p : Finset ι} :
    p ∈ slice e B q ↔ paste e p q ∈ B := by simp [slice]

omit [Fintype α] in
private theorem slice_uc (e : ι ↪ α) (B : Family α) (q : Outside e) (uc : UC B) :
    UC (slice e B q) := by
  intro p hp r hr
  rw [mem_slice,paste_union]
  exact uc _ (mem_slice.mp hp) _ (mem_slice.mp hr)

omit [Fintype α] in
private theorem slice_high (e : ι ↪ α) (B : Family α) (q : Outside e) (E : Finset ι) :
    slice e (high B (E.map e)) q = high (slice e B q) E := by
  ext p
  simp only [mem_slice,high,mem_filter,subset_paste,paste_del]

omit [Fintype α] in
private theorem slice_defect (e : ι ↪ α) (B : Family α) (q : Outside e) (E : Finset ι) :
    slice e (defect B (E.map e)) q = defect (slice e B q) E := by
  ext p
  simp only [mem_slice,defect,mem_filter,paste_add]

omit [DecidableEq ι] in
private theorem card_slices (e : ι ↪ α) (B : Family α) :
    B.card = ∑ q : Outside e, (slice e B q).card := by
  classical
  calc
    _ = ∑ u : Finset α, if u ∈ B then 1 else 0 := by simp
    _ = ∑ t : Finset ι × Outside e, if paste e t.1 t.2 ∈ B then 1 else 0 :=
      ((cubeEquiv e).sum_comp (fun u => if u ∈ B then 1 else (0 : ℕ))).symm
    _ = _ := by rw [Fintype.sum_prod_type,sum_comm]; simp only [slice,card_filter]

private theorem row_slices (e : ι ↪ α) (B : Family α) (i : ι) :
    frequencyRow B (e i) = ∑ q : Outside e, frequencyRow (slice e B q) i := by
  classical
  change (∑ u ∈ B, if e i ∈ u then (1 : ℤ) else -1) =
    ∑ q, ∑ p ∈ slice e B q, if i ∈ p then (1 : ℤ) else -1
  rw [← sum_ite_mem_eq B, ← (cubeEquiv e).sum_comp,Fintype.sum_prod_type,sum_comm]
  simp [cubeEquiv,slice,sum_filter,mem_paste]

/-- Slicing carries any finite uniform defect bound through every support embedding. -/
theorem ambient_with_penalty {A : Family ι} {w : ι → ℝ} {margin k : ℝ}
    (local_bound : ∀ B : Family ι, UC B →
      margin * (∑ E ∈ A, ((high B E).card : ℝ)) ≤ (∑ i, w i * (frequencyRow B i : ℝ)) +
        k * (∑ E ∈ A, ((defect B E).card : ℝ)))
    (e : ι ↪ α) (B : Family α) (uc : UC B) :
    margin * (∑ E ∈ A, ((high B (E.map e)).card : ℝ)) -
        k * (∑ E ∈ A, ((defect B (E.map e)).card : ℝ)) ≤
      ∑ i, w i * (frequencyRow B (e i) : ℝ) := by
  classical
  have h := sum_le_sum (s := (univ : Finset (Outside e)))
    (fun q _ => local_bound (slice e B q) (slice_uc e B q uc))
  have high_sum (E : Finset ι) : ((high B (E.map e)).card : ℝ) =
      ∑ q : Outside e, ((high (slice e B q) E).card : ℝ) := by
    exact_mod_cast (by simpa only [slice_high] using card_slices e (high B (E.map e)) :
      (high B (E.map e)).card = ∑ q : Outside e, (high (slice e B q) E).card)
  have defect_sum (E : Finset ι) : ((defect B (E.map e)).card : ℝ) =
      ∑ q : Outside e, ((defect (slice e B q) E).card : ℝ) := by
    exact_mod_cast (by simpa only [slice_defect] using card_slices e (defect B (E.map e)) :
      (defect B (E.map e)).card = ∑ q : Outside e, (defect (slice e B q) E).card)
  simp only [high_sum,defect_sum,row_slices e B,Int.cast_sum,mul_sum]
  rw [sum_comm (s := A),sum_comm (s := A),sum_comm (s := (univ : Finset ι))]
  simpa only [mul_sum,sum_add_distrib,sub_le_iff_le_add] using h

/-- The universal finite penalty depends on the support size, even in a larger cube. -/
theorem ambient {A : Family ι} {w : ι → ℝ} {margin : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hd : 0 ≤ margin) (rob : Robust A w margin)
    (e : ι ↪ α) (B : Family α) (uc : UC B) :
    margin * (∑ E ∈ A, ((high B (E.map e)).card : ℝ)) -
        penalty A w margin * (∑ E ∈ A, ((defect B (E.map e)).card : ℝ)) ≤
      ∑ i, w i * (frequencyRow B (e i) : ℝ) :=
  ambient_with_penalty (finite_defect hw hd rob) e B uc


end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.RobustLift
