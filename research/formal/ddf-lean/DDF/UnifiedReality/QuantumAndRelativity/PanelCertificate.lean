module
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import DDF.UnifiedReality.QuantumAndRelativity.PanelStability

/-!
# A single extra event for verifying a sparse detector

Isolate one allowed word at a time. A full-rank mixture controls all
unexpected words at once without enumerating them separately.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset Module
open scoped InnerProductSpace
noncomputable section
open scoped Classical
open Trade
variable {I : Type} [DecidableEq I]

namespace Verification

/-- One element of a small known set can always be isolated by a short panel. -/
theorem isolate {k : ℕ} {S : Finset (Finset I)} (nz : S.Nonempty) (few : S.card < 2^(k+1)) :
    ∃ T : Finset I, T.card ≤ k ∧ ∃ w ∈ S, ∀ v ∈ S, v ∩ T = w ∩ T → v = w := by
  induction k generalizing S with
  | zero =>
    obtain ⟨w,hw⟩ := nz
    exact ⟨∅,le_rfl,w,hw,fun _ hv _ => card_le_one.mp (by norm_num at few; omega) _ hv _ hw⟩
  | succ k ih =>
    by_cases hs : S.card ≤ 1
    · obtain ⟨w,hw⟩ := nz
      exact ⟨∅,Nat.zero_le _,w,hw,fun _ hv _ => card_le_one.mp hs _ hv _ hw⟩
    obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (lt_of_not_ge hs)
    obtain ⟨i,d⟩ : ∃ i, ¬(i ∈ u ↔ i ∈ v) := by
      by_contra! z
      exact ne (Finset.ext z)
    have pick : ∃ Q : Finset (Finset I), Q.Nonempty ∧ Q.card < 2^(k+1) ∧ Q ⊆ S ∧
        ∀ a ∈ S, ∀ b ∈ Q, (i ∈ a ↔ i ∈ b) → a ∈ Q := by
      have sum := card_filter_add_card_filter_not (s := S) (fun a => i ∈ a)
      rw [pow_succ] at few
      by_cases small : (S.filter fun a => i ∈ a).card < 2^(k+1)
      · refine ⟨S.filter fun a => i ∈ a,?_,small,filter_subset ..,fun _ ha _ hb h =>
          mem_filter.mpr ⟨ha,h.mpr (mem_filter.mp hb).2⟩⟩
        by_cases yes : i ∈ u
        · exact ⟨u, mem_filter.mpr ⟨hu,yes⟩⟩
        · exact ⟨v, mem_filter.mpr ⟨hv,by tauto⟩⟩
      · refine ⟨S.filter fun a => i ∉ a,?_,by omega,filter_subset ..,fun _ ha _ hb h =>
          mem_filter.mpr ⟨ha,mt h.mp (mem_filter.mp hb).2⟩⟩
        by_cases yes : i ∈ u
        · exact ⟨v,mem_filter.mpr ⟨hv,by tauto⟩⟩
        · exact ⟨u,mem_filter.mpr ⟨hu,yes⟩⟩
    obtain ⟨Q,n,m,sub,l⟩ := pick
    obtain ⟨T,t,w,h,recover⟩ := ih n m
    refine ⟨insert i T, (card_insert_le ..).trans (Nat.add_le_add_right t _),w,sub h,?_⟩
    intro a ha e
    have ei := Finset.ext_iff.mp e i
    simp only [mem_inter,mem_insert_self,and_true] at ei
    apply recover a (l a ha w h ei)
    ext j
    have r := Finset.ext_iff.mp e j
    simp only [mem_inter,mem_insert] at r ⊢
    tauto

/-- An explicit inverse estimate. No bound on the number of coordinates is used. -/
theorem inverse {G : Type} [NormedAddCommGroup G] {k : ℕ} {S : Finset (Finset I)} (few : S.card < 2^(k+1))
  (f : Finset I → G) (δ : ℝ)
  (data : ∀ T : Finset I, T.card ≤ k → ∀ A ⊆ T, ‖∑ w ∈ S with w ∩ T = A, f w‖ ≤ δ) :
  ∑ w ∈ S, ‖f w‖ ≤ ((2:ℝ)^S.card - 1)*δ := by
  induction S using Finset.strongInductionOn generalizing δ
  rename_i S ih
  rcases S.eq_empty_or_nonempty with e|nz
  · simp [e]
  obtain ⟨T,t,w,hw,one⟩ := isolate nz few
  have eq : S.filter (fun x => x ∩ T = w ∩ T) = {w} := by
    ext x
    simp only [mem_filter,mem_singleton]
    exact ⟨fun h => one _ h.1 h.2,by rintro rfl; exact ⟨hw,rfl⟩⟩
  have small := data T t (w ∩ T) inter_subset_right
  rw [eq,sum_singleton] at small
  have next : ∀ U : Finset I, U.card ≤ k → ∀ A ⊆ U,
      ‖∑ v ∈ S.erase w with v ∩ U = A, f v‖ ≤ 2*δ := by
    intro U hu A ha
    have l := data U hu A ha
    rw [← insert_erase hw,filter_insert] at l
    split at l
    · rw [sum_insert (by simp)] at l
      have b := norm_sub_le (f w + ∑ v ∈ S.erase w with v ∩ U = A, f v) (f w)
      rw [add_sub_cancel_left] at b
      linarith
    · linarith [norm_nonneg (f w)]
  have e := card_erase_add_one hw
  have b := ih (S.erase w) (erase_ssubset hw) (by omega) _ next
  rw [← add_sum_erase _ _ hw,← e,pow_succ]
  linarith

end Verification

namespace Table
variable [Fintype I] {E V W : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype V] [Fintype W]
variable (M : Table I V E) (N : Table I W E)
variable {ι : Type} [Fintype ι]

/-- Probability of a word outside the allowed set, before averaging over probes. -/
def outside (S : Finset (Finset I)) (x : E) := ∑ w ∈ Sᶜ, M.mass univ w x

omit [DecidableEq I] [Fintype I] [Fintype V] [Fintype W] in
theorem row_trace (r : E →ₗ[ℂ] ℂ) (b : OrthonormalBasis ι ℂ E) {x : E} (hx : ‖x‖ = 1) :
    Complex.normSq (r x) ≤ ∑ i, Complex.normSq (r (b i)) := by
  let := FiniteDimensional.completeSpace ℂ E
  let y := (InnerProductSpace.toDual ℂ E).symm r.toContinuousLinearMap
  have eq (a : E) : Complex.normSq (r a) = ‖⟪y,a⟫_ℂ‖^2 := by
    rw [← Complex.sq_norm,← InnerProductSpace.toDual_apply_apply]
    simp [y]
  simp_rw [eq,b.sum_sq_norm_inner_left]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [hx] using norm_inner_le_norm (𝕜 := ℂ) y x) _

theorem outside_trace (S : Finset (Finset I)) (b : OrthonormalBasis ι ℂ E)
    {x : E} (hx : ‖x‖ = 1) : M.outside S x ≤ ∑ i, M.outside S (b i) := by
  unfold outside mass
  rw [sum_comm (s := univ)]
  refine sum_le_sum fun w _ => ?_
  rw [sum_comm (s := univ)]
  exact sum_le_sum fun v _ => row_trace _ b hx

/-- A single aggregate outcome on a maximally mixed probe, together with
small panels, controls the entire output law on every input. The support
promise is one-sided. Neither ranks nor informational completeness enter. -/
theorem certificate {k : ℕ} {S : Finset (Finset I)} (few : S.card < 2^(k+1))
    (known : ∀ v, M.label v ∈ S) (b : OrthonormalBasis ι ℂ E) {δ : ℝ}
    (data : ∀ T : Finset I, T.card ≤ k → ∀ A ⊆ T, ∀ x, ‖x‖ = 1 → |M.gap N T A x| ≤ δ)
    {x : E} (hx : ‖x‖ = 1) :
    (∑ w, |M.gap N univ w x|) ≤ ((2:ℝ)^S.card - 1)*δ + 2^S.card * ∑ i, N.outside S (b i) := by
  let f (w : Finset I) := M.gap N univ w x
  let a := N.outside S x
  have out : ∑ w ∈ Sᶜ, |f w| = a := by
    refine sum_congr rfl fun w hw => ?_
    have h : M.bucket univ w = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have eq := (mem_filter.mp hv).2
      rw [inter_univ] at eq
      exact (mem_compl.mp hw) (eq ▸ known v)
    change |M.mass univ w x - _| = _
    rw [mass,h,sum_empty,zero_sub,abs_neg,abs_of_nonneg (N.mass_nn ..)]
  have lower : ∀ T : Finset I, T.card ≤ k → ∀ A ⊆ T,
      |∑ w ∈ S with w ∩ T = A, f w| ≤ δ + a := by
    intro T ht A ha
    have l := data T ht A ha x hx
    rw [← gap_proj,proj,sum_filter,← sum_add_sum_compl S,← sum_filter,← sum_filter] at l
    have u : |∑ w ∈ Sᶜ with w ∩ T = A, f w| ≤ a := by
      apply (abs_sum_le_sum_abs ..).trans
      rw [← out]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => abs_nonneg _)
    unfold f at u ⊢
    rw [abs_le] at l u ⊢
    constructor <;> linarith
  rw [← sum_add_sum_compl S]
  change (∑ w ∈ S, |f w|) + (∑ w ∈ Sᶜ, |f w|) ≤ _
  rw [out]
  have bound := @Verification.inverse I _ ℝ _ k S few f (δ+a)
  simp only [Real.norm_eq_abs] at bound
  apply (add_le_add (bound lower) (le_refl a)).trans
  have h : a ≤ ∑ i, N.outside S (b i) := N.outside_trace S b hx
  linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^S.card)]

omit [Fintype I] in
/-- Summing distances across the cube saves a factor of two over bounding
each path by the diameter. The distinguished answer can be any word. -/
theorem average (S : Finset I) (f : Finset I → ℝ) (δ : ℝ)
    (edge : ∀ i ∈ S, ∀ A ⊆ S, i ∉ A → |f (insert i A) + f A| ≤ δ)
    (w : Finset I) (sub : w ⊆ S) :
    2 * (∑ B ∈ S.powerset, |f B|) ≤
      2^S.card * (2*|f w| + S.card*δ) := by
  induction S using Finset.induction_on generalizing f w with
  | empty => simp [subset_empty.mp sub]
  | @insert i S out ih =>
    let z := w.erase i
    have hz : z ⊆ S := fun j hj =>
      (mem_insert.mp (sub (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
    have si := subset_insert i S
    have a := ih f (fun l hl A ha hn => edge l (si hl) A (ha.trans si) hn) z hz
    have b := ih (fun D => f (insert i D)) (by
      intro l hl A ha hn
      have ne : l ≠ i := by rintro rfl; contradiction
      rw [insert_comm i l]
      exact edge l (si hl) (insert i A) (insert_subset_insert i ha) (by simp [ne,hn])) z hz
    have step := edge i (mem_insert_self ..) z (hz.trans si) (notMem_erase _ _)
    have bound : |f z| + |f (insert i z)| ≤ 2 * |f w| + δ := by
      have l := le_abs_self (f w)
      have m := neg_le_abs (f w)
      have h : z = w ∨ insert i z = w := by
        by_cases p : i ∈ w
        · exact Or.inr (insert_erase p)
        · exact Or.inl (erase_eq_of_notMem p)
      rw [abs_le] at step
      rcases h with h|h
      · rw [h] at step ⊢
        cases le_total (f (insert i w)) 0 with
        | inl g => rw [abs_of_nonpos g]; linarith
        | inr g => rw [abs_of_nonneg g]; linarith
      · rw [h] at step ⊢
        cases le_total (f z) 0 with
        | inl g => rw [abs_of_nonpos g]; linarith
        | inr g => rw [abs_of_nonneg g]; linarith
    rw [sum_powerset_insert out,card_insert_of_notMem out,Nat.cast_add,Nat.cast_one,pow_succ]
    linarith [mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ (2:ℝ)^S.card)]

/-- A single missing word when calibration omits one bit. The unaveraged
trace on the right equals dimension times the maximally mixed frequency. -/
theorem missing_word {k : ℕ} {δ : ℝ} (size : Fintype.card I = k+1)
    (b : OrthonormalBasis ι ℂ E) (err : M.Close N k δ) (w : Finset I)
    (missing : ∀ z, M.mass univ w z = 0) {x : E} (hx : ‖x‖ = 1) :
    2 * (∑ A, |M.gap N univ A x|) ≤
      2^(k+1) * (2 * (∑ i, N.mass univ w (b i)) + ((k:ℝ)+1)*δ) := by
  have edge : ∀ i ∈ (univ : Finset I), ∀ A ⊆ univ, i ∉ A →
      |M.gap N univ (insert i A) x + M.gap N univ A x| ≤ δ := by
    intro i hi A ha hn
    have l := err (univ.erase i) (by rw [card_erase_of_mem hi,card_univ,size]; omega)
      A (fun a h => mem_erase.mpr ⟨by rintro rfl; contradiction,ha h⟩) x
    rw [hx,one_pow,mul_one,gap,← M.split_cell hi hn,← N.split_cell hi hn] at l
    convert l using 2
    unfold gap
    ring
  have r := average univ (fun A => M.gap N univ A x) δ edge w (subset_univ _)
  rw [show (univ : Finset I).powerset = univ by ext; simp,card_univ,size,Nat.cast_add,
    Nat.cast_one] at r
  apply r.trans
  have v : N.mass univ w x ≤ ∑ i, N.mass univ w (b i) := by
    unfold mass
    rw [sum_comm (s := univ)]
    exact sum_le_sum fun _ _ => row_trace _ b hx
  rw [gap,missing,zero_sub,abs_neg,abs_of_nonneg (N.mass_nn ..)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Table
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
