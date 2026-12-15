module
public import DDF.UnifiedReality.QuantumAndRelativity.PanelCells

/-!
# Separating the six rows

Four occupied cells leave room for two exceptional cells. Distinguishing
a record within one cell and separating it from all other exceptions
cost at most two more tests in total.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset Module
open scoped InnerProductSpace
noncomputable section
open scoped Classical
open Table

namespace Conditioning
variable {I V W E : Type} [DecidableEq I] [Fintype V] [Fintype W]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {M : Table I V E} {N : Table I W E}

variable {T A S B : Finset I} {d H : ℝ} {x y : E}

/- A set of s binary records can be distinguished by at most s-1 readers. -/
omit [DecidableEq I] in
theorem discord {u v : Finset I} (ne : u ≠ v) :
    ∃ i, ¬(i ∈ u ↔ i ∈ v) := by
  by_contra! h
  exact ne (Finset.ext h)

theorem project {u v J K : Finset I} (jk : J ⊆ K) (eq : u ∩ K = v ∩ K) :
    u ∩ J = v ∩ J := by
  have h := congrArg (· ∩ J) eq
  rwa [inter_assoc,inter_assoc,inter_eq_right.mpr jk] at h

theorem separate (U : Finset (Finset I)) :
    ∃ J : Finset I, J.card ≤ U.card - 1 ∧ Set.InjOn (fun w => w ∩ J) (↑U : Set (Finset I)) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert u U hu ih =>
    obtain ⟨J,c,inj⟩ := ih
    rw [card_insert_of_notMem hu]
    suffices ∃ K : Finset I, K.card ≤ U.card ∧ J ⊆ K ∧ ∀ v ∈ U, u ∩ K ≠ v ∩ K by
      obtain ⟨K,k,s,h⟩ := this
      refine ⟨K,by omega,?_⟩
      intro a ha b hb he
      rcases mem_insert.mp ha with ea|aU <;> rcases mem_insert.mp hb with eb|bU
      · exact ea.trans eb.symm
      · subst a; exact (h b bU he).elim
      · subst b; exact (h a aU he.symm).elim
      · exact inj aU bU (project s he)
    by_cases e : ∃ v ∈ U, u ∩ J = v ∩ J
    · obtain ⟨v,hv,h⟩ := e
      obtain ⟨i,hi⟩ := discord (show u ≠ v from fun eq => hu (eq ▸ hv))
      refine ⟨insert i J,by have := card_insert_le i J; have := card_pos.mpr ⟨v,hv⟩; omega,
        subset_insert ..,?_⟩
      intro w hw eq
      have vw : v = w := inj hv hw (h.symm.trans (project (subset_insert ..) eq))
      subst w
      apply hi
      simpa using (show i ∈ u ∩ insert i J ↔ i ∈ v ∩ insert i J by rw [eq])
    · exact ⟨J,by omega,Subset.rfl,fun v hv eq => e ⟨v,hv,eq⟩⟩

def extra (M : Table I V E) (T : Finset I) (P : Finset (Finset I)) :=
  T.powerset.filter fun w => (if w ∈ P then 1 else 0) < (M.bucket T w).card

theorem count (few : Fintype.card V ≤ 6) {P : Finset (Finset I)}
    (ps : P ⊆ T.powerset) (cp : P.card = 4)
    (occ : ∀ z ∈ P, (M.bucket T z).Nonempty) :
    (extra M T P).card ≤ 2 ∧
    ∀ z ∈ P, (M.bucket T z).card + ((extra M T P).erase z).card ≤ 3 := by
  let J := extra M T P
  have sj : J ⊆ T.powerset := filter_subset ..
  have base (w : Finset I) : (if w ∈ P then 1 else 0) ≤ (M.bucket T w).card := by
    split_ifs with h
    · exact card_pos.mpr (occ w h)
    · omega
  have b (w : Finset I) : (if w ∈ P then 1 else 0) + (if w ∈ J then 1 else 0) ≤
      (M.bucket T w).card := by
    by_cases h : w ∈ J
    · rw [ite_eq_left h]; exact (mem_filter.mp h).2
    · simpa [h] using base w
  have tot (U : Finset (Finset I)) (h : U ⊆ T.powerset) :
      ∑ w ∈ T.powerset, (if w ∈ U then 1 else 0) = U.card := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h]; simp
  constructor
  · have l := sum_le_sum (s:=T.powerset) (fun w _ => b w)
    rw [sum_add_distrib,tot P ps,tot J sj,sum_bucket,cp] at l
    change J.card ≤ 2
    omega
  intro z hz
  have l : ∀ w ∈ T.powerset, (if w ∈ P then 1 else 0) + (if w ∈ J.erase z then 1 else 0) +
      (if z = w then (M.bucket T z).card - 1 else 0) ≤ (M.bucket T w).card := by
    intro w _
    by_cases e : z = w
    · subst w
      have := card_pos.mpr (occ z hz)
      simp [hz]; omega
    · simpa [e,Ne.symm e] using b w
  have L := sum_le_sum l
  rw [sum_add_distrib,sum_add_distrib,tot P ps,tot _ ((erase_subset ..).trans sj),
    sum_bucket,cp] at L
  simp [ps hz] at L
  change (M.bucket T z).card + (J.erase z).card ≤ 3
  omega


theorem isolate (few : Fintype.card V ≤ 6) {P : Finset (Finset I)}
    (ps : P ⊆ T.powerset) (cp : P.card = 4)
    (occ : ∀ z ∈ P, (M.bucket T z).Nonempty)
    {R : Finset V} (cr : 3 ≤ R.card) (inj : Set.InjOn M.label (↑R : Set V)) :
    ∃ z ∈ P, ∃ U : Finset I, U.card ≤ 2 ∧ M.bucket T z ⊆ R ∧
      Set.InjOn (fun v => M.label v ∩ (T ∪ U)) (↑(M.bucket T z) : Set V) ∧
      ∀ B : Finset I, ∀ F : Finset I, B ∩ T = z → F ∩ U = B ∩ U → F ∩ T ≠ z → F ∩ T ∉ extra M T P := by
  let Z := (univ \ R).image (fun v => M.label v ∩ T)
  have b : ¬P ⊆ Z := by
    intro s
    have l := (card_le_card s).trans card_image_le
    rw [card_sdiff_of_subset (subset_univ _),card_univ,cp] at l
    omega
  obtain ⟨z,hz,az⟩ := not_subset.mp b
  have sub : M.bucket T z ⊆ R := by
    intro v hv
    by_contra h
    exact az (mem_image.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,h⟩,(mem_filter.mp hv).2⟩)
  let J := extra M T P
  obtain ⟨K,k,ik⟩ := separate ((M.bucket T z).image M.label)
  obtain ⟨L,l,il⟩ := separate (insert z (J.erase z))
  have c : (K ∪ (L ∩ T)).card ≤ 2 := by
    have w : (M.bucket T z).card + (J.erase z).card ≤ 3 := (count few ps cp occ).2 z hz
    rw [card_insert_of_notMem (notMem_erase _ _)] at l
    have := card_pos.mpr (occ z hz)
    have := card_union_le K (L ∩ T)
    have := card_le_card (inter_subset_left (s₁:=L) (s₂:=T))
    have := card_image_le (s := M.bucket T z) (f := M.label)
    omega
  refine ⟨z,hz,K ∪ (L ∩ T),c,sub,?_,?_⟩
  · intro v hv w hw e
    apply inj (sub hv) (sub hw)
    exact ik (mem_image_of_mem _ hv) (mem_image_of_mem _ hw)
      (project (subset_union_left.trans subset_union_right) e)
  intro B F bt fu ne h
  apply ne
  apply il (mem_insert_of_mem (mem_erase.mpr ⟨ne,h⟩)) (mem_insert_self ..)
  have p := project (show L ∩ T ⊆ K ∪ (L ∩ T) from subset_union_right) fu
  dsimp only
  rw [← bt,inter_assoc,inter_assoc,inter_comm T L]
  exact p


def val (M : Table I V E) (R : Finset V) (x : E) : ℝ :=
  ∑ i ∈ R, Complex.normSq (M.row i x)

section
omit [DecidableEq I] [Fintype V]

theorem val_le (M : Table I V E) {R L : Finset V} (s : R ⊆ L) (x : E) :
    val M R x ≤ val M L x :=
  sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => Complex.normSq_nonneg _)

theorem val_nn (M : Table I V E) (R : Finset V) (x : E) : 0 ≤ val M R x :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem val_smul (M : Table I V E) (R : Finset V) (a : ℂ) (x : E) :
    val M R (a • x) = ‖a‖^2 * val M R x := by
  simp [val,map_smul,mul_pow,Complex.normSq_eq_norm_sq,mul_sum]

theorem quad (M : Table I V E) (R : Finset V) (x y : E) :
    val M R (y+x) ≤ 2*val M R y + 2*val M R x := by
  unfold val
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [map_add,Complex.normSq_eq_norm_sq]
  nlinarith [norm_add_le (M.row i y) (M.row i x),norm_nonneg (M.row i y+M.row i x),
    sq_nonneg (‖M.row i y‖ - ‖M.row i x‖)]

theorem variation (M : Table I V E) (R : Finset V) (x y : E) (a : ℂ) :
    |val M R (y+a • x) - ‖a‖^2 * val M R x| ≤
      100000001 * val M R y + ‖a‖^2 * val M R x / 100000000 := by
  rw [← val_smul]
  unfold val
  rw [← sum_sub_distrib,mul_sum,sum_div,← sum_add_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  simp only [map_add,Complex.normSq_eq_norm_sq]
  generalize M.row i y = b
  generalize M.row i (a • x) = c
  have l := norm_add_le b c
  have u : ‖c‖ - ‖b‖ ≤ ‖b+c‖ := by simpa [add_comm] using norm_sub_norm_le c (-b)
  rw [abs_le]
  constructor <;> nlinarith [norm_nonneg (b+c),norm_nonneg b,norm_nonneg c,
    sq_nonneg (100000000*‖b‖-‖c‖),mul_nonneg (norm_nonneg b) (norm_nonneg c)]

end

theorem cancel_row (one : (M.bucket T A).card ≤ 1)
    (hx : 0 < M.mass T A x) (y : E) :
    ∃ a : ℂ, M.mass T A (y+a • x) = 0 ∧ M.mass T A y = ‖a‖^2*M.mass T A x := by
  have h : (M.bucket T A).Nonempty := by
    by_contra! h
    simp [mass,h] at hx
  obtain ⟨i,r⟩ := card_eq_one.mp (one.antisymm (card_pos.mpr h))
  simp only [mass,r,sum_singleton] at hx ⊢
  have h₀ : M.row i x ≠ 0 := by intro l; simp [l] at hx
  let a := -M.row i y / M.row i x
  have eq : a * M.row i x = -M.row i y := div_mul_cancel₀ _ h₀
  refine ⟨a,by simp [map_add,map_smul,eq],?_⟩
  have := congrArg Complex.normSq eq
  rw [Complex.normSq_neg,Complex.normSq_mul,Complex.normSq_eq_norm_sq a] at this
  exact this.symm
end Conditioning
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
