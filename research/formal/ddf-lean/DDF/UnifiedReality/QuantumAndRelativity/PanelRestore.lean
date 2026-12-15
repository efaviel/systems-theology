module
public import DDF.UnifiedReality.QuantumAndRelativity.PanelTriple

/-!
# From six readers to the whole output law

Choose at most five bits identifying the supported labels and group all
other bits by their columns. The conditioning cost is paid only a bounded
number of times, while each duplicate bit costs at most the pair error.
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

section
omit [DecidableEq I] [Fintype V]

theorem union_bound (M : Table I V E) (L R : Finset V) (x : E) :
    val M (L ∪ R) x ≤ val M L x + val M R x := by
  have u : val M (L ∪ R) x + val M (L ∩ R) x = val M L x + val M R x := by
    unfold val; exact sum_union_inter
  have n := val_nn M (L ∩ R) x
  unfold val at *
  linarith

theorem many_bound (M : Table I V E) (L : Finset I) (f : I → Finset V) (x : E)
    (b : ℝ) (h : ∀ i, val M (f i) x ≤ b) :
    val M (L.biUnion f) x ≤ L.card*b := by
  induction L using Finset.induction_on with
  | empty => simp [val]
  | @insert i L hi ih =>
    rw [biUnion_insert,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact (union_bound M _ _ x).trans (by linarith [h i])

end

def wrong (N : Table I W E) (w J : Finset I) (i : I) :=
  (N.bucket J (w ∩ J)).filter fun v => ¬(i ∈ N.label v ↔ i ∈ w)

theorem rare {J w : Finset I} {i : I} {j : ℕ} (g : Ends M N j d) (hd : 0 ≤ d)
    (c : J.card < j) (fixes : ∀ v ∈ M.bucket J (w ∩ J), i ∈ M.label v ↔ i ∈ w) (x : E) :
    val N (wrong N w J i) x ≤ d*‖x‖^2 := by
  by_cases h : (wrong N w J i).Nonempty
  · obtain ⟨a,ha⟩ := h
    obtain ⟨m,ne⟩ := mem_filter.mp ha
    let B := N.label a ∩ insert i J
    have p : B ∩ J = w ∩ J := by
      unfold B; rw [inter_assoc,inter_eq_right.mpr (subset_insert ..)]
      exact (mem_filter.mp m).2
    have e : M.bucket (insert i J) B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have b : i ∈ M.label v ↔ i ∈ N.label a := by
        have r : M.label v ∩ insert i J = N.label a ∩ insert i J := (mem_filter.mp hv).2
        simpa using (show i ∈ M.label v ∩ insert i J ↔ i ∈ N.label a ∩ insert i J by rw [r])
      exact ne (b.symm.trans (fixes v (refine_bucket M (subset_insert ..) p hv)))
    have s : wrong N w J i ⊆ N.bucket (insert i J) B := by
      intro v hv
      obtain ⟨b,l⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have q : N.label v ∩ J = N.label a ∩ J := (mem_filter.mp b).2.trans (mem_filter.mp m).2.symm
      ext k
      by_cases ik : k = i
      · subst k; simp [B]; tauto
      · simpa [B,ik] using (show k ∈ N.label v ∩ J ↔ k ∈ N.label a ∩ J by rw [q])
    have z := (abs_le.mp (g (insert i J) (by have := card_insert_le i J; omega)
      B inter_subset_right x)).1
    rw [gap,mass,e,sum_empty] at z
    exact (val_le N s x).trans (show N.mass (insert i J) B x ≤ _ by linarith)
  · rw [not_nonempty_iff_eq_empty.mp h,val,sum_empty]
    positivity

variable [Fintype I]

theorem restore [Nonempty I] (few : Fintype.card V ≤ 6)
    (pairs : Ends M N 2 d) (hd : 0 ≤ d) (g : Ends M N 6 H) (hp : 0 ≤ H)
    {w : Finset I} (hw : w ∈ univ.image M.label) (x : E) :
    |M.gap N univ w x| ≤ (65*H+Fintype.card I*d)*‖x‖^2 := by
  obtain ⟨J,c,inj⟩ := separate (univ.image M.label)
  have cj : J.card < 6 := by
    have k := card_image_le (s:=(univ : Finset V)) (f:=M.label)
    rw [card_univ] at k
    omega
  have exactJ (v : V) (hv : v ∈ M.bucket J (w ∩ J)) :
      M.label v = w := inj (mem_image_of_mem M.label (mem_univ v)) hw (mem_filter.mp hv).2
  have e : M.bucket J (w ∩ J) = M.bucket univ w := by
    apply Subset.antisymm _ (refine_bucket M (subset_univ _) rfl)
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,by rw [exactJ v hv,inter_univ]⟩
  let col (i : I) := univ.filter (fun v => i ∈ M.label v)
  let r : I → I := Function.invFun col ∘ col
  have same (i : I) (v : V) : i ∈ M.label v ↔ r i ∈ M.label v := by
    have p : col (r i) = col i := Function.invFun_eq (f:=col) ⟨i,rfl⟩
    have z : v ∈ col i ↔ v ∈ col (r i) := by rw [p]
    simpa [col] using z
  let R := univ.image r
  have rc : R.card ≤ 64 := by
    have b : R ⊆ univ.image (Function.invFun col) := by
      intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact mem_image_of_mem _ (mem_univ (col i))
    apply ((card_le_card b).trans card_image_le).trans
    rw [card_univ,Fintype.card_finset]
    exact Nat.pow_le_pow_right (by decide) few
  let f := wrong N w J
  let k (i : I) := wrong N w {r i} i
  have a : val N (R.biUnion f) x ≤ 64*(H*‖x‖^2) := by
    apply (many_bound N R f x (H*‖x‖^2) (fun i =>
      rare g hp cj (fun v hv => by rw [exactJ v hv]) x)).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast rc) (by positivity)
  have b : val N (univ.biUnion k) x ≤ (Fintype.card I:ℝ)*(d*‖x‖^2) := by
    rw [← card_univ]
    apply many_bound
    intro i
    apply rare pairs hd (by simp)
    intro v hv
    have u := (mem_filter.mp hv).2
    have q : r i ∈ M.label v ↔ r i ∈ w := by
      simpa using (show r i ∈ M.label v ∩ {r i} ↔ r i ∈ w ∩ {r i} by rw [u])
    obtain ⟨t,_,et⟩ := mem_image.mp hw
    rw [← et] at q ⊢
    exact (same i v).trans (q.trans (same i t).symm)
  have cover : N.bucket J (w ∩ J) ⊆ N.bucket univ w ∪ (R.biUnion f ∪ univ.biUnion k) := by
    intro v hv
    by_cases eq : N.label v = w
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by simp [eq]⟩)
    obtain ⟨i,h⟩ := discord eq
    apply mem_union_right
    by_cases t : r i ∈ N.label v ↔ r i ∈ w
    · refine mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,h⟩⟩)
      ext j
      by_cases e : j = r i <;> simp [e,t]
    exact mem_union_left _ (mem_biUnion.mpr ⟨r i,mem_image_of_mem _ (mem_univ i),
      mem_filter.mpr ⟨hv,t⟩⟩)
  have z : N.mass J (w ∩ J) x ≤ N.mass univ w x + (64*(H*‖x‖^2) +
      Fintype.card I*(d*‖x‖^2)) :=
    (val_le N cover x).trans ((union_bound N _ _ x).trans (add_le_add le_rfl
      ((union_bound N _ _ x).trans (add_le_add a b))))
  have a₁ : N.mass univ w x ≤ N.mass J (w ∩ J) x :=
    val_le N (refine_bucket N (subset_univ _) rfl) x
  have l := abs_le.mp (g J cj.le (w ∩ J) inter_subset_right x)
  have u : M.mass J (w ∩ J) x = M.mass univ w x := by rw [mass,e]; rfl
  rw [gap,u] at l
  rw [gap,abs_le]
  constructor <;> linarith [show 0 ≤ H*‖x‖^2 by positivity,
    show 0 ≤ (Fintype.card I:ℝ)*(d*‖x‖^2) by positivity]

theorem supported_loss {K : Type} [Fintype K] (t : Probe.Test M N K) (hd : 0 ≤ d)
    (few : Fintype.card V ≤ 6)
    (bound : ∀ w ∈ univ.image M.label, ∀ x, |M.gap N univ w x| ≤ d*‖x‖^2) :
    Probe.loss t ≤ 6*d := by
  let f (w : Finset I) (j : K) := M.gap N univ w (t.input w j)
  let g (w : Finset I) := (∑ j, |f w j|) + ∑ j, f w j
  have e : ∑ w, ∑ j, f w j = 0 := by simp only [f,gap,sum_sub_distrib,t.left,t.right,sub_self]
  have z : ∑ w, g w = ∑ w ∈ univ.image M.label, g w := by
    symm
    apply sum_subset (subset_univ _)
    intro w _ hw
    have empty : M.bucket univ w = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have eq := (mem_filter.mp hv).2
      rw [inter_univ] at eq
      exact hw (mem_image.mpr ⟨v,mem_univ _,eq⟩)
    unfold g
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro j _
    have l : f w j ≤ 0 := by
      unfold f gap
      rw [mass,empty,sum_empty]
      exact sub_nonpos.mpr (N.nonneg ..)
    rw [abs_of_nonpos l,neg_add_cancel]
  have u : ∑ w ∈ univ.image M.label, g w ≤ 6*(2*d) := by
    have h (w) (hw : w ∈ univ.image M.label) : g w ≤ 2*d := by
      have l : ∑ j, |f w j| ≤ d := by
        apply (sum_le_sum (s:=univ) (fun j _ => bound w hw (t.input w j))).trans
        rw [← mul_sum]
        exact mul_le_of_le_one_right hd (t.unit w)
      unfold g
      linarith [sum_le_sum (s:=univ) (fun j _ => le_abs_self (f w j))]
    apply (sum_le_sum h).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (card_image_le.trans ((card_univ (α:=V)).le.trans few))) (by positivity)
  rw [← z] at u
  unfold g at u
  rw [sum_add_distrib,e] at u
  unfold Probe.loss
  unfold f at u
  linarith
end Conditioning
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
