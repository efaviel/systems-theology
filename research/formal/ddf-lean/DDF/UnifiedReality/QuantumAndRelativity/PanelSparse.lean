module
public import DDF.UnifiedReality.QuantumAndRelativity.PanelBalanced

/-!
# Conditioning from small panels

Sharp energy bounds for signed responses on six and seven supported words.
The two-bit estimates do not depend on the number of readers.
A split into groups of three and four controls the seven-word case.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset Module
open scoped InnerProductSpace
noncomputable section
open scoped Classical
open Table

namespace SelfTest
variable {I : Type} [DecidableEq I] {S : Finset (Finset I)}
  {k : ℕ} {f : Finset I → ℝ} {h : ℝ}

def Bounded (S : Finset (Finset I)) (k : ℕ) (f : Finset I → ℝ) (h : ℝ) : Prop :=
  ∀ T : Finset I, T.card ≤ k → ∀ A ⊆ T, |∑ w ∈ S with w ∩ T = A, f w| ≤ h

def part (S : Finset (Finset I)) (T w : Finset I) :=
  S.filter fun v => v ∩ T = w ∩ T

theorem smaller (S : Finset (Finset I)) (w : Finset I) (k : ℕ) :
    ∃ T : Finset I, T.card ≤ k ∧ (part S T w).card ≤ max 1 (S.card-k) := by
  induction k with
  | zero => exact ⟨∅,by simp,by simp [part]⟩
  | succ k ih =>
    obtain ⟨T,c,p⟩ := ih
    by_cases j : 1 < (part S T w).card
    · obtain ⟨v,hv,ne⟩ := exists_mem_ne j w
      obtain ⟨i,hi⟩ := Conditioning.discord ne
      refine ⟨insert i T,(card_insert_le ..).trans (Nat.add_le_add_right c _),?_⟩
      have s : part S (insert i T) w ⊆ part S T w := by
        intro u hu
        exact mem_filter.mpr ⟨(mem_filter.mp hu).1,
          Conditioning.project (subset_insert ..) (mem_filter.mp hu).2⟩
      have l : v ∉ part S (insert i T) w := by
        intro h
        apply hi
        simpa using Finset.ext_iff.mp (mem_filter.mp h).2 i
      have := card_lt_card ((ssubset_iff_of_subset s).mpr ⟨v,hv,l⟩)
      omega
    exact ⟨T,by omega,by omega⟩

theorem restricted (b : Bounded S (k+1) f h) (i : I) (w : Finset I) :
    Bounded (part S {i} w) k f h := by
  intro T c A a
  by_cases e : i ∈ T
  · by_cases l : A ∩ {i} = w ∩ {i}
    · have r : (part S {i} w).filter (fun u => u ∩ T = A) = S.filter (fun u => u ∩ T = A) := by
        ext u
        simp only [mem_filter,part]
        refine ⟨fun v => ⟨v.1.1,v.2⟩,fun v => ⟨⟨v.1,?_⟩,v.2⟩⟩
        rw [← l,← v.2,inter_assoc,inter_eq_right.mpr (singleton_subset_iff.mpr e)]
      rw [r]
      exact b T (by omega) A a
    · have r : (part S {i} w).filter (fun u => u ∩ T = A) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨v,g⟩ := mem_filter.mp hu
        apply l
        rw [← g,inter_assoc,inter_eq_right.mpr (singleton_subset_iff.mpr e)]
        exact (mem_filter.mp v).2
      rw [r,sum_empty,abs_zero]
      exact (abs_nonneg _).trans (b ∅ (by simp) ∅ Subset.rfl)
  let B := A ∪ (w ∩ {i})
  have sub : B ⊆ insert i T := union_subset (a.trans (subset_insert ..))
    (inter_subset_right.trans (singleton_subset_iff.mpr (mem_insert_self ..)))
  have p : B ∩ {i} = w ∩ {i} := by
    ext v
    by_cases g : v = i
    · subst v; simp [B,notMem_mono a e]
    simp [B,g]
  have q : B ∩ T = A := by
    ext v
    by_cases g : v = i
    · subst v; simp [B,e,notMem_mono a e]
    simp only [B,mem_inter,mem_union,mem_singleton]
    exact ⟨fun r => r.1.resolve_right (fun j => g j.2),fun r => ⟨Or.inl r,a r⟩⟩
  have r : (part S {i} w).filter (fun u => u ∩ T = A) = S.filter (fun u => u ∩ insert i T = B) := by
    ext u
    simp only [part,mem_filter]
    constructor
    · rintro ⟨⟨m,g⟩,s⟩
      refine ⟨m,?_⟩
      rw [show insert i T = T ∪ {i} by simp,inter_union_distrib_left,s,g]
    rintro ⟨m,g⟩
    refine ⟨⟨m,?_⟩,?_⟩
    · rw [← p,← g,inter_assoc,inter_eq_right.mpr (singleton_subset_iff.mpr (mem_insert_self ..))]
    · rw [← q,← g,inter_assoc,inter_eq_right.mpr (subset_insert ..)]
  rw [r]
  exact b _ ((card_insert_le ..).trans (Nat.add_le_add_right c _)) _ sub

theorem tiny (b : Bounded S k f h) (w : Finset I) (hw : w ∈ S)
    (c : S.card ≤ k+1) : |f w| ≤ h := by
  obtain ⟨T,t,r⟩ := smaller S w k
  have e : part S T w = {w} := by
    have wm : w ∈ part S T w := mem_filter.mpr ⟨hw,rfl⟩
    ext v
    rw [mem_singleton]
    exact ⟨fun hv => card_le_one.mp (by omega : (part S T w).card ≤ 1) v hv w wm,
      fun eq => eq.symm ▸ wm⟩
  have l : |∑ v ∈ part S T w, f v| ≤ h := b T t _ inter_subset_right
  rwa [e,sum_singleton] at l

theorem lone (b : Bounded S k f h) (h0 : 0 ≤ h) (w : Finset I) (hw : w ∈ S)
    (one : ∀ u ∈ S, u ≠ w → |f u| ≤ h) {m : ℕ}
    (p : 1 ≤ m) (c : S.card ≤ k+m) :
    ∑ u ∈ S, (f u)^2 ≤ ((m:ℝ)^2+(S.card-1:ℕ))*h^2 := by
  obtain ⟨T,t,r⟩ := smaller S w k
  have wm : w ∈ part S T w := mem_filter.mpr ⟨hw,rfl⟩
  have a : |∑ u ∈ part S T w, f u| ≤ h := b T t _ inter_subset_right
  have l : |∑ u ∈ (part S T w).erase w, f u| ≤ ((m:ℝ)-1)*h := by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_card_nsmul ((part S T w).erase w) (fun u => |f u|) h (fun u hu => one u
      (mem_filter.mp (mem_erase.mp hu).2).1 (mem_erase.mp hu).1)).trans
    rw [nsmul_eq_mul,card_erase_of_mem wm]
    exact mul_le_mul_of_nonneg_right (by
      have q : (((part S T w).card-1:ℕ):ℝ) ≤ ((m-1:ℕ):ℝ) :=
        by exact_mod_cast (show (part S T w).card-1 ≤ m-1 by omega)
      rwa [Nat.cast_sub p,Nat.cast_one] at q) h0
  have z : |f w| ≤ (m:ℝ)*h := by
    rw [abs_le] at a l ⊢
    constructor <;> linarith only [a,l,sum_erase_add (part S T w) f wm]
  have i := pow_le_pow_left₀ (abs_nonneg _) z 2
  rw [sq_abs,mul_pow] at i
  have g := sum_le_card_nsmul (S.erase w) (fun x => (f x)^2) (h^2) (fun x hx => by
    have u := one x (mem_erase.mp hx).2 (mem_erase.mp hx).1
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) u 2)
  rw [nsmul_eq_mul,card_erase_of_mem hw] at g
  rw [← sum_erase_add _ _ hw]
  linarith

theorem sides {u v : Finset I} (ne : u ≠ v) :
    ∃ i, Disjoint (part S {i} u) (part S {i} v) ∧ part S {i} u ∪ part S {i} v = S := by
  obtain ⟨i,d⟩ := Conditioning.discord ne
  have key (a b : Finset I) : a ∩ {i} = b ∩ {i} ↔ (i ∈ a ↔ i ∈ b) := by
    constructor
    · intro e; simpa using Finset.ext_iff.mp e i
    · intro h; ext x; by_cases r : x = i
      · subst x; simp [h]
      simp [r]
  refine ⟨i,disjoint_left.mpr ?_,?_⟩
  · intro x ha hb
    exact d (((key x u).mp (mem_filter.mp ha).2).symm.trans ((key x v).mp (mem_filter.mp hb).2))
  ext x
  simp only [part,mem_union,mem_filter,key]
  tauto

theorem single (b : Bounded S 1 f h) (h0 : 0 ≤ h) (c : S.card ≤ 3) :
    ∑ u ∈ S, (f u)^2 ≤ 6*h^2 := by
  by_cases j : ∃ w ∈ S, h < |f w|
  · obtain ⟨w,hw,e⟩ := j
    have one (u) (hu : u ∈ S) (ne : u ≠ w) : |f u| ≤ h := by
      obtain ⟨i,d,s⟩ := sides (S:=S) ne
      have k := card_union_of_disjoint d
      rw [s] at k
      have a : 1 < (part S {i} w).card := by
        by_contra! l
        exact e.not_ge (tiny (restricted (k:=0) b i w) _ (mem_filter.mpr ⟨hw,rfl⟩) l)
      exact tiny (restricted (k:=0) b i u) _ (mem_filter.mpr ⟨hu,rfl⟩) (by omega)
    apply (lone b h0 w hw one (m:=2) (by decide) c).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have a : ((S.card-1:ℕ):ℝ) ≤ 2 := by exact_mod_cast (show S.card-1 ≤ 2 by omega)
    push_cast
    linarith
  push Not at j
  apply (sum_le_card_nsmul _ _ (h^2) (fun x hx => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (j x hx) 2)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.card ≤ 6 by omega)) (sq_nonneg _)

theorem six (b : Bounded S 2 f h) (h0 : 0 ≤ h) (c : S.card ≤ 6) :
    ∑ u ∈ S, (f u)^2 ≤ 21*h^2 := by
  by_cases j : ∃ w ∈ S, h < |f w|
  · obtain ⟨w,hw,e⟩ := j
    by_cases t : ∀ u ∈ S, u ≠ w → |f u| ≤ h
    · apply (lone b h0 w hw t (m:=4) (by decide) c).trans
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have a : ((S.card-1:ℕ):ℝ) ≤ 5 := by exact_mod_cast (show S.card-1 ≤ 5 by omega)
      push_cast
      linarith
    push Not at t
    obtain ⟨u,hu,ne,l⟩ := t
    obtain ⟨i,d,s⟩ := sides (S:=S) ne
    have k := card_union_of_disjoint d
    rw [s] at k
    have a : 2 < (part S {i} w).card := by
      by_contra! r
      exact e.not_ge (tiny (restricted (k:=1) b i w) _ (mem_filter.mpr ⟨hw,rfl⟩) r)
    have z : 2 < (part S {i} u).card := by
      by_contra! r
      exact l.not_ge (tiny (restricted (k:=1) b i u) _ (mem_filter.mpr ⟨hu,rfl⟩) r)
    conv_lhs => rw [← s,sum_union d]
    linarith [single (restricted (k:=1) b i w) h0 (by omega),
      single (restricted (k:=1) b i u) h0 (by omega),sq_nonneg h]
  push Not at j
  apply (sum_le_card_nsmul _ _ (h^2) (fun x hx => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (j x hx) 2)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.card ≤ 21 by omega)) (sq_nonneg _)

/-- A one-bit bound on three words controls even sums on arbitrary subsets. -/
theorem three_subset (b : Bounded S 1 f h) (h0 : 0 ≤ h) (c : S.card ≤ 3)
    (U : Finset (Finset I)) (sub : U ⊆ S) : |∑ u ∈ U, f u| ≤ 2*h := by
  have tot : |∑ u ∈ S, f u| ≤ h := by
    simpa using b ∅ (by simp) ∅ Subset.rfl
  have small (V : Finset (Finset I)) (e : V.card ≤ 1) (g : ∀ v ∈ V, |f v| ≤ h) :
      |∑ v ∈ V, f v| ≤ h := by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_card_nsmul _ _ _ g).trans
    rw [nsmul_eq_mul]
    simpa using mul_le_mul_of_nonneg_right (show (V.card:ℝ) ≤ 1 by exact_mod_cast e) h0
  by_cases all : U = S
  · rw [all]; linarith
  have cn := card_lt_card ((ssubset_iff_of_subset sub).mpr (by
    by_contra! bad
    exact all (Subset.antisymm sub bad)))
  by_cases big : ∃ w ∈ U, h < |f w|
  · obtain ⟨w,hw,e⟩ := big
    have other (v) (hv : v ∈ S) (ne : v ≠ w) : |f v| ≤ h := by
      obtain ⟨i,d,s⟩ := sides (S:=S) ne
      have k := card_union_of_disjoint d
      rw [s] at k
      have a : 1 < (part S {i} w).card := by
        by_contra! l
        exact e.not_ge (tiny (restricted (k:=0) b i w) _ (mem_filter.mpr ⟨sub hw,rfl⟩) l)
      exact tiny (restricted (k:=0) b i v) _ (mem_filter.mpr ⟨hv,rfl⟩) (by omega)
    by_cases n : 2 ≤ U.card
    · have a := small (S \ U) (by rw [card_sdiff_of_subset sub]; omega) (fun v hv =>
        other v (mem_sdiff.mp hv).1 (fun eq => (mem_sdiff.mp hv).2 (eq.symm ▸ hw)))
      have z : (∑ v ∈ S \ U, f v) + ∑ v ∈ U, f v = ∑ v ∈ S, f v := sum_sdiff sub
      rw [abs_le] at a tot ⊢
      constructor <;> linarith only [a,tot,z]
    have eq : U = {w} := by
      ext v
      rw [mem_singleton]
      exact ⟨fun hv => card_le_one.mp (by omega : U.card ≤ 1) v hv w hw,fun g => g.symm ▸ hw⟩
    obtain ⟨T,t,r⟩ := smaller S w 1
    have wm : w ∈ part S T w := mem_filter.mpr ⟨sub hw,rfl⟩
    have l : |∑ u ∈ part S T w, f u| ≤ h := b T t _ inter_subset_right
    have a := small ((part S T w).erase w) (by rw [card_erase_of_mem wm]; omega)
      (fun v hv => other v (mem_filter.mp (mem_erase.mp hv).2).1 (mem_erase.mp hv).1)
    rw [eq,sum_singleton]
    rw [abs_le] at a l ⊢
    constructor <;> linarith only [a,l,sum_erase_add (part S T w) f wm]
  push Not at big
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_card_nsmul _ _ _ big).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show U.card ≤ 2 by omega)) h0

/-- Two different large words force a 4+3 split. At most one can exceed 2h. -/
theorem seven (b : Bounded S 2 f h) (h0 : 0 ≤ h) (c : S.card ≤ 7) :
    ∑ u ∈ S, (f u)^2 ≤ 31*h^2 := by
  have side (w) (hw : w ∈ S) (e : 2*h < |f w|) (i : I) :
      3 < (part S {i} w).card := by
    by_contra! l
    have p : {w} ⊆ part S {i} w := singleton_subset_iff.mpr (mem_filter.mpr ⟨hw,rfl⟩)
    exact e.not_ge (by simpa using three_subset (restricted (k:=1) b i w) h0 l _ p)
  have sq (V : Finset (Finset I)) (g : ∀ v ∈ V, |f v| ≤ 2*h) :
      ∑ v ∈ V, (f v)^2 ≤ (V.card:ℝ)*(2*h)^2 := by
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul V (fun v => (f v)^2)
      ((2*h)^2) (fun v hv => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (g v hv) 2)
  by_cases j : ∃ w ∈ S, 2*h < |f w|
  case neg =>
    push Not at j
    have r : (S.card:ℝ) ≤ 7 := by exact_mod_cast c
    nlinarith only [sq S j,mul_le_mul_of_nonneg_right r (sq_nonneg (2*h)),sq_nonneg h]
  obtain ⟨w,hw,e⟩ := j
  by_cases t : ∀ u ∈ S, u ≠ w → |f u| ≤ h
  · apply (lone b h0 w hw t (m:=5) (by decide) c).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have a : ((S.card-1:ℕ):ℝ) ≤ 6 := by exact_mod_cast (show S.card-1 ≤ 6 by omega)
    push_cast
    linarith
  push Not at t
  obtain ⟨u,hu,ne,l⟩ := t
  obtain ⟨i,d,s⟩ := sides (S:=S) ne
  have k := card_union_of_disjoint d
  rw [s] at k
  have a := side w hw e i
  have z : 2 < (part S {i} u).card := by
    by_contra! r
    exact l.not_ge (tiny (restricted (k:=1) b i u) _ (mem_filter.mpr ⟨hu,rfl⟩) r)
  let A := part S {i} w
  let B := part S {i} u
  have wa : w ∈ A := mem_filter.mpr ⟨hw,rfl⟩
  have ac : A.card ≤ 4 := by unfold A; omega
  have bc : B.card ≤ 3 := by unfold B; omega
  have ba : Bounded A 1 f h := restricted b i w
  have bb : Bounded B 1 f h := restricted b i u
  have bound : ∑ v ∈ A, (f v)^2 ≤ 25*h^2 := by
    by_cases o : ∀ v ∈ A, v ≠ w → |f v| ≤ h
    · apply (lone ba h0 w wa o (m:=3) (by decide) ac).trans
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have a' : ((A.card-1:ℕ):ℝ) ≤ 3 := by exact_mod_cast (show A.card-1 ≤ 3 by omega)
      push_cast
      linarith
    push Not at o
    obtain ⟨v,hv,dv,lv⟩ := o
    obtain ⟨k',d',s'⟩ := sides (S:=A) dv
    have r := card_union_of_disjoint d'
    rw [s'] at r
    have jv : 1 < (part A {k'} v).card := by
      by_contra! r'
      exact lv.not_ge (tiny (restricted (k:=0) ba k' v) _ (mem_filter.mpr ⟨hv,rfl⟩) r')
    have aa : Bounded A 2 f (3*h) := by
      intro T t C cnt
      have g := b T t C cnt
      rw [← s,filter_union,sum_union (d.mono (filter_subset ..) (filter_subset ..))] at g
      have m := three_subset bb h0 bc _ (filter_subset (fun v => v ∩ T = C) B)
      change |(∑ v ∈ B with v ∩ T = C, f v) + ∑ v ∈ A with v ∩ T = C, f v| ≤ h at g
      rw [abs_le] at g m ⊢
      constructor <;> linarith only [g,m]
    have wh := tiny (restricted (k:=1) aa k' w) w (mem_filter.mpr ⟨wa,rfl⟩) (by omega)
    have tail := sq (A.erase w) (by
      intro v hv'
      by_contra! l'
      obtain ⟨j',dd,ss⟩ := sides (S:=S) (mem_erase.mp hv').1
      have card := card_union_of_disjoint dd
      rw [ss] at card
      have av := side v (mem_filter.mp (mem_erase.mp hv').2).1 l' j'
      have aw := side w hw e j'
      omega)
    have n : ((A.erase w).card:ℝ) ≤ 3 := by
      exact_mod_cast (show (A.erase w).card ≤ 3 by rw [card_erase_of_mem wa]; omega)
    have wh' := pow_le_pow_left₀ (abs_nonneg _) wh 2
    rw [sq_abs] at wh'
    rw [← sum_erase_add _ _ wa]
    nlinarith only [tail,wh',mul_le_mul_of_nonneg_right n (sq_nonneg (2*h)),sq_nonneg h]
  conv_lhs => rw [← s,sum_union d]
  linarith only [bound,single bb h0 bc]

theorem cell_sq {s : ℕ} (c : S.card ≤ s) (T A : Finset I) (f : Finset I → ℝ) :
    (∑ u ∈ S with u ∩ T = A, f u)^2 ≤ (s:ℝ)*∑ u ∈ S, (f u)^2 := by
  let R := S.filter (fun u => u ∩ T = A)
  have sub : R ⊆ S := filter_subset ..
  have p := sum_mul_sq_le_sq_mul_sq R (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at p
  exact p.trans (mul_le_mul (by exact_mod_cast (card_le_card sub).trans c)
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _))
    (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
end SelfTest
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
