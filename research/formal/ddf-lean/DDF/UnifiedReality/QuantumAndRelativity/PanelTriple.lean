module
public import DDF.UnifiedReality.QuantumAndRelativity.PanelOrdinary

/-!
# Conditioning of all triples from pairs

The spread parameter belongs to full outcomes. No individual projected
triple needs to be informationally complete.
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

variable {P : Finset (Finset I)} {w : Finset I}

theorem locate [FiniteDimensional ℂ E] (dim : finrank ℂ E = 2) (few : Fintype.card V ≤ 6)
    (hd : 0 ≤ d) (hp : 10000000000*d < H) (pairs : Ends M N 2 d) (g : Ends M N 3 H)
    (ct : T.card = 3) (at₁ : A ⊆ T) (nx : ‖x‖ = 1) (bad : H/2 < |M.gap N T A x|) :
    ∃ w P y, Peak M N T w P x y H d := by
  obtain ⟨w,hw,empty⟩ := vacant M (T:=T) (u:=T.powerset) Subset.rfl
    (by rw [card_powerset,ct]; omega)
  have wt := mem_powerset.mp hw
  have e (v : E) : M.gap N T w v = -N.mass T w v := by simp [gap,mass,empty]
  have prox (z : Finset I) (s : z ⊆ T) (v : E) :
      |M.gap N T z v - sign z*M.gap N T ∅ v| ≤ 3*(d*‖v‖^2) := by
    apply (alternate (j:=2) pairs ct v s).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card s).trans ct.le)
      (by positivity)
  have cmp (z : Finset I) (s : z ⊆ T) (v : E) :
      |M.gap N T z v| ≤ N.mass T w v + 6*(d*‖v‖^2) := by
    have j := abs_le.mp (prox z s v)
    have k := abs_le.mp (prox w wt v)
    rw [e] at k
    rw [abs_le]
    rcases sign_cases z with f|f <;> rcases sign_cases w with r|r <;>
      rw [f] at j <;> rw [r] at k <;> constructor <;>
      linarith only [j,k,N.nonneg T w v]
  have high : H/4 ≤ N.mass T w x := by
    have u := cmp A at₁ x
    rw [nx] at u
    linarith
  let P := half T (-sign w)
  have ps : P ⊆ T.powerset := filter_subset ..
  have cp : P.card = 4 := halves (j:=2)
    (by rcases sign_cases w with s|s <;> simp [s]) ct
  have plus (z : Finset I) (hz : z ∈ P) (v : E) :
      |M.gap N T z v - N.mass T w v| ≤ 6*(d*‖v‖^2) := by
    have j := abs_le.mp (prox z (mem_powerset.mp (ps hz)) v)
    have k := abs_le.mp (prox w wt v)
    rw [(mem_filter.mp hz).2] at j
    rw [e] at k
    rw [abs_le]
    constructor <;> linarith only [j,k]
  have occ (z : Finset I) (hz : z ∈ P) : (M.bucket T z).Nonempty := by
    by_contra! h
    have k := (abs_le.mp (plus z hz x)).1
    rw [gap,mass,h,sum_empty,nx] at k
    linarith [N.nonneg T z x]
  have c := (count few ps cp occ).1
  obtain ⟨z,hz,a⟩ := not_subset.mp (show ¬P ⊆ extra M T P by
    intro t; have := card_le_card t; omega)
  have one : (M.bucket T z).card = 1 := by
    have := card_pos.mpr (occ z hz)
    by_contra neq
    exact a (mem_filter.mpr ⟨ps hz,by rw [ite_eq_left hz]; omega⟩)
  obtain ⟨i,iz⟩ := card_eq_one.mp one
  obtain ⟨v,hv,vn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=M.row i) (by simp [dim]))
  let y := (‖v‖:ℂ)⁻¹ • v
  have ny : ‖y‖ = 1 := norm_smul_inv_norm (𝕜:=ℂ) vn
  have zy : M.mass T z y = 0 := by
    simp [mass,iz,y,LinearMap.mem_ker.mp hv]
  have low : N.mass T w y ≤ 6*d := by
    have u := (abs_le.mp (plus z hz y)).1
    rw [gap,zy,ny] at u
    linarith [N.nonneg T z y]
  have hn : 0 ≤ H := by linarith
  have b₄ := grow hn g (by omega)
  have b₅ := grow (by positivity) b₄ (by omega)
  norm_num at b₅
  rw [← mul_assoc] at b₅
  norm_num at b₅
  refine ⟨w,P,y,hd,hp,nx,ny,ct,ps,cp,few,pairs,b₅,high,low,?_,plus,?_⟩
  · have l := (abs_le.mp (g T ct.le w wt x)).1
    rw [e,nx] at l
    linarith
  · intro b s
    have l := cmp b s y
    rw [ny] at l
    linarith

theorem substantial (p : Peak M N T w P x y H d) (z : Finset I) (hz : z ∈ P)
    (st : T ⊆ S) (cs : S.card ≤ 5) :
    ∃ B ∈ children S T z, H/300 ≤ M.gap N S B x := by
  by_contra! h
  have hp : 0 < H := by linarith [p.large,p.nn]
  have f := sum_le_sum (s:=children S T z) (fun B hb => (h B hb).le)
  rw [divide_gap st,sum_const,nsmul_eq_mul] at f
  have b : ((children S T z).card:ℝ) ≤ 32 := by exact_mod_cast few_children cs T z
  linarith [mul_le_mul_of_nonneg_right b hp.le,top p hz]

theorem localize (p : Peak M N T w P x y H d)
    {U : Finset I} (cu : U.card ≤ 2) (us : U ⊆ S) (st : T ⊆ S) (cs : S.card ≤ 5)
    (bs : B ⊆ S) (rest : ∀ F ∈ children S U (B ∩ U), F ≠ B → F ∩ T ∉ extra M T P)
    (high : H/300 ≤ M.gap N S B x) (one : (M.bucket S B).card ≤ 1) :
    M.mass S B y*H ≤ 100000000000000000000*d*M.mass S B x := by
  have hd := p.nn
  have hp := p.large
  have m : 0 < M.mass S B x := by
    rw [gap] at high
    linarith [N.nonneg S B x]
  obtain ⟨a,ca,ay⟩ := cancel_row one m y
  let C := children S U (B ∩ U)
  have bc : B ∈ C := mem_filter.mpr ⟨mem_powerset.mpr bs,rfl⟩
  let f := fun F => diff (M.gap N S F) x y a
  have u : f B + ∑ F ∈ C.erase B, f F = diff (M.gap N U (B ∩ U)) x y a := by
    rw [add_sum_erase _ _ bc]
    simp only [f,diff,C,sum_sub_distrib,← mul_sum,divide_gap us]
  have v : (∑ F ∈ C.erase B, f F) ≤ 32*(1000000000000000*d+‖a‖^2*H/100000) := by
    apply (sum_le_sum (s:=C.erase B) (fun F h => (le_abs_self (f F)).trans
      (ordinary p st cs (mem_powerset.mp (mem_filter.mp (mem_erase.mp h).2).1) rfl
        (rest F (mem_erase.mp h).2 (mem_erase.mp h).1) a))).trans
    rw [sum_const,nsmul_eq_mul]
    have b : (C.erase B).card ≤ 32 :=
      (card_le_card (erase_subset ..)).trans (few_children cs ..)
    have hn : 0 ≤ H := by linarith
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast b) (by positivity)
  have lo : -(2*d+3*‖a‖^2*d) ≤ diff (M.gap N U (B ∩ U)) x y a := by
    have l := (abs_le.mp (p.pairs U cu (B ∩ U) inter_subset_right x)).2
    rw [p.nx] at l
    unfold diff
    linarith only [(abs_le.mp (p.pairs U cu (B ∩ U) inter_subset_right (y+a • x))).1,
      shifted (a:=a) p.nx p.ny hd,mul_le_mul_of_nonneg_left l (sq_nonneg ‖a‖)]
  have l : f B ≤ -‖a‖^2*(H/300) := by
    unfold f diff
    have l : M.gap N S B (y+a • x) ≤ 0 := by
      rw [gap,ca]; exact sub_nonpos.mpr (N.nonneg ..)
    linarith only [l,mul_le_mul_of_nonneg_left high (sq_nonneg ‖a‖)]
  have k : ‖a‖^2 * H ≤ 100000000000000000000*d := by
    linarith only [l,u,v,lo,hd,mul_le_mul_of_nonneg_left hp.le (sq_nonneg ‖a‖)]
  rw [ay,mul_right_comm]
  exact mul_le_mul_of_nonneg_right k m.le

variable [Fintype I]

/-- For every pure input three different output labels have substantial mass. -/
def Spread (M : Table I V E) (b : ℝ) : Prop :=
  ∀ y : E, ‖y‖ = 1 → ∃ R : Finset V, 3 ≤ R.card ∧ Set.InjOn M.label (↑R : Set V) ∧
    ∀ v ∈ R, b ≤ M.mass univ (M.label v) y

theorem peak_bound (p : Peak M N T w P x y H d) (m : M.Complete)
    {b : ℝ} (spread : Spread M b) : b*H ≤ 100000000000000000000*d := by
  have hd := p.nn
  have hp : 0 < H := by linarith [p.large]
  have occ (z : Finset I) (hz : z ∈ P) : (M.bucket T z).Nonempty := by
    by_contra! h
    have t := top p hz
    rw [gap,mass,h,sum_empty] at t
    linarith [N.nonneg T z x]
  obtain ⟨R,cr,iR,hot⟩ := spread y p.ny
  obtain ⟨z,hz,U,cu,sub,inj,avoid⟩ := isolate p.few p.sub p.four occ cr iR
  let S := T ∪ U
  have ts : T ⊆ S := subset_union_left
  have us : U ⊆ S := subset_union_right
  have cs : S.card ≤ 5 := (card_union_le T U).trans (by rw [p.triple]; omega)
  obtain ⟨B,hB,high⟩ := substantial p z hz ts cs
  obtain ⟨hb,bt⟩ := mem_filter.mp hB
  have bs := mem_powerset.mp hb
  have sb := refine_bucket M ts bt
  have one : (M.bucket S B).card ≤ 1 := by
    refine card_le_one.mpr (fun v hv i hi => inj (sb hv) (sb hi) ?_)
    exact (mem_filter.mp hv).2.trans (mem_filter.mp hi).2.symm
  have rest : ∀ F ∈ children S U (B ∩ U), F ≠ B → F ∩ T ∉ extra M T P := by
    intro F hf ne
    obtain ⟨fs,fu⟩ := mem_filter.mp hf
    apply avoid B F bt fu
    intro ft
    apply ne
    calc
      F = F ∩ S := (inter_eq_left.mpr (mem_powerset.mp fs)).symm
      _ = B ∩ S := by rw [show S = T ∪ U from rfl,inter_union_distrib_left,
          inter_union_distrib_left,ft,bt,fu]
      _ = B := inter_eq_left.mpr bs
  have l := localize p cu us ts cs bs rest high one
  have ne : (M.bucket S B).Nonempty := by
    by_contra! t
    rw [gap,mass,t,sum_empty] at high
    linarith [N.nonneg S B x]
  obtain ⟨v,hv⟩ := ne
  have k : M.bucket univ (M.label v) ⊆ M.bucket S B :=
    refine_bucket M (subset_univ S) (mem_filter.mp hv).2
  have a : b ≤ M.mass S B y := (hot v (sub (sb hv))).trans (val_le M k y)
  have u := M.upper m S B x
  rw [p.nx,one_pow] at u
  exact (mul_le_mul_of_nonneg_right a hp.le).trans
    (l.trans (mul_le_of_le_one_right (by positivity) u))

variable [FiniteDimensional ℂ E]

theorem triples (m : M.Complete) (n : N.Complete) (dim : finrank ℂ E = 2)
    (few : Fintype.card V ≤ 6) (hd : 0 ≤ d) (pairs : Ends M N 2 d)
    {b : ℝ} (spread : Spread M b) (hb : 0 < b) (b1 : b ≤ 1) :
    Ends M N 3 (100000000000000000000*d/b) := by
  let L := 100000000000000000000*d/b
  have lp : 0 ≤ L := by unfold L; positivity
  have lbig : 10000000000*d ≤ L := by
    unfold L
    rw [le_div_iff₀ hb]
    linarith [mul_le_of_le_one_right (show 0 ≤ 10000000000*d by positivity) b1]
  have step (h : ℝ) (hl : L < h) (g : Ends M N 3 h) : Ends M N 3 (h/2) := by
    intro S cs B bs v
    by_cases small : S.card ≤ 2
    · apply (pairs S small B bs v).trans
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have ct : S.card = 3 := by omega
    by_cases z : v = 0
    · simp [z,gap,mass]
    by_contra! bad
    let a := (‖v‖:ℂ)⁻¹
    have nv : ‖a • v‖ = 1 := norm_smul_inv_norm (𝕜:=ℂ) z
    have bad' : h/2 < |M.gap N S B (a • v)| := by
      have eq : M.gap N S B (a • v) = ‖a‖^2 * M.gap N S B v := by
        unfold gap
        rw [mul_sub]
        exact congrArg₂ (· - ·) (val_smul M _ a v) (val_smul N _ a v)
      have j : ‖a‖^2 * ‖v‖^2 = 1 := by rw [← mul_pow,← norm_smul,nv,one_pow]
      rw [eq,abs_mul,abs_of_nonneg (sq_nonneg _)]
      have k : 0 < ‖a‖^2 := lt_of_le_of_ne (sq_nonneg _) (fun e => by
        rw [← e,zero_mul] at j; norm_num at j)
      linarith only [mul_lt_mul_of_pos_left bad k,congrArg (h/2 * ·) j]
    obtain ⟨w,P,y,p⟩ := locate dim few hd (lbig.trans_lt hl) pairs g ct bs nv bad'
    have l := peak_bound p m spread
    unfold L at hl
    rw [div_lt_iff₀ hb] at hl
    linarith
  have approx (k : ℕ) : Ends M N 3 (max L ((1/2:ℝ)^k)) := by
    induction k with
    | zero =>
      intro S _ B _ v
      have t := mul_le_mul_of_nonneg_right (le_max_right L ((1/2:ℝ)^0)) (sq_nonneg ‖v‖)
      rw [gap,abs_le]
      constructor <;> linarith [M.upper m S B v,N.upper n S B v,M.nonneg S B v,N.nonneg S B v]
    | succ k ih =>
      by_cases h : L < (1/2:ℝ)^k
      · rw [max_eq_right h.le] at ih
        intro S cs B bs v
        apply (step _ h ih S cs B bs v).trans
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [pow_succ,div_eq_mul_one_div]
        exact le_max_right ..
      · rw [max_eq_left (le_of_not_gt h)] at ih
        intro S cs B bs v
        exact (ih S cs B bs v).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
  intro S cs B bs v
  change |M.gap N S B v| ≤ L*‖v‖^2
  by_contra! fail
  have hi : 0 < |M.gap N S B v| / (‖v‖^2+1) := div_pos
    (lt_of_le_of_lt (by positivity) fail) (by positivity)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hi (show (1/2:ℝ) < 1 by norm_num)
  rw [lt_div_iff₀ (by positivity)] at hk
  have t := approx k S cs B bs v
  rcases max_choice L ((1/2:ℝ)^k) with h|h <;> rw [h] at t <;>
    linarith [show 0 < (1/2:ℝ)^k by positivity]
end Conditioning
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
