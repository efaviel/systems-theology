module
public import DDF.UnifiedReality.QuantumAndRelativity.PanelCounter

/-!
# Minimax calibration for one missing output

Probe states are in spectral coordinates. The upper estimate permits
outcome-dependent decompositions of the input, with normalization of
both output laws. A diagonal detector attains the bound on a basis input.
The zero word denotes the known missing label after relabeling bits.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset Module
open scoped InnerProductSpace
noncomputable section
open scoped Classical
open Table
namespace Probe
variable {I J E V W : Type} [DecidableEq I] [Fintype J]

def budget (n : ℕ) (c δ : ℝ) := 2^n * (2*c+n*δ)/4

def swing (c δ : ℝ) (w : Finset I) := (-1:ℝ)^w.card * (c+w.card*δ)

def pay (c δ : ℝ) (w : Finset I) := (c+w.card*δ - swing c δ w)/2

theorem size_sum (S : Finset I) (c δ : ℝ) :
    ∑ w ∈ S.powerset, (c+w.card*δ) = 2 * budget S.card c δ := by
  induction S using Finset.induction_on generalizing c with
  | empty => simp [budget]; ring
  | @insert i S hi ih =>
    rw [sum_powerset_insert hi,ih]
    have t : ∑ w ∈ S.powerset, (c+((insert i w).card:ℝ)*δ) =
        ∑ w ∈ S.powerset, ((c+δ)+w.card*δ) := by
      refine sum_congr rfl fun w hw => ?_
      rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hw) hi)]
      push_cast
      ring
    rw [t,ih,card_insert_of_notMem hi]
    simp only [budget,pow_succ,Nat.cast_add,Nat.cast_one]
    ring

theorem adjacent (c δ : ℝ) {i : I} {w : Finset I} (h : i ∉ w) :
    swing c δ (insert i w) + swing c δ w = -((-1:ℝ)^w.card)*δ := by
  rw [swing,swing,card_insert_of_notMem h,pow_succ,Nat.cast_add,Nat.cast_one]
  ring

theorem cancel (S : Finset I) (h : 2 ≤ S.card) (c δ : ℝ) :
    ∑ w ∈ S.powerset, swing c δ w = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have l := card_erase_add_one hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (S.erase i).card by omega)
  rw [← insert_erase hi,sum_powerset_insert (notMem_erase _ _),add_comm,← sum_add_distrib]
  have u (w : Finset I) (hw : w ∈ (S.erase i).powerset) :=
    adjacent c δ (notMem_mono (mem_powerset.mp hw) (notMem_erase i S))
  rw [sum_congr rfl u,← insert_erase hj,sum_powerset_insert (notMem_erase _ _),
    ← sum_add_distrib]
  apply sum_eq_zero
  intro w hw
  rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hw) (notMem_erase _ _)),pow_succ]
  ring

omit [DecidableEq I] in
theorem swing_abs {c δ : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ δ) (w : Finset I) :
    |swing c δ w| = c+w.card*δ := by
  rw [swing,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by positivity)]

variable [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype V] [Fintype W]
variable (M : Table I V E) (N : Table I W E)
variable (b : OrthonormalBasis J ℂ E)

/-- A probe given by its eigenvalues in a specified orthonormal basis. -/
def reads (a : J → ℝ) (w : Finset I) := ∑ i, a i * M.mass univ w (b i)

/-- Finite ensembles representing reference-system tests. Each outcome
may be tested with a different decomposition of the same input. Only
normalization of the two resulting laws and the input budgets are needed. -/
structure Test (K : Type) [Fintype K] where
  input : Finset I → K → E
  unit : ∀ w, (∑ j, ‖input w j‖^2) ≤ 1
  left : (∑ w, ∑ j, M.mass univ w (input w j)) = 1
  right : (∑ w, ∑ j, N.mass univ w (input w j)) = 1

variable {M N} {K : Type} [Fintype K]

def loss (t : Test M N K) := (∑ w, ∑ j, |M.gap N univ w (t.input w j)|)/2

omit [FiniteDimensional ℂ E] in
theorem cap (t : Test M N K) : loss t ≤ 1 := by
  have p : ∀ w j, |M.gap N univ w (t.input w j)| ≤
      M.mass univ w (t.input w j)+N.mass univ w (t.input w j) := by
    intro w j
    rw [gap,abs_le]
    constructor <;> linarith [M.nonneg univ w (t.input w j),N.nonneg univ w (t.input w j)]
  have l := sum_le_sum (s := univ) (fun w _ => sum_le_sum (s:=univ) (fun j _ => p w j))
  simp only [sum_add_distrib,t.left,t.right] at l
  unfold loss
  linarith

omit [FiniteDimensional ℂ E] in
theorem walk {k : ℕ} {c δ : ℝ} (size : Fintype.card I = k+1)
    (err : M.Close N k δ) (h : ∀ x, |M.gap N univ ∅ x| ≤ c*‖x‖^2)
    (w : Finset I) (x : E) : |M.gap N univ w x| ≤ (c+w.card*δ)*‖x‖^2 := by
  induction w using Finset.induction_on with
  | empty => simpa using h x
  | @insert i w hi ih =>
    have e := err (univ.erase i) (by rw [card_erase_of_mem (mem_univ _),card_univ,size]; omega)
      w (fun a h => mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩) x
    rw [gap,← M.split_cell (mem_univ i) hi,← N.split_cell (mem_univ i) hi,abs_le] at e
    rw [gap,abs_le] at ih
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,gap,abs_le]
    constructor <;> linarith

theorem word_bound {c : ℝ}
    (h : ∑ i, M.mass univ ∅ (b i) ≤ c) (x : E) :
    M.mass univ ∅ x ≤ c*‖x‖^2 := by
  by_cases e : x = 0
  · simp [e,mass]
  have ny := norm_smul_inv_norm (𝕜 := ℂ) e
  have l : M.mass univ ∅ ((↑‖x‖ : ℂ)⁻¹ • x) ≤ c := by
    refine le_trans ?_ h
    unfold mass
    rw [sum_comm (s := univ)]
    exact sum_le_sum fun _ _ => row_trace _ b ny
  have q := mul_le_mul_of_nonneg_right l (sq_nonneg ‖x‖)
  rw [← block_sq,map_smul,norm_smul,← mul_pow,mul_right_comm _ _ ‖x‖] at q
  rw [norm_smul] at ny
  change ‖(↑‖x‖ : ℂ)⁻¹‖ * ‖x‖ = 1 at ny
  rwa [ny,one_mul,block_sq] at q

theorem upper [Nonempty J] {k : ℕ} {c δ : ℝ} (size : Fintype.card I = k+1)
    (err : M.Close N k δ) (missing : ∀ x, M.mass univ ∅ x = 0)
    (h : ∑ i, N.mass univ ∅ (b i) ≤ c) (t : Test M N K) :
    loss t ≤ min 1 (budget (k+1) c δ) := by
  refine le_min (cap t) ?_
  have base (x) : |M.gap N univ ∅ x| ≤ c*‖x‖^2 := by
    rw [gap,missing,zero_sub,abs_neg,abs_of_nonneg (N.nonneg ..)]
    exact word_bound b h x
  have each (w : Finset I) :
      ∑ j, |M.gap N univ w (t.input w j)| ≤ c+w.card*δ := by
    apply (sum_le_sum (fun j _ => walk size err base w (t.input w j))).trans
    rw [← mul_sum]
    have u := walk size err base w (b (Classical.arbitrary J))
    rw [b.norm_eq_one,one_pow,mul_one] at u
    exact mul_le_of_le_one_right ((abs_nonneg _).trans u) (t.unit w)
  have le := sum_le_sum (s := univ) (fun w _ => each w)
  have eq := size_sum (univ : Finset I) c δ
  rw [show (univ : Finset I).powerset = univ by ext; simp,card_univ,size] at eq
  unfold loss
  linarith

variable (I) in
def diag (g : Finset I → J → ℝ) : Table I (Finset I × J) E :=
  ⟨Prod.fst, fun wi =>
    ((Real.sqrt (g wi.1 wi.2) : ℝ) : ℂ) • (innerₛₗ ℂ (b wi.2))⟩

omit [FiniteDimensional ℂ E] in
theorem eval {g : Finset I → J → ℝ} (p : ∀ w i, 0 ≤ g w i)
    (w : Finset I) (x : E) : (diag I b g).mass univ w x =
      ∑ i, g w i * ‖⟪b i,x⟫_ℂ‖^2 := by
  simp only [mass,bucket,sum_filter,Fintype.sum_prod_type,diag,inter_univ]
  rw [sum_eq_single w]
  · apply sum_congr rfl
    intro i _
    simp [innerₛₗ_apply_apply,Complex.sq_norm,Complex.normSq_mul,
      Complex.normSq_ofReal,← sq,Real.sq_sqrt (p w i)]
  · intro a _ ha; simp [ha]
  · simp

omit [FiniteDimensional ℂ E] in
theorem normalized {g : Finset I → J → ℝ} (p : ∀ w i, 0 ≤ g w i)
    (h : ∀ i, ∑ w, g w i = 1) : (diag I b g).Complete := by
  intro x
  rw [← marginal,Trade.proj]
  simp only [inter_empty,filter_true,eval b p]
  rw [sum_comm]
  simp_rw [← sum_mul,h,one_mul]
  exact b.sum_sq_norm_inner_right x

omit [FiniteDimensional ℂ E] in
theorem on_basis {g : Finset I → J → ℝ} (p : ∀ w i, 0 ≤ g w i)
    (w : Finset I) (j : J) : (diag I b g).mass univ w (b j) = g w j := by
  rw [eval b p,sum_eq_single j]
  · simp [inner_self_eq_norm_sq_to_K,b.norm_eq_one]
  · intro i _ h; simp [b.orthonormal.2 h]
  · simp

omit [Fintype I] [DecidableEq I] in
theorem both {c δ : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ δ) (w : Finset I) :
    0 ≤ pay c δ w ∧ 0 ≤ pay c δ w + swing c δ w := by
  have l := abs_le.mp (swing_abs hc hd w).le
  unfold pay
  constructor <;> linarith

theorem sum_pay (size : 2 ≤ Fintype.card I) (c δ : ℝ) :
    ∑ w : Finset I, pay c δ w = budget (Fintype.card I) c δ := by
  have a := size_sum (univ : Finset I) c δ
  have e := cancel (univ : Finset I) (by simpa using size) c δ
  rw [show (univ : Finset I).powerset = univ by ext; simp,card_univ] at a
  rw [show (univ : Finset I).powerset = univ by ext; simp] at e
  unfold pay
  rw [← sum_div,sum_sub_distrib,a,e]
  ring

omit [FiniteDimensional ℂ E] in
theorem eq_layer {k : ℕ} {c δ : ℝ} (size : Fintype.card I = k+1) (a : J)
    (id : ∀ w x, M.gap N univ w x = -swing c δ w * ‖⟪b a,x⟫_ℂ‖^2) :
    ∀ T : Finset I, T.card = k → ∀ A ⊆ T, ∀ x, M.gap N T A x =
      (-1:ℝ)^A.card * δ * ‖⟪b a,x⟫_ℂ‖^2 := by
  intro T ht A ha x
  obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < (univ : Finset I).card by rw [card_univ,size,ht]; omega)
  have z : i ∉ A := fun h => out (ha h)
  have eq : T = (univ : Finset I).erase i :=
    eq_of_subset_of_card_le (fun j hj => mem_erase.mpr
      ⟨by rintro rfl; contradiction,mem_univ _⟩)
      (by rw [card_erase_of_mem hi,card_univ,size,ht]; omega)
  have d : M.gap N T A x = M.gap N univ (insert i A) x + M.gap N univ A x := by
    rw [eq,gap,← M.split_cell hi z,← N.split_cell hi z,gap,gap]
    ring
  rw [d,id,id,← add_mul,← neg_add,adjacent c δ z]
  ring


omit [FiniteDimensional ℂ E] in
theorem through {k : ℕ} {c δ : ℝ} (hd : 0 ≤ δ) (size : Fintype.card I = k+1) (a : J)
    (id : ∀ w x, M.gap N univ w x = -swing c δ w * ‖⟪b a,x⟫_ℂ‖^2) :
    ∀ l ≤ k, M.Close N l δ := by
  have top := eq_layer b size a id
  have zero : ∀ l < k, ∀ T : Finset I, T.card = l → ∀ A ⊆ T, ∀ x, M.gap N T A x = 0 := by
    suffices aux : ∀ u : ℕ, ∀ T : Finset I, T.card + u + 1 = k →
        ∀ A ⊆ T, ∀ x, M.gap N T A x = 0 by
      exact fun l hl T ht => aux (k-l-1) T (by omega)
    intro u
    induction u with
    | zero =>
      intro T ht A ha x
      obtain ⟨i,_,out⟩ := exists_mem_notMem_of_card_lt_card
        (show T.card < (univ : Finset I).card by rw [card_univ,size]; omega)
      have z : i ∉ A := fun h => out (ha h)
      have ct : (insert i T).card = k := by rw [card_insert_of_notMem out]; omega
      have e : M.gap N T A x = M.gap N (insert i T) A x +
          M.gap N (insert i T) (insert i A) x := by
        simp only [gap]
        have l := M.split_cell (mem_insert_self i T) z x
        have r := N.split_cell (mem_insert_self i T) z x
        rw [erase_insert out] at l r
        linarith
      rw [e,top _ ct A (ha.trans (subset_insert ..)),top _ ct _ (insert_subset_insert i ha),
        card_insert_of_notMem z,pow_succ]
      ring
    | succ u ih =>
      intro T ht A ha x
      obtain ⟨i,_,out⟩ := exists_mem_notMem_of_card_lt_card
        (show T.card < (univ : Finset I).card by rw [card_univ,size]; omega)
      have z : i ∉ A := fun h => out (ha h)
      have ct : (insert i T).card + u + 1 = k := by rw [card_insert_of_notMem out]; omega
      have l := M.split_cell (mem_insert_self i T) z x
      have r := N.split_cell (mem_insert_self i T) z x
      rw [erase_insert out] at l r
      have m := ih _ ct A (ha.trans (subset_insert ..)) x
      have n := ih _ ct _ (insert_subset_insert i ha) x
      unfold gap at m n ⊢
      linarith
  intro l h
  rcases h.eq_or_lt with rfl|lt
  · intro T ht A ha x
    rw [top _ ht A ha,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg hd,abs_of_nonneg (sq_nonneg _)]
    have l := norm_inner_le_norm (𝕜 := ℂ) (b a) x
    rw [b.norm_eq_one,one_mul] at l
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) l 2) hd
  · intro T ht A ha x
    rw [zero l lt T ht A ha,abs_zero]
    positivity

omit [FiniteDimensional ℂ E] in
theorem sum_one (m : M.Complete) {x : E} (hx : ‖x‖ = 1) :
    ∑ w, M.mass univ w x = 1 := by
  have l := M.total univ x
  rwa [show (univ : Finset I).powerset = univ by ext; simp,m,hx,one_pow] at l

omit [FiniteDimensional ℂ E] in
/-- One physical direction carries the whole signed difference. -/
theorem attain {k : ℕ} (size : Fintype.card I = k + 1) (hk : 0 < k)
    (a : J) (r : J → ℝ) {c δ : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ δ)
    (room : budget (k+1) c δ ≤ 1) :
    ∃ L R : Table I (Finset I × J) E, L.Complete ∧ R.Complete ∧
      (∀ l ≤ k, L.Close R l δ) ∧ (∀ x, L.mass univ ∅ x = 0) ∧ reads R b r ∅ = r a * c ∧
      ∃ t : Test L R Unit, loss t = budget (k+1) c δ := by
  let u (w : Finset I) (j : J) := if w = univ then
    (if j = a then 1 - budget (k+1) c δ else 1) else 0
  let f (w : Finset I) (j : J) := u w j + if j = a then pay c δ w else 0
  let g (w : Finset I) (j : J) := u w j + if j = a then pay c δ w + swing c δ w else 0
  have hu (w j) : 0 ≤ u w j := by unfold u; split_ifs <;> linarith
  have hf (w j) : 0 ≤ f w j := by
    apply add_nonneg (hu ..)
    split; exact (both hc hd w).1; exact le_rfl
  have hg (w j) : 0 ≤ g w j := by
    apply add_nonneg (hu ..)
    split; exact (both hc hd w).2; exact le_rfl
  have h : 2 ≤ Fintype.card I := by omega
  have hsum : ∑ w : Finset I, swing c δ w = 0 := by
    simpa [show (univ : Finset I).powerset = univ by ext; simp] using
      cancel (univ : Finset I) (by simpa using h) c δ
  have cf : (diag I b f).Complete := by
    apply normalized b hf
    intro i
    by_cases e : i = a <;> simp [f,u,e,sum_add_distrib,sum_pay h,size]
  have cg : (diag I b g).Complete := by
    apply normalized b hg
    intro i
    by_cases e : i = a <;> simp [g,u,e,sum_add_distrib,sum_pay h,size,hsum]
  have ne : (∅ : Finset I) ≠ univ := by
    intro e
    have l := congrArg Finset.card e
    rw [card_univ,card_empty] at l; omega
  have id (w : Finset I) (x : E) : (diag I b f).gap (diag I b g) univ w x =
      -swing c δ w * ‖⟪b a,x⟫_ℂ‖^2 := by
    rw [gap,eval b hf,eval b hg,← sum_sub_distrib,sum_eq_single a]
    · simp [f,g]; ring
    · intro i _ hi; simp [f,g,hi]
    · simp
  refine ⟨_,_,cf,cg,through b hd size a id,?_,?_,?_⟩
  · intro x
    rw [eval b hf]
    simp [f,u,pay,swing,ne]
  · unfold reads
    simp_rw [on_basis b hg]
    rw [sum_eq_single a]
    · simp [g,u,pay,swing,ne]
    · intro i _ hi; simp [g,u,hi,ne]
    · simp
  · let t : Test (diag I b f) (diag I b g) Unit :=
      ⟨fun _ _ => b a,by simp,by simpa using sum_one cf (b.norm_eq_one a),
        by simpa using sum_one cg (b.norm_eq_one a)⟩
    refine ⟨t,?_⟩
    have eq := size_sum (univ : Finset I) c δ
    rw [show (univ : Finset I).powerset = univ by ext; simp,card_univ,size] at eq
    simp [loss,t,id,inner_self_eq_norm_sq_to_K,swing_abs hc hd]
    linarith

/-- Achievable losses for a fixed spectral probe, over complete detectors
and arbitrary finite input refinements, without a row budget. -/
def possible (I : Type) [DecidableEq I] [Fintype I] (k : ℕ) (a : J → ℝ)
    (p δ : ℝ) : Set ℝ :=
  {q | ∃ (V W K : Type) (_ : Fintype V) (_ : Fintype W) (_ : Fintype K)
    (L : Table I V E) (R : Table I W E), L.Complete ∧ R.Complete ∧
    (∀ l ≤ k, L.Close R l δ) ∧ (∀ x, L.mass univ ∅ x = 0) ∧ reads R b a ∅ ≤ p ∧
    ∃ t : Test L R K, loss t = q}

variable (I) in
omit [FiniteDimensional ℂ E] in
theorem get {k : ℕ} (size : Fintype.card I = k+1) (hk : 0 < k)
    (a : J → ℝ) (j : J) (p : ℝ) {c δ ε : ℝ}
    (hc : 0 ≤ c) (he : 0 ≤ ε) (le : ε ≤ δ) (l : a j*c ≤ p)
    (room : budget (k+1) c ε ≤ 1) :
    budget (k+1) c ε ∈ possible b I k a p δ := by
  obtain ⟨L,R,m,n,u,w,e,t,r⟩ := attain b size hk j a hc he room
  exact ⟨_,_,_,inferInstance,inferInstance,inferInstance,L,R,m,n,
    fun i hi T ht A ha x => (u i hi T ht A ha x).trans
      (mul_le_mul_of_nonneg_right le (sq_nonneg _)),w,e.le.trans l,t,r⟩

/-- Exact minimax calibration error, including saturation. The missing
answer is encoded as the empty set, by choosing the zero label on each bit. -/
theorem exact_rate {k : ℕ} (size : Fintype.card I = k+1) (hk : 0 < k)
    (a : J → ℝ) (j : J) (low : ∀ i, a j ≤ a i) (pos : 0 < a j)
    {p δ : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ δ) :
    IsGreatest (possible b I k a p δ) (min 1 (budget (k+1) (p/a j) δ)) := by
  let _ : Nonempty J := ⟨j⟩
  constructor
  · let u := budget (k+1) (p/a j) δ
    by_cases room : u ≤ 1
    · rw [min_eq_right room]
      exact get I b size hk a j p (div_nonneg hp pos.le) hd le_rfl
        (by rw [mul_div_cancel₀ _ pos.ne']) room
    · have h : 0 < u := by linarith
      have e : budget (k+1) (p/a j/u) (δ/u) = 1 := by
        calc
          _ = u/u := by unfold u budget; ring
          _ = 1 := div_self h.ne'
      rw [min_eq_left (le_of_not_ge room)]
      exact e ▸ get I b size hk a j p (by positivity : 0 ≤ p/a j/u) (by positivity : 0 ≤ δ/u)
        (div_le_self hd (by linarith)) (by
          rw [← mul_div_assoc,mul_div_cancel₀ _ pos.ne']
          exact div_le_self hp (by linarith)) e.le
  · rintro q ⟨V',W',K',_,_,_,L,R,_,_,err,hole,read,t,rfl⟩
    apply upper b size (err k le_rfl) hole _ t
    rw [le_div_iff₀ pos,mul_comm,mul_sum]
    exact (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (low i)
      (R.nonneg univ ∅ (b i)))).trans read

omit [FiniteDimensional ℂ E] in
theorem singular {k : ℕ} (size : Fintype.card I = k+1) (hk : 0 < k)
    (a : J → ℝ) (j : J) (zero : a j = 0) {p δ : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ δ) :
    IsGreatest (possible b I k a p δ) 1 := by
  constructor
  · have e : budget (k+1) (1/(2:ℝ)^k) 0 = 1 := by
      unfold budget; rw [pow_succ]; field_simp; ring
    exact e ▸ get I b size hk a j p (by positivity : 0 ≤ 1/(2:ℝ)^k) (le_refl 0)
      hd (by rw [zero,zero_mul]; exact hp) e.le
  · rintro q ⟨V',W',K',_,_,_,L,R,_,_,_,_,_,t,rfl⟩
    exact cap t

omit [DecidableEq I] in
/-- In a normalized spectrum the minimum cannot exceed 1/d. Equality
forces all the weights to coincide. -/
theorem spectrum (a : J → ℝ) (j : J) (low : ∀ i, a j ≤ a i) (h : ∑ i, a i = 1) :
    (Fintype.card J : ℝ) * a j ≤ 1 ∧
    ((Fintype.card J : ℝ) * a j = 1 → ∀ i, a i = a j) := by
  have p : ∀ i ∈ (univ : Finset J), 0 ≤ a i-a j := fun i _ => sub_nonneg.mpr (low i)
  have e : ∑ i, (a i-a j) = 1 - (Fintype.card J : ℝ) * a j := by
    rw [sum_sub_distrib,h,sum_const,card_univ,nsmul_eq_mul]
  refine ⟨by linarith [sum_nonneg p],fun eq i => ?_⟩
  rw [eq,sub_self] at e
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg p).mp e i (mem_univ _))

/-- Among all single-probe tests for the one missing word, uniform mixing
minimizes worst-case loss. In the unsaturated positive-rate regime each
nonuniform probe admits a strictly larger error. -/
theorem minimax {k : ℕ} (size : Fintype.card I = k+1) (hk : 0 < k)
    (a : J → ℝ) (j : J) (low : ∀ i, a j ≤ a i) (h : ∑ i, a i = 1) (nonneg : 0 ≤ a j)
    {p δ : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ δ) :
    let d := (Fintype.card J : ℝ)
    let q := min 1 (budget (k+1) (p*d) δ)
    IsGreatest (possible b I k (fun _ => 1/d) p δ) q ∧
    ∃ v, IsGreatest (possible b I k a p δ) v ∧ q ≤ v ∧
      (0 < p → q < 1 → q = v → ∀ i, a i = 1/d) := by
  intro d q
  have dp : 0 < d := by
    unfold d
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty J from ⟨j⟩))
  constructor
  · simpa [div_div_eq_mul_div,q] using exact_rate b size hk (fun _ => 1/d)
      j (fun _ => le_rfl) (by positivity) hp hd
  rcases nonneg.eq_or_lt with e|e
  · exact ⟨1,singular b size hk a j e.symm hp hd,min_le_left _ _,
      fun _ lt eq => (lt.ne eq).elim⟩
  obtain ⟨dj,r⟩ := spectrum a j low h
  have u : p*d ≤ p/a j := by
    rw [le_div_iff₀ e,mul_assoc]
    exact mul_le_of_le_one_right hp dj
  have ub : budget (k+1) (p*d) δ ≤ budget (k+1) (p/a j) δ := by
    unfold budget
    gcongr
  refine ⟨_,exact_rate b size hk a j low e hp hd,min_le_min le_rfl ub,?_⟩
  intro pp qs tie i
  have eq : d*a j = 1 := by
    by_contra ne
    have u' : p*d < p/a j := by
      rw [lt_div_iff₀ e,mul_assoc]
      exact mul_lt_of_lt_one_right pp (lt_of_le_of_ne dj ne)
    have lt : budget (k+1) (p*d) δ < budget (k+1) (p/a j) δ := by
      unfold budget
      gcongr
    exact (lt_min qs ((min_le_right _ _).trans_lt lt)).ne tie
  rw [r eq i,eq_div_iff dp.ne',mul_comm,eq]
end Probe
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
