module

public import DDF.UnifiedReality.QuantumAndRelativity.PanelTrade
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The complete interval of compatible detectors

The first table alone has a budget. At equality its positive labels form
one side of a parity cube. Every possible table, regardless of its size,
lies on one explicit interval. Orthogonal projection constructs all points.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset
noncomputable section
open scoped Classical
variable {I : Type} [DecidableEq I] [Fintype I]

namespace Table
open Trade
open scoped InnerProductSpace
variable {V W E : Type} [Fintype V] [Fintype W] [AddCommGroup E] [Module ℂ E]
variable (M : Table I V E) (N : Table I W E)

/-- The amplitude map into the rows in one cell. -/
def block (T A : Finset I) : E →ₗ[ℂ] EuclideanSpace ℂ (M.bucket T A) where
  toFun x := WithLp.toLp 2 (fun v => M.row v.val x)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

omit [Fintype I] in
theorem block_sq (T A : Finset I) (y : E) :
    ‖M.block T A y‖ ^ 2 = M.mass T A y := by
  rw [EuclideanSpace.norm_sq_eq, mass, ← sum_attach (M.bucket T A)]
  refine sum_congr rfl fun i _ => ?_
  exact Complex.sq_norm _

theorem marginal (T A : Finset I) (x : E) :
    proj (fun w => M.mass univ w x) T A = M.mass T A x := by
  unfold proj
  have f := sum_fiberwise_of_maps_to (s := M.bucket T A)
    (t := univ.filter (fun w => w ∩ T = A)) (g := M.label)
    (fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩)
    (fun v => Complex.normSq (M.row v x))
  unfold mass
  rw [← f]
  refine sum_congr rfl fun w hw => ?_
  have hh : M.bucket univ w = (M.bucket T A).filter (fun v => M.label v = w) := by
    ext v
    simp only [bucket,mem_filter,mem_univ,true_and,inter_univ]
    exact ⟨fun e => ⟨by rw [e]; exact (mem_filter.mp hw).2,e⟩,And.right⟩
  simp only [hh]

theorem gap_proj (T A : Finset I) (x : E) :
    proj (fun w => M.gap N univ w x) T A = M.gap N T A x := by
  simp only [proj,gap,sum_sub_distrib]
  exact congrArg₂ (· - ·) (M.marginal T A x) (N.marginal T A x)

theorem silent_iff (k : ℕ) :
    M.Agree N k ↔ ∀ x, Silent (fun w => M.gap N univ w x) k := by
  constructor
  · intro h x T ht A ha
    rw [gap_proj]
    exact sub_eq_zero.mpr (h T ht A (mem_powerset.mpr ha) x)
  · intro h T ht A ha x
    apply sub_eq_zero.mp
    exact (M.gap_proj N T A x).symm.trans (h x T ht A (mem_powerset.mp ha))

/-- Greatest allowable decrement on a word in the direction u. -/
def Can (u : E →ₗ[ℂ] ℂ) (w : Finset I) (c : ℝ) : Prop :=
  ∀ y, c * Complex.normSq (u y) ≤ M.mass univ w y

def Holds (u : E →ₗ[ℂ] ℂ) : Finset (Finset I) :=
  {w | ∃ c > 0, M.Can u w c}

theorem minimize (u : E →ₗ[ℂ] ℂ) {x : E} (hx : u x = 1) (w : Finset I) :
    ∃ y : E, u y = 1 ∧ ∀ z,
      M.mass univ w z = M.mass univ w (z - u z • y) +
        M.mass univ w y * Complex.normSq (u z) := by
  let A := M.block univ w
  let K := (LinearMap.ker u).map A
  have hu : K.starProjection (A x) ∈ K := by
    rw [Submodule.starProjection_apply]; exact Subtype.property _
  obtain ⟨v,hv,he⟩ := hu
  let y := x-v
  have hy : u y = 1 := by simp [y,hx,LinearMap.mem_ker.mp hv]
  refine ⟨y,hy,?_⟩
  intro z
  have hy' : A y ∈ Kᗮ := by
    unfold y
    rw [map_sub,he]
    exact Submodule.sub_starProjection_mem_orthogonal _
  have h0 : A (z - u z • y) ∈ K :=
    ⟨_, LinearMap.mem_ker.mpr (by simp [hy]),rfl⟩
  have orth := (Submodule.mem_orthogonal K (A y)).mp hy' _ h0
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (A (z - u z • y)) (u z • A y) (𝕜 := ℂ) (by rw [inner_smul_right,orth,mul_zero])
  rw [show A (z - u z • y) + u z • A y = A z by rw [map_sub,map_smul,sub_add_cancel],
    ← sq,← sq,← sq,norm_smul,mul_pow,Complex.sq_norm,mul_comm (Complex.normSq _)] at e
  simpa only [A,block_sq] using e

/-- Subtract the requested mass and give a row realization, including
at singular endpoints. The nonnegativity condition is also necessary. -/
theorem realize (u : E →ₗ[ℂ] ℂ) {x : E} (hx : u x = 1)
    (d : Finset I → ℝ) (ok : ∀ w, M.Can u w (d w)) :
    ∃ B : Table I (V ⊕ Finset I) E, ∀ w z, M.gap B univ w z = d w * Complex.normSq (u z) := by
  choose y hy hm using M.minimize u hx
  let a := fun w => M.mass univ w (y w) - d w
  have ha : ∀ w, 0 ≤ a w := fun w => sub_nonneg.mpr (by simpa [hy] using ok w (y w))
  let res := fun v => M.row v - (M.row v (y (M.label v))) • u
  let plusRow := fun w => (Real.sqrt (a w) : ℂ) • u
  let B : Table I (V ⊕ Finset I) E := ⟨Sum.elim M.label id,Sum.elim res plusRow⟩
  refine ⟨B,?_⟩
  intro w z
  have eq : B.mass univ w z = M.mass univ w (z - u z • y w) + a w * Complex.normSq (u z) := by
    have en : Complex.normSq (plusRow w z) = a w * Complex.normSq (u z) := by
      simp [plusRow,Complex.normSq_ofReal,Real.mul_self_sqrt (ha w)]
    have es : (∑ a₂, if a₂ = w then Complex.normSq ((plusRow a₂) z) else 0) =
        a w * Complex.normSq (u z) := by simpa using en
    simp only [mass,bucket,sum_filter,B,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      inter_univ,id_eq]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    by_cases e : M.label v = w <;> simp [e,res,mul_comm]
  rw [gap,eq,hm w z]
  unfold a
  ring

/-- At least the dimension of the span minus one words are transverse. -/
def across (u : E →ₗ[ℂ] ℂ) : Finset (Finset I) :=
  {w | ∃ v ∈ M.bucket univ w, Transverse u (M.row v)}

theorem counts (u : E →ₗ[ℂ] ℂ) {x : E} (hx : u x = 1) :
    (M.Holds u).card + (M.across u).card ≤ Fintype.card V := by
  have eq : ∑ A : Finset I, (M.bucket univ A).card = Fintype.card V := by
    simpa [show (univ : Finset I).powerset = univ by ext; simp] using M.sum_bucket univ
  unfold Holds across
  rw [card_filter,card_filter,← sum_add_distrib,← eq]
  refine sum_le_sum fun w _ => ?_
  split
  next h =>
    obtain ⟨c,hc,h⟩ := h
    have lb : 1 ≤ (M.bucket univ w).card := by
      by_contra! low
      have emp := card_eq_zero.mp (show (M.bucket univ w).card = 0 by omega)
      have := h x
      simp [mass,emp,hx] at this
      linarith
    split
    next hh =>
      obtain ⟨v,hv,ht⟩ := hh
      by_contra! low
      have e : M.bucket univ w = {v} := by
        ext a
        exact ⟨fun ha => mem_singleton.mpr (card_le_one.mp (by omega) a ha v hv),
          fun ha => (mem_singleton.mp ha).symm ▸ hv⟩
      obtain ⟨z,hu,hn⟩ := cancel_input u _ ht x
      have e0 : M.mass univ w (x+z) = 0 := by simp [mass,e,hn,-map_add]
      have := h (x+z)
      rw [e0,map_add,hx,hu] at this
      simp at this
      linarith
    next => exact lb
  next =>
    split
    next hh =>
      obtain ⟨v,hv,_⟩ := hh
      exact card_pos.mpr ⟨v,hv⟩
    next => exact Nat.zero_le _

theorem limit {m k : ℕ} (ic : M.IndependentWords m)
    (tight : Fintype.card V + 1 = 2^k + m)
    (u : E →ₗ[ℂ] ℂ) {x : E} (hx : u x = 1) :
    (M.Holds u).card ≤ 2^k := by
  obtain ⟨R,hr,inj,ht⟩ := M.representatives ic u x (by rw [hx]; exact one_ne_zero)
  have le : R.card ≤ (M.across u).card := by
    apply card_le_card_of_injOn M.label _ inj
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,v,by simp [bucket],ht v hv⟩
  have c := M.counts u hx
  omega

theorem normalized_ray {k : ℕ} (h : M.Agree N k) (size : Fintype.card V < 2 * 2^k)
    (bad : ∃ A x, M.mass univ A x ≠ N.mass univ A x) :
    ∃ (u : E →ₗ[ℂ] ℂ) (x : E), u x = 1 ∧
      (∀ A y, M.gap N univ A y = M.gap N univ A x * Complex.normSq (u y)) ∧
      2^k ≤ (plus (fun A => M.gap N univ A x)).card := by
  obtain ⟨u,x,hx,a,p⟩ := M.rigid N h size bad
  refine ⟨(u x)⁻¹ • u,x,by simp [hx],?_,?_⟩
  · intro A y
    let c := u y / u x
    have he : u (y - c • x) = 0 := by simp [c,div_mul_cancel₀ _ hx]
    have ee := a A (mem_powerset.mpr (subset_univ _)) _ he (c • x)
    rw [add_sub_cancel] at ee
    rw [ee]
    simp only [gap,mass,map_smul,smul_eq_mul,map_mul,← mul_sum,← mul_sub,c,
      LinearMap.smul_apply,div_eq_inv_mul]
    ring
  · simpa only [plus,show (univ : Finset I).powerset = univ by ext; simp] using p

theorem holds_of_gap (u : E →ₗ[ℂ] ℂ) (x : E)
    (e : ∀ A y, M.gap N univ A y = M.gap N univ A x * Complex.normSq (u y)) :
    plus (fun A => M.gap N univ A x) ⊆ M.Holds u := by
  intro A ha
  refine mem_filter.mpr ⟨mem_univ _,_,mem_plus.mp ha,fun y => ?_⟩
  rw [← e,gap]
  exact sub_le_self _ (N.nonneg ..)

theorem same_ray {k : ℕ} (h : M.Agree N k) (size : Fintype.card V < 2*2^k)
    (u : E →ₗ[ℂ] ℂ) {x : E} (hx : u x = 1) (large : 2^k ≤ (M.Holds u).card) :
    ∀ w y, M.gap N univ w y = M.gap N univ w x * Complex.normSq (u y) := by
  by_cases bad : ∃ A z, M.mass univ A z ≠ N.mass univ A z
  · obtain ⟨v,z,_,e,p⟩ := M.normalized_ray N h size bad
    have c := M.counts u hx
    obtain ⟨w,hw,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show (M.across u).card < (plus (fun A => M.gap N univ A z)).card by omega)
    have vanish : ∀ a, u a = 0 → v a = 0 := by
      intro a ha
      by_contra ne
      have zero : M.mass univ w a = 0 := by
        apply sum_eq_zero
        intro i hi
        have ee : M.row i a = 0 := by
          by_contra nn
          exact hn (mem_filter.mpr ⟨mem_univ _,i,hi,a,ha,nn⟩)
        simp [ee]
      have pos : 0 < M.gap N univ w a := (e w a).symm ▸
        mul_pos (mem_plus.mp hw) (Complex.normSq_pos.mpr ne)
      unfold gap at pos
      linarith [N.nonneg univ w a]
    intro A y
    have a := vanish (y - u y • x) (by simp [hx])
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at a
    rw [e A y,e A x,a,map_mul]
    ring
  · push Not at bad
    simp [gap,bad]

theorem differing {k : ℕ} (h : M.Agree N k) (size : Fintype.card V < 2*2^k)
    (bad : ∃ A x, M.mass univ A x ≠ N.mass univ A x) (u : E →ₗ[ℂ] ℂ) (x : E)
    (e : ∀ A y, M.gap N univ A y = M.gap N univ A x * Complex.normSq (u y)) :
    ∃ T : Finset I, T.card = k+1 ∧ proj (fun w => M.gap N univ w x) T ∅ ≠ 0 := by
  have fail : ¬ M.Agree N (k+1) := by
    intro hh
    have small : Fintype.card V < 2^(k+1) := by rwa [pow_succ,mul_comm]
    obtain ⟨v,z,hz,eq,p⟩ := M.normalized_ray N hh (by omega) bad
    have ll := p.trans (card_le_card (M.holds_of_gap N v z eq))
    have c := M.counts v hz
    omega
  unfold Agree at fail
  push Not at fail
  obtain ⟨T,ht,A,ha,y,ne⟩ := fail
  have eq : T.card = k+1 := by
    by_contra hn
    exact ne (h T (by omega) A ha y)
  refine ⟨T,eq,fun z => ?_⟩
  have flat : Flat (fun w => M.gap N univ w x) T :=
    fun U _ lt => (M.silent_iff N k).mp h x U (by omega)
  have zn := abs_eq_zero.mp ((abs_proj flat (mem_powerset.mp ha)).trans (by rw [z,abs_zero]))
  apply ne
  apply sub_eq_zero.mp
  change M.gap N T A y = 0
  rw [← gap_proj]
  unfold proj at zn ⊢
  exact (sum_congr rfl fun w _ => e w y).trans (by rw [← sum_mul,zn,zero_mul])

/-- Exact interval of all measured tables, including arbitrary competitors
and an explicit row realization at every point of the closed interval.
The right endpoint is the largest common permitted decrement. -/
structure Segment (k : ℕ) (T : Finset I) (p : Finset I → ℝ)
    (u : E →ₗ[ℂ] ℂ) (x : E) (C : ℝ) : Prop where
  cube : Cube k T p
  normalized : u x = 1
  support_eq : M.Holds u = plus p
  positive : 0 < C
  maximum : ∀ c, c ≤ C ↔ ∀ w ∈ plus p, M.Can u w c
  complete : ∀ {J : Type} [Fintype J] (B : Table I J E), M.Agree B k ↔
      ∃ t ∈ Set.Icc (0 : ℝ) C, ∀ w z, M.gap B univ w z = t * p w * Complex.normSq (u z)
  realizable : ∀ t ∈ Set.Icc (0 : ℝ) C, ∃ B : Table I (V ⊕ Finset I) E,
      M.Agree B k ∧ ∀ w z, M.gap B univ w z = t * p w * Complex.normSq (u z)

theorem capacity {k : ℕ} {T : Finset I} {p : Finset I → ℝ} {u : E →ₗ[ℂ] ℂ}
    {x : E} (hx : u x = 1) (c : Cube k T p) (he : M.Holds u = plus p) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, t ≤ C ↔ ∀ w ∈ plus p, M.Can u w t := by
  choose y hy hm using M.minimize u hx
  let a := fun w => M.mass univ w (y w)
  have aux : ∀ w t, M.Can u w t ↔ t ≤ a w := by
    intro w t
    constructor
    · intro h
      simpa [hy,a] using h (y w)
    · intro h z
      rw [hm w z]
      exact le_add_of_nonneg_of_le (M.nonneg ..) (mul_le_mul_of_nonneg_right h
        (Complex.normSq_nonneg _))
  obtain ⟨v,hv,hmin⟩ := exists_min_image (plus p) a (card_pos.mp (by rw [c.count]; positivity))
  obtain ⟨q,hq,ok⟩ := (mem_filter.mp (he.symm ▸ hv : v ∈ M.Holds u)).2
  exact ⟨a v,hq.trans_le ((aux v q).mp ok),fun t =>
    ⟨fun l w hw => (aux w t).mpr (l.trans (hmin w hw)),fun h => (aux v t).mp (h v hv)⟩⟩

/-- Conversely any available parity side produces the complete family. -/
theorem from_cube {k : ℕ} {T : Finset I} {p : Finset I → ℝ} {u : E →ₗ[ℂ] ℂ}
    {x : E} (hk : 2 ≤ k) (size : Fintype.card V < 2*2^k)
    (hx : u x = 1) (c : Cube k T p) (he : M.Holds u = plus p) :
    ∃ C, M.Segment k T p u x C := by
  obtain ⟨C,hC,cap⟩ := M.capacity hx c he
  have all : ∀ {J : Type} [Fintype J] (B : Table I J E), M.Agree B k ↔
      ∃ t ∈ Set.Icc (0 : ℝ) C, ∀ w z, M.gap B univ w z = t * p w * Complex.normSq (u z) := by
    intro J _ B
    constructor
    · intro h
      have r := M.same_ray B h size u hx (by rw [he,c.count])
      have sub := M.holds_of_gap B u x r
      rw [he] at sub
      obtain ⟨t,ht,eq⟩ := c.unique hk ((M.silent_iff B k).mp h x) sub
      have e : ∀ w z, M.gap B univ w z = t * p w * Complex.normSq (u z) := by
        intro w z
        rw [r w z,eq w]
      refine ⟨t,⟨ht,(cap t).mpr ?_⟩,e⟩
      intro w hw z
      have pos := mem_plus.mp hw
      have pw : p w = 1 := by rcases c.sign hk w with h|h|h <;> linarith
      have l := e w z
      rw [pw,mul_one] at l
      rw [← l,gap]
      exact sub_le_self _ (B.nonneg ..)
    · rintro ⟨t,_,e⟩
      apply (M.silent_iff B k).mpr
      intro z U hu A ha
      unfold proj
      have hh := c.silent U hu A ha
      unfold proj at hh
      rw [sum_congr rfl (fun w _ => e w z),← sum_mul,← mul_sum,hh,mul_zero,zero_mul]
  refine ⟨C,c,hx,he,hC,cap,all,?_⟩
  intro t ht
  have ok : ∀ w, M.Can u w (t * p w) := by
    intro w
    by_cases pos : 0 < p w
    · have pw : p w = 1 := by rcases c.sign hk w with h|h|h <;> linarith
      rw [pw,mul_one]
      exact (cap t).mp ht.2 w (mem_plus.mpr pos)
    · intro z
      exact (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos ht.1 (le_of_not_gt pos))
        (Complex.normSq_nonneg _)).trans (M.nonneg ..)
  obtain ⟨B,eq⟩ := M.realize u hx _ ok
  exact ⟨B,(all B).mpr ⟨t,ht,eq⟩,eq⟩

theorem classification {k m : ℕ} (hk : 2 ≤ k) (ic : M.IndependentWords m)
    (size : Fintype.card V < 2*2^k) (tight : Fintype.card V + 1 = 2^k + m)
    (h : M.Agree N k) (bad : ∃ A x, M.mass univ A x ≠ N.mass univ A x) :
    ∃ T p u x C, M.Segment k T p u x C := by
  obtain ⟨u,x,hx,ray,lb⟩ := M.normalized_ray N h size bad
  obtain ⟨T,ht,ne⟩ := M.differing N h size bad u x ray
  have lim := M.limit ic tight u hx
  have sub := M.holds_of_gap N u x ray
  obtain ⟨p,c,hp,_⟩ := cube_of_min ((M.silent_iff N k).mp h x) ht
    ((card_le_card sub).trans lim) ne
  have he := (eq_of_subset_of_card_le sub (lim.trans lb)).symm.trans hp.symm
  exact ⟨T,p,u,x,M.from_cube hk size hx c he⟩

/-- Conditional error law. Both devices fit the exact lower-order data.
The all-yes event on T controls every full word. A finite probe ensemble
can include weights by absorbing their square roots into the inputs. -/
theorem calibration {k : ℕ} {T : Finset I} {p : Finset I → ℝ} {u : E →ₗ[ℂ] ℂ}
    {x : E} {C : ℝ} (s : M.Segment k T p u x C) (hk : 2 ≤ k)
    {J L : Type} [Fintype J] [Fintype L] (B : Table I J E)
    (h : M.Agree N k) (h' : M.Agree B k) (probe : L → E) (w : Finset I) (y : E) :
    |N.gap B univ w y| * (∑ i, Complex.normSq (u (probe i))) ≤
      |∑ i, N.gap B T T (probe i)| * Complex.normSq (u y) := by
  obtain ⟨t,_,l⟩ := (s.complete N).mp h
  obtain ⟨r,_,m⟩ := (s.complete B).mp h'
  have d : ∀ v z, N.gap B univ v z = p v * ((r-t) * Complex.normSq (u z)) := by
    intro v z
    have a := l v z
    have b := m v z
    unfold gap at a b ⊢
    linarith
  have eq : ∀ z, N.gap B T T z = proj p T T * ((r-t) * Complex.normSq (u z)) := by
    intro z
    rw [← gap_proj]
    unfold proj
    rw [sum_congr rfl (fun a _ => d a z),sum_mul]
  have a : |proj p T T| = 1 :=
    (abs_proj (f := p) (T := T) (fun U _ lt => s.cube.silent U
      (by have := s.cube.size; omega)) (Subset.refl _)).trans s.cube.origin
  have b : |p w| ≤ 1 := by
    rcases s.cube.sign hk w with hw|hw|hw <;> simp [hw]
  have nn : 0 ≤ ∑ i, Complex.normSq (u (probe i)) :=
    sum_nonneg fun _ _ => Complex.normSq_nonneg _
  simp only [eq,← mul_sum,d,abs_mul,a,abs_of_nonneg nn,abs_of_nonneg (Complex.normSq_nonneg _)]
  calc
    _ ≤ 1 * (|r - t| * Complex.normSq (u y)) * (∑ i, Complex.normSq (u (probe i))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b
        (mul_nonneg (abs_nonneg _) (Complex.normSq_nonneg _))) nn
    _ = _ := by ring

end Table
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
