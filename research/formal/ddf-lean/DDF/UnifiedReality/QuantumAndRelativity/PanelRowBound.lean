module

public import DDF.UnifiedReality.QuantumAndRelativity.PanelRows

/-!
# Rigidity below twice the parity size

Below 2^(k+1) rows all full-word differences lie on one rank-one line.
Adding a reader cannot expose another direction. Such a change would need
at least 2^k transverse cells in addition to 2^k positive cells. This gives
a sharp reconstruction bound in terms of the real dimension of the span
of the complete word effects. Only the first table is subject to a budget.
-/

@[expose] public section

set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset
noncomputable section
open scoped Classical

variable {I V W E : Type} [DecidableEq I] [Fintype V] [Fintype W]
  [AddCommGroup E] [Module ℂ E]

namespace Table

variable (M : Table I V E) (N : Table I W E)

/-- A positive singleton forces the common discrepancy to vanish on its kernel. -/
private theorem line {T : Finset I} {P : Finset (Finset I)} {H : E → ℝ} {x : E}
    (sub : P ⊆ T.powerset) (small : Fintype.card V < 2 * P.card)
    (pos : 0 < H x) (nn : ∀ y, 0 ≤ H y)
    (eq : ∀ A ∈ P, M.gap N T A = H) :
    ∃ u : E →ₗ[ℂ] ℂ, u x ≠ 0 ∧ ∀ z, u z = 0 → H z = 0 ∧ ∀ y, H (y + z) = H y := by
  obtain ⟨A,hA,hc⟩ : ∃ A ∈ P, (M.bucket T A).card ≤ 1 := by
    by_contra! h
    have hl : 2 * P.card ≤ ∑ A ∈ P, (M.bucket T A).card := by
      simpa [mul_comm] using sum_le_sum (s := P) (f := fun _ => 2)
        (g := fun A => (M.bucket T A).card) h
    exact small.not_ge (hl.trans ((sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => Nat.zero_le _)).trans_eq (M.sum_bucket T)))
  have pm : 0 < M.mass T A x := by
    have hx := congrFun (eq A hA) x
    unfold gap at hx
    linarith [N.nonneg T A x]
  obtain ⟨v,hv⟩ : (M.bucket T A).Nonempty := by
    by_contra! empty
    simp [mass,empty] at pm
  have e : M.bucket T A = {v} := by
    ext w
    exact ⟨fun hw => mem_singleton.mpr (card_le_one.mp hc w hw v hv),
      fun hw => (mem_singleton.mp hw).symm ▸ hv⟩
  refine ⟨M.row v, ?_, ?_⟩
  · simpa [mass,e,Complex.normSq_pos] using pm
  · intro z hz
    have hh := congrFun (eq A hA) z
    have ez : M.mass T A z = 0 := by simp [mass,e,hz]
    unfold gap at hh
    have nz : N.mass T A z = 0 := by linarith [nn z,N.nonneg T A z]
    refine ⟨by linarith, ?_⟩
    intro y
    rw [← eq A hA]
    have ne : N.mass T A (y + z) = N.mass T A y :=
      sum_congr rfl (fun w hw => by simp [N.vanish nz w hw])
    simp [gap,ne]
    simp [mass,e,hz]


private theorem coarse {S T B : Finset I} (h : S ⊆ T) (x : E) :
    ∑ A ∈ T.powerset with A ∩ S = B, M.mass T A x = M.mass S B x := by
  have f := sum_fiberwise_of_maps_to (s := M.bucket S B) (t := T.powerset)
    (g := fun v => M.label v ∩ T) (fun _ _ => mem_powerset.mpr inter_subset_right)
    (fun v => Complex.normSq (M.row v x))
  rw [sum_filter, mass, ← f]
  refine sum_congr rfl fun A _ => ?_
  by_cases he : A ∩ S = B
  · rw [ite_eq_left he]
    unfold mass
    congr 1
    ext v
    simp only [bucket,mem_filter,mem_univ,true_and]
    exact ⟨fun hv => ⟨by rw [← he,← hv,inter_assoc,inter_eq_right.mpr h],hv⟩,And.right⟩
  · rw [ite_eq_right he]
    symm
    apply sum_eq_zero
    intro v hv
    obtain ⟨hv,heq⟩ := mem_filter.mp hv
    exact (he (by rw [← heq,inter_assoc,inter_eq_right.mpr h]; exact (mem_filter.mp hv).2)).elim

private theorem coarse_gap {S T B : Finset I} (h : S ⊆ T) (x : E) :
    ∑ A ∈ T.powerset with A ∩ S = B, M.gap N T A x = M.gap N S B x := by
  simp only [gap,sum_sub_distrib,M.coarse h,N.coarse h]

/-- Projection cannot increase the number of strictly positive cells. -/
private theorem positives {T U : Finset I} (x : E) (h : T ⊆ U)
    {P : Finset (Finset I)}
    (hp : ∀ A ∈ P, 0 < M.gap N T A x) :
    P.card ≤ (U.powerset.filter (fun A => 0 < M.gap N U A x)).card := by
  apply le_trans _ (card_image_le (f := fun A => A ∩ T))
  apply card_le_card
  intro A ha
  have p := hp A ha
  rw [← M.coarse_gap N h] at p
  by_contra hn
  apply p.not_ge
  refine sum_nonpos fun B hb => le_of_not_gt fun he => ?_
  exact hn (mem_image.mpr ⟨B, mem_filter.mpr ⟨(mem_filter.mp hb).1,he⟩,(mem_filter.mp hb).2⟩)

/-- Any two inputs seeing different discrepancies require at least
2^(k+1) such disagreements on the given panel. -/
private theorem spread {k : ℕ} (h : M.Agree N k) (T : Finset I) (x y : E)
    (bad : ∃ A ∈ T.powerset, M.gap N T A x ≠ M.gap N T A y) :
    2 * 2 ^ k ≤ (T.powerset.filter (fun A => M.gap N T A x ≠ M.gap N T A y)).card := by
  let D := fun U A => M.gap N U A x - M.gap N U A y
  let F := T.powerset.filter (fun U => ∃ A ∈ U.powerset, D U A ≠ 0)
  have hf : F.Nonempty := by
    obtain ⟨A,hA,he⟩ := bad
    exact ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),A,hA,sub_ne_zero.mpr he⟩⟩
  obtain ⟨U,hu,hm⟩ := exists_min_image F card hf
  obtain ⟨ht,A,ha,hx⟩ := mem_filter.mp hu
  have sub := mem_powerset.mp ht
  have lt : k + 1 ≤ U.card := by
    by_contra! hn
    have lo : U.card ≤ k := by omega
    exact hx (by simp [D,gap,h U lo A ha])
  have alt : ∀ B ⊆ U, D U B = 0 ↔ D U ∅ = 0 := by
    intro B hb
    induction B using Finset.induction_on with
    | empty => rfl
    | @insert i B hi ih =>
      obtain ⟨hit,hB⟩ := insert_subset_iff.mp hb
      have he : B ⊆ U.erase i := fun j hj => mem_erase.mpr
        ⟨by rintro rfl; contradiction,hB hj⟩
      have hn : D (U.erase i) B = 0 := by
        by_contra heq
        exact (card_erase_lt_of_mem hit).not_ge (hm _ (mem_filter.mpr
          ⟨mem_powerset.mpr ((erase_subset i U).trans sub),B,mem_powerset.mpr he,heq⟩))
      rw [← ih hB]
      unfold D gap at hn ⊢
      constructor <;> intro hh <;> linarith [M.split_cell hit hi x,N.split_cell hit hi x,
        M.split_cell hit hi y,N.split_cell hit hi y]
  have all : ∀ B ∈ U.powerset, D U B ≠ 0 := by
    intro B hb he
    exact hx ((alt A (mem_powerset.mp ha)).mpr ((alt B (mem_powerset.mp hb)).mp he))
  have lower : 2 * 2^k ≤ U.powerset.card := by
    rw [card_powerset,mul_comm,← pow_succ]
    exact pow_le_pow_right₀ (by decide) lt
  refine lower.trans (le_trans ?_ (card_image_le (f := fun B => B ∩ U)))
  apply card_le_card
  intro B hb
  by_contra hn
  apply all B hb
  unfold D
  rw [← M.coarse_gap N sub x,← M.coarse_gap N sub y,sub_eq_zero]
  refine sum_congr rfl fun C hc => ?_
  by_contra hne
  exact hn (mem_image.mpr ⟨C,mem_filter.mpr ⟨(mem_filter.mp hc).1,hne⟩,(mem_filter.mp hc).2⟩)

/-- All gap functions on panel T are constant under translation by ker u. -/
def Along (T : Finset I) (u : E →ₗ[ℂ] ℂ) : Prop :=
  ∀ A ∈ T.powerset, ∀ z, u z = 0 → ∀ x, M.gap N T A (x+z) = M.gap N T A x

private def mixed (T : Finset I) (u : E →ₗ[ℂ] ℂ) :=
  T.powerset.filter (fun A => ∃ v ∈ M.bucket T A, Transverse u (M.row v))

/-- Each positive cell costs one row in addition to any transverse direction. -/
private theorem cost {T : Finset I} {u : E →ₗ[ℂ] ℂ} (a : M.Along N T u) (x : E) :
    (T.powerset.filter (fun A => 0 < M.gap N T A x)).card +
      (M.mixed T u).card ≤ Fintype.card V := by
  unfold mixed
  rw [card_filter,card_filter,← sum_add_distrib,← M.sum_bucket T]
  refine sum_le_sum fun A hA => ?_
  by_cases pos : 0 < M.gap N T A x
  · have lb : 1 ≤ (M.bucket T A).card := by
      by_contra! hn
      have emp := card_eq_zero.mp (show (M.bucket T A).card = 0 by omega)
      have e : M.mass T A x = 0 := by simp [mass,emp]
      unfold gap at pos
      linarith [N.nonneg T A x]
    rw [ite_eq_left pos]
    split
    next hh =>
      obtain ⟨v,hv,ht⟩ := hh
      by_contra! low
      have e : M.bucket T A = {v} := by
        ext w
        exact ⟨fun hw => mem_singleton.mpr (card_le_one.mp (by omega) w hw v hv),
          fun hw => (mem_singleton.mp hw).symm ▸ hv⟩
      obtain ⟨z,hu,hn⟩ := cancel_input u _ ht x
      have e0 : M.mass T A (x + z) = 0 := by simp [mass,e,hn,-map_add]
      rw [← a A hA z hu x] at pos
      unfold gap at pos
      linarith [N.nonneg T A (x+z)]
    next => exact lb
  · rw [ite_eq_right pos]
    split
    next hh =>
      obtain ⟨v,hv,_⟩ := hh
      exact card_pos.mpr ⟨v,hv⟩
    next => exact Nat.zero_le _

private theorem locked {T A : Finset I} {u : E →ₗ[ℂ] ℂ} (a : M.Along N T u)
    (ha : A ∈ T.powerset) (hn : A ∉ M.mixed T u) {z : E} (hz : u z = 0) :
    (∀ v ∈ M.bucket T A, M.row v z = 0) ∧ (∀ v ∈ N.bucket T A, N.row v z = 0) := by
  have l : ∀ v ∈ M.bucket T A, M.row v z = 0 := by
    intro v hv
    by_contra ne
    exact hn (mem_filter.mpr ⟨ha,v,hv,z,hz,ne⟩)
  have me : M.mass T A z = 0 := sum_eq_zero fun v hv => by simp [l v hv]
  have e := a A ha z hz 0
  have z0 : M.gap N T A 0 = 0 := by simp [gap,mass]
  rw [zero_add,z0] at e
  exact ⟨l,N.vanish ((sub_eq_zero.mp e).symm.trans me)⟩

private theorem restrict_const {T B A : Finset I} (i : I) (he : A = B ∩ T)
    {z : E} (h : ∀ v ∈ M.bucket T A, M.row v z = 0) (x : E) :
    M.mass (insert i T) B (x+z) = M.mass (insert i T) B x := by
  refine sum_congr rfl fun v hv => ?_
  have e : v ∈ M.bucket T A := by
    rw [he,← (mem_filter.mp hv).2,inter_assoc,inter_eq_right.mpr (subset_insert i T)]
    simp [bucket]
  simp [h v e]

/-- One extra reader can split each transverse cell in at most two.
A new direction would require twice as many cells as are available. -/
private theorem extend_line {k : ℕ} (h : M.Agree N k) {T : Finset I} {u : E →ₗ[ℂ] ℂ}
    (a : M.Along N T u) (small : (M.mixed T u).card < 2^k) (i : I) :
    M.Along N (insert i T) u := by
  intro B hb z hz x
  by_contra ne
  have bound := M.spread N h (insert i T) (x+z) x ⟨B,hb,ne⟩
  let J := M.mixed T u
  have sub : ((insert i T).powerset.filter
      (fun A => M.gap N (insert i T) A (x+z) ≠ M.gap N (insert i T) A x)) ⊆
      J ∪ J.image (insert i) := by
    intro A ha
    obtain ⟨hs,hd⟩ := mem_filter.mp ha
    have hj : A ∩ T ∈ J := by
      by_contra hn
      obtain ⟨l,r⟩ := M.locked N a (mem_powerset.mpr inter_subset_right) hn hz
      exact hd (by rw [gap,gap,M.restrict_const i rfl l,N.restrict_const i rfl r])
    have ss := mem_powerset.mp hs
    by_cases hi : i ∈ A
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨A ∩ T,hj,by
        ext j
        simp only [mem_insert,mem_inter]
        have e := fun h : j ∈ A => mem_insert.mp (ss h)
        grind⟩))
    · have eq : A ∩ T = A := inter_eq_left.mpr (by
        intro j hj
        exact (mem_insert.mp (ss hj)).resolve_left (by rintro rfl; contradiction))
      exact mem_union.mpr (.inl (eq ▸ hj))
  have le := bound.trans ((card_le_card sub).trans (card_union_le _ _))
  have c : (J.image (insert i)).card ≤ J.card := card_image_le
  change J.card < 2^k at small
  omega

/-- Below twice the parity size all complete-word gaps are invariant
under the same codimension-one kernel. At least 2^k words have positive gap. -/
theorem rigid [Fintype I] {k : ℕ} (h : M.Agree N k)
    (size : Fintype.card V < 2 * 2^k)
    (bad : ∃ A x, M.mass univ A x ≠ N.mass univ A x) :
    ∃ (u : E →ₗ[ℂ] ℂ) (x : E), u x ≠ 0 ∧ M.Along N univ u ∧
      2^k ≤ (univ.powerset.filter (fun A => 0 < M.gap N univ A x)).card := by
  obtain ⟨T,P,H,x,sub,lb,pos,nn,eq,signs⟩ := M.core N h size bad
  obtain ⟨u,hx,hz⟩ := M.line N sub (by omega) pos nn eq
  have hp : ∀ A ∈ P, 0 < M.gap N T A x := fun A ha => by rwa [eq A ha]
  have more : ∀ S : Finset I, M.Along N (T ∪ S) u := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [union_empty]
      intro A ha z hzz y
      rcases signs A ha with e|e <;> simp [e,(hz z hzz).2 y]
    | @insert i S _ ih =>
      have c := M.cost N ih x
      have p := M.positives N x (show T ⊆ T ∪ S from subset_union_left) hp
      rw [union_insert]
      exact M.extend_line N h ih (by omega) i
  exact ⟨u,x,hx,by simpa using more univ,lb.trans (M.positives N x (subset_univ _) hp)⟩

/-- All disagreements factor through the same squared complex amplitude. -/
theorem common_ray [Fintype I] {k : ℕ} (h : M.Agree N k)
    (size : Fintype.card V < 2 * 2^k)
    (bad : ∃ A x, M.mass univ A x ≠ N.mass univ A x) :
    ∃ (u : E →ₗ[ℂ] ℂ) (x : E), u x ≠ 0 ∧
      ∀ A y, M.gap N univ A y = Complex.normSq (u y / u x) * M.gap N univ A x := by
  obtain ⟨u,x,hx,a,_⟩ := M.rigid N h size bad
  refine ⟨u,x,hx,?_⟩
  intro A y
  let c := u y / u x
  have he : u (y - c • x) = 0 := by simp [c,div_mul_cancel₀ _ hx]
  have ee := a A (mem_powerset.mpr (subset_univ _)) _ he (c • x)
  rw [add_sub_cancel] at ee
  rw [ee]
  simp only [gap,mass,map_smul,smul_eq_mul,map_mul,← mul_sum,← mul_sub,c]

/-- A full-rank probe is represented by a finite spanning ensemble, with
weights absorbed into the vectors. For each panel of k+1 readers only the
single all-yes frequency on that probe is needed, in addition to k-panel
calibration. Informational completeness of the detector is unnecessary. -/
theorem one_probe [Fintype I] {k : ℕ} {J : Type} [Fintype J]
    (h : M.Agree N k) (size : Fintype.card V < 2 * 2^k) (e : J → E)
    (faithful : ∀ u : E →ₗ[ℂ] ℂ, (∀ i, u (e i) = 0) → ∀ x, u x = 0)
    (yes : ∀ T : Finset I, T.card = k+1 →
      ∑ i, M.mass T T (e i) = ∑ i, N.mass T T (e i)) :
    ∀ A x, M.mass univ A x = N.mass univ A x := by
  by_contra! bad
  obtain ⟨u,x,hx,ray⟩ := M.common_ray N h size bad
  have total : 0 < ∑ i, Complex.normSq (u (e i) / u x) := by
    obtain ⟨j,hj⟩ : ∃ i, u (e i) ≠ 0 := by
      by_contra! hn
      exact hx (faithful u hn x)
    exact sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨j,mem_univ _,Complex.normSq_pos.mpr (div_ne_zero hj hx)⟩
  have lift : M.Agree N (k+1) := by
    intro T ht A ha y
    by_cases small : T.card ≤ k
    · exact h T small A ha y
    have te : T.card = k+1 := by omega
    have factor : ∀ z, M.gap N T T z = Complex.normSq (u z / u x) * M.gap N T T x := by
      intro z
      rw [← M.coarse_gap N (subset_univ T) z,← M.coarse_gap N (subset_univ T) x, mul_sum]
      exact sum_congr rfl fun B _ => ray B z
    have zero : ∑ i, M.gap N T T (e i) = 0 := by
      simp only [gap,sum_sub_distrib,yes T te,sub_self]
    have split : (∑ i, Complex.normSq (u (e i) / u x)) * M.gap N T T x = 0 := by
      rw [sum_mul,← zero]
      exact sum_congr rfl fun i _ => (factor (e i)).symm
    have vanish : M.gap N T T y = 0 := by
      rw [factor y,(mul_eq_zero.mp split).resolve_left total.ne',mul_zero]
    have alt := M.alternating N (T := T) (by
      intro S hs B hb z
      exact sub_eq_zero.mpr (h S (by omega) B hb z))
    apply sub_eq_zero.mp
    change M.gap N T A y = 0
    have hv : M.gap N T ∅ y = 0 := by
      rcases alt T (Subset.refl _) with a|a <;> simpa [a] using vanish
    rcases alt A (mem_powerset.mp ha) with b|b <;> simp [b,hv]
  have low : Fintype.card V < 2^(k+1) := by rwa [pow_succ,mul_comm]
  obtain ⟨v,y,_,a,p⟩ := M.rigid N lift (by omega) bad
  have c := M.cost N a y
  omega

private theorem budget [Fintype I] {m : ℕ} {u : E →ₗ[ℂ] ℂ} {x : E}
    (ic : M.IndependentWords m) (hx : u x ≠ 0) (a : M.Along N univ u) :
    (univ.powerset.filter (fun A => 0 < M.gap N univ A x)).card + m ≤
      Fintype.card V + 1 := by
  obtain ⟨R,hr,inj,ht⟩ := M.representatives ic u x hx
  have le : R.card ≤ (M.mixed univ u).card := by
    apply card_le_card_of_injOn M.label _ inj
    intro v hv
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), v,
      by simp [bucket],ht v hv⟩
  have c := M.cost N a x
  omega

/-- The second detector has no budget. Independence is imposed on word
effects after merging every repeated label, never on the raw list of rows. -/
theorem row_bound [Fintype I] {k m : ℕ} (h : M.Agree N k)
    (size : Fintype.card V < 2 * 2^k) (ic : M.IndependentWords m)
    (bad : ∃ A x, M.mass univ A x ≠ N.mass univ A x) :
    2^k + m ≤ Fintype.card V + 1 := by
  obtain ⟨u,x,hx,a,p⟩ := M.rigid N h size bad
  have c := M.budget N ic hx a
  omega

/-- At the boundary, exactly 2^k complete labels have positive difference.
This is a one-sided count, with no bound on the second table. -/
theorem equality_support [Fintype I] {k m : ℕ} (h : M.Agree N k)
    (size : Fintype.card V < 2 * 2^k) (ic : M.IndependentWords m)
    (tight : Fintype.card V + 1 = 2^k + m)
    (bad : ∃ A x, M.mass univ A x ≠ N.mass univ A x) :
    ∃ (u : E →ₗ[ℂ] ℂ) (x : E), u x ≠ 0 ∧ M.Along N univ u ∧
      (univ.powerset.filter (fun A => 0 < M.gap N univ A x)).card = 2^k := by
  obtain ⟨u,x,hx,a,p⟩ := M.rigid N h size bad
  have c := M.budget N ic hx a
  exact ⟨u,x,hx,a,by omega⟩

theorem reconstruct [Fintype I] {k m : ℕ} (h : M.Agree N k)
    (size : Fintype.card V < 2 * 2^k) (small : Fintype.card V + 1 < 2^k + m)
    (ic : M.IndependentWords m) : ∀ A x, M.mass univ A x = N.mass univ A x := by
  by_contra! bad
  exact small.not_ge (M.row_bound N h size ic bad)

/-- Pairwise data determine any qubit measurement with at most six scalar rows
and four linearly independent complete-word effects. -/
theorem six_rows [Fintype I] (agree : M.Agree N 2) (size : Fintype.card V ≤ 6)
    (ic : M.IndependentWords 4) :
    ∀ A x, M.mass univ A x = N.mass univ A x :=
  M.reconstruct N agree (by norm_num; omega) (by norm_num; omega) ic

end Table
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows

end
