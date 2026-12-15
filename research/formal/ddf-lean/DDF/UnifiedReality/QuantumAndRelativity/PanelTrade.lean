module

public import DDF.UnifiedReality.QuantumAndRelativity.PanelRowBound

/-!
# One-sided equality in the signed binary marginal bound

If a nonzero projection onto k+1 readers has the minimum number of
positive words, every extra bit on the pair hull is constant, copied or
complemented. This forces every compatible signed change onto a single ray.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset
noncomputable section
open scoped Classical
variable {I : Type} [DecidableEq I] [Fintype I]
namespace Trade
variable {k : ℕ} {T A : Finset I} {f g : Finset I → ℝ}

/-- Signed mass over an exact answer to a panel. -/
def proj (f : Finset I → ℝ) (T A : Finset I) : ℝ :=
  ∑ w with w ∩ T = A, f w

def Silent (f : Finset I → ℝ) (k : ℕ) : Prop :=
  ∀ T : Finset I, T.card ≤ k → ∀ A ⊆ T, proj f T A = 0

def plus (f : Finset I → ℝ) : Finset (Finset I) := {w | 0 < f w}

omit [DecidableEq I] in
theorem mem_plus {w : Finset I} : w ∈ plus f ↔ 0 < f w := by simp [plus]

def bit (f : Finset I → ℝ) (i : I) (b : Prop) (w : Finset I) : ℝ :=
  if i ∈ w ↔ b then f w else 0

theorem split (f : Finset I → ℝ) (i : I) (T A : Finset I) :
    proj (bit f i True) T A + proj (bit f i False) T A = proj f T A := by
  unfold proj
  rw [← sum_add_distrib]
  exact sum_congr rfl fun w _ => by by_cases h : i ∈ w <;> simp [bit,h]

theorem slice (f : Finset I → ℝ) (i : I) (b : Prop) (T A : Finset I)
    (out : i ∉ T) (ha : A ⊆ T) :
    proj (bit f i b) T A = proj f (insert i T) (if b then insert i A else A) := by
  have hi : i ∉ A := fun h => out (ha h)
  unfold proj
  simp only [bit, ← sum_filter,filter_filter]
  congr 1
  ext w
  simp only [mem_filter,mem_univ,true_and]
  by_cases e : i ∈ w
  · rw [inter_insert_of_mem e]
    have h : i ∉ w ∩ T := fun hm => out (mem_inter.mp hm).2
    by_cases hb : b
    · simp [e,hb]
      exact ⟨congrArg _, fun eq => by simpa [h,hi] using congrArg (fun s => s.erase i) eq⟩
    · have ne : insert i (w ∩ T) ≠ A := fun h => hi (h ▸ mem_insert_self ..)
      simp [e,hb,ne]
  · rw [inter_insert_of_notMem e]
    have ne : w ∩ T ≠ insert i A := fun h => e (mem_inter.mp
      (show i ∈ w ∩ T by rw [h]; simp)).1
    by_cases hb : b <;> simp [hb,e,ne]

theorem flip (h : ∀ U ⊆ T, U.card < T.card → ∀ B ⊆ U, proj f U B = 0)
    {i : I} (hi : i ∈ T) (ha : A ⊆ T) (hn : i ∉ A) :
    proj f T (insert i A) = -proj f T A := by
  have sub : A ⊆ T.erase i := by
    intro j hj
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,ha hj⟩
  have e := split f i (T.erase i) A
  rw [slice f _ True _ _ (notMem_erase _ _) sub, slice f _ False _ _ (notMem_erase _ _) sub,
    insert_erase hi, h _ (erase_subset ..) (card_erase_lt_of_mem hi) _ sub] at e
  simpa using eq_neg_of_add_eq_zero_left e

def Flat (f : Finset I → ℝ) (T : Finset I) :=
  ∀ U ⊆ T, U.card < T.card → ∀ B ⊆ U, proj f U B = 0

theorem parallel (h : Flat f T) (hg : Flat g T) (ha : A ⊆ T) :
    proj f T A * proj g T ∅ = proj g T A * proj f T ∅ := by
  induction A using Finset.induction_on with
  | empty => exact mul_comm ..
  | @insert i A hn ih =>
    obtain ⟨hi,hA⟩ := insert_subset_iff.mp ha
    rw [flip h hi hA hn,flip hg hi hA hn,neg_mul,neg_mul,ih hA]

theorem abs_proj (h : Flat f T) (ha : A ⊆ T) : |proj f T A| = |proj f T ∅| := by
  induction A using Finset.induction_on with
  | empty => rfl
  | @insert i A hn ih =>
    obtain ⟨hi,hA⟩ := insert_subset_iff.mp ha
    rw [flip h hi hA hn,abs_neg,ih hA]

theorem nonzero (h : Flat f T) (he : proj f T ∅ ≠ 0) (ha : A ⊆ T) :
    proj f T A ≠ 0 := abs_pos.mp (by rwa [abs_proj h ha, abs_pos])

theorem bit_flat (h : Silent f k) (ht : T.card ≤ k) (j : I) : Flat (bit f j True) T := by
  intro U _ lt B hb
  by_cases e : j ∈ U
  · have eq : proj (bit f j True) U B = if j ∈ B then proj f U B else 0 := by
      unfold proj
      have aux : ∀ w ∈ univ.filter (fun w : Finset I => w ∩ U = B),
          bit f j True w = if j ∈ B then f w else 0 := by
        intro w hw
        have hj : j ∈ B ↔ j ∈ w := by rw [← (mem_filter.mp hw).2]; simp [e]
        simp [bit,hj]
      rw [sum_congr rfl aux,sum_ite_irrel,sum_const_zero]
    rw [eq,h U (by omega) B hb]
    simp
  · rw [slice f j True _ _ e hb]
    apply h
    · rw [card_insert_of_notMem e]; omega
    · simpa using insert_subset_insert j hb

theorem positive_cell (h : 0 < proj f T A) :
    ∃ w ∈ plus f, w ∩ T = A := by
  by_contra! neg
  exact h.not_ge (sum_nonpos fun w hw => le_of_not_gt fun hp =>
    neg w (mem_plus.mpr hp) (mem_filter.mp hw).2)

theorem choose_bit (h : Silent f k) (ht : T.card ≤ k) (ha : A ⊆ T)
    {j : I} (hn : proj (bit f j True) T A ≠ 0) :
    ∃ w ∈ plus f, w ∩ T = A ∧ (j ∈ w ↔ 0 < proj (bit f j True) T A) := by
  have e := split f j T A
  rw [h T ht A ha] at e
  rcases hn.lt_or_gt with neg|pos
  · obtain ⟨w,hw,he⟩ := positive_cell (show 0 < proj (bit f j False) T A by linarith)
    have hh := mem_plus.mp hw
    by_cases hj : j ∈ w
    · simp [bit,hj] at hh
    · exact ⟨w,mem_plus.mpr (by simpa [bit,hj] using hh),he,by simp [hj,neg.not_gt]⟩
  · obtain ⟨w,hw,he⟩ := positive_cell pos
    have hh := mem_plus.mp hw
    by_cases hj : j ∈ w
    · exact ⟨w,mem_plus.mpr (by simpa [bit,hj] using hh),he,by simp [hj,pos]⟩
    · simp [bit,hj] at hh

/-- A nonzero extra column on a k-panel fixes this bit on the positive
support, up to the sign of the alternating projection. -/
theorem forced (h : Silent f k) (ht : T.card = k) (bound : (plus f).card ≤ 2^k)
    {j : I} (nz : proj (bit f j True) T ∅ ≠ 0) :
    ∀ w ∈ plus f, j ∈ w ↔ 0 < proj (bit f j True) T (w ∩ T) := by
  have all := fun A (ha : A ⊆ T) => choose_bit h ht.le ha
    (nonzero (bit_flat h ht.le j) nz ha)
  have inj : Set.InjOn (fun w => w ∩ T) ↑(plus f) := by
    apply card_image_iff.mp
    apply le_antisymm card_image_le
    refine bound.trans ?_
    rw [← ht, ← card_powerset]
    apply card_le_card
    intro A ha
    obtain ⟨w,hw,he,_⟩ := all A (mem_powerset.mp ha)
    exact mem_image.mpr ⟨w,hw,he⟩
  intro w hw
  obtain ⟨z,hz,e,hh⟩ := all _ (inter_subset_right (s₁ := w))
  have ze : z = w := inj hz hw e
  subst z
  exact hh

theorem use_all (h : Flat f T) (ht : T.card = k+1) (nz : proj f T ∅ ≠ 0) :
    2^k ≤ (plus f).card := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
  have hc : (T.erase i).card = k := by rw [card_erase_of_mem hi,ht]; omega
  rw [← hc, ← card_powerset]
  apply le_trans _ (card_image_le (f := fun w => w ∩ T.erase i))
  apply card_le_card
  intro A ha
  have h1 := mem_powerset.mp ha
  have ha' := h1.trans (erase_subset i T)
  have miss : i ∉ A := fun hh => notMem_erase i T (h1 hh)
  have e := flip h hi ha' miss
  rcases (nonzero h nz ha').lt_or_gt with neg | pos
  · obtain ⟨w,hw,he⟩ := positive_cell (show 0 < proj f T (insert i A) by linarith)
    exact mem_image.mpr ⟨w,hw,by
      rw [← inter_eq_right.mpr (erase_subset i T),← inter_assoc,he]
      ext a; simp only [mem_inter,mem_erase,mem_insert]
      exact ⟨fun hh => hh.1.resolve_left hh.2.1, fun hh => ⟨Or.inr hh,mem_erase.mp (h1 hh)⟩⟩⟩
  · obtain ⟨w,hw,he⟩ := positive_cell pos
    exact mem_image.mpr ⟨w,hw,by rw [← inter_eq_right.mpr (erase_subset i T),← inter_assoc,he,
                                    inter_eq_left.mpr h1]⟩

theorem col (h : Silent f k) (ht : T.card = k+1) (bound : (plus f).card ≤ 2^k)
    (nz : proj f T ∅ ≠ 0) (j : I) :
    ∃ i ∈ T, ∀ v ∈ plus f, ∀ w ∈ plus f, (i ∈ v ↔ i ∈ w) → (j ∈ v ↔ j ∈ w) := by
  by_cases active : ∃ i ∈ T, proj (bit f j True) (T.erase i) ∅ ≠ 0
  · obtain ⟨i,hi,hj⟩ := active
    have hc : (T.erase i).card = k := by rw [card_erase_of_mem hi,ht]; omega
    have yes : proj (bit f i True) (T.erase i) ∅ ≠ 0 := by
      rw [slice f i _ _ _ (notMem_erase _ _) (empty_subset _), insert_erase hi]
      exact nonzero (fun U _ hu => h U (by omega)) nz (by simpa)
    refine ⟨i,hi,?_⟩
    intro v hv w hw same
    have hi' := bit_flat h hc.le i
    have hj' := bit_flat h hc.le j
    have ai := forced h hc bound yes
    have aj := forced h hc bound hj
    rw [ai v hv,ai w hw] at same
    have av := abs_proj hi' (inter_subset_right (s₁ := v))
    have aw := abs_proj hi' (inter_subset_right (s₁ := w))
    have eq : proj (bit f i True) (T.erase i) (v ∩ T.erase i) =
        proj (bit f i True) (T.erase i) (w ∩ T.erase i) := by
      by_cases a : 0 < proj (bit f i True) (T.erase i) (v ∩ T.erase i)
      · rw [abs_of_pos a] at av
        rw [abs_of_pos (same.mp a)] at aw
        exact av.trans aw.symm
      · rw [abs_of_nonpos (le_of_not_gt a)] at av
        rw [abs_of_nonpos (le_of_not_gt (mt same.mpr a))] at aw
        exact neg_injective (av.trans aw.symm)
    have l := parallel hj' hi' (inter_subset_right (s₁ := v))
    rw [eq] at l
    have r := parallel hj' hi' (inter_subset_right (s₁ := w))
    rw [aj v hv,aj w hw,mul_right_cancel₀ yes (l.trans r.symm)]
  · push Not at active
    have flat : Flat (bit f j True) T := by
      intro U hu lt B hb
      by_cases e : U.card = k
      · obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card lt
        have eq : U = T.erase i := eq_of_subset_of_card_le
          (fun a ha => mem_erase.mpr ⟨by rintro rfl; contradiction, hu ha⟩)
          (by rw [card_erase_of_mem hi]; omega)
        have z := active i hi
        rw [← eq] at z
        exact abs_eq_zero.mp ((abs_proj (bit_flat h e.le j) hb).trans (by rw [z,abs_zero]))
      · obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card lt
        have hc : (T.erase i).card = k := by rw [card_erase_of_mem hi,ht]; omega
        exact bit_flat h hc.le j U
          (fun a ha => mem_erase.mpr ⟨by rintro rfl; contradiction, hu ha⟩) (by omega) B hb
    have aux : ∃ b : Prop, Flat (bit f j b) T ∧ proj (bit f j b) T ∅ ≠ 0 := by
      by_cases z : proj (bit f j True) T ∅ = 0
      · refine ⟨False,?_,?_⟩
        · intro U hu lt B hb
          have e := split f j U B
          rw [flat U hu lt B hb, h U (by omega) B hb,zero_add] at e
          exact e
        · simpa [z] using (show proj (bit f j True) T ∅ + proj (bit f j False) T ∅ ≠ 0
            by rw [split]; exact nz)
      · exact ⟨True,flat,z⟩
    obtain ⟨b,fb,nb⟩ := aux
    have all : plus (bit f j b) = plus f := by
      refine eq_of_subset_of_card_le ?_ (bound.trans (use_all fb ht nb))
      intro w hw
      have := mem_plus.mp hw
      unfold bit at this
      split at this
      · exact mem_plus.mpr this
      · exact absurd this (lt_irrefl _)
    have const : ∀ w ∈ plus f, j ∈ w ↔ b := by
      rw [← all]
      intro w hw
      by_contra hn
      have := mem_plus.mp hw
      simp [bit,hn] at this
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
    exact ⟨i,hi,fun v hv w hw _ => (const v hv).trans (const w hw).symm⟩

/-- A word survives the pair constraints if every two-bit restriction
occurs in the positive support. -/
def Hull (S : Finset (Finset I)) (w : Finset I) : Prop :=
  ∀ U : Finset I, U.card ≤ 2 → ∃ v ∈ S, v ∩ U = w ∩ U

theorem support {S : Finset (Finset I)} (h : Silent g k) (hk : 2 ≤ k)
    (sub : plus g ⊆ S) {w : Finset I} (hw : g w ≠ 0) : Hull S w := by
  intro U hu
  by_contra! no
  have neg : ∀ v ∈ (univ : Finset (Finset I)).filter (fun v => v ∩ U = w ∩ U), g v ≤ 0 :=
    fun v hv => le_of_not_gt fun p => no v (sub (mem_plus.mpr p)) (mem_filter.mp hv).2
  have eq := h U (hu.trans hk) (w ∩ U) inter_subset_right
  exact hw ((sum_eq_zero_iff_of_nonpos neg).mp eq w (by simp))

/-- On the hull, a column is a constant, a copy, or a complemented copy.
The implication encodes all three cases without choosing an orientation. -/
def Columns (S : Finset (Finset I)) (T : Finset I) : Prop :=
  ∀ j : I, ∃ i ∈ T, ∀ v w, Hull S v → Hull S w → (i ∈ v ↔ i ∈ w) → (j ∈ v ↔ j ∈ w)

theorem columns (h : Silent f k) (ht : T.card = k+1) (bound : (plus f).card ≤ 2^k)
    (nz : proj f T ∅ ≠ 0) : Columns (plus f) T := by
  intro j
  obtain ⟨i,hi,dep⟩ := col h ht bound nz j
  refine ⟨i,hi,?_⟩
  intro v w hv hw e
  obtain ⟨a,ha,ea⟩ := hv {i,j} (by simpa using card_insert_le i ({j} : Finset I))
  obtain ⟨b,hb,eb⟩ := hw {i,j} (by simpa using card_insert_le i ({j} : Finset I))
  have both : ∀ {a v : Finset I}, a ∩ {i,j} = v ∩ {i,j} →
      (i ∈ a ↔ i ∈ v) ∧ (j ∈ a ↔ j ∈ v) := fun he =>
    ⟨by simpa using Finset.ext_iff.mp he i,by simpa using Finset.ext_iff.mp he j⟩
  exact (both ea).2.symm.trans ((dep a ha b hb
    ((both ea).1.trans (e.trans (both eb).1.symm))).trans (both eb).2)

theorem at_word {S : Finset (Finset I)} (cols : Columns S T)
    (h : Silent g k) (hk : 2 ≤ k) (sub : plus g ⊆ S) {w : Finset I} (hw : Hull S w) :
    proj g T (w ∩ T) = g w := by
  refine sum_eq_single_of_mem w (by simp) fun v hv ne => ?_
  by_contra hn
  refine ne (Finset.ext fun j => ?_)
  obtain ⟨i,hi,dep⟩ := cols j
  exact dep v w (support h hk sub hn) hw
    (by simpa [hi] using Finset.ext_iff.mp (mem_filter.mp hv).2 i)

theorem scale {S : Finset (Finset I)} (cols : Columns S T) (ht : T.card = k+1)
    (hk : 2 ≤ k) (h : Silent f k) (hg : Silent g k)
    (sub : plus f ⊆ S) (sub' : plus g ⊆ S) (w : Finset I) :
    g w * proj f T ∅ = f w * proj g T ∅ := by
  by_cases hw : Hull S w
  · rw [← at_word cols h hk sub hw,← at_word cols hg hk sub' hw]
    exact parallel (fun U _ lt => hg U (by omega)) (fun U _ lt => h U (by omega))
      inter_subset_right
  · have z : f w = 0 := by by_contra ne; exact hw (support h hk sub ne)
    have z' : g w = 0 := by by_contra ne; exact hw (support hg hk sub' ne)
    simp [z,z']

/-- The cube is encoded by its core and signed weights. Its projection
onto the core alternates between +1 and -1. Every other bit is determined
by one core bit. -/
structure Cube (k : ℕ) (T : Finset I) (p : Finset I → ℝ) : Prop where
  size : T.card = k+1
  silent : Silent p k
  origin : |proj p T ∅| = 1
  columns : Columns (plus p) T
  count : (plus p).card = 2^k

theorem mult (f : Finset I → ℝ) (c : ℝ) (T A : Finset I) :
    proj (fun w => c * f w) T A = c * proj f T A := by simp [proj,mul_sum]

theorem cube_of_min (h : Silent f k) (ht : T.card = k+1) (bound : (plus f).card ≤ 2^k)
    (nz : proj f T ∅ ≠ 0) :
    ∃ p, Cube k T p ∧ plus p = plus f ∧ ∀ w, f w = |proj f T ∅| * p w := by
  let c := |proj f T ∅|⁻¹
  let p := fun w => c * f w
  have pos : 0 < c := inv_pos.mpr (abs_pos.mpr nz)
  have ep : plus p = plus f := by
    ext w
    simp only [mem_plus,p,mul_pos_iff_of_pos_left pos]
  refine ⟨p,⟨ht,?_,?_,ep.symm ▸ columns h ht bound nz,?_⟩,ep,?_⟩
  · intro U hu A ha
    unfold p
    rw [mult,h U hu A ha,mul_zero]
  · unfold p
    rw [mult,abs_mul,abs_of_pos pos,inv_mul_cancel₀ (abs_ne_zero.mpr nz)]
  · rw [ep]
    exact le_antisymm bound (use_all (fun U _ lt => h U (by omega)) ht nz)
  · intro w
    unfold p c
    rw [← mul_assoc,mul_inv_cancel₀ (abs_ne_zero.mpr nz),one_mul]

theorem Cube.unit {p : Finset I → ℝ} (c : Cube k T p) (hk : 2 ≤ k)
    {w : Finset I} (hw : Hull (plus p) w) : |p w| = 1 := by
  rw [← at_word c.columns c.silent hk (Subset.refl _) hw]
  exact (abs_proj (f := p) (T := T) (fun U _ lt => c.silent U (by have := c.size; omega))
    inter_subset_right).trans c.origin

theorem Cube.sign {p : Finset I → ℝ} (c : Cube k T p) (hk : 2 ≤ k) (w : Finset I) :
    p w = 0 ∨ p w = 1 ∨ p w = -1 := by
  by_cases hw : p w = 0
  · exact Or.inl hw
  have eq := c.unit hk (support c.silent hk (Subset.refl _) hw)
  rcases le_total 0 (p w) with h|h
  · rw [abs_of_nonneg h] at eq; exact Or.inr (.inl eq)
  · rw [abs_of_nonpos h] at eq; exact Or.inr (.inr (by linarith))

theorem Cube.unique {p : Finset I → ℝ} (c : Cube k T p) (hk : 2 ≤ k)
    (hg : Silent g k) (sub : plus g ⊆ plus p) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ w, g w = t * p w := by
  have ne : proj p T ∅ ≠ 0 := abs_pos.mp (by rw [c.origin]; norm_num)
  let t := proj g T ∅ / proj p T ∅
  have eq : ∀ w, g w = t * p w := by
    intro w
    apply mul_right_cancel₀ ne
    rw [scale c.columns c.size hk c.silent hg (Subset.refl _) sub]
    unfold t
    field_simp
  refine ⟨t,le_of_not_gt fun neg => ?_,eq⟩
  have all : ∀ w, g w ≤ 0 := by
    intro w
    by_contra! pos
    have hp := mem_plus.mp (sub (mem_plus.mpr pos))
    exact (mul_neg_of_neg_of_pos neg hp).not_ge (by rw [← eq]; exact pos.le)
  have sum0 := hg ∅ (by simp) ∅ (by simp)
  have z : ∀ w, g w = 0 := by
    simpa [proj,sum_eq_zero_iff_of_nonpos (fun w _ => all w)] using sum0
  have : proj g T ∅ = 0 := sum_eq_zero fun w _ => z w
  simp [t,this] at neg

end Trade
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
