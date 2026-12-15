module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Binary panels of complex amplitude rows

The first differing projection of two row tables is an alternating cube.
One empty cell fixes the sign across *all* inputs. We also extract independent
word representatives outside a fixed amplitude line, even with repeated labels.
The row budget and the sharp qubit example are in PanelRowBound and SevenRows.
-/

@[expose] public section

set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset
noncomputable section
open scoped Classical

variable {I V W E : Type} [DecidableEq I] [Fintype V] [Fintype W]
  [AddCommGroup E] [Module ℂ E]
/-- One complex amplitude per row. Multiple rows may carry the same word.
Normalization is needed only when interpreting the table as a detector. -/
structure Table (I V E : Type) [AddCommGroup E] [Module ℂ E] where
  label : V → Finset I
  row : V → E →ₗ[ℂ] ℂ

namespace Table

variable (M : Table I V E) (N : Table I W E)

/-- The rows giving exactly answer A among the readers T. -/
def bucket (T A : Finset I) : Finset V := {v | M.label v ∩ T = A}

/-- Unnormalized probability on a pure input. -/
def mass (T A : Finset I) (x : E) : ℝ :=
  ∑ v ∈ M.bucket T A, Complex.normSq (M.row v x)

def gap (T A : Finset I) (x : E) : ℝ := M.mass T A x - N.mass T A x

def Agree (k : ℕ) : Prop :=
  ∀ T : Finset I, T.card ≤ k → ∀ A ∈ T.powerset, ∀ x, M.mass T A x = N.mass T A x

/-- An explicit lower bound on the dimension of the real span of the word effects. -/
def IndependentWords [Fintype I] (m : ℕ) : Prop :=
  ∃ a : Fin m → Finset I, ∀ c : Fin m → ℝ,
    (∀ x, ∑ i, c i * M.mass univ (a i) x = 0) → ∀ i, c i = 0

theorem nonneg (T A : Finset I) (x : E) : 0 ≤ M.mass T A x :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem vanish {T A : Finset I} {x : E} (h : M.mass T A x = 0) :
    ∀ v ∈ M.bucket T A, M.row v x = 0 :=
  fun v hv => Complex.normSq_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp h v hv)

theorem sum_bucket (T : Finset I) :
    ∑ A ∈ T.powerset, (M.bucket T A).card = Fintype.card V := by
  simpa [bucket] using sum_fiberwise_of_maps_to
    (s := (univ : Finset V)) (t := T.powerset) (g := fun v => M.label v ∩ T)
    (fun _ _ => mem_powerset.mpr inter_subset_right) (fun _ => (1 : ℕ))

theorem total (T : Finset I) (x : E) :
    ∑ A ∈ T.powerset, M.mass T A x = M.mass ∅ ∅ x := by
  simpa [mass, bucket] using sum_fiberwise_of_maps_to
    (s := (univ : Finset V)) (t := T.powerset) (g := fun v => M.label v ∩ T)
    (fun _ _ => mem_powerset.mpr inter_subset_right) (fun v => Complex.normSq (M.row v x))

theorem split_cell {T A : Finset I} {i : I}
    (hi : i ∈ T) (ha : i ∉ A) (x : E) :
    M.mass T A x + M.mass T (insert i A) x = M.mass (T.erase i) A x := by
  simp only [mass, bucket, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  have e : (M.label v ∩ T) ∩ T.erase i = M.label v ∩ T.erase i := by
    ext; simp only [mem_inter, mem_erase]; tauto
  have l : M.label v ∩ T.erase i = A ↔
      M.label v ∩ T = A ∨ M.label v ∩ T = insert i A := by
    constructor
    · intro h
      by_cases hv : i ∈ M.label v
      · right; rw [← h]; ext; simp only [mem_inter, mem_erase, mem_insert]; grind
      · left; rw [← h]; ext; simp only [mem_inter, mem_erase]; grind
    · rintro (h|h)
      · rw [← e, h]
        have sub : A ⊆ T := h ▸ inter_subset_right (s₁ := M.label v)
        ext j; simp only [mem_inter, mem_erase]; exact ⟨fun a => a.1,
          fun a => ⟨a, by rintro rfl; contradiction, sub a⟩⟩
      · rw [← e, h]
        have sub : insert i A ⊆ T := h ▸ inter_subset_right (s₁ := M.label v)
        ext j; simp only [mem_inter, mem_erase, mem_insert]
        exact ⟨fun a => a.1.resolve_left a.2.1, fun a =>
          ⟨Or.inr a, by rintro rfl; contradiction, sub (mem_insert_of_mem a)⟩⟩
  have ne : A ≠ insert i A := fun h => ha (h.symm ▸ mem_insert_self ..)
  simp only [l]
  split_ifs <;> grind

/-- At the first disagreement the entire cube alternates, simultaneously for every input. -/
theorem alternating {T : Finset I}
    (h : ∀ S : Finset I, S.card < T.card → ∀ A ∈ S.powerset, ∀ x, M.gap N S A x = 0)
    (A : Finset I) (ha : A ⊆ T) :
    M.gap N T A = M.gap N T ∅ ∨ M.gap N T A = - M.gap N T ∅ := by
  induction A using Finset.induction_on with
  | empty => exact Or.inl rfl
  | @insert i A hi ih =>
    obtain ⟨hit, hA⟩ := insert_subset_iff.mp ha
    have he : A ⊆ T.erase i := fun j hj => mem_erase.mpr
      ⟨by rintro rfl; contradiction, hA hj⟩
    have hs : M.gap N T (insert i A) = -M.gap N T A := by
      funext x
      have hd := h _ (card_erase_lt_of_mem hit) A (mem_powerset.mpr he) x
      simp only [gap, Pi.neg_apply] at hd ⊢
      linarith [M.split_cell hit hi x, N.split_cell hit hi x]
    rw [hs]
    rcases ih hA with e | e <;> simp [e]

/-- The first disagreement contains a whole parity class of positive gaps.
An empty cell on the first side forces a common sign for all input vectors. -/
theorem core [Fintype I] {k : ℕ} (h : M.Agree N k)
    (small : Fintype.card V < 2 * 2 ^ k)
    (bad : ∃ A x, M.mass univ A x ≠ N.mass univ A x) :
    ∃ (T : Finset I) (P : Finset (Finset I)) (H : E → ℝ) (x : E),
      P ⊆ T.powerset ∧ 2 ^ k ≤ P.card ∧ 0 < H x ∧ (∀ y, 0 ≤ H y) ∧
      (∀ A ∈ P, M.gap N T A = H) ∧
      (∀ A ∈ T.powerset, M.gap N T A = H ∨ M.gap N T A = -H) := by
  let F := (univ : Finset (Finset I)).filter (fun T => ∃ A ∈ T.powerset, ∃ x, M.gap N T A x ≠ 0)
  have hF : F.Nonempty := by
    obtain ⟨A,x,hax⟩ := bad
    exact ⟨univ, mem_filter.mpr ⟨mem_univ _, A, mem_powerset.mpr (subset_univ _),
      x, sub_ne_zero.mpr hax⟩⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_image F card hF
  obtain ⟨A,ha,x,hx⟩ := (mem_filter.mp hT).2
  have ht : k + 1 ≤ T.card := by
    by_contra! lt
    exact hx (sub_eq_zero.mpr (h T (by omega) A ha x))
  have size : 2 * 2 ^ k ≤ T.powerset.card := by
    rw [card_powerset, mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ (by decide) ht
  have alt := M.alternating N (T := T) (by
    intro S hs B hb y
    by_contra hn
    exact hs.not_ge (hmin S (mem_filter.mpr ⟨mem_univ _,B,hb,y,hn⟩)))
  obtain ⟨B,hb,empty⟩ : ∃ B ∈ T.powerset, M.bucket T B = ∅ := by
    by_contra! full
    have e : T.powerset.card ≤ Fintype.card V := by
      rw [← M.sum_bucket T]
      simpa using sum_le_sum (s := T.powerset) (f := fun _ => 1)
        (g := fun B => (M.bucket T B).card)
        (fun B hB => card_pos.mpr (full B hB))
    omega
  let H := -M.gap N T B
  have nn : ∀ y, 0 ≤ H y := by
    intro y
    have ez : M.mass T B y = 0 := by simp [mass, empty]
    simpa [H, gap, ez] using N.nonneg T B y
  have signs : ∀ C ∈ T.powerset, M.gap N T C = H ∨ M.gap N T C = -H := by
    intro C hc
    rcases alt B (mem_powerset.mp hb) with l|l <;>
      rcases alt C (mem_powerset.mp hc) with j|j <;> simp [H,l,j]
  have pos : 0 < H x := by
    refine lt_of_le_of_ne (nn x) fun he => hx ?_
    rcases signs A ha with e|e <;> simp [e, ← he]
  let P := T.powerset.filter (fun C => M.gap N T C = H)
  have eq : ∀ C ∈ P, M.gap N T C = H := fun _ hc => (mem_filter.mp hc).2
  refine ⟨T,P,H,x,filter_subset ..,?_,pos,nn,eq,signs⟩
  let Q := T.powerset.filter (fun C => ¬ M.gap N T C = H)
  have eq' : ∀ C ∈ Q, M.gap N T C = -H := fun C hc =>
    (signs C (mem_filter.mp hc).1).resolve_left (mem_filter.mp hc).2
  have total0 : ∑ C ∈ T.powerset, M.gap N T C x = 0 := by
    simp only [gap, sum_sub_distrib, total]
    exact sub_eq_zero.mpr (h ∅ (by simp) ∅ (by simp) x)
  have calc0 : (P.card : ℝ) * H x + (Q.card : ℝ) * -H x = 0 := by
    rw [← total0, ← sum_filter_add_sum_filter_not T.powerset (fun C => M.gap N T C = H)]
    change _ = (∑ C ∈ P, M.gap N T C x) + ∑ C ∈ Q, M.gap N T C x
    congr 1
    · rw [sum_congr rfl (g := fun _ => H x) (fun C hc => congrFun (eq C hc) x)]
      simp
    · rw [sum_congr rfl (g := fun _ => -H x) (fun C hc => congrFun (eq' C hc) x)]
      simp
  have card : P.card = Q.card := by
    have ee : (P.card : ℝ) = Q.card := mul_right_cancel₀ pos.ne' (by linarith)
    exact_mod_cast ee
  have add : P.card + Q.card = T.powerset.card := card_filter_add_card_filter_not ..
  omega

/-- A row is transverse if it can see some vector invisible to u. -/
def Transverse (u v : E →ₗ[ℂ] ℂ) : Prop := ∃ z, u z = 0 ∧ v z ≠ 0

theorem cancel_input (u v : E →ₗ[ℂ] ℂ) (h : Transverse u v) (x : E) :
    ∃ z, u z = 0 ∧ v (x + z) = 0 := by
  obtain ⟨y,hy,hn⟩ := h
  refine ⟨(-v x / v y) • y, by simp [hy], ?_⟩
  simp [div_mul_cancel₀ _ hn]

private theorem on_line (u : E →ₗ[ℂ] ℂ) (x : E) (hx : u x ≠ 0)
    (T A : Finset I) (h : ¬ ∃ v ∈ M.bucket T A, Transverse u (M.row v)) (y : E) :
    M.mass T A y = Complex.normSq (u y / u x) * M.mass T A x := by
  rw [mass, mass, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have he : M.row v (y - (u y / u x) • x) = 0 := by
    by_contra hn
    exact h ⟨v,hv,_,by simp [div_mul_cancel₀ _ hx],hn⟩
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at he
  rw [he, map_mul]

/-- At least m - 1 independent labels have rows transverse to any given line. -/
theorem representatives [Fintype I] {m : ℕ} (h : M.IndependentWords m)
    (u : E →ₗ[ℂ] ℂ) (x : E) (hx : u x ≠ 0) :
    ∃ R : Finset V, m ≤ R.card + 1 ∧ Set.InjOn M.label ↑R ∧
      ∀ v ∈ R, Transverse u (M.row v) := by
  obtain ⟨a,ha⟩ := h
  have distinct : ∀ i j : Fin m, i ≠ j → ∀ b : ℝ,
      ¬ ∀ y, M.mass univ (a i) y = b * M.mass univ (a j) y := by
    intro i j ne b eq
    let c := fun l : Fin m => (if l = i then (1 : ℝ) else 0) - (if l = j then b else 0)
    have hh := ha c (by
      intro y
      simp [c, sub_mul, ite_mul, sum_sub_distrib, eq y]) i
    simp [c,ne] at hh
  have inj : Function.Injective a := by
    intro i j hij
    by_contra ne
    exact distinct i j ne 1 (by simp [hij])
  let p := fun i => ∃ v ∈ M.bucket univ (a i), Transverse u (M.row v)
  let s := univ.filter p
  have one : (univ.filter (fun i => ¬ p i)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have e := M.on_line u x hx univ (a i) (mem_filter.mp hi).2
    have f := M.on_line u x hx univ (a j) (mem_filter.mp hj).2
    by_contra ne
    by_cases hz : M.mass univ (a j) x = 0
    · exact distinct j i (Ne.symm ne) 0 fun y => by rw [f, hz, mul_zero, zero_mul]
    · apply distinct i j ne (M.mass univ (a i) x / M.mass univ (a j) x)
      intro y
      rw [e y, f y]
      field_simp
  have lb : m ≤ s.card + 1 := by
    have ee := card_filter_add_card_filter_not (s := univ) p
    rw [card_univ, Fintype.card_fin] at ee
    unfold s
    omega
  have choose : ∀ i : s, ∃ v, M.label v = a i ∧ Transverse u (M.row v) := by
    intro i
    obtain ⟨v,hv,hv'⟩ := (mem_filter.mp i.property).2
    exact ⟨v,by simpa [bucket] using hv,hv'⟩
  choose f hf ht using choose
  have fi : Function.Injective f := by
    intro i j eq
    exact Subtype.ext (inj ((hf i).symm.trans (by rw [eq,hf])))
  refine ⟨s.attach.image f, ?_, ?_, ?_⟩
  · rwa [card_image_of_injective _ fi, card_attach]
  · intro v hv w hw he
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    rw [hf,hf] at he
    exact congrArg f (Subtype.ext (inj he))
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact ht i

end Table
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows

end
