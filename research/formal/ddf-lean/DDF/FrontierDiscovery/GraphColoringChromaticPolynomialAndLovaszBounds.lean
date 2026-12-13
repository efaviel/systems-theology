import Mathlib

/-!
# The pentagon as a zero-error channel

Two distinct words are adjacent exactly when every coordinate is equal or adjacent.
The five-word code in two coordinates attains the square of the umbrella bound.
For arbitrary block lengths the tensor inner product factors coordinatewise, so
Bessel's inequality bounds every independent code in every strong power.
-/

namespace DDF.FrontierDiscovery.GraphColoringChromaticPolynomialAndLovaszBounds

open Finset Real
open scoped BigOperators InnerProductSpace

noncomputable section

variable {V W : Type*}

/-- Single-use confusability on the cyclic alphabet of size five. -/
abbrev C5 : SimpleGraph (Fin 5) := SimpleGraph.cycleGraph 5

/-- Maximum cardinality of an independent code, using Mathlib's graph invariant. -/
abbrev alpha (G : SimpleGraph V) : ℕ := G.indepNum

/-- The reflexive closure of adjacency allows a coordinate to stay fixed. -/
def Confusable (G : SimpleGraph V) (x y : V) : Prop := x = y ∨ G.Adj x y

theorem Confusable.symm {G : SimpleGraph V} {x y : V} (h : Confusable G x y) :
    Confusable G y x :=
  h.elim (fun e => Or.inl e.symm) (fun a => Or.inr a.symm)

/-- Strong product for two possibly different alphabets. -/
def strongProduct (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := x ≠ y ∧ Confusable G x.1 y.1 ∧ Confusable H x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The confusability graph of words of length `n`. -/
def strongPower (G : SimpleGraph V) (n : ℕ) : SimpleGraph (Fin n → V) where
  Adj x y := x ≠ y ∧ ∀ i, Confusable G (x i) (y i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun i => (h.2 i).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Distinct words are distinguishable iff some coordinate distinguishes them. -/
theorem distinguishable_iff {G : SimpleGraph V} {n : ℕ} {x y : Fin n → V} (h : x ≠ y) :
    ¬(strongPower G n).Adj x y ↔ ∃ i, x i ≠ y i ∧ ¬G.Adj (x i) (y i) := by
  classical
  simp [strongPower, Confusable, h, not_or]

private theorem alpha_le_of_iso {A B : Type*} [Finite B] {F : SimpleGraph A}
    {K : SimpleGraph B} (f : F ≃g K) : alpha F ≤ alpha K := by
  obtain ⟨s, hs⟩ := F.exists_isNIndepSet_indepNum
  have ht : K.IsIndepSet (s.map f.toEquiv.toEmbedding) := by
    intro x hx y hy hxy ha
    obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb', rfl⟩ := Finset.mem_map.mp hy
    exact hs.isIndepSet ha' hb' (fun eq => hxy (congrArg f eq)) (f.map_rel_iff.mp ha)
  simpa only [Finset.card_map, hs.card_eq] using ht.card_le_indepNum

/-- A vertex relabeling which preserves and reflects adjacency preserves the optimum. -/
theorem alpha_iso [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : alpha G = alpha H :=
  le_antisymm (alpha_le_of_iso e) (alpha_le_of_iso e.symm)

/-- Reading the two coordinates identifies the word graph with the binary strong product. -/
def squareIso (G : SimpleGraph V) : strongPower G 2 ≃g strongProduct G G where
  toEquiv := finTwoArrowEquiv V
  map_rel_iff' := by
    intro x y
    change ((finTwoArrowEquiv V) x ≠ (finTwoArrowEquiv V) y ∧ _ ∧ _) ↔
      (x ≠ y ∧ ∀ i, Confusable G (x i) (y i))
    rw [ne_eq, Equiv.apply_eq_iff_eq]
    exact and_congr_right fun _ =>
      (Fin.forall_fin_two (p := fun i => Confusable G (x i) (y i))).symm

/-- Doubling the cyclic index interchanges the edges and nonedges. -/
theorem double_interchanges_edges :
    ∀ x y : Fin 5, x ≠ y → (C5.Adj (2 * x) (2 * y) ↔ ¬C5.Adj x y) := by
  decide

/-- Two distinct symbols cannot be confusable both before and after doubling. -/
theorem doubling_separates {a b : Fin 5} (hab : a ≠ b) :
    ¬(Confusable C5 a b ∧ Confusable C5 (2 * a) (2 * b)) := by
  rintro ⟨h₁, h₂⟩
  have hinj : Function.Injective (fun z : Fin 5 => 2 * z) := by decide
  exact ((double_interchanges_edges a b hab).mp (h₂.resolve_left (hinj.ne hab)))
    (h₁.resolve_left hab)

/-- The optimal code as a graph of the doubling map modulo five. -/
def pentagonCode : Finset (Fin 5 × Fin 5) :=
  univ.map ⟨fun x => (x, 2 * x), fun _ _ h => congrArg Prod.fst h⟩

theorem pentagonCode_explicit :
    pentagonCode = {(0, 0), (1, 2), (2, 4), (3, 1), (4, 3)} := by decide

theorem pentagonCode_card : pentagonCode.card = 5 := by simp [pentagonCode]

theorem pentagonCode_independent : (strongProduct C5 C5).IsIndepSet pentagonCode := by
  intro x hx y hy hxy ha
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hy
  have hab : a ≠ b := fun h => hxy (congrArg (fun z : Fin 5 => (z, 2 * z)) h)
  exact doubling_separates hab ha.2

/-- At most two of the five symbols are distinguishable in a single use. -/
theorem alpha_C5_eq_two : alpha C5 = 2 := by
  have upper : ∀ s : Finset (Fin 5), C5.IsIndepSet s → s.card ≤ 2 := by decide
  obtain ⟨s, hs⟩ := C5.exists_isNIndepSet_indepNum
  have pair : C5.IsNIndepSet 2 {0, 2} := by decide
  apply le_antisymm
  · simpa only [hs.card_eq] using upper s hs.isIndepSet
  · simpa only [pair.card_eq] using pair.isIndepSet.card_le_indepNum

theorem five_le_alpha_square : 5 ≤ alpha (strongProduct C5 C5) := by
  simpa only [pentagonCode_card] using pentagonCode_independent.card_le_indepNum

theorem strict_supermultiplicativity :
    alpha C5 * alpha C5 < alpha (strongProduct C5 C5) := by
  rw [alpha_C5_eq_two]
  exact lt_of_lt_of_le (by decide : 2 * 2 < 5) five_le_alpha_square

/-! ## The three-dimensional umbrella -/

/-- Squared height of each spoke above the horizontal plane. -/
def heightSq : ℝ := 1 / √5

private theorem sqrt_five_sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private theorem heightSq_pos : 0 < heightSq := by unfold heightSq; positivity

private theorem heightSq_le_one : heightSq ≤ 1 := by
  rw [heightSq, div_le_iff₀ (by positivity : 0 < (√5 : ℝ))]
  nlinarith [sqrt_five_sq, Real.sqrt_nonneg 5]

private def phase (v : Fin 5) : ℝ := 2 * (v.val : ℝ) * π / 5

/-- The five unit vectors are equally spaced on a circle of latitude. -/
def umbrella (v : Fin 5) : EuclideanSpace ℝ (Fin 3) :=
  !₂[√(1 - heightSq) * cos (phase v), √(1 - heightSq) * sin (phase v), √heightSq]

/-- The vertical handle. -/
def handle : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]

theorem handle_unit : ⟪handle, handle⟫_ℝ = 1 := by
  rw [PiLp.inner_apply]
  norm_num [handle, Fin.sum_univ_succ, Real.inner_apply]

theorem handle_overlap (v : Fin 5) : ⟪handle, umbrella v⟫_ℝ ^ 2 = 1 / √5 := by
  change ⟪handle, umbrella v⟫_ℝ ^ 2 = heightSq
  simpa [handle, umbrella, PiLp.inner_apply, Fin.sum_univ_succ, Real.inner_apply]
    using Real.sq_sqrt heightSq_pos.le

theorem umbrella_inner (v w : Fin 5) :
    ⟪umbrella v, umbrella w⟫_ℝ =
      (1 - heightSq) * cos (phase v - phase w) + heightSq := by
  simp only [umbrella, PiLp.inner_apply, Fin.sum_univ_succ, Real.inner_apply,
    Real.cos_sub]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
  have hr := Real.sq_sqrt (sub_nonneg.mpr heightSq_le_one)
  have hh := Real.sq_sqrt heightSq_pos.le
  linear_combination (cos (phase v) * cos (phase w) + sin (phase v) * sin (phase w)) * hr + hh

theorem umbrella_unit (v : Fin 5) : ⟪umbrella v, umbrella v⟫_ℝ = 1 := by
  rw [umbrella_inner, sub_self, Real.cos_zero, mul_one]
  ring

private theorem cos_diagonal_forward (v w : Fin 5)
    (h : v.val = w.val + 2 ∨ v.val = w.val + 3) :
    cos (phase v - phase w) = -(1 + √5) / 4 := by
  rcases h with h | h
  · have e : phase v - phase w = π - π / 5 := by unfold phase; rw [h]; push_cast; ring
    rw [e, Real.cos_pi_sub, Real.cos_pi_div_five]; ring
  · have e : phase v - phase w = π / 5 + π := by unfold phase; rw [h]; push_cast; ring
    rw [e, Real.cos_add_pi, Real.cos_pi_div_five]; ring

theorem umbrella_orthogonal {v w : Fin 5} (hne : v ≠ w) (h : ¬C5.Adj v w) :
    ⟪umbrella v, umbrella w⟫_ℝ = 0 := by
  have gaps : ∀ a b : Fin 5, a ≠ b → ¬C5.Adj a b →
      (a.val = b.val + 2 ∨ a.val = b.val + 3) ∨
      (b.val = a.val + 2 ∨ b.val = a.val + 3) := by decide
  have hc : cos (phase v - phase w) = -(1 + √5) / 4 := by
    rcases gaps v w hne h with forward | backward
    · exact cos_diagonal_forward v w forward
    · rw [← Real.cos_neg, neg_sub]
      exact cos_diagonal_forward w v backward
  rw [umbrella_inner, hc, heightSq]
  field_simp
  nlinarith [sqrt_five_sq]

/-! ## Orthonormal representations in every block length -/

/-- A real orthonormal representation with a unit handle. Only distinguishable
vertices must be orthogonal. -/
structure Representation (G : SimpleGraph V) (d : ℕ) where
  spoke : V → EuclideanSpace ℝ (Fin d)
  axis : EuclideanSpace ℝ (Fin d)
  spoke_unit : ∀ v, ⟪spoke v, spoke v⟫_ℝ = 1
  axis_unit : ⟪axis, axis⟫_ℝ = 1
  orthogonal : ∀ {v w}, v ≠ w → ¬G.Adj v w → ⟪spoke v, spoke w⟫_ℝ = 0

/-- The umbrella realizes this representation in dimension three. -/
def pentagonRepresentation : Representation C5 3 where
  spoke := umbrella
  axis := handle
  spoke_unit := umbrella_unit
  axis_unit := handle_unit
  orthogonal := umbrella_orthogonal

/-- Coordinates of the pure tensor of an indexed family of Euclidean vectors. -/
def tensorWord {n d : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n → Fin d) :=
  WithLp.toLp 2 fun j => ∏ i, u i (j i)

/-- The tensor inner product factors even for the empty word. -/
theorem tensorWord_inner {n d : ℕ} (u v : Fin n → EuclideanSpace ℝ (Fin d)) :
    ⟪tensorWord u, tensorWord v⟫_ℝ = ∏ i, ⟪u i, v i⟫_ℝ := by
  classical
  simp only [PiLp.inner_apply, Real.inner_apply]
  change (∑ j : Fin n → Fin d, (∏ i, u i (j i)) * ∏ i, v i (j i)) = _
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => u i j * v i j)).symm

namespace Representation

variable {G : SimpleGraph V} {d n : ℕ} (R : Representation G d)

/-- The tensors indexed by an independent code form an orthonormal family. -/
theorem code_orthonormal (s : Finset (Fin n → V)) (hs : (strongPower G n).IsIndepSet s) :
    Orthonormal ℝ (fun x : s => tensorWord (fun i => R.spoke (x.val i))) := by
  classical
  rw [orthonormal_iff_ite]
  intro x y
  rw [tensorWord_inner]
  by_cases e : x = y
  · subst y
    simp only [R.spoke_unit, Finset.prod_const_one, ↓reduceIte]
  · simp only [e, ↓reduceIte]
    have hxy : x.val ≠ y.val := fun h => e (Subtype.ext h)
    obtain ⟨i, hne, hsep⟩ := (distinguishable_iff hxy).mp (hs x.prop y.prop hxy)
    exact Finset.prod_eq_zero (mem_univ i) (R.orthogonal hne hsep)

/-- Lower bounds on the squared overlaps multiply across all channel uses. -/
theorem tensor_overlap_ge {t : ℝ} (ht : 0 < t)
    (hover : ∀ v, 1 / t ≤ ⟪R.axis, R.spoke v⟫_ℝ ^ 2) (x : Fin n → V) :
    (1 / t) ^ n ≤
      ⟪tensorWord (fun i => R.spoke (x i)), tensorWord (fun _ => R.axis)⟫_ℝ ^ 2 := by
  rw [tensorWord_inner, ← Finset.prod_pow]
  have h := Finset.prod_le_prod₀ (s := (univ : Finset (Fin n)))
    (f := fun _ => 1 / t) (g := fun i => ⟪R.spoke (x i), R.axis⟫_ℝ ^ 2)
    (fun _ _ => by positivity) (fun i _ => by rw [real_inner_comm]; exact hover (x i))
  simpa using h

/-- Bessel's inequality bounds the cardinality of each finite independent code. -/
theorem card_code_le {t : ℝ} (ht : 0 < t)
    (hover : ∀ v, 1 / t ≤ ⟪R.axis, R.spoke v⟫_ℝ ^ 2)
    (s : Finset (Fin n → V)) (hs : (strongPower G n).IsIndepSet s) :
    (s.card : ℝ) ≤ t ^ n := by
  classical
  let c : EuclideanSpace ℝ (Fin n → Fin d) := tensorWord (fun _ => R.axis)
  have hc : ‖c‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (tensorWord_inner _ _).trans (by simp only [R.axis_unit, Finset.prod_const_one])
  have bessel := (R.code_orthonormal s hs).sum_inner_products_le (s := univ) c
  have mass : (s.card : ℝ) * (1 / t) ^ n ≤ 1 := calc
    _ = ∑ _ : s, (1 / t) ^ n := by simp
    _ ≤ ∑ x : s, ‖⟪tensorWord (fun i => R.spoke (x.val i)), c⟫_ℝ‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro x _
      simpa only [Real.norm_eq_abs, sq_abs, c] using R.tensor_overlap_ge ht hover x.val
    _ ≤ 1 := bessel.trans_eq hc
  rw [div_pow, one_pow, ← div_eq_mul_one_div] at mass
  simpa using (div_le_iff₀ (pow_pos ht n)).mp mass

/-- The geometric bound applies to the graph invariant itself. -/
theorem alpha_power_le {t : ℝ} (ht : 0 < t)
    (hover : ∀ v, 1 / t ≤ ⟪R.axis, R.spoke v⟫_ℝ ^ 2) (n : ℕ) :
    (alpha (strongPower G n) : ℝ) ≤ t ^ n := by
  obtain ⟨s, hs⟩ := (strongPower G n).exists_isNIndepSet_indepNum
  simpa only [hs.card_eq] using R.card_code_le ht hover s hs.isIndepSet

end Representation

/-! ## Capacity and the Lovász number -/

/-- The per-use number of messages achieved at block length `n`. -/
def blockRate [Finite V] (G : SimpleGraph V) (n : ℕ) : ℝ :=
  (alpha (strongPower G n) : ℝ) ^ (n : ℝ)⁻¹

/-- Shannon's zero-error capacity in message units, over positive block lengths. -/
def shannonCapacity [Finite V] (G : SimpleGraph V) : ℝ :=
  sSup {r | ∃ n : ℕ, 0 < n ∧ r = blockRate G n}

/-- A positive bound on the largest reciprocal squared handle overlap. -/
def ThetaFeasible (G : SimpleGraph V) (t : ℝ) : Prop :=
  0 < t ∧ ∃ d : ℕ, ∃ R : Representation G d, ∀ v, 1 / t ≤ ⟪R.axis, R.spoke v⟫_ℝ ^ 2

/-- The Lovász number, taking the infimum over all finite real dimensions and handles. -/
def lovaszTheta (G : SimpleGraph V) : ℝ := sInf {t | ThetaFeasible G t}

theorem ThetaFeasible.blockRate_le [Finite V] {G : SimpleGraph V} {t : ℝ} (ht : ThetaFeasible G t)
    {n : ℕ} (hn : 0 < n) : blockRate G n ≤ t := by
  obtain ⟨ht, d, R, hover⟩ := ht
  unfold blockRate
  calc
    _ ≤ (t ^ n) ^ (n : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity)
      (R.alpha_power_le ht hover n) (by positivity)
    _ = t := Real.pow_rpow_inv_natCast ht.le hn.ne'

theorem ThetaFeasible.capacity_le [Finite V] {G : SimpleGraph V} {t : ℝ} (ht : ThetaFeasible G t) :
    shannonCapacity G ≤ t := by
  unfold shannonCapacity
  apply csSup_le
  · exact ⟨blockRate G 1, 1, by decide, rfl⟩
  rintro _ ⟨n, hn, rfl⟩
  exact ht.blockRate_le hn

/-- For any nonempty finite alphabet, distinct coordinate vectors and the flat
unit handle give a feasible value equal to the alphabet size. -/
theorem alphabetSize_feasible (G : SimpleGraph V) [Fintype V] [Nonempty V] :
    ThetaFeasible G (Fintype.card V : ℝ) := by
  classical
  let d := Fintype.card V
  let e : V ≃ Fin d := Fintype.equivFin V
  let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ => √(1 / (d : ℝ)))
  have hd : 0 < (d : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hh : (√(1 / (d : ℝ))) ^ 2 = 1 / d := Real.sq_sqrt (by positivity)
  have hc : ⟪c, c⟫_ℝ = 1 := by
    rw [PiLp.inner_apply]
    simp only [c, Real.inner_apply, ← sq, hh, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have gram := orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single
    (ι := Fin d) (𝕜 := ℝ))
  let R : Representation G d := {
    spoke := fun v => EuclideanSpace.single (e v) 1
    axis := c
    spoke_unit := fun v => by simpa only [↓reduceIte] using gram (e v) (e v)
    axis_unit := hc
    orthogonal := fun {v w} h _ => by
      simpa only [e.injective.ne h, ↓reduceIte] using gram (e v) (e w) }
  refine ⟨hd, d, R, fun v => ?_⟩
  change 1 / (d : ℝ) ≤ ⟪c, EuclideanSpace.single (e v) 1⟫_ℝ ^ 2
  simp [EuclideanSpace.inner_single_right, c]

/-- Every positive block rate is bounded by capacity. The alphabet-size certificate
keeps the supremum finite independently of the choice of graph edges. -/
theorem blockRate_le_capacity (G : SimpleGraph V) [Finite V] [Nonempty V]
    {n : ℕ} (hn : 0 < n) : blockRate G n ≤ shannonCapacity G := by
  let := Fintype.ofFinite V
  apply le_csSup (s := {r | ∃ m : ℕ, 0 < m ∧ r = blockRate G m}) ?_ ⟨n, hn, rfl⟩
  refine ⟨Fintype.card V, ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  exact (alphabetSize_feasible G).blockRate_le hm

/-- The Lovász number bounds the Shannon capacity of every nonempty finite graph. -/
theorem shannonCapacity_le_lovaszTheta (G : SimpleGraph V) [Finite V] [Nonempty V] :
    shannonCapacity G ≤ lovaszTheta G := by
  let := Fintype.ofFinite V
  apply le_csInf
  · exact ⟨_, alphabetSize_feasible G⟩
  · exact fun _ ht => ht.capacity_le

/-- The same certificate gives the bound for every block length of the pentagon. -/
theorem alpha_C5_power_le (n : ℕ) : (alpha (strongPower C5 n) : ℝ) ≤ (√5) ^ n :=
  pentagonRepresentation.alpha_power_le (by positivity) (fun v => (handle_overlap v).ge) n

theorem umbrella_feasible : ThetaFeasible C5 (√5) :=
  ⟨by positivity, 3, pentagonRepresentation, fun v => (handle_overlap v).ge⟩

theorem alpha_C5_square_eq_five : alpha (strongProduct C5 C5) = 5 := by
  have upper := alpha_C5_power_le 2
  rw [alpha_iso (squareIso C5), sqrt_five_sq] at upper
  exact le_antisymm (by exact_mod_cast upper) five_le_alpha_square

/-- Concatenate a message with its coordinatewise double. The first half decodes
the message, and a difference in one position is protected by the paired position. -/
def pairedEncoding (k : ℕ) : (Fin k → Fin 5) ↪ (Fin (k + k) → Fin 5) where
  toFun x := Fin.append x (fun i => 2 * x i)
  inj' := by
    intro a b h
    funext i
    simpa only [Fin.append_left] using congrFun h (Fin.castAdd k i)

def pairedCode (k : ℕ) : Finset (Fin (k + k) → Fin 5) := univ.map (pairedEncoding k)

theorem pairedCode_card (k : ℕ) : (pairedCode k).card = 5 ^ k := by
  simp [pairedCode]

theorem pairedCode_independent (k : ℕ) :
    (strongPower C5 (k + k)).IsIndepSet (pairedCode k) := by
  classical
  intro x hx y hy hxy ha
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hy
  have hab : a ≠ b := fun eq => hxy (congrArg (pairedEncoding k) eq)
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := Function.ne_iff.mp hab
  have conf : ∀ j, Confusable C5 (Fin.append a (fun i => 2 * a i) j)
      (Fin.append b (fun i => 2 * b i) j) := ha.2
  apply doubling_separates hi
  constructor
  · simpa only [Fin.append_left] using conf (Fin.castAdd k i)
  · simpa only [Fin.append_right] using conf (Fin.natAdd k i)

/-- The tensor bound is sharp at every even block length, including length zero. -/
theorem alpha_C5_even_power (k : ℕ) : alpha (strongPower C5 (2 * k)) = 5 ^ k := by
  apply le_antisymm
  · have upper := alpha_C5_power_le (2 * k)
    rw [pow_mul, sqrt_five_sq] at upper
    exact_mod_cast upper
  · rw [two_mul]
    simpa only [pairedCode_card] using (pairedCode_independent k).card_le_indepNum

/-- The supremum is attained already at two uses of the channel. -/
theorem blockRate_two : blockRate C5 2 = √5 := by
  rw [blockRate, alpha_iso (squareIso C5), alpha_C5_square_eq_five, Real.sqrt_eq_rpow]
  norm_num [one_div]

/-- The five-word code alone gives the lower bound on capacity. -/
theorem sqrt_five_le_capacity : √5 ≤ shannonCapacity C5 := by
  have h : (5 : ℝ) ≤ alpha (strongPower C5 2) := by
    rw [alpha_iso (squareIso C5)]
    exact_mod_cast five_le_alpha_square
  apply le_trans ?_ (blockRate_le_capacity C5 (n := 2) (by decide))
  rw [Real.sqrt_eq_rpow, blockRate]
  norm_num only [Nat.cast_ofNat, one_div]
  exact Real.rpow_le_rpow (by positivity) h (by positivity)

/-- Exact zero-error capacity, as an equality of real numbers. -/
theorem shannonCapacity_C5 : shannonCapacity C5 = √5 :=
  le_antisymm umbrella_feasible.capacity_le sqrt_five_le_capacity

/-- At odd length the real bound is irrational, whereas every code has integral size. -/
theorem alpha_C5_power_eq_bound_iff (n : ℕ) :
    (alpha (strongPower C5 n) : ℝ) = (√5) ^ n ↔ Even n := by
  constructor
  · intro h
    obtain ⟨k, he | ho⟩ := Nat.even_or_odd' n
    · exact ⟨k, by simpa only [two_mul] using he⟩
    · rw [ho, pow_succ, pow_mul, sqrt_five_sq] at h
      have irr : Irrational (√5) := by
        simpa using (show Nat.Prime 5 by decide).irrational_sqrt
      have prodIrr := irr.natCast_mul (m := 5 ^ k) (by positivity)
      exact (prodIrr.ne_nat _ (by simpa using h.symm)).elim
  · rintro ⟨k, rfl⟩
    rw [← two_mul, alpha_C5_even_power, pow_mul, sqrt_five_sq]
    norm_cast

/-- Precisely the positive even block lengths achieve the capacity supremum. -/
theorem blockRate_eq_capacity_iff_even {n : ℕ} (hn : 0 < n) :
    blockRate C5 n = shannonCapacity C5 ↔ Even n := by
  rw [blockRate, shannonCapacity_C5, ← alpha_C5_power_eq_bound_iff]
  constructor
  · intro h
    have ha : 0 ≤ (alpha (strongPower C5 n) : ℝ) := Nat.cast_nonneg _
    simpa only [Real.rpow_inv_natCast_pow ha hn.ne'] using congrArg (fun x : ℝ => x ^ n) h
  · intro h
    rw [h, Real.pow_rpow_inv_natCast (by positivity) hn.ne']

/-- Every feasible handle bound lies above the two-letter rate, and each larger
bound is realized by the same three-dimensional umbrella. -/
theorem thetaFeasible_C5_iff (t : ℝ) : ThetaFeasible C5 t ↔ √5 ≤ t := by
  constructor
  · intro h
    exact shannonCapacity_C5 ▸ h.capacity_le
  · intro ht
    refine ⟨lt_of_lt_of_le (by positivity) ht, 3, pentagonRepresentation, fun v => ?_⟩
    change 1 / t ≤ ⟪handle, umbrella v⟫_ℝ ^ 2
    rw [handle_overlap]
    exact one_div_le_one_div_of_le (by positivity) ht

theorem lovaszTheta_C5 : lovaszTheta C5 = √5 := by
  apply le_antisymm
  · exact csInf_le ⟨0, fun t ht => ht.1.le⟩ umbrella_feasible
  · exact le_csInf ⟨√5, umbrella_feasible⟩ fun t ht => (thetaFeasible_C5_iff t).mp ht

end

end DDF.FrontierDiscovery.GraphColoringChromaticPolynomialAndLovaszBounds
