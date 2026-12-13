import DDF.Meta.KernelHygieneAndVacuityAudit
import DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery
import DDF.Reality.SilhouetteIdentifiability
import DDF.Reality.TypedBridgeConstitution
import DDF.FrontierDiscovery.QuantumContextualityKochenSpeckerAndRealism
import DDF.FrontierDiscovery.MultipartiteEntanglementMonogamyAndHolism

/-!
# Contextuality, marginal locality and four-party entropy

The entropy definitions and proof below adapt the Apache-2.0 open-math-agents
statement and proof of itp-entropy-region. Statement credited to nnkostov,
proof by Yohsuke Takahashi with OpenAI Codex. Copyright 2026 Guillaume Baud
and the Left to Solve contributors. The local version retains the finite-law
copy construction, polynomial obstruction and finite geometry witnesses.

The Conway-Kochen configuration and spectral arguments adapt PaperLib's
KochenSpecker (formal-papers, Apache-2.0). The binary mixture and marginal
locality arguments draw on its Deterministic and CHSHPolytope modules.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.ConwayKochenMonogamyAndNonSemialgebraicDPI

open DDF.FrontierDiscovery.QuantumContextualityKochenSpeckerAndRealism
open MeasureTheory

/-! The first seventeen tests are bases. Each remaining edge is orthogonal
and belongs to no basis among these rays. -/

private def ray3 (a b c : ℤ) (j : Fin 3) : ℤ :=
  match j.1 with
  | 0 => a
  | 1 => b
  | _ => c

def ckRays (i : Fin 31) (j : Fin 3) : ℤ :=
  match i.1 with
  | 0 => ray3 1 0 0 j
  | 1 => ray3 0 1 0 j
  | 2 => ray3 0 0 1 j
  | 3 => ray3 1 1 0 j
  | 4 => ray3 1 (-1) 0 j
  | 5 => ray3 1 0 1 j
  | 6 => ray3 1 0 (-1) j
  | 7 => ray3 0 1 1 j
  | 8 => ray3 0 1 (-1) j
  | 9 => ray3 1 1 1 j
  | 10 => ray3 1 1 (-1) j
  | 11 => ray3 1 (-1) 1 j
  | 12 => ray3 1 (-1) (-1) j
  | 13 => ray3 2 1 1 j
  | 14 => ray3 1 (-2) 1 j
  | 15 => ray3 1 1 2 j
  | 16 => ray3 1 (-1) (-2) j
  | 17 => ray3 2 (-1) (-1) j
  | 18 => ray3 2 (-1) 1 j
  | 19 => ray3 1 2 (-1) j
  | 20 => ray3 2 1 (-1) j
  | 21 => ray3 2 (-1) 0 j
  | 22 => ray3 1 0 (-2) j
  | 23 => ray3 1 2 0 j
  | 24 => ray3 2 1 0 j
  | 25 => ray3 2 0 (-1) j
  | 26 => ray3 2 0 1 j
  | 27 => ray3 0 1 2 j
  | 28 => ray3 1 (-2) 0 j
  | 29 => ray3 1 0 2 j
  | _ => ray3 0 2 (-1) j

inductive CKTest where
  | triad (i j k : Fin 31)
  | pair (i j : Fin 31)
  deriving DecidableEq

def ckTests (t : Fin 37) : CKTest :=
  match t.1 with
  | 0 => .triad 0 1 2
  | 1 => .triad 0 7 8
  | 2 => .triad 0 27 30
  | 3 => .triad 1 5 6
  | 4 => .triad 1 22 26
  | 5 => .triad 1 25 29
  | 6 => .triad 2 3 4
  | 7 => .triad 2 21 23
  | 8 => .triad 2 24 28
  | 9 => .triad 3 11 16
  | 10 => .triad 4 10 15
  | 11 => .triad 5 12 19
  | 12 => .triad 6 9 14
  | 13 => .triad 7 10 18
  | 14 => .triad 7 11 20
  | 15 => .triad 8 9 17
  | 16 => .triad 8 12 13
  | 17 => .pair 3 12
  | 18 => .pair 4 9
  | 19 => .pair 5 10
  | 20 => .pair 6 11
  | 21 => .pair 13 22
  | 22 => .pair 13 28
  | 23 => .pair 14 24
  | 24 => .pair 14 27
  | 25 => .pair 15 25
  | 26 => .pair 15 30
  | 27 => .pair 16 26
  | 28 => .pair 16 30
  | 29 => .pair 17 23
  | 30 => .pair 17 29
  | 31 => .pair 18 22
  | 32 => .pair 18 23
  | 33 => .pair 19 21
  | 34 => .pair 19 27
  | 35 => .pair 20 28
  | _ => .pair 20 29

def ckDot (i j : Fin 31) : ℤ :=
  ckRays i 0 * ckRays j 0 + ckRays i 1 * ckRays j 1 + ckRays i 2 * ckRays j 2

def ckOrthogonalTest : CKTest → Prop
  | .triad i j k => i < j ∧ j < k ∧ ckDot i j = 0 ∧ ckDot i k = 0 ∧ ckDot j k = 0
  | .pair i j => i < j ∧ ckDot i j = 0 ∧ ∀ k, ckDot i k ≠ 0 ∨ ckDot j k ≠ 0

instance (t : CKTest) : Decidable (ckOrthogonalTest t) := by
  cases t <;> unfold ckOrthogonalTest <;> infer_instance

theorem ck_geometry : ∀ t, ckOrthogonalTest (ckTests t) := by decide

/-- All 31 Conway-Kochen representatives are nonzero and pairwise
projectively distinct, witnessed by a nonzero integer cross product
for every pair of distinct indices. -/
theorem ck_rays_projectively_distinct :
    (∀ i : Fin 31, 0 < ckDot i i) ∧
    (∀ i j : Fin 31, i ≠ j →
      ckRays i 1 * ckRays j 2 - ckRays i 2 * ckRays j 1 ≠ 0 ∨
      ckRays i 2 * ckRays j 0 - ckRays i 0 * ckRays j 2 ≠ 0 ∨
      ckRays i 0 * ckRays j 1 - ckRays i 1 * ckRays j 0 ≠ 0) := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- Every ordered representative of an orthogonal basis or a maximal pair
occurs in the catalogue. The guards skip nonorthogonal edges first. -/
theorem ck_geometry_complete :
    (∀ i j : Fin 31, i < j → ckDot i j = 0 → ∀ k : Fin 31, j < k →
      ckDot i k = 0 → ckDot j k = 0 → ∃ t, ckTests t = .triad i j k) ∧
    (∀ i j : Fin 31, ckOrthogonalTest (.pair i j) → ∃ t, ckTests t = .pair i j) := by decide

def ckPass (f : Fin 31 → Bool) : CKTest → Bool
  | .triad i j k => (f i).toNat + (f j).toNat + (f k).toNat == 1
  | .pair i j => !(f i && f j)

abbrev ckTestSatisfied (f : Fin 31 → Bool) (t : Fin 37) : Prop := ckPass f (ckTests t) = true

/-- The 31 low-order bits record the colors in ray order. -/
def ckFailureMask (j : Fin 37) : Nat :=
  match j.1 with
  | 0 => 442699984
  | 1 => 173216836
  | 2 => 39388484
  | 3 => 1678265604
  | 4 => 671195812
  | 5 => 138645700
  | 6 => 172167380
  | 7 => 1342982418
  | 8 => 1083720970
  | 9 => 1175979332
  | 10 => 172167364
  | 11 => 173081924
  | 12 => 675386052
  | 13 => 172168388
  | 14 => 738241188
  | 15 => 675385540
  | 16 => 173086020
  | 17 => 411079306
  | 18 => 411112082
  | 19 => 1677741348
  | 20 => 1678249284
  | 21 => 675390116
  | 22 => 371615793
  | 23 => 1100498186
  | 24 => 738511140
  | 25 => 172200132
  | 26 => 1678035236
  | 27 => 738304676
  | 28 => 1113130308
  | 29 => 127542345
  | 30 => 675516612
  | 31 => 58134609
  | 32 => 1351371026
  | 33 => 1345079570
  | 34 => 173606212
  | 35 => 1352156426
  | _ => 624206377

def ckSingleFailure (j : Fin 37) (i : Fin 31) := (ckFailureMask j).testBit i.val

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ck_single_failure : ∀ j t, ckTestSatisfied (ckSingleFailure j) t ↔ t ≠ j := by decide

private abbrev Literal := Fin 31 × Bool
private abbrev Clauses := List (List Literal)

private def CKTest.clauses : CKTest → Clauses
  | .triad i j k =>
    [[(i,true),(j,true),(k,true)], [(i,false),(j,false)], [(i,false),(k,false)], [(j,false),(k,false)]]
  | .pair i j => [[(i,false),(j,false)]]

private def models (f : Fin 31 → Bool) (cs : Clauses) : Prop :=
  ∀ c ∈ cs, ∃ l ∈ c, f l.1 = l.2

private def restrictClauses (cs : Clauses) (i : Fin 31) (b : Bool) : Clauses :=
  (cs.filter fun c => !c.contains (i,b)).map fun c => c.filter fun l => l.1 != i

private theorem restriction_sound {f : Fin 31 → Bool} {cs : Clauses} (h : models f cs)
    (i : Fin 31) : models f (restrictClauses cs i (f i)) := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hd, absent⟩ := List.mem_filter.mp hd
  obtain ⟨⟨j,v⟩, hl, hv⟩ := h d hd
  refine ⟨(j,v), List.mem_filter.mpr ⟨hl, ?_⟩, hv⟩
  simp only [bne_iff_ne]
  rintro rfl
  change f j = v at hv
  subst v
  simp at absent
  exact absent hl

/-- Branch on the shortest clause, so a unit clause immediately closes
one branch. An empty clause is the only successful terminal certificate. -/
private def refuted : Nat → Clauses → Bool
  | 0, cs => cs.contains []
  | fuel + 1, cs =>
    match cs with
    | [] => false
    | hd :: tl =>
      match tl.foldl (fun a c => if c.length < a.length then c else a) hd with
      | [] => true
      | (i,_) :: _ => refuted fuel (restrictClauses cs i false) && refuted fuel (restrictClauses cs i true)

private theorem shortest_member (hd : List Literal) (tl : Clauses) :
    tl.foldl (fun a c => if c.length < a.length then c else a) hd ∈ hd :: tl := by
  induction tl generalizing hd with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons]
    split_ifs
    · exact List.mem_cons_of_mem _ (ih a)
    · rcases List.mem_cons.mp (ih hd) with he | he
      · exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)

private theorem refutation_sound (f : Fin 31 → Bool) (fuel : Nat) (cs : Clauses)
    (h : models f cs) : refuted fuel cs = false := by
  induction fuel generalizing cs with
  | zero =>
    have absent : [] ∉ cs := by
      intro he
      obtain ⟨_, bad, _⟩ := h [] he
      exact List.not_mem_nil bad
    simpa [refuted] using absent
  | succ fuel ih =>
    cases cs with
    | nil => rfl
    | cons hd tl =>
      unfold refuted
      generalize he : List.foldl _ hd tl = shortest
      cases shortest with
      | nil =>
        have hem := shortest_member hd tl
        rw [he] at hem
        obtain ⟨_, bad, _⟩ := h [] hem
        exact (List.not_mem_nil bad).elim
      | cons l tail =>
        rcases l with ⟨i,b⟩
        have good := ih _ (restriction_sound h i)
        cases hv : f i <;> simp only [hv] at good <;> simp [he, good]

private def ckClauses : Clauses := (List.ofFn ckTests).flatMap CKTest.clauses

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem ck_refutation : refuted 31 ckClauses = true := by decide

private theorem test_models (f : Fin 31 → Bool) (t : CKTest) (h : ckPass f t = true) :
    models f t.clauses := by
  cases t with
  | triad i j k =>
    cases hi : f i <;> cases hj : f j <;> cases hk : f k <;>
      simp_all [ckPass, CKTest.clauses, models, exists_or]
  | pair i j =>
    cases hi : f i <;> cases hj : f j <;> simp_all [ckPass, CKTest.clauses, models]

theorem ck_uncolorable (f : Fin 31 → Bool) : ∃ t : Fin 37, ¬ ckTestSatisfied f t := by
  by_contra! h
  have sat : models f ckClauses := by
    intro c hc
    obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact test_models f _ (h i) c hc
  have impossible := refutation_sound f 31 ckClauses sat
  rw [ck_refutation] at impossible
  contradiction

noncomputable def ckWeightedScore (w : Fin 37 → ℝ) (f : Fin 31 → Bool) : ℝ :=
  (∑ t, w t) - ∑ t, if ckPass f (ckTests t) then 0 else w t

theorem ck_weighted_optimum (w : Fin 37 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    IsGreatest (Set.range (ckWeightedScore w))
      ((∑ t, w t) - Finset.univ.inf' Finset.univ_nonempty w) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w
  constructor
  · refine ⟨ckSingleFailure j, ?_⟩
    unfold ckWeightedScore
    congr 1
    change (∑ t, if ckTestSatisfied (ckSingleFailure j) t then 0 else w t) = _
    simp_rw [ck_single_failure]
    simpa using hj.symm
  · rintro _ ⟨f, rfl⟩
    apply sub_le_sub_left
    obtain ⟨t, ht⟩ := ck_uncolorable f
    calc
      _ ≤ w t := Finset.inf'_le _ (Finset.mem_univ t)
      _ = (if ckPass f (ckTests t) then 0 else w t) := by rw [ite_eq_right ht]
      _ ≤ _ := Finset.single_le_sum (f := fun k => if ckPass f (ckTests k) then 0 else w k)
        (fun k _ => by split <;> simp [hw]) (Finset.mem_univ t)

theorem ck_uniform_randomized_optimum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsGreatest (mixedScores μ (ckWeightedScore fun _ => 1 / 37)) (36 / 37) := by
  apply mixedScores_optimum
  convert ck_weighted_optimum (fun _ => 1 / 37) (fun _ => by norm_num) using 1
  norm_num

noncomputable section
open scoped InnerProductSpace

abbrev Hilbert (d : ℕ) := EuclideanSpace ℂ (Fin d)
abbrev ray {d : ℕ} (x : Hilbert d) := Submodule.span ℂ {x}

/-- A context-independent color on rays with exactly one positive outcome
in each full orthonormal frame. Equal lines receive the same color. -/
def IsRayFrame (d : ℕ) (color : Submodule ℂ (Hilbert d) → Bool) : Prop :=
  ∀ b : OrthonormalBasis (Fin d) ℂ (Hilbert d), ∑ i, (color (ray (b i))).toNat = 1

private abbrev QubitH := EuclideanSpace ℂ (Fin 2)

private def blochKey (L : Submodule ℂ QubitH) : ℝ ×ₗ ℝ ×ₗ ℝ ×ₗ ℝ :=
  let δ₀ : QubitH := EuclideanSpace.single 0 1; let δ₁ : QubitH := EuclideanSpace.single 1 1
  ((⟪δ₀, L.starProjection δ₀⟫_ℂ).re, (⟪δ₁, L.starProjection δ₁⟫_ℂ).re,
    (⟪δ₀, L.starProjection δ₁⟫_ℂ).re, (⟪δ₀, L.starProjection δ₁⟫_ℂ).im)

private lemma blochKey_injective : Function.Injective blochKey := by
  intro L₁ L₂ h
  let δ₀ : QubitH := EuclideanSpace.single 0 1; let δ₁ : QubitH := EuclideanSpace.single 1 1
  have him_self : ∀ (L : Submodule ℂ QubitH) (x : QubitH), (⟪x, L.starProjection x⟫_ℂ).im = 0 :=
    fun L x ↦ Complex.conj_eq_iff_im.mp (by
      rw [inner_conj_symm]; exact L.starProjection_isSymmetric x x)
  have h00 : ⟪δ₀, L₁.starProjection δ₀⟫_ℂ = ⟪δ₀, L₂.starProjection δ₀⟫_ℂ :=
    Complex.ext (congrArg Prod.fst h) ((him_self L₁ δ₀).trans (him_self L₂ δ₀).symm)
  have h11 : ⟪δ₁, L₁.starProjection δ₁⟫_ℂ = ⟪δ₁, L₂.starProjection δ₁⟫_ℂ :=
    Complex.ext (congrArg (fun t ↦ t.2.1) h) ((him_self L₁ δ₁).trans (him_self L₂ δ₁).symm)
  have h01 : ⟪δ₀, L₁.starProjection δ₁⟫_ℂ = ⟪δ₀, L₂.starProjection δ₁⟫_ℂ :=
    Complex.ext (congrArg (fun t ↦ t.2.2.1) h) (congrArg (fun t ↦ t.2.2.2) h)
  have h10 : ⟪δ₁, L₁.starProjection δ₀⟫_ℂ = ⟪δ₁, L₂.starProjection δ₀⟫_ℂ := by
    have hs₁ : ⟪L₁.starProjection δ₀, δ₁⟫_ℂ = ⟪δ₀, L₁.starProjection δ₁⟫_ℂ :=
      L₁.starProjection_isSymmetric δ₀ δ₁
    have hs₂ : ⟪L₂.starProjection δ₀, δ₁⟫_ℂ = ⟪δ₀, L₂.starProjection δ₁⟫_ℂ :=
      L₂.starProjection_isSymmetric δ₀ δ₁
    rw [← inner_conj_symm δ₁ (L₁.starProjection δ₀), hs₁,
      ← inner_conj_symm δ₁ (L₂.starProjection δ₀), hs₂, h01]
  have hij : ∀ i j : Fin 2,
      ⟪EuclideanSpace.single i (1 : ℂ), L₁.starProjection (EuclideanSpace.single j 1)⟫_ℂ =
      ⟪EuclideanSpace.single i (1 : ℂ), L₂.starProjection (EuclideanSpace.single j 1)⟫_ℂ :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> assumption
  have hproj : L₁.starProjection = L₂.starProjection := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
    have hy : y = ∑ i : Fin 2, y.ofLp i • EuclideanSpace.single i (1 : ℂ) := by
      simpa using ((EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr y).symm
    have hx : x = ∑ j : Fin 2, x.ofLp j • EuclideanSpace.single j (1 : ℂ) := by
      simpa using ((EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr x).symm
    conv_lhs => rw [hy, hx]
    conv_rhs => rw [hy, hx]
    simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right, hij]
  ext x
  rw [← Submodule.starProjection_eq_self_iff (K := L₁),
    ← Submodule.starProjection_eq_self_iff (K := L₂), hproj]


theorem qubit_ray_frame : ∃ color, IsRayFrame 2 color := by
  classical
  let color (L : Submodule ℂ (Hilbert 2)) : Bool := decide (blochKey L < blochKey Lᗮ)
  refine ⟨color, fun b => ?_⟩
  let : Fact (Module.finrank ℂ (Hilbert 2) = 2) := ⟨by simp⟩
  have ne (i : Fin 2) : b i ≠ 0 := b.orthonormal.ne_zero i
  have orth := b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  have perp : (ray (b 0))ᗮ = ray (b 1) := eq_span_singleton_of_mem_of_finrank_eq_one
    (Submodule.finrank_orthogonal_span_singleton (n := 1) (ne 0))
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr orth) (ne 1)
  have back : (ray (b 1))ᗮ = ray (b 0) := by rw [← perp, Submodule.orthogonal_orthogonal]
  have distinct : blochKey (ray (b 0)) ≠ blochKey (ray (b 1)) := by
    intro h
    have hmem := Submodule.mem_span_singleton_self (R := ℂ) (b 0)
    have h0 : b 0 ∈ (ray (b 0))ᗮ := by rw [perp, ← blochKey_injective h]; exact hmem
    exact ne 0 (inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp h0))
  simp only [Fin.sum_univ_two, color, perp, back]
  rcases lt_or_gt_of_ne distinct with h | h <;> simp [h, not_lt_of_gt h]

private def embedOrthonormalTriple {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : Fin 3 → H) (he : Orthonormal ℂ e) : EuclideanSpace ℂ (Fin 3) →ₗᵢ[ℂ] H where
  toLinearMap :=
    { toFun := fun x ↦ ∑ k : Fin 3, x k • e k
      map_add' := fun x y ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum, RingHom.id_apply] }
  norm_map' := fun x ↦ by
    change ‖∑ k : Fin 3, x.ofLp k • e k‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    have hinner : ⟪∑ j : Fin 3, x.ofLp j • e j, ∑ k : Fin 3, x.ofLp k • e k⟫_ℂ =
        ((∑ k : Fin 3, ‖x.ofLp k‖ ^ 2 : ℝ) : ℂ) := by
      simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp he,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]
    exact Complex.ofReal_injective
      ((by rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl :
        ⟪∑ j : Fin 3, x.ofLp j • e j, ∑ k : Fin 3, x.ofLp k • e k⟫_ℂ =
          ((‖∑ k : Fin 3, x.ofLp k • e k‖ ^ 2 : ℝ) : ℂ)).symm.trans hinner)


private def rawRay (v : Fin 3 → ℤ) : Hilbert 3 := WithLp.toLp 2 (fun k => (v k : ℂ))
private def unitRay (v : Fin 3 → ℤ) : Hilbert 3 := (‖rawRay v‖⁻¹ : ℂ) • rawRay v

private def completeTest : CKTest → Fin 3 → Fin 3 → ℤ
  | .triad i j k => ![ckRays i, ckRays j, ckRays k]
  | .pair i j =>
    let a := ckRays i
    let b := ckRays j
    ![a, b, ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]]

private theorem completed_orthonormal (t : Fin 37) :
    Orthonormal ℂ (fun k => unitRay (completeTest (ckTests t) k)) := by
  let v := completeTest (ckTests t)
  have pos : ∀ (t : Fin 37) (i : Fin 3), 0 < ∑ j, (completeTest (ckTests t) i j)^2 := by decide
  have perp : ∀ (t : Fin 37) (i j : Fin 3), i ≠ j →
      ∑ k, completeTest (ckTests t) i k * completeTest (ckTests t) j k = 0 := by decide
  constructor
  · intro i
    have hn : rawRay (v i) ≠ 0 := by
      intro h
      have hz (k : Fin 3) : v i k = 0 := by
        have he := congrArg (fun x : Hilbert 3 => x k) h
        simpa [rawRay] using he
      have hp := pos t i
      change 0 < ∑ k, (v i k)^2 at hp
      simp [hz] at hp
    change ‖(‖rawRay (v i)‖⁻¹ : ℂ) • rawRay (v i)‖ = 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · intro i j hij
    have hz : ⟪rawRay (v i), rawRay (v j)⟫_ℂ = 0 := by
      have h : ((∑ k, v i k * v j k : ℤ) : ℂ) = 0 := by exact_mod_cast perp t i j hij
      simpa [rawRay, PiLp.inner_apply, mul_comm] using h
    change ⟪unitRay (v i), unitRay (v j)⟫_ℂ = 0
    simp only [unitRay, inner_smul_left, inner_smul_right, hz, mul_zero]

private theorem frame_sum {d : ℕ} {color} (h : IsRayFrame d color)
    {ι : Type} [Fintype ι] (card : Fintype.card ι = d) (v : ι → Hilbert d)
    (hv : Orthonormal ℂ v) : ∑ i, (color (ray (v i))).toNat = 1 := by
  classical
  let e := Fintype.equivFinOfCardEq card
  let b := OrthonormalBasis.mk hv (top_le_iff.mpr (Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hv.linearIndependent, card, finrank_euclideanSpace_fin])))
  have total := h (b.reindex e)
  rw [← e.symm.sum_comp (fun i => (color (ray (v i))).toNat)]
  simpa only [OrthonormalBasis.reindex_apply, b, OrthonormalBasis.coe_mk] using total

theorem no_higher_ray_frame (d : ℕ) (hd : 3 ≤ d) : ¬ ∃ color, IsRayFrame d color := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  rintro ⟨color, hf⟩
  let I := Fin 3 ⊕ Fin n
  have card : Fintype.card I = 3 + n := by simp [I]
  let base := (EuclideanSpace.basisFun (Fin (3+n)) ℂ).reindex (Fintype.equivFinOfCardEq card).symm
  have total := frame_sum hf card base base.orthonormal
  obtain ⟨pivot, hp⟩ : ∃ i, color (ray (base i)) = true := by
    by_contra! h
    simp [h] at total
  let origin : I := Sum.inl 0
  let b := base.reindex (Equiv.swap pivot origin)
  have selected : color (ray (b (Sum.inl 0))) = true := by
    simpa [b, origin, OrthonormalBasis.reindex_apply] using hp
  let e : Fin 3 → Hilbert (3+n) := fun i => b (Sum.inl i)
  let U := embedOrthonormalTriple e (b.orthonormal.comp _ Sum.inl_injective)
  let f := fun i => color (ray (U (unitRay (ckRays i))))
  obtain ⟨t, bad⟩ := ck_uncolorable f
  let w := fun k => unitRay (completeTest (ckTests t) k)
  let v : I → Hilbert (3+n) := Sum.elim (fun i => U (w i)) (fun i => b (Sum.inr i))
  have cross (x : Hilbert 3) (i : Fin n) : ⟪U x, b (Sum.inr i)⟫_ℂ = 0 := by
    change ⟪∑ k, x k • b (Sum.inl k), b (Sum.inr i)⟫_ℂ = 0
    simp [sum_inner, inner_smul_left, orthonormal_iff_ite.mp b.orthonormal]
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i <;> cases j <;> simp [v, U.inner_map_map,
      orthonormal_iff_ite.mp (completed_orthonormal t), w, cross,
      inner_eq_zero_symm.mpr (cross ..), orthonormal_iff_ite.mp b.orthonormal]; split_ifs <;> grind
  have baseSum := frame_sum hf card b b.orthonormal
  have changed := frame_sum hf card v hv
  dsimp only [I] at baseSum changed
  simp only [Fintype.sum_sum_type, Fin.sum_univ_three, selected, Bool.toNat_true] at baseSum
  simp only [Fintype.sum_sum_type, v, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_three] at changed
  have one : (color (ray (U (w 0)))).toNat + (color (ray (U (w 1)))).toNat +
      (color (ray (U (w 2)))).toNat = 1 := by omega
  apply bad
  cases ht : ckTests t with
  | triad i j k =>
    change ckPass f (ckTests t) = true
    rw [ht]
    exact beq_iff_eq.mpr (by simpa [w, ht, completeTest, f] using one)
  | pair i j =>
    change ckPass f (ckTests t) = true
    rw [ht]
    have bound : (f i).toNat + (f j).toNat ≤ 1 := by
      have eq := one
      simp [w, ht, completeTest] at eq
      dsimp [f]
      omega
    cases h₁ : f i <;> cases h₂ : f j <;> simp_all [ckPass]

theorem spectral_threshold (d : ℕ) (hd : 2 ≤ d) :
    (∃ color, IsRayFrame d color) ↔ d = 2 := by
  constructor
  · intro h
    by_contra ne
    exact no_higher_ray_frame d (by omega) h
  · rintro rfl
    exact qubit_ray_frame

end

open DDF.FrontierDiscovery.MultipartiteEntanglementMonogamyAndHolism
open DDF.Physics.QuantumEntanglementAndBellInequality

noncomputable section

abbrev BinaryBox := Bool → Bool → Bool → Bool → ℝ

structure BinaryNS (P : BinaryBox) : Prop where
  nonneg : ∀ x y a b, 0 ≤ P x y a b
  normalized : ∀ x y, ∑ a, ∑ b, P x y a b = 1
  left : ∀ x y z a, (∑ b, P x y a b) = ∑ b, P x z a b
  right : ∀ x z y b, (∑ a, P x y a b) = ∑ a, P z y a b

/-- A joint law for all four predetermined outcomes reproduces every cell. -/
def IsLocalBox (P : BinaryBox) : Prop :=
  ∃ w : Bool × Bool × Bool × Bool → ℝ, (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
    (∀ a b, ∑ a₁, ∑ b₁, w (a,a₁,b,b₁) = P false false a b) ∧
    (∀ a b, ∑ a₁, ∑ b₀, w (a,a₁,b₀,b) = P false true a b) ∧
    (∀ a b, ∑ a₀, ∑ b₁, w (a₀,a,b,b₁) = P true false a b) ∧
    (∀ a b, ∑ a₀, ∑ b₀, w (a₀,a,b₀,b) = P true true a b)

def facetParity (μ ν σ x y : Bool) := xor (x && y) (xor (μ && x) (xor (ν && y) σ))

/-- The sign masks are precisely the four-entry masks of odd parity. -/
theorem fine_masks_complete : ∀ a b c d : Bool, xor (xor a b) (xor c d) = true ↔
    ∃ μ ν σ : Bool, facetParity μ ν σ false false = a ∧ facetParity μ ν σ false true = b ∧
      facetParity μ ν σ true false = c ∧ facetParity μ ν σ true true = d := by decide

def chshVariantWinProb (μ ν σ : Bool) (P : BinaryBox) : ℝ :=
  (1 / 4 : ℝ) * ∑ x, ∑ y, ∑ a, ∑ b,
    if xor a b = facetParity μ ν σ x y then P x y a b else 0

def correlation (P : BinaryBox) (x y : Bool) : ℝ :=
  ∑ a, ∑ b, (sign a * sign b) * P x y a b

def fineFacet (P : BinaryBox) (μ ν σ : Bool) : ℝ :=
  ∑ x, ∑ y, (if facetParity μ ν σ x y then -1 else 1) * correlation P x y

def AllFineFacets (P : BinaryBox) : Prop := ∀ μ ν σ, fineFacet P μ ν σ ≤ 2

private lemma chshVariantWinProb_000 (P : BinaryBox) :
    4 * chshVariantWinProb false false false P =
      (P false false false false + P false false true true) +
      (P false true false false + P false true true true) +
      (P true false false false + P true false true true) +
      (P true true false true + P true true true false) := by
  norm_num [chshVariantWinProb, facetParity, Fintype.sum_bool]; ring

private lemma chshVariantWinProb_001 (P : BinaryBox) :
    4 * chshVariantWinProb false false true P =
      (P false false false true + P false false true false) +
      (P false true false true + P false true true false) +
      (P true false false true + P true false true false) +
      (P true true false false + P true true true true) := by
  norm_num [chshVariantWinProb, facetParity, Fintype.sum_bool]; ring

private lemma chshVariantWinProb_010 (P : BinaryBox) :
    4 * chshVariantWinProb false true false P =
      (P false false false false + P false false true true) +
      (P false true false true + P false true true false) +
      (P true false false false + P true false true true) +
      (P true true false false + P true true true true) := by
  norm_num [chshVariantWinProb, facetParity, Fintype.sum_bool]; ring

private lemma chshVariantWinProb_011 (P : BinaryBox) :
    4 * chshVariantWinProb false true true P =
      (P false false false true + P false false true false) +
      (P false true false false + P false true true true) +
      (P true false false true + P true false true false) +
      (P true true false true + P true true true false) := by
  norm_num [chshVariantWinProb, facetParity, Fintype.sum_bool]; ring

private lemma chshVariantWinProb_100 (P : BinaryBox) :
    4 * chshVariantWinProb true false false P =
      (P false false false false + P false false true true) +
      (P false true false false + P false true true true) +
      (P true false false true + P true false true false) +
      (P true true false false + P true true true true) := by
  norm_num [chshVariantWinProb, facetParity, Fintype.sum_bool]; ring

private lemma chshVariantWinProb_101 (P : BinaryBox) :
    4 * chshVariantWinProb true false true P =
      (P false false false true + P false false true false) +
      (P false true false true + P false true true false) +
      (P true false false false + P true false true true) +
      (P true true false true + P true true true false) := by
  norm_num [chshVariantWinProb, facetParity, Fintype.sum_bool]; ring

private lemma chshVariantWinProb_110 (P : BinaryBox) :
    4 * chshVariantWinProb true true false P =
      (P false false false false + P false false true true) +
      (P false true false true + P false true true false) +
      (P true false false true + P true false true false) +
      (P true true false true + P true true true false) := by
  norm_num [chshVariantWinProb, facetParity, Fintype.sum_bool]; ring

private lemma chshVariantWinProb_111 (P : BinaryBox) :
    4 * chshVariantWinProb true true true P =
      (P false false false true + P false false true false) +
      (P false true false false + P false true true true) +
      (P true false false false + P true false true true) +
      (P true true false false + P true true true true) := by
  norm_num [chshVariantWinProb, facetParity, Fintype.sum_bool]; ring

private lemma ns_row_sum {P : BinaryBox} (hP : BinaryNS P)
    (x y : Bool) :
    P x y false false + P x y false true + P x y true false + P x y true true = 1 := by
  have h := hP.normalized x y; simp only [Fintype.sum_bool] at h; linarith

private lemma ns_left_eq {P : BinaryBox} (hP : BinaryNS P)
    (x a : Bool) :
    P x false a false + P x false a true = P x true a false + P x true a true := by
  have h := hP.left x false true a; simp only [Fintype.sum_bool] at h; linarith

private lemma ns_right_eq {P : BinaryBox} (hP : BinaryNS P)
    (y b : Bool) :
    P false y false b + P false y true b = P true y false b + P true y true b := by
  have h := hP.right false true y b; simp only [Fintype.sum_bool] at h; linarith

private lemma ns_equations {P : BinaryBox} (hP : BinaryNS P) :
    (P false false false false + P false false false true + P false false true false +
       P false false true true = 1) ∧
    (P false true false false + P false true false true + P false true true false +
       P false true true true = 1) ∧
    (P true false false false + P true false false true + P true false true false +
       P true false true true = 1) ∧
    (P true true false false + P true true false true + P true true true false +
       P true true true true = 1) ∧
    (P false false false false + P false false false true = P false true false false +
       P false true false true) ∧
    (P false false true false + P false false true true = P false true true false +
       P false true true true) ∧
    (P true false false false + P true false false true = P true true false false +
       P true true false true) ∧
    (P true false true false + P true false true true = P true true true false +
       P true true true true) ∧
    (P false false false false + P false false true false = P true false false false +
       P true false true false) ∧
    (P false false false true + P false false true true = P true false false true +
       P true false true true) ∧
    (P false true false false + P false true true false = P true true false false +
       P true true true false) ∧
    (P false true false true + P false true true true = P true true false true +
       P true true true true) :=
  ⟨ns_row_sum hP false false, ns_row_sum hP false true,
   ns_row_sum hP true false, ns_row_sum hP true true,
   ns_left_eq hP false false, ns_left_eq hP false true,
   ns_left_eq hP true false, ns_left_eq hP true true,
   ns_right_eq hP false false, ns_right_eq hP false true,
   ns_right_eq hP true false, ns_right_eq hP true true⟩

private lemma ns_nonneg_tuple {P : BinaryBox} (hP : BinaryNS P) :
    (0 ≤ P false false false false ∧ 0 ≤ P false false false true ∧
     0 ≤ P false false true false ∧ 0 ≤ P false false true true) ∧
    (0 ≤ P false true false false ∧ 0 ≤ P false true false true ∧
     0 ≤ P false true true false ∧ 0 ≤ P false true true true) ∧
    (0 ≤ P true false false false ∧ 0 ≤ P true false false true ∧
     0 ≤ P true false true false ∧ 0 ≤ P true false true true) ∧
    (0 ≤ P true true false false ∧ 0 ≤ P true true false true ∧
     0 ≤ P true true true false ∧ 0 ≤ P true true true true) :=
  ⟨⟨hP.nonneg _ _ _ _, hP.nonneg _ _ _ _, hP.nonneg _ _ _ _, hP.nonneg _ _ _ _⟩,
   ⟨hP.nonneg _ _ _ _, hP.nonneg _ _ _ _, hP.nonneg _ _ _ _, hP.nonneg _ _ _ _⟩,
   ⟨hP.nonneg _ _ _ _, hP.nonneg _ _ _ _, hP.nonneg _ _ _ _, hP.nonneg _ _ _ _⟩,
   ⟨hP.nonneg _ _ _ _, hP.nonneg _ _ _ _, hP.nonneg _ _ _ _, hP.nonneg _ _ _ _⟩⟩

private lemma chsh_variant_4_le {P : BinaryBox}
    (hCHSH : ∀ μ ν σ : Bool, chshVariantWinProb μ ν σ P ≤ 3 / 4) (μ ν σ : Bool) :
    4 * chshVariantWinProb μ ν σ P ≤ 3 := by
  linarith [hCHSH μ ν σ]

private lemma fine_exists_r00 {P : BinaryBox}
    (hP : BinaryNS P)
    (hCHSH : ∀ μ ν σ : Bool, chshVariantWinProb μ ν σ P ≤ 3 / 4) :
    let B₀ := P false false false false + P false false true false
    let B₁ := P false true false false + P false true true false
    ∃ r₀₀ : ℝ,
      (0 ≤ r₀₀ ∧ B₀ + B₁ - 1 ≤ r₀₀ ∧ P false true false false - P false false false true ≤ r₀₀ ∧
       B₀ + B₁ - 1 + P false false false true - P false true false false ≤ r₀₀ ∧
       P true true false false - P true false false true ≤ r₀₀ ∧
       B₀ + B₁ - 1 + P true false false true - P true true false false ≤ r₀₀) ∧
      (r₀₀ ≤ B₀ ∧ r₀₀ ≤ B₁ ∧ r₀₀ ≤ B₀ + P false true false false - P false false false false ∧
       r₀₀ ≤ B₁ + P false false false false - P false true false false ∧
       r₀₀ ≤ B₀ + P true true false false - P true false false false ∧
       r₀₀ ≤ B₁ + P true false false false - P true true false false) := by
  intro B₀ B₁
  -- Step 1: Unpack no-signaling linear equations, nonnegativity, and the eight CHSH bounds.
  rcases ns_equations hP with ⟨hs00, hs01, hs10, hs11, hl00, _, hl10, _, hr00, _, hr10, _⟩
  rcases ns_nonneg_tuple hP with
    ⟨⟨hn0000, hn0001, hn0010, hn0011⟩, ⟨hn0100, hn0101, hn0110, hn0111⟩,
     ⟨hn1000, hn1001, hn1010, hn1011⟩, ⟨hn1100, hn1101, hn1110, hn1111⟩⟩
  let L₁ : ℝ := 0
  let L₂ : ℝ := B₀ + B₁ - 1
  let L₃ : ℝ := P false true false false - P false false false true
  let L₄ : ℝ := B₀ + B₁ - 1 + P false false false true - P false true false false
  let L₅ : ℝ := P true true false false - P true false false true
  let L₆ : ℝ := B₀ + B₁ - 1 + P true false false true - P true true false false
  let U₁ : ℝ := B₀
  let U₂ : ℝ := B₁
  let U₃ : ℝ := B₀ + P false true false false - P false false false false
  let U₄ : ℝ := B₁ + P false false false false - P false true false false
  let U₅ : ℝ := B₀ + P true true false false - P true false false false
  let U₆ : ℝ := B₁ + P true false false false - P true true false false
  have hc000 := chsh_variant_4_le hCHSH false false false; rw [chshVariantWinProb_000] at hc000
  have hc001 := chsh_variant_4_le hCHSH false false true; rw [chshVariantWinProb_001] at hc001
  have hc010 := chsh_variant_4_le hCHSH false true false; rw [chshVariantWinProb_010] at hc010
  have hc011 := chsh_variant_4_le hCHSH false true true; rw [chshVariantWinProb_011] at hc011
  have hc100 := chsh_variant_4_le hCHSH true false false; rw [chshVariantWinProb_100] at hc100
  have hc101 := chsh_variant_4_le hCHSH true false true; rw [chshVariantWinProb_101] at hc101
  have hc110 := chsh_variant_4_le hCHSH true true false; rw [chshVariantWinProb_110] at hc110
  have hc111 := chsh_variant_4_le hCHSH true true true; rw [chshVariantWinProb_111] at hc111
  -- Step 2: Check all 36 pairwise inequalities `Lᵢ ≤ Uⱼ`.
  have hL1U : L₁ ≤ U₁ ∧ L₁ ≤ U₂ ∧ L₁ ≤ U₃ ∧ L₁ ≤ U₄ ∧ L₁ ≤ U₅ ∧ L₁ ≤ U₆ :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hL2U : L₂ ≤ U₁ ∧ L₂ ≤ U₂ ∧ L₂ ≤ U₃ ∧ L₂ ≤ U₄ ∧ L₂ ≤ U₅ ∧ L₂ ≤ U₆ :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hL3U : L₃ ≤ U₁ ∧ L₃ ≤ U₂ ∧ L₃ ≤ U₃ ∧ L₃ ≤ U₄ ∧ L₃ ≤ U₅ ∧ L₃ ≤ U₆ :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hL4U : L₄ ≤ U₁ ∧ L₄ ≤ U₂ ∧ L₄ ≤ U₃ ∧ L₄ ≤ U₄ ∧ L₄ ≤ U₅ ∧ L₄ ≤ U₆ :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hL5U : L₅ ≤ U₁ ∧ L₅ ≤ U₂ ∧ L₅ ≤ U₃ ∧ L₅ ≤ U₄ ∧ L₅ ≤ U₅ ∧ L₅ ≤ U₆ :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hL6U : L₆ ≤ U₁ ∧ L₆ ≤ U₂ ∧ L₆ ≤ U₃ ∧ L₆ ≤ U₄ ∧ L₆ ≤ U₅ ∧ L₆ ≤ U₆ :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  -- Step 3: Set `r₀₀ := max {L₁, ..., L₆}` and verify both bound families.
  let r₀₀ : ℝ := max L₁ (max L₂ (max L₃ (max L₄ (max L₅ L₆))))
  have hL : L₁ ≤ r₀₀ ∧ L₂ ≤ r₀₀ ∧ L₃ ≤ r₀₀ ∧ L₄ ≤ r₀₀ ∧ L₅ ≤ r₀₀ ∧ L₆ ≤ r₀₀ := by
    simp only [r₀₀, le_max_iff]
    exact ⟨Or.inl le_rfl, Or.inr (Or.inl le_rfl), Or.inr (Or.inr (Or.inl le_rfl)),
      Or.inr (Or.inr (Or.inr (Or.inl le_rfl))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl le_rfl)))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr le_rfl))))⟩
  have hU : r₀₀ ≤ U₁ ∧ r₀₀ ≤ U₂ ∧ r₀₀ ≤ U₃ ∧ r₀₀ ≤ U₄ ∧ r₀₀ ≤ U₅ ∧ r₀₀ ≤ U₆ := by
    simp only [r₀₀, max_le_iff]
    exact ⟨⟨hL1U.1, hL2U.1, hL3U.1, hL4U.1, hL5U.1, hL6U.1⟩,
      ⟨hL1U.2.1, hL2U.2.1, hL3U.2.1, hL4U.2.1, hL5U.2.1, hL6U.2.1⟩,
      ⟨hL1U.2.2.1, hL2U.2.2.1, hL3U.2.2.1, hL4U.2.2.1, hL5U.2.2.1, hL6U.2.2.1⟩,
      ⟨hL1U.2.2.2.1, hL2U.2.2.2.1, hL3U.2.2.2.1, hL4U.2.2.2.1, hL5U.2.2.2.1, hL6U.2.2.2.1⟩,
      ⟨hL1U.2.2.2.2.1, hL2U.2.2.2.2.1, hL3U.2.2.2.2.1, hL4U.2.2.2.2.1, hL5U.2.2.2.2.1,
        hL6U.2.2.2.2.1⟩,
      ⟨hL1U.2.2.2.2.2, hL2U.2.2.2.2.2, hL3U.2.2.2.2.2, hL4U.2.2.2.2.2, hL5U.2.2.2.2.2,
        hL6U.2.2.2.2.2⟩⟩
  exact ⟨r₀₀, hL, hU⟩

private lemma fine_x_false_dist {P : BinaryBox}
    (hP : BinaryNS P)
    (r₀₀ : ℝ)
    (hL1 : 0 ≤ r₀₀)
    (hL2 : (P false false false false + P false false true false) +
      (P false true false false + P false true true false) - 1 ≤ r₀₀)
    (hL3 : P false true false false - P false false false true ≤ r₀₀)
    (hL4 : (P false false false false + P false false true false) +
      (P false true false false + P false true true false) - 1 +
      P false false false true - P false true false false ≤ r₀₀)
    (hU1 : r₀₀ ≤ P false false false false + P false false true false)
    (hU2 : r₀₀ ≤ P false true false false + P false true true false)
    (hU3 : r₀₀ ≤ (P false false false false + P false false true false) +
      P false true false false - P false false false false)
    (hU4 : r₀₀ ≤ (P false true false false + P false true true false) +
      P false false false false - P false true false false) :
    let B₀ := P false false false false + P false false true false
    let B₁ := P false true false false + P false true true false
    let r : Bool → Bool → ℝ := fun b₀ b₁ ↦ match b₀, b₁ with
      | false, false => r₀₀
      | false, true => B₀ - r₀₀
      | true, false => B₁ - r₀₀
      | true, true => 1 - B₀ - B₁ + r₀₀
    ∃ p₃ : Bool → Bool → Bool → ℝ,
      (∀ a₀ b₀ b₁, 0 ≤ p₃ a₀ b₀ b₁) ∧
      (∀ b₀ b₁, p₃ false b₀ b₁ + p₃ true b₀ b₁ = r b₀ b₁) ∧
      (∀ a₀ b₀, p₃ a₀ b₀ false + p₃ a₀ b₀ true = P false false a₀ b₀) ∧
      (∀ a₀ b₁, p₃ a₀ false b₁ + p₃ a₀ true b₁ = P false true a₀ b₁) := by
  intro B₀ B₁ r
  rcases ns_equations hP with ⟨hs00, hs01, _, _, hl00, _, _, _, _, _, _, _⟩
  rcases ns_nonneg_tuple hP with ⟨⟨hn0000, hn0001, hn0010, hn0011⟩,
    ⟨hn0100, hn0101, hn0110, hn0111⟩, _, _⟩
  let l₁ : ℝ := 0
  let l₂ : ℝ := P false false false false - (B₀ - r₀₀)
  let l₃ : ℝ := P false true false false - (B₁ - r₀₀)
  let l₄ : ℝ := P false true false false - P false false false true
  let u₁ : ℝ := r₀₀
  let u₂ : ℝ := P false false false false
  let u₃ : ℝ := P false true false false
  let u₄ : ℝ := (1 - B₀ - B₁ + r₀₀) + P false true false false - P false false false true
  let u : ℝ := max l₁ (max l₂ (max l₃ l₄))
  have hl_le : l₁ ≤ u ∧ l₂ ≤ u ∧ l₃ ≤ u ∧ l₄ ≤ u :=
    ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
     le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
     le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  have hu_le : u ≤ u₁ ∧ u ≤ u₂ ∧ u ≤ u₃ ∧ u ≤ u₄ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [u, max_le_iff] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  let p₃ : Bool → Bool → Bool → ℝ := fun a₀ b₀ b₁ ↦ match a₀, b₀, b₁ with
    | false, false, false => u
    | false, false, true => P false false false false - u
    | false, true, false => P false true false false - u
    | false, true, true => P false false false true - P false true false false + u
    | true, b₀, b₁ => r b₀ b₁ - match b₀, b₁ with
        | false, false => u
        | false, true => P false false false false - u
        | true, false => P false true false false - u
        | true, true => P false false false true - P false true false false + u
  refine ⟨p₃, fun a₀ b₀ b₁ ↦ ?_, fun b₀ b₁ ↦ ?_, fun a₀ b₀ ↦ ?_, fun a₀ b₁ ↦ ?_⟩
  · cases a₀ <;> cases b₀ <;> cases b₁ <;> dsimp only [p₃, r] <;> linarith
  · cases b₀ <;> cases b₁ <;> dsimp only [p₃, r] <;> ring
  · cases a₀ <;> cases b₀ <;> dsimp only [p₃, r, B₀, B₁] <;> linarith
  · cases a₀ <;> cases b₁ <;> dsimp only [p₃, r, B₀, B₁] <;> linarith

private lemma fine_combine {P : BinaryBox}
    (r : Bool → Bool → ℝ) (p₃ q₃ : Bool → Bool → Bool → ℝ)
    (hr0 : ∀ b₀ b₁, 0 ≤ r b₀ b₁)
    (hr1 : ∑ b₀ : Bool, ∑ b₁ : Bool, r b₀ b₁ = 1)
    (hp0 : ∀ a₀ b₀ b₁, 0 ≤ p₃ a₀ b₀ b₁)
    (hpr : ∀ b₀ b₁, p₃ false b₀ b₁ + p₃ true b₀ b₁ = r b₀ b₁)
    (hp00 : ∀ a₀ b₀, p₃ a₀ b₀ false + p₃ a₀ b₀ true = P false false a₀ b₀)
    (hp01 : ∀ a₀ b₁, p₃ a₀ false b₁ + p₃ a₀ true b₁ = P false true a₀ b₁)
    (hq0 : ∀ a₁ b₀ b₁, 0 ≤ q₃ a₁ b₀ b₁)
    (hqr : ∀ b₀ b₁, q₃ false b₀ b₁ + q₃ true b₀ b₁ = r b₀ b₁)
    (hq10 : ∀ a₁ b₀, q₃ a₁ b₀ false + q₃ a₁ b₀ true = P true false a₁ b₀)
    (hq11 : ∀ a₁ b₁, q₃ a₁ false b₁ + q₃ a₁ true b₁ = P true true a₁ b₁) :
    IsLocalBox P := by
  -- Step 1: Define the Markov gluing weights `w` over `Bool × Bool × Bool × Bool`.
  let w : Bool × Bool × Bool × Bool → ℝ := fun ⟨a₀, a₁, b₀, b₁⟩ ↦
    if r b₀ b₁ = 0 then 0 else p₃ a₀ b₀ b₁ * q₃ a₁ b₀ b₁ / r b₀ b₁
  have hp_le (a₀ b₀ b₁ : Bool) : p₃ a₀ b₀ b₁ ≤ r b₀ b₁ := by
    cases a₀ <;> linarith [hp0 false b₀ b₁, hp0 true b₀ b₁, hpr b₀ b₁]
  have hq_le (a₁ b₀ b₁ : Bool) : q₃ a₁ b₀ b₁ ≤ r b₀ b₁ := by
    cases a₁ <;> linarith [hq0 false b₀ b₁, hq0 true b₀ b₁, hqr b₀ b₁]
  -- Step 2: Check nonnegativity and marginals over `a₁` and `a₀`.
  have hw0 (k : Bool × Bool × Bool × Bool) : 0 ≤ w k := by
    rcases k with ⟨a₀, a₁, b₀, b₁⟩
    dsimp only [w]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hp0 a₀ b₀ b₁) (hq0 a₁ b₀ b₁)) (hr0 b₀ b₁)
  have hw_sum_a1 (a₀ b₀ b₁ : Bool) :
      w (a₀, false, b₀, b₁) + w (a₀, true, b₀, b₁) = p₃ a₀ b₀ b₁ := by
    dsimp only [w]
    by_cases h0 : r b₀ b₁ = 0
    · simp only [h0, ↓reduceIte, add_zero]
      linarith [hp0 a₀ b₀ b₁, hp_le a₀ b₀ b₁]
    · simp only [h0, ↓reduceIte]
      have hs := hqr b₀ b₁
      field_simp
      linear_combination p₃ a₀ b₀ b₁ * hs
  have hw_sum_a0 (a₁ b₀ b₁ : Bool) :
      w (false, a₁, b₀, b₁) + w (true, a₁, b₀, b₁) = q₃ a₁ b₀ b₁ := by
    dsimp only [w]
    by_cases h0 : r b₀ b₁ = 0
    · simp only [h0, ↓reduceIte, add_zero]
      linarith [hq0 a₁ b₀ b₁, hq_le a₁ b₀ b₁]
    · simp only [h0, ↓reduceIte]
      have hs := hpr b₀ b₁
      field_simp
      linear_combination q₃ a₁ b₀ b₁ * hs
  have hw1 : ∑ k : Bool × Bool × Bool × Bool, w k = 1 := by
    simp only [Fintype.sum_prod_type]
    calc ∑ a₀ : Bool, ∑ a₁ : Bool, ∑ b₀ : Bool, ∑ b₁ : Bool, w (a₀, a₁, b₀, b₁)
        = ∑ b₀ : Bool, ∑ b₁ : Bool,
            ((w (false, false, b₀, b₁) + w (false, true, b₀, b₁)) +
             (w (true, false, b₀, b₁) + w (true, true, b₀, b₁))) := by
            simp only [Fintype.sum_bool]; ring
      _ = ∑ b₀ : Bool, ∑ b₁ : Bool, r b₀ b₁ := by
            refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
            rw [hw_sum_a1, hw_sum_a1, hpr]
      _ = 1 := hr1
  have hff (a₀ b₀ : Bool) :
      ∑ a₁ : Bool, ∑ b₁ : Bool, w (a₀, a₁, b₀, b₁) = P false false a₀ b₀ := by
    simp only [Fintype.sum_bool]
    linarith [hw_sum_a1 a₀ b₀ false, hw_sum_a1 a₀ b₀ true, hp00 a₀ b₀]
  have hft (a₀ b₁ : Bool) :
      ∑ a₁ : Bool, ∑ b₀ : Bool, w (a₀, a₁, b₀, b₁) = P false true a₀ b₁ := by
    simp only [Fintype.sum_bool]
    linarith [hw_sum_a1 a₀ false b₁, hw_sum_a1 a₀ true b₁, hp01 a₀ b₁]
  have htf (a₁ b₀ : Bool) :
      ∑ a₀ : Bool, ∑ b₁ : Bool, w (a₀, a₁, b₀, b₁) = P true false a₁ b₀ := by
    simp only [Fintype.sum_bool]
    linarith [hw_sum_a0 a₁ b₀ false, hw_sum_a0 a₁ b₀ true, hq10 a₁ b₀]
  have htt (a₁ b₁ : Bool) :
      ∑ a₀ : Bool, ∑ b₀ : Bool, w (a₀, a₁, b₀, b₁) = P true true a₁ b₁ := by
    simp only [Fintype.sum_bool]
    linarith [hw_sum_a0 a₁ false b₁, hw_sum_a0 a₁ true b₁, hq11 a₁ b₁]
  exact ⟨w, hw0, hw1, hff, hft, htf, htt⟩

theorem local_of_fine_facets {P : BinaryBox} (hP : BinaryNS P) (facets : AllFineFacets P) :
    IsLocalBox P := by
  have hCHSH (μ ν σ : Bool) : chshVariantWinProb μ ν σ P ≤ 3 / 4 := by
    have h := facets μ ν σ
    obtain ⟨s₀, s₁, s₂, s₃, _⟩ := ns_equations hP
    cases μ <;> cases ν <;> cases σ <;>
      norm_num [chshVariantWinProb, fineFacet, correlation, facetParity, sign, Fintype.sum_bool] at h ⊢ <;>
      linarith
  -- Step 1: Select Bob's joint marginal `r₀₀` satisfying the 36 Fine interval bounds.
  rcases fine_exists_r00 hP hCHSH with
    ⟨r₀₀, ⟨hL1, hL2, hL3, hL4, hL5, hL6⟩, ⟨hU1, hU2, hU3, hU4, hU5, hU6⟩⟩
  let B₀ : ℝ := P false false false false + P false false true false
  let B₁ : ℝ := P false true false false + P false true true false
  let r : Bool → Bool → ℝ := fun b₀ b₁ ↦ match b₀, b₁ with
    | false, false => r₀₀
    | false, true => B₀ - r₀₀
    | true, false => B₁ - r₀₀
    | true, true => 1 - B₀ - B₁ + r₀₀
  -- Step 2: Construct the 3-bit marginal `p₃` for `x = false` and `q₃` for `x = true`.
  rcases fine_x_false_dist hP r₀₀ hL1 hL2 hL3 hL4 hU1 hU2 hU3 hU4 with
    ⟨p₃, hp0, hpr, hp00, hp01⟩
  let P' : BinaryBox := fun x y a b ↦ P (!x) y a b
  have hP' : BinaryNS P' :=
    BinaryNS.mk (fun x y a b ↦ hP.nonneg _ _ _ _) (fun x y ↦ hP.normalized _ _)
      (fun x y₁ y₂ a ↦ hP.left _ _ _ _) (fun x₁ x₂ y b ↦ hP.right _ _ _ _)
  have hB0 : P' false false false false + P' false false true false = B₀ :=
    (ns_right_eq hP false false).symm
  have hB1 : P' false true false false + P' false true true false = B₁ :=
    (ns_right_eq hP true false).symm
  rcases fine_x_false_dist hP' r₀₀ hL1 (by rw [hB0, hB1]; exact hL2) hL5
      (by rw [hB0, hB1]; exact hL6) (by rw [hB0]; exact hU1) (by rw [hB1]; exact hU2)
      (by rw [hB0]; exact hU5) (by rw [hB1]; exact hU6) with
    ⟨q₃, hq0, hqr', hq10, hq11⟩
  -- Step 3: Glue `p₃` and `q₃` along `r` into a 4-bit local hidden-variable distribution.
  have hqr : ∀ b₀ b₁, q₃ false b₀ b₁ + q₃ true b₀ b₁ = r b₀ b₁ := by
    intro b₀ b₁; have h := hqr' b₀ b₁
    cases b₀ <;> cases b₁ <;> dsimp only [r] <;> linarith [hB0, hB1]
  have hr0 : ∀ b₀ b₁, 0 ≤ r b₀ b₁ := by
    intro b₀ b₁; cases b₀ <;> cases b₁ <;> dsimp only [r, B₀, B₁] <;> linarith
  have hr1 : ∑ b₀ : Bool, ∑ b₁ : Bool, r b₀ b₁ = 1 := by
    simp only [Fintype.sum_bool, r]; ring
  exact fine_combine r p₃ q₃ hr0 hr1 hp0 hpr hp00 hp01 hq0 hqr hq10 hq11


end

noncomputable section

def abBox (P : NoSignalingBox) : BinaryBox := fun x y a b => ∑ c, P.p x y false a b c
def acBox (P : NoSignalingBox) : BinaryBox := fun x z a c => ∑ b, P.p x false z a b c

private def swapPartners (P : NoSignalingBox) : NoSignalingBox where
  p x y z a b c := P.p x z y a c b
  nonneg _ _ _ _ _ _ := P.nonneg .. 
  normalized x y z := by simpa only [Finset.sum_comm (f := fun b c => P.p x z y _ c b)] using P.normalized x z y
  ab x y z a b := P.ac x z y a b
  ac x y z a c := P.ab x z y a c
  bc x y z b c := P.bc x z y c b

private theorem abNS (P : NoSignalingBox) : BinaryNS (abBox P) where
  nonneg _ _ _ _ := Finset.sum_nonneg fun _ _ => P.nonneg ..
  normalized x y := P.normalized x y false
  left x y z a := by
    unfold abBox
    calc
      _ = ∑ c, ∑ b, P.p x y false a b c := Finset.sum_comm
      _ = ∑ c, ∑ b, P.p x false false a b c := Finset.sum_congr rfl fun c _ => P.ac .. 
      _ = ∑ c, ∑ b, P.p x z false a b c := Finset.sum_congr rfl fun c _ => (P.ac ..).symm
      _ = _ := Finset.sum_comm
  right x z y b := by
    unfold abBox
    calc
      _ = ∑ c, ∑ a, P.p x y false a b c := Finset.sum_comm
      _ = ∑ c, ∑ a, P.p false y false a b c := Finset.sum_congr rfl fun c _ => P.bc ..
      _ = ∑ c, ∑ a, P.p z y false a b c := Finset.sum_congr rfl fun c _ => (P.bc ..).symm
      _ = _ := Finset.sum_comm

private theorem sum_flip (f : Bool → ℝ) (s : Bool) : ∑ i, f (xor i s) = ∑ i, f i := by
  cases s <;> simp [add_comm]

private def setting (μ y : Bool) := xor y μ
private def flipBit (μ ν σ y : Bool) := xor (ν && setting μ y) σ

/-- Each partner independently permutes its inputs and flips its outputs.
Alice retains the same two measurements in both experiments. -/
private def relabel (P : NoSignalingBox) (μ ν σ u v s : Bool) : NoSignalingBox where
  p x y z a b c := P.p x (setting μ y) (setting u z) a
    (xor b (flipBit μ ν σ y)) (xor c (flipBit u v s z))
  nonneg _ _ _ _ _ _ := P.nonneg ..
  normalized x y z := by
    calc
      _ = ∑ a, ∑ b, ∑ c, P.p x (setting μ y) (setting u z) a (xor b (flipBit μ ν σ y)) c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sum_flip _ _
      _ = ∑ a, ∑ b, ∑ c, P.p x (setting μ y) (setting u z) a b c :=
        Finset.sum_congr rfl fun a _ => sum_flip (fun b => ∑ c, P.p x (setting μ y) (setting u z) a b c) _
      _ = 1 := P.normalized ..
  ab x y z a b := (sum_flip _ _).trans <| (P.ab ..).trans <| (P.ab ..).symm.trans (sum_flip _ _).symm
  ac x y z a c := by
    exact (sum_flip (fun b' => P.p x (setting μ y) (setting u z) a b' (xor c (flipBit u v s z))) _).trans <|
      (P.ac ..).trans <| (P.ac ..).symm.trans (sum_flip (fun b' => P.p x (setting μ false) (setting u z) a b' (xor c (flipBit u v s z))) _).symm
  bc x y z b c := P.bc ..

private def relabelPair (P : BinaryBox) (μ ν σ : Bool) : BinaryBox :=
  fun x y a b => P x (setting μ y) a (xor b (flipBit μ ν σ y))

private theorem relabelMarginals (P : NoSignalingBox) (μ ν σ u v s : Bool) :
    abBox (relabel P μ ν σ u v s) = relabelPair (abBox P) μ ν σ ∧
    acBox (relabel P μ ν σ u v s) = relabelPair (acBox P) u v s := by
  constructor <;> funext x y a b
  · unfold abBox relabel relabelPair
    rw [sum_flip]; exact P.ab ..
  · unfold acBox relabel relabelPair
    exact (sum_flip (fun b' => P.p x (setting μ false) (setting u y) a b' (xor b (flipBit u v s y))) _).trans (P.ac ..)

private theorem relabel_score (P : BinaryBox) (μ ν σ : Bool) :
    chsh (correlation (relabelPair P μ ν σ)) false true false true = fineFacet P μ ν σ := by
  cases μ <;> cases ν <;> cases σ <;>
    norm_num [chsh, correlation, relabelPair, setting, flipBit, fineFacet, facetParity,
      Fintype.sum_bool, sign] <;> ring

theorem cross_facet_monogamy (P : NoSignalingBox) (μ ν σ u v s : Bool) :
    |fineFacet (abBox P) μ ν σ| + |fineFacet (acBox P) u v s| ≤ 4 := by
  let Q := relabel P μ ν σ u v s
  have bound := no_signaling_chsh_monogamy Q
  change |chsh (correlation (abBox Q)) false true false true| +
    |chsh (correlation (acBox Q)) false true false true| ≤ 4 at bound
  obtain ⟨hab, hac⟩ := relabelMarginals P μ ν σ u v s
  simpa only [Q, hab, hac, relabel_score] using bound

theorem full_marginal_locality (P : NoSignalingBox) :
    (AllFineFacets (abBox P) ∧ IsLocalBox (abBox P)) ∨
    (AllFineFacets (acBox P) ∧ IsLocalBox (acBox P)) := by
  by_cases h : AllFineFacets (abBox P)
  · exact Or.inl ⟨h, local_of_fine_facets (abNS P) h⟩
  unfold AllFineFacets at h
  push Not at h
  obtain ⟨μ, ν, σ, h⟩ := h
  have good : AllFineFacets (acBox P) := by
    intro u v s
    linarith [cross_facet_monogamy P μ ν σ u v s, le_abs_self (fineFacet (abBox P) μ ν σ),
      le_abs_self (fineFacet (acBox P) u v s)]
  exact Or.inr ⟨good, local_of_fine_facets (abNS (swapPartners P)) good⟩

theorem one_local_box (P : NoSignalingBox) : IsLocalBox (abBox P) ∨ IsLocalBox (acBox P) :=
  (full_marginal_locality P).imp And.right And.right

def signalingAtom (k : Bool) : BinaryBox := fun x y a b =>
  if a = k ∧ b = xor k (x && y) then 1 else 0

theorem signaling_components (k : Bool) :
    (∀ x y, ∃ a b, signalingAtom k x y a b = 1 ∧
      ∀ a' b', (a', b') ≠ (a, b) → signalingAtom k x y a' b' = 0) ∧
    (∑ a, signalingAtom k false true a k) ≠ ∑ a, signalingAtom k true true a k := by
  constructor
  · intro x y
    refine ⟨k, xor k (x && y), by simp [signalingAtom], ?_⟩
    intro a b h
    simp [signalingAtom, Prod.mk.injEq] at h ⊢
    exact h
  · cases k <;> norm_num [signalingAtom, Fintype.sum_bool]

def halfMixture : BinaryBox := fun x y a b =>
  (signalingAtom false x y a b + signalingAtom true x y a b) / 2

theorem signaling_mixture_trap :
    (∀ k, ¬ BinaryNS (signalingAtom k)) ∧ BinaryNS halfMixture ∧
    (∀ x y a, (∑ b, halfMixture x y a b) = 1/2) ∧
    (∀ x y b, (∑ a, halfMixture x y a b) = 1/2) ∧ fineFacet halfMixture false false false = 4 := by
  have fairA (x y a : Bool) : (∑ b, halfMixture x y a b) = 1/2 := by
    cases x <;> cases y <;> cases a <;> norm_num [halfMixture, signalingAtom, Fintype.sum_bool]
  have fairB (x y b : Bool) : (∑ a, halfMixture x y a b) = 1/2 := by
    cases x <;> cases y <;> cases b <;> norm_num [halfMixture, signalingAtom, Fintype.sum_bool]
  refine ⟨?_, ⟨?_, ?_, fun _ _ _ _ => (fairA ..).trans (fairA ..).symm,
    fun _ _ _ _ => (fairB ..).trans (fairB ..).symm⟩, fairA, fairB, ?_⟩
  · intro k hk
    exact (signaling_components k).2 (hk.right false true true k)
  · intro x y a b
    unfold halfMixture signalingAtom
    positivity
  · intro x y
    simp_rw [fairA]
    norm_num
  · norm_num [fineFacet, correlation, facetParity, halfMixture, signalingAtom, Fintype.sum_bool, sign]

end

open DDF.FrontierDiscovery.MultipartiteEntanglementMonogamyAndHolism
open DDF.Physics.QuantumEntanglementAndBellInequality
noncomputable section

open Matrix
open scoped Kronecker Matrix ComplexOrder

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

theorem commuting_chsh_bound (ρ : Density ((ι × κ) × τ)) (A : Bool → Spin ι)
    (B : Bool → Spin κ) (C : Bool → Spin τ)
    (comm : (A false).op * (A true).op = (A true).op * (A false).op) :
    |(quantumCorrelations ρ A B C).S_AB| ≤ 2 := by
  let T (x y : Bool) := tensor (A x).op (B y).op (1 : Operator τ)
  let M := T false false + T false true + T true false - T true true
  have herm : M.IsHermitian := by
    unfold Matrix.IsHermitian
    simp [M, T, tensor, conjTranspose_kronecker, (A _).hermitian.eq, (B _).hermitian.eq]
  have square : M * M = 1 + 1 + 1 + 1 := by
    simp only [M, T, tensor, sub_mul, add_mul, mul_sub, mul_add, ← mul_kronecker_mul,
      mul_one, (A _).involution, (B _).involution, comm, one_kronecker_one]
    abel
  have v := DDF.Physics.QuantumCore.Density.born_variance ρ M herm
  rw [square] at v
  have val : ρ.expect M = (quantumCorrelations ρ A B C).S_AB := by
    simp [M, T, quantumCorrelations, Correlations.S_AB, chsh, Density.expect, mul_add, mul_sub]
  rw [val] at v
  have norm : ρ.expect (1 + 1 + 1 + 1) = 4 := by
    simp [Density.expect, mul_add, ρ.trace_one]
    norm_num
  rw [norm] at v
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem violation_forces_incompatibility (ρ : Density ((ι × κ) × τ)) (A : Bool → Spin ι)
    (B : Bool → Spin κ) (C : Bool → Spin τ) (h : 2 < |(quantumCorrelations ρ A B C).S_AB|) :
    (A false).op * (A true).op ≠ (A true).op * (A false).op ∧
      |(quantumCorrelations ρ A B C).S_AC| < 2 := by
  refine ⟨fun comm => h.not_ge (commuting_chsh_bound ρ A B C comm), ?_⟩
  have disk := quantum_toner_verstraete ρ A B C
  dsimp only at disk
  rw [← sq_abs (quantumCorrelations ρ A B C).S_AB, ← sq_abs (quantumCorrelations ρ A B C).S_AC] at disk
  nlinarith [sq_nonneg (|(quantumCorrelations ρ A B C).S_AB| - 2),
    sq_nonneg (|(quantumCorrelations ρ A B C).S_AC| - 2)]

theorem tsirelson_no_broadcast (ρ : Density ((ι × κ) × τ)) (A : Bool → Spin ι)
    (B : Bool → Spin κ) (C : Bool → Spin τ)
    (h : |(quantumCorrelations ρ A B C).S_AB| = 2 * Real.sqrt 2) :
    (A false).op * (A true).op ≠ (A true).op * (A false).op ∧
      (quantumCorrelations ρ A B C).S_AC = 0 := by
  refine ⟨(violation_forces_incompatibility ρ A B C ?_).1,
    abs_eq_zero.mp (tsirelson_forces_zero ρ A B C h)⟩
  rw [h]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

end

namespace Entropy

namespace OMA.S_itp_entropy_region

open scoped BigOperators

/-- Nonempty subsets of `Fin n`, indexing the `2^n - 1` joint entropy coordinates. -/
abbrev NonemptySubset (n : ℕ) := {S : Finset (Fin n) // S.Nonempty}

/-- Marginal probability mass of the subvector `(X_i)_{i ∈ S}` at outcome `y : S → Fin k`,
given a joint probability mass function `p` on `Fin n → Fin k`. -/
noncomputable def marginalMass {n k : ℕ} (p : (Fin n → Fin k) → ℝ)
    (S : Finset (Fin n)) (y : S → Fin k) : ℝ :=
  ∑ x : Fin n → Fin k, if (fun i : S => x i.1) = y then p x else 0

/-- Joint Shannon entropy `H(X_S)` in bits for a subset `S ⊆ Fin n`. -/
noncomputable def subsetEntropy {n k : ℕ} (p : (Fin n → Fin k) → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  (∑ y : S → Fin k, Real.negMulLog (marginalMass p S y)) / Real.log 2

/-- The set `Γ*_n` of entropic vectors of `n` jointly distributed discrete random variables
with finite alphabets, as a subset of `ℝ^{2^n - 1}`. -/
def entropicVectors (n : ℕ) : Set (NonemptySubset n → ℝ) :=
  {h | ∃ (k : ℕ) (p : (Fin n → Fin k) → ℝ),
    (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
    ∀ S : NonemptySubset n, h S = subsetEntropy p S.1}

/-- A subset of `ℝ^ι` is semialgebraic if it is a finite union of basic semialgebraic sets
cut out by finitely many real multivariate polynomial equations and strict inequalities. -/
def IsSemialgebraic {ι : Type*} (A : Set (ι → ℝ)) : Prop :=
  ∃ (m : ℕ) (r s : Fin m → ℕ)
    (P : (i : Fin m) → Fin (r i) → MvPolynomial ι ℝ)
    (Q : (i : Fin m) → Fin (s i) → MvPolynomial ι ℝ),
    A = ⋃ i : Fin m,
      {x | (∀ j : Fin (r i), MvPolynomial.eval x (P i j) = 0) ∧
           (∀ l : Fin (s i), 0 < MvPolynomial.eval x (Q i l))}

end OMA.S_itp_entropy_region

section
open Finset
namespace N0

variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]
variable [DecidableEq X] [DecidableEq Y]
noncomputable def mass (f : Ω → X) (x : X) : ℝ := by
  classical
  exact ((univ.filter fun a => f a = x).card : ℝ) / Fintype.card Ω

omit [Fintype Y] in
/-- Summing the joint masses over complete configurations induces the same
marginal as counting directly in the row space. The restriction map of the
official statement is the special case g(x)=x restricted to the subset. -/
lemma d24 (f : Ω → X) (g : X → Y) (y : Y) :
    (∑ x : X, if g x = y then mass f x else 0) = mass (g ∘ f) y := by
  classical
  simp only [mass,Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,Nat.cast_zero]
  simp_rw [Finset.sum_div]
  calc
    _ = ∑ x : X, ∑ a : Ω, if g x = y then (if f a = x then (1:ℝ) else 0) / Fintype.card Ω else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : g x=y <;> simp only [h,ite_true,ite_false,Finset.sum_const_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single (f a)]
      · by_cases h : g (f a)=y <;> simp [h]
      · intro x _ hx
        simp [Ne.symm hx]
      · simp

omit [Fintype X] in
/-- Equal fibre sizes imply the required uniform probabilities. Zeros off the
support are allowed; C is the support cardinality and F the common fibre size. -/
lemma d83 (f : Ω → X) (S : Finset X) (F : ℕ)
    (hcard : Fintype.card Ω = S.card * F) (hF : 0<F)
    (hf : ∀ x, (Finset.univ.filter fun a => f a=x).card = if x∈S then F else 0)
    (x : X) : mass f x = if x∈S then (S.card:ℝ)⁻¹ else 0 := by
  classical
  rw [mass,hf,hcard]
  by_cases h : x∈S
  · simp only [h,ite_true,Nat.cast_mul]
    have hf' : (F:ℝ) ≠ 0 := by exact_mod_cast hF.ne'
    have hs' : (S.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨x,h⟩).ne'
    field_simp
  · simp [h]

end N0
end

section
namespace N1

abbrev d117 (R : Type*) := Fin 5 → R

/-- Coordinates of weights are f, l, m, defect=P/4 and v=V. Masks use A=1,B=2,C=4,D=8. -/
def profile {R : Type*} [CommRing R] (w : d117 R) (i : Fin 16) : R :=
  let f := w 0
  let L := w 1 + w 2
  let m := w 2
  let defect := w 3
  let v := w 4
  match i.val with
  | 0 => 0
  | 1 | 2 => 2*f+L
  | 3 => 2*f+2*L+3*defect+v
  | 4 | 8 => f+m
  | 5 | 6 | 9 | 10 => 2*f+L+m
  | 12 => 2*f+2*m-defect
  | 13 | 14 => 2*f+L+2*m-defect
  | _ => 2*f+2*L+m+2*defect+v

def J {R : Type*} [CommRing R] (h : Fin 16 → R) := h 1+h 2-h 3
def V {R : Type*} [CommRing R] (h : Fin 16 → R) :=
  J h - (h 5+h 6-h 4-h 7) - (h 9+h 10-h 8-h 11) - (h 4+h 8-h 12)
def P {R : Type*} [CommRing R] (h : Fin 16 → R) :=
  (h 3+h 6-h 2-h 7)+(h 3+h 5-h 1-h 7)+(h 3+h 10-h 2-h 11)+(h 3+h 9-h 1-h 11)

lemma d33 {R : Type*} [CommRing R] (w : d117 R) :
    J (profile w) = 2*w 0-3*w 3-w 4 ∧
    V (profile w) = w 4 ∧ P (profile w) = 4*w 3 := by
  refine ⟨?_,?_,?_⟩ <;> simp [J,V,P,profile] <;> ring

def cell {R : Type*} [Field R] (x y : R) : d117 R := ![1/2,1,1,x*y/4,y]

/-- Properties pulled back from an almost-entropic cone by the linear profile. -/
structure d63 (E : Set (d117 ℝ)) : Prop where
  add : ∀ a ∈ E, ∀ b ∈ E, a+b ∈ E
  scale : ∀ a ∈ E, ∀ c : ℝ, 0 ≤ c → c • a ∈ E
  shared : ![1,0,0,0,0] ∈ E
  privateBits : ![0,1,0,0,0] ∈ E
  parity : ![0,0,1,0,0] ∈ E

lemma d51 {E} (c : d63 E) {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : 0 ≤ m) : ![a,b,m,0,0] ∈ E := by
  have h := c.add _ (c.add _ (c.scale _ c.shared a ha) _ (c.scale _ c.privateBits b hb))
    _ (c.scale _ c.parity m hm)
  convert h using 1
  funext i
  fin_cases i <;> simp [Pi.add_apply,smul_eq_mul]

lemma d118 {E} (c : d63 E) {w : d117 ℝ} (hw : w ∈ E)
    {x : ℝ} (hpos : 0 < w 4) (hray : 4*w 3=x*w 4) :
    ∃ y : ℝ, 0 < y ∧ cell x y ∈ E := by
  let B := 1+|w 0|+|w 1|+|w 2|
  have hB : 0 < B := by dsimp [B]; linarith [abs_nonneg (w 0),abs_nonneg (w 1),abs_nonneg (w 2)]
  let t := 1/(2*B)
  have ht : 0 < t := div_pos zero_lt_one (by linarith)
  have bound (i : Fin 5) (hi : w i ≤ B) : t*w i ≤ 1/2 := by
    dsimp [t]; rw [one_div_mul_eq_div]
    apply (div_le_iff₀ (by linarith : 0 < 2*B)).mpr
    linarith
  have h₀ := bound 0 (by dsimp [B]; linarith [le_abs_self (w 0),abs_nonneg (w 1),abs_nonneg (w 2)])
  have h₁ := bound 1 (by dsimp [B]; linarith [abs_nonneg (w 0),le_abs_self (w 1),abs_nonneg (w 2)])
  have h₂ := bound 2 (by dsimp [B]; linarith [abs_nonneg (w 0),abs_nonneg (w 1),le_abs_self (w 2)])
  have hn := d51 c (a:=1/2-t*w 0) (b:=1-t*w 1) (m:=1-t*w 2)
    (by linarith) (by linarith) (by linarith)
  refine ⟨t*w 4,mul_pos ht hpos,?_⟩
  have h := c.add _ (c.scale _ hw t ht.le) _ hn
  convert h using 1
  funext i
  fin_cases i <;> simp [cell,Pi.add_apply,Pi.smul_apply,smul_eq_mul];
    nlinarith [congrArg (t * ·) hray]

/-- The positive and negative tables may be combined and padded to hit each desired ray. -/
lemma d119 {E} (c : d63 E) {x : ℝ} (hx : 0 < x)
    {u v : d117 ℝ} (hu : u ∈ E) (hv : v ∈ E) (hup : 0 < u 3) (hvp : 0 < v 3)
    (huv : 4*u 3 < x*u 4) (hvv : x*v 4 < 4*v 3) :
    ∃ y : ℝ, 0 < y ∧ cell x y ∈ E := by
  let a := 4*v 3-x*v 4
  let b := x*u 4-4*u 3
  have ha : 0 < a := sub_pos.mpr hvv
  have hb : 0 < b := sub_pos.mpr huv
  let w := a • u + b • v
  have hw : w ∈ E := c.add _ (c.scale _ hu _ ha.le) _ (c.scale _ hv _ hb.le)
  have hw₃ : 0 < w 3 := add_pos (mul_pos ha hup) (mul_pos hb hvp)
  have hr : 4*w 3=x*w 4 := by dsimp [w,a,b,Pi.add_apply,Pi.smul_apply]; ring
  have hw₄ : 0 < w 4 := by by_contra! hn; nlinarith [mul_nonpos_of_nonneg_of_nonpos hx.le hn]
  exact d118 c hw hw₄ hr

/-- On the dyadic ray the symmetrized DFZ bound implies double-exponential thinness.
Only the single DFZ index s=2^n is used for a sample at n. -/
lemma d64 (n : ℕ) (y : ℝ) (hy : 0 ≤ y) :
    let s := (2:ℕ)^n
    let T := (2:ℝ)^s
    let x := (1/2:ℝ)^(n+3)
    let h := profile (cell x y)
    (2*T-1)*V h ≤ J h+(((s:ℝ)-1)*T+1)*P h →
      y ≤ (1/2:ℝ)^s := by
  dsimp only
  let s := (2:ℕ)^n
  let T := (2:ℝ)^s
  let x := (1/2:ℝ)^(n+3)
  have hforms := d33 (cell x y)
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hs : 1 ≤ (s:ℝ) := by exact_mod_cast (Nat.pow_pos (by decide : 0<2) : 0<s)
  have hxy : 0 ≤ x*y := mul_nonneg (pow_nonneg (by norm_num) _) hy
  have hxs : (s:ℝ)*x = 1/8 := by
    dsimp [s,x]; push_cast
    rw [pow_add]
    calc (2:ℝ)^n * ((1/2:ℝ)^n*(1/2:ℝ)^3) = (2*(1/2:ℝ))^n*(1/2:ℝ)^3 := by rw [mul_pow]; ring
         _ = _ := by norm_num
  change (2*T-1)*V (profile (cell x y)) ≤ _ → _
  intro h
  rw [hforms.1,hforms.2.1,hforms.2.2] at h
  simp only [cell,Matrix.cons_val_zero] at h
  change (2*T-1)*y ≤ 2*(1/2)-3*(x*y/4)-y+(((s:ℝ)-1)*T+1)*(4*(x*y/4)) at h
  have haux : (((s:ℝ)-1)*T+1)*(x*y) ≤ T*y/8 := calc
    _ ≤ ((s:ℝ)*T)*(x*y) := mul_le_mul_of_nonneg_right (by nlinarith) hxy
    _ = _ := by nlinarith only [congrArg (fun t : ℝ => T*y*t) hxs]
  have hty : T*y ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hT) hy]
  rw [one_div,inv_pow]
  change y ≤ T⁻¹
  rw [← one_div]
  exact (le_div_iff₀ (lt_of_lt_of_le zero_lt_one hT)).mpr (by simpa [mul_comm] using hty)

end N1
end

section
namespace N2

private lemma overhead (j : ℕ) : 8 * (j+3) + 1 ≤ 2 ^ (2*(j+3)) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [show 2*(j.succ+3) = 2*(j+3)+2 by omega, pow_add]
    norm_num
    omega

private lemma regroup (b d a : ℕ) :
    (2*b)^d * (a*b^2) = b^d * (a*(2^d*b^2)) := by rw [mul_pow]; ring

private lemma d34 (h : ℕ) :
    2^(2*h) * (2^(4*h) * (2^(4*h))^2) = (2:ℕ)^(14*h) := by
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  omega

private lemma d127 (h : ℕ) : ((2:ℕ)^(4*h))^(4*h) = 2^(16*h^2) := by
  rw [← pow_mul]
  congr 1
  ring

private lemma d52 (a b n : ℕ) :
    2*((2:ℕ)^a*2^b)^n = 2^((a+b)*n+1) := by
  rw [← pow_add, ← pow_mul, pow_succ, Nat.mul_comm]

set_option maxHeartbeats 900000 in
/-- The explicit digit parameters beat every prescribed integer threshold.
The field size only enters through q ≥ 2 in the final comparison. -/
lemma d14 (k q : ℕ) (hq : 2 ≤ q) :
    let h := 4*k+3
    let d := 4*h
    let b := 2^d
    let r := b^d
    let m := (2*b-1)^d * (2*d*(b-1)^2+1)
    q*m^(4*k+2) < (q-1)*r^(4*k+3) := by
  let h := 4*k+3
  let d := 4*h
  let b := 2^d
  let r := b^d
  let m := (2*b-1)^d * (2*d*(b-1)^2+1)
  change q*m^(4*k+2) < (q-1)*r^(4*k+3)
  have hb : 1 ≤ b^2 := Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2))
  have hc : 2*d*(b-1)^2 + 1 ≤ (2*d+1)*b^2 := calc
    _ ≤ 2*d*b^2 + b^2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)) hb
    _ = _ := by ring
  have hd : 2*d + 1 ≤ 2^(2*h) := by
    rw [show 2*d = 8*h by dsimp only [d]; omega]
    exact overhead (4*k)
  have hm : m ≤ r*2^(14*h) := calc
    m ≤ (2*b)^d * ((2*d+1)*b^2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le _ _) _) hc
    _ = r * ((2*d+1)*(2^d*b^2)) := regroup b d (2*d+1)
    _ ≤ r * (2^(2*h)*(2^d*b^2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)
    _ = r * 2^(14*h) := congrArg (r * ·) (d34 h)
  have hr : r = 2^(16*h^2) := d127 h
  have h1 : 2*m^(4*k+2) < r^(4*k+3) := calc
    _ ≤ 2*(r*2^(14*h))^(4*k+2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
    _ = 2^((16*h^2+14*h)*(4*k+2)+1) := by rw [hr]; exact d52 _ _ _
    _ < 2^((16*h^2)*(4*k+3)) := by
      apply Nat.pow_lt_pow_right (by decide : 1 < 2)
      dsimp [h]
      nlinarith
    _ = r^(4*k+3) := by rw [hr,pow_mul]
  calc
    q*m^(4*k+2) ≤ ((q-1)*2)*m^(4*k+2) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = (q-1)*(2*m^(4*k+2)) := Nat.mul_assoc _ _ _
    _ < (q-1)*r^(4*k+3) := Nat.mul_lt_mul_of_pos_left h1 (by omega)

end N2
end

section
open Finset
namespace N3

noncomputable def push {Ω X : Type*} [Fintype Ω] (p : Ω → ℝ) (f : Ω → X) (x : X) : ℝ := by
  classical exact ∑ a, if f a=x then p a else 0

lemma d99 {Ω X : Type*} [Fintype Ω] [Fintype X] (p : Ω → ℝ) (f : Ω → X) :
    ∑ x, push p f x = ∑ a, p a := by classical simp [push,Finset.sum_comm]

lemma d53 {Ω X : Type*} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a)
    (f : Ω → X) (x : X) : 0 ≤ push p f x := by
  classical exact Finset.sum_nonneg (fun a _ => by split <;> simp [hp a])

lemma d84 {Ω X Y : Type*} [Fintype Ω] [Fintype X] (p : Ω → ℝ) (f : Ω → X)
    (g : X → Y) : push (push p f) g = push p (g ∘ f) := by
  classical
  funext y
  change (∑ x : X, if g x=y then push p f x else 0) = _
  calc
    _ = ∑ x : X, ∑ a : Ω, if g x=y then (if f a=x then p a else 0) else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases h : g x=y <;> simp [h,push]
    _ = _ := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_eq_single (f a)]
      · simp
      · intro x _ h; simp [Ne.symm h]
      · simp

lemma d85 {Ω Ξ X Y : Type*} [Fintype Ω] [Fintype Ξ]
    (p : Ω → ℝ) (q : Ξ → ℝ) (f : Ω → X) (g : Ξ → Y) (x : X) (y : Y) :
    push (fun a : Ω × Ξ => p a.1*q a.2) (Prod.map f g) (x,y) = push p f x*push q g y := by
  classical
  simp only [push,Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases h : f a=x <;> by_cases k : g b=y <;> simp [Prod.map,h,k]

lemma d25 {X Y : Type*} [Fintype X] (p : X → ℝ) (f : X → Y)
    (hf : Function.Injective f) (a : X) : push p f (f a) = p a := by
  classical simp [push,hf.eq_iff]
lemma d26 {X Y : Type*} [Fintype X] (p : X → ℝ) (f : X → Y)
    (y : Y) (hy : y ∉ Set.range f) : push p f y = 0 := by
  classical
  apply sum_eq_zero
  intro a _
  exact ite_eq_right (fun h => hy ⟨a,h⟩)

end N3
end

section
open Polynomial

namespace N4

/-- Divide out the maximal power of X, retaining the first nonzero coefficient. -/
private lemma stripLow {R : Type*} [CommRing R] {p : R[X]} :
    p ≠ 0 → ∃ (d : ℕ) (a : R) (t : R[X]), a ≠ 0 ∧ p = X^d * (C a + X*t) := by
  induction p using Polynomial.recOnHorner with
  | M0 => simp
  | MC p a hc ha _ =>
    intro _
    refine ⟨0,a,p.divX,ha,?_⟩
    have he := X_mul_divX_add p
    rw [hc,C_0,add_zero] at he
    simp [he,add_comm]
  | MX p hp ih =>
    intro _
    obtain ⟨d,a,t,ha,hd⟩ := ih hp
    refine ⟨d+1,a,t,ha,?_⟩
    rw [hd,pow_succ]
    ring

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private lemma boundedOne (p : K[X]) :
    ∃ M : K, 0 ≤ M ∧ ∀ x : K, 0 ≤ x → x ≤ 1 → |p.eval x| ≤ M := by
  induction p using Polynomial.induction_on' with
  | monomial n a =>
    refine ⟨|a|,abs_nonneg _,?_⟩
    intro x hx hx1
    rw [eval_monomial,abs_mul,abs_of_nonneg (pow_nonneg hx _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx hx1)
  | add p q hp hq =>
    obtain ⟨M,hM,hm⟩ := hp
    obtain ⟨N,hN,hn⟩ := hq
    exact ⟨M+N,add_nonneg hM hN,fun x hx hx1 => by
      rw [eval_add]
      exact (abs_add_le ..).trans (add_le_add (hm _ hx hx1) (hn _ hx hx1))⟩

/-- Inner variable X is evaluated at x, outer variable Y at y. -/
noncomputable def value (p : Polynomial (Polynomial K)) (x y : K) : K := (p.eval (C y)).eval x

private lemma boundedTwo (p : Polynomial (Polynomial K)) :
    ∃ M : K, 0 ≤ M ∧ ∀ x y : K, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → |value p x y| ≤ M := by
  induction p using Polynomial.induction_on' with
  | monomial n a =>
    obtain ⟨M,hM,hm⟩ := boundedOne a
    refine ⟨M,hM,?_⟩
    intro x y hx hx1 hy hy1
    simp only [value,eval_monomial,eval_mul,eval_pow,eval_C,abs_mul,abs_of_nonneg (pow_nonneg hy n)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hy hy1)).trans (hm _ hx hx1)
  | add p q hp hq =>
    obtain ⟨M,hM,hm⟩ := hp
    obtain ⟨N,hN,hn⟩ := hq
    refine ⟨M+N,add_nonneg hM hN,?_⟩
    intro x y hx hx1 hy hy1
    simp only [value, eval_add]
    exact (abs_add_le ..).trans (add_le_add (hm _ _ hx hx1 hy hy1) (hn _ _ hx hx1 hy hy1))

/-- S contains positive points below every prescribed power near the origin. -/
def d35 (S : Set (K × K)) : Prop :=
  ∀ (d : ℕ) (ε : K), 0 < ε → ∃ x y : K, (x,y) ∈ S ∧
    0 < x ∧ x ≤ 1 ∧ x < ε ∧ 0 < y ∧ y ≤ 1 ∧ y < ε*x^d

/-- The graph obtained by the substitution x=1/z in the cone argument
cannot lie in the zero set of any nonzero bivariate polynomial. -/
lemma d3 {S : Set (K × K)} (hs : d35 S)
    {p : Polynomial (Polynomial K)} (hp : p ≠ 0) :
    ∃ x y : K, (x,y) ∈ S ∧ value p x y ≠ 0 := by
  obtain ⟨j,a,B,ha,hpform⟩ := stripLow hp
  obtain ⟨d,c,T,hc,haform⟩ := stripLow ha
  obtain ⟨M,hM,hT⟩ := boundedOne T
  obtain ⟨N,hN,hB⟩ := boundedTwo B
  let ε := |c| / (M+N+1)
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have hden : 0 < M+N+1 := by linarith
  have heps : 0 < ε := div_pos hcpos hden
  have hsmall : ε*(M+N) < |c| := by
    have h : ε*(M+N+1) = |c| := div_mul_cancel₀ _ hden.ne'
    linarith only [heps,h,show ε*(M+N+1)=ε*(M+N)+ε by ring]
  obtain ⟨x,y,hxy,hx,hx1,hxe,hy,hy1,hflat⟩ := hs d ε heps
  refine ⟨x,y,hxy,?_⟩
  intro hz
  rw [hpform] at hz
  simp only [value,eval_mul,eval_pow,eval_X,eval_add,eval_C] at hz
  have hzero := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hy.ne')
  rw [haform] at hzero
  simp only [eval_mul,eval_pow,eval_X,eval_add,eval_C] at hzero
  have hxd := pow_pos hx d
  have hq : y/x^d < ε := (div_lt_iff₀ hxd).mpr hflat
  have hq0 : 0 ≤ y/x^d := (div_pos hy hxd).le
  have hcancel : c = -(x*T.eval x + (y/x^d)*value B x y) := by
    apply (mul_right_cancel₀ hxd.ne')
    dsimp [value]
    field_simp [hxd.ne']
    nlinarith only [hzero]
  have hbad : |c| ≤ ε*(M+N) := calc
    |c| = |x*T.eval x + (y/x^d)*value B x y| := by
      calc |c| = |-(x*T.eval x + (y/x^d)*value B x y)| := congrArg abs hcancel
           _ = _ := abs_neg _
    _ ≤ |x*T.eval x| + |(y/x^d)*value B x y| := abs_add_le ..
    _ = x*|T.eval x| + (y/x^d)*|value B x y| := by rw [abs_mul,abs_mul,abs_of_pos hx,abs_of_nonneg hq0]
    _ ≤ ε*M+ε*N := add_le_add
      (mul_le_mul hxe.le (hT _ hx.le hx1) (abs_nonneg _) heps.le)
      (mul_le_mul hq.le (hB _ _ hx.le hx1 hy.le hy1) (abs_nonneg _) heps.le)
    _ = _ := by ring
  exact (not_lt_of_ge hbad) hsmall


/-- A dyadic version of exponential flatness, with no logarithms or limits.
For the normalized graph choose z=2^(n+3), x=1/z and y=g(z). -/
lemma d4 [Archimedean K] {S : Set (K × K)}
    (samples : ∀ n : ℕ, ∃ y : K, (((1/2 : K)^(n+3)),y) ∈ S ∧
      0 < y ∧ y ≤ (1/2 : K)^(2^n : ℕ)) : d35 S := by
  intro d ε he
  let b : K := 1/2
  have hb : 0 < b := by dsimp [b]; norm_num
  have hb1 : b < 1 := by dsimp [b]; norm_num
  obtain ⟨u,hu⟩ := exists_pow_lt_of_lt_one he hb1
  let t := 3*d+u+10
  let n := 2*t
  have hun : u ≤ n+3 := by dsimp [n,t]; omega
  have hn : u+(n+3)*d ≤ 2^n := calc
    _ ≤ (t+1)*(t+1) := by dsimp [n,t]; nlinarith
    _ ≤ (2^t)*(2^t) := Nat.mul_le_mul Nat.lt_two_pow_self Nat.lt_two_pow_self
    _ = 2^n := by rw [← pow_add]; dsimp only [n]; congr 1; omega
  obtain ⟨y,hs,hy,hyb⟩ := samples n
  refine ⟨b^(n+3),y,hs,pow_pos hb _,pow_le_one₀ hb.le hb1.le,?_,hy,?_,?_⟩
  · exact (pow_le_pow_of_le_one hb.le hb1.le hun).trans_lt hu
  · exact hyb.trans (pow_le_one₀ hb.le hb1.le)
  · calc
      y ≤ b^(2^n : ℕ) := hyb
      _ ≤ b^(u+(n+3)*d) := pow_le_pow_of_le_one hb.le hb1.le hn
      _ = b^u*(b^(n+3))^d := by rw [pow_add,pow_mul]
      _ < ε*(b^(n+3))^d := mul_lt_mul_of_pos_right hu (pow_pos (pow_pos hb _) _)

/-- The non-algebraicity step with the bound needed from the entropy estimate. -/
lemma d0 [Archimedean K] {S : Set (K × K)}
    (samples : ∀ n : ℕ, ∃ y : K, (((1/2 : K)^(n+3)),y) ∈ S ∧
      0 < y ∧ y ≤ (1/2 : K)^(2^n : ℕ))
    {p : Polynomial (Polynomial K)} (hp : p ≠ 0) :
    ∃ x y : K, (x,y) ∈ S ∧ value p x y ≠ 0 :=
  d3 (d4 samples) hp


private lemma d100 (p : Polynomial (Polynomial K)) {x y : K}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hp : 0 < value p x y) :
    ∃ e : K, 0 < e ∧ ∀ defect : K, 0 < defect → defect < e → 0 < value p x (y+defect) := by
  let q := p.comp (X + C (C y))
  obtain ⟨M,hM,hm⟩ := boundedTwo q.divX
  have ht (defect : K) : value q x defect = value p x (y+defect) := by
    simp [value,q,eval_comp,map_add,add_comm]
  have he (defect : K) : value q x defect = defect * value q.divX x defect + (q.coeff 0).eval x := by
    conv_lhs => rw [← X_mul_divX_add q]
    simp only [value,eval_add,eval_mul,eval_X,eval_C]
  have hconst : (q.coeff 0).eval x = value p x y := by
    have h1 := he 0
    rw [ht] at h1
    simpa using h1.symm
  have hd : 0 < M+1 := by linarith
  refine ⟨min 1 (value p x y/(M+1)),lt_min zero_lt_one (div_pos hp hd),?_⟩
  intro defect hdefect hdefecte
  have hdefect1 := (lt_min_iff.mp hdefecte).1.le
  have hdefectm := (lt_div_iff₀ hd).mp (lt_min_iff.mp hdefecte).2
  have hlow := (abs_le.mp (hm x defect hx hx1 hdefect.le hdefect1)).1
  rw [← ht,he,hconst]
  nlinarith only [hdefectm,hdefect,mul_le_mul_of_nonneg_left hlow hdefect.le]

private lemma d101 (qs : List (Polynomial (Polynomial K))) {x y : K}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hq : ∀ p ∈ qs, 0 < value p x y) :
    ∃ e : K, 0 < e ∧ ∀ defect : K, 0 < defect → defect < e → ∀ p ∈ qs, 0 < value p x (y+defect) := by
  induction qs with
  | nil => exact ⟨1,zero_lt_one,by simp⟩
  | cons p qs ih =>
    obtain ⟨e,he,hep⟩ := d100 p hx hx1 (hq p (by simp))
    obtain ⟨f,hf,hfq⟩ := ih (fun q hq' => hq q (by simp [hq']))
    refine ⟨min e f,lt_min he hf,?_⟩
    intro defect hdefect hdefectef q hq'
    rcases List.mem_cons.mp hq' with rfl | h
    · exact hep defect hdefect (lt_min_iff.mp hdefectef).1
    · exact hfq defect hdefect (lt_min_iff.mp hdefectef).2 q h

/-- Every nonzero polynomial in a finite list is nonvanishing wherever this
single nonzero product is nonvanishing. Identically zero tests are skipped. -/
private lemma d65 (ps : List (Polynomial (Polynomial K))) :
    ∃ p : Polynomial (Polynomial K), p ≠ 0 ∧ ∀ x y, value p x y ≠ 0 →
      ∀ q ∈ ps, q ≠ 0 → value q x y ≠ 0 := by
  classical
  induction ps with
  | nil => exact ⟨1,one_ne_zero,by simp⟩
  | cons q qs ih =>
    obtain ⟨p,hp,hs⟩ := ih
    by_cases hq : q = 0
    · exact ⟨p,hp,fun x y hv t ht hne => by
        rcases List.mem_cons.mp ht with rfl | h
        · exact (hne hq).elim
        · exact hs x y hv t h hne⟩
    · refine ⟨q*p,mul_ne_zero hq hp,?_⟩
      intro x y hv t ht hne
      have hmult : value q x y * value p x y ≠ 0 := by simpa [value] using hv
      rcases List.mem_cons.mp ht with rfl | h
      · exact left_ne_zero_of_mul hmult
      · exact hs x y (right_ne_zero_of_mul hmult) t h hne

/-- Finite unions of basic sets defined by polynomial equalities and strict
positivities. The polynomials are in K[X][Y]. -/
def d9 (S : Set (K × K)) : Prop :=
  ∃ pieces : List (List (Polynomial (Polynomial K)) × List (Polynomial (Polynomial K))), ∀ x y,
    (x,y) ∈ S ↔ ∃ w ∈ pieces,
      (∀ p ∈ w.1, value p x y = 0) ∧ (∀ q ∈ w.2, 0 < value q x y)

/-- No single-valued planar set with the dyadic samples furnished by the
stability estimate admits a finite basic semialgebraic description. -/
lemma d2 [Archimedean K] {S : Set (K × K)}
    (single : ∀ x y z, (x,y) ∈ S → (x,z) ∈ S → y = z)
    (samples : ∀ n : ℕ, ∃ y : K, (((1/2 : K)^(n+3)),y) ∈ S ∧
      0 < y ∧ y ≤ (1/2 : K)^(2^n : ℕ)) : ¬ d9 S := by
  rintro ⟨pieces,desc⟩
  let S' : Set (K × K) := {u | u ∈ S ∧ 0 ≤ u.1 ∧ u.1 ≤ 1}
  have samples' (n : ℕ) : ∃ y : K, (((1/2 : K)^(n+3)),y) ∈ S' ∧
      0 < y ∧ y ≤ (1/2 : K)^(2^n : ℕ) := by
    obtain ⟨y,h,hy,hyb⟩ := samples n
    exact ⟨y,⟨h,pow_nonneg (by norm_num) _,pow_le_one₀ (by norm_num) (by norm_num)⟩,hy,hyb⟩
  obtain ⟨p,hp,havoid⟩ := d65 (pieces.flatMap Prod.fst)
  obtain ⟨x,y,⟨hs,hx,hx1⟩,hv⟩ := d0 samples' hp
  obtain ⟨w,hw,heq,hpos⟩ := (desc x y).mp hs
  have hz : ∀ q ∈ w.1, q = 0 := by
    intro q hq
    by_contra hne
    exact (havoid x y hv q (List.mem_flatMap.mpr ⟨w,hw,hq⟩) hne) (heq q hq)
  obtain ⟨e,he,hnear⟩ := d101 w.2 hx hx1 hpos
  have h1 : 0 < e/2 := by linarith
  have h2 : e/2 < e := by linarith
  have hother : (x,y+e/2) ∈ S := (desc _ _).mpr
    ⟨w,hw,fun q hq => by simp [hz q hq,value],hnear _ h1 h2⟩
  have := single _ _ _ hs hother
  linarith


/-- Boundary points of a basic description must be on its equation loci
when the only allowed one-sided motion is in the vertical direction. Only
the original set, not the set of its fibre maxima, needs a description. -/
lemma d1 [Archimedean K] {S : Set (K × K)}
    (samples : ∀ n : ℕ, let x := (1/2 : K)^(n+3)
      ∃ y : K, (x,y) ∈ S ∧ 0 < y ∧ y ≤ (1/2 : K)^(2^n : ℕ) ∧
        ∀ t, (x,t) ∈ S → t ≤ y) : ¬ d9 S := by
  rintro ⟨pieces,desc⟩
  let T : Set (K × K) := {u | u ∈ S ∧ 0 ≤ u.1 ∧ u.1 ≤ 1 ∧ ∀ t, (u.1,t) ∈ S → t ≤ u.2}
  have sam (n : ℕ) : ∃ y : K, (((1/2 : K)^(n+3)),y) ∈ T ∧
      0 < y ∧ y ≤ (1/2 : K)^(2^n : ℕ) := by
    obtain ⟨y,h,hp,hb,hm⟩ := samples n
    exact ⟨y,⟨h,pow_nonneg (by norm_num) _,pow_le_one₀ (by norm_num) (by norm_num),hm⟩,hp,hb⟩
  obtain ⟨p,hp,havoid⟩ := d65 (pieces.flatMap Prod.fst)
  obtain ⟨x,y,⟨hxy,hx,hx1,htop⟩,hv⟩ := d0 sam hp
  obtain ⟨w,hw,heq,hpos⟩ := (desc x y).mp hxy
  have hz (q) (hq : q ∈ w.1) : q = 0 := by
    by_contra hne
    exact (havoid x y hv q (List.mem_flatMap.mpr ⟨w,hw,hq⟩) hne) (heq q hq)
  obtain ⟨e,he,hnear⟩ := d101 w.2 hx hx1 hpos
  have h₁ : 0 < e/2 := by linarith
  have h₂ : e/2 < e := by linarith
  have hother : (x,y+e/2) ∈ S := (desc _ _).mpr
    ⟨w,hw,fun q hq => by simp [hz q hq,value],hnear _ h₁ h₂⟩
  have := htop _ hother
  linarith

end N4
end

section
open Finset N0 N1
namespace N5

noncomputable def bits (n : ℕ) := Real.log n / Real.log 2

/-- Entropy of a uniform marginal, including all zero-mass configurations. -/
lemma d41 {Y : Type*} [Fintype Y] [DecidableEq Y]
    (S : Finset Y) (hS : 0 < S.card) :
    (∑ y : Y, let p := if y∈S then (S.card : ℝ)⁻¹ else 0; -p*Real.log p)/Real.log 2
    = bits S.card := by
  classical
  have hn : (S.card:ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have hterm (y : Y) :
      (let p := if y∈S then (S.card : ℝ)⁻¹ else 0; -p*Real.log p) =
      if y∈S then (S.card:ℝ)⁻¹*Real.log S.card else 0 := by
    by_cases hy : y∈S <;> simp [hy,Real.log_inv]
  simp_rw [hterm]
  simp [bits,Finset.sum_ite_mem, nsmul_eq_mul,hn]

noncomputable def weights (d q m : ℕ) : d117 ℝ :=
  ![(d:ℝ)*bits q,bits q-bits m,bits m,bits m-bits (d+1),
    bits (q-1)-bits q+3*bits (d+1)-2*bits m]

/-- d=r-1. All joint support orders, indexed by the mask of the marginal. -/
def supportCard (d q m : ℕ) (i : Fin 16) : ℕ :=
  let N := q^(2*d+1)
  match i.val with
  | 0 => 1
  | 1 | 2 => N
  | 3 => N*m*(q-1)
  | 4 | 8 => m*q^d
  | 5 | 6 | 9 | 10 => N*m
  | 12 => m*(d+1)*q^(2*d)
  | 13 | 14 => N*m*(d+1)
  | _ => N*m*(d+1)*(q-1)

lemma d21 (d q m : ℕ) (hq : 2 ≤ q) (hm : 0 < m) (i : Fin 16) :
    bits (supportCard d q m i) = profile (weights d q m) i := by
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast (by omega : q≠0)
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have ht' : ((q-1:ℕ):ℝ) ≠ 0 := by exact_mod_cast (by omega : q-1≠0)
  have hr' : ((d+1:ℕ):ℝ) ≠ 0 := by exact_mod_cast (by omega : d+1≠0)
  have hr'' : (d:ℝ)+1 ≠ 0 := by exact_mod_cast (by omega : d+1≠0)
  fin_cases i <;> simp [supportCard,profile,weights,bits,Nat.cast_sub (show 1≤q by omega),
    Real.log_mul,Real.log_pow,hq',hm',hr'',sub_ne_zero.mpr (show (q:ℝ)≠1 by exact_mod_cast (by omega : q≠1))] <;> ring

/-- This conclusion uses the sixteen marginal entropies, with no MI assumptions. -/
lemma d5 (d q m : ℕ) (hq : 2 ≤ q) (hm : 0 < m)
    (h : Fin 16 → ℝ) (counts : ∀ i, h i = bits (supportCard d q m i)) :
    V h = bits (q-1)-bits q+3*bits (d+1)-2*bits m ∧ P h=4*(bits m-bits (d+1)) := by
  have e : h=profile (weights d q m) := funext (fun i => (counts i).trans (d21 _ _ _ hq hm i))
  rw [e]
  exact (d33 _).2

end N5
end

section
open Finset
namespace N6

def code (S : Finset (Fin 4)) : Fin 16 := Fin.ofNat 16 (∑ i ∈ S, 2^i.val)
def decode (k : Fin 16) := univ.filter fun i : Fin 4 => k.val.testBit i.val
lemma d54 : ∀ S : Finset (Fin 4), decode (code S) = S := by decide +kernel
lemma d55 : ∀ i : Fin 16, code (decode i) = i := by decide +kernel

-- A sample is encoded by its low bits. Every variable has alphabet Fin 32.
def row (t : Fin 4) (a : Fin (if t=3 then 32 else 8)) (i : Fin 4) : Fin 32 :=
  let z := a.val
  let k := match t.val with
    | 0 => match i.val with | 0 | 1 => z%4 | 2 => z%2 | _ => (z/2)%2
    | 1 => match i.val with | 0 => z%2 | 1 => (z/2)%2 | _ => 0
    | 2 => match i.val with | 0 => z%2 | 1 => (z/2)%2 | 2 => (z/4)%2
                            | _ => (z%2+(z/2)%2+(z/4)%2)%2
    | _ => z &&& (![3,12,21,26] i : ℕ)
  Fin.ofNat 32 k

def view (t : Fin 4) (S : Finset (Fin 4)) (a : Fin (if t=3 then 32 else 8)) :=
  fun i : S => row t a i.1

-- Integer entropies in bits for each projected table. The order of masks is ABCD low-to-high.
def rank (t : Fin 4) (i : Fin 16) : ℕ :=
  match t.val with
  | 0 => match i.1 with | 0 => 0 | 4 | 8 => 1 | _ => 2
  | 1 => match i.1 with | 0 | 4 | 8 | 12 => 0 | 1 | 2 | 5 | 6 | 9 | 10 | 13 | 14 => 1 | _ => 2
  | 2 => match i.1 with | 0 => 0 | 1 | 2 | 4 | 8 => 1 | 3 | 5 | 6 | 9 | 10 | 12 => 2 | _ => 3
  | _ => match i.1 with | 0 => 0 | 1 | 2 => 2 | 4 | 8 => 3 | 3 | 5 | 6 | 9 | 10 => 4 | _ => 5

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
/-- Exact finite enumeration of four small models, including all nonempty fibres. -/
lemma counts : ∀ (t : Fin 4) (S : Finset (Fin 4)),
    (univ.image (view t S)).card = 2^(rank t (code S)) ∧
    ∀ a, (univ.filter fun b => view t S b = view t S a).card * 2^(rank t (code S)) =
      (if t=3 then 32 else 8) := by decide +kernel

def wt (t : Fin 4) (j : Fin 5) : ℝ :=
  match t.val,j.val with
  | 0,0 | 1,1 | 2,2 | 3,0 | 3,3 => 1
  | 3,1 => -2
  | 3,2 => 2
  | 3,4 => -1
  | _,_ => 0

lemma d42 (t : Fin 4) (i : Fin 16) :
    (rank t i : ℝ) = N1.profile (wt t) i := by
  fin_cases t <;> fin_cases i <;> dsimp [rank,wt,N1.profile,Matrix.cons_val] <;> norm_num

end N6
end

section
open Finset N3 Real
namespace N7

noncomputable def ent {X : Type*} [Fintype X] (p : X → ℝ) : ℝ :=
  (∑ x, negMulLog (p x))/log 2
noncomputable def obs {Ω X : Type*} [Fintype Ω] [Fintype X] (p : Ω → ℝ) (f : Ω → X) : ℝ :=
  ent (push p f)

lemma d120 {X Y : Type*} [Fintype X] [Fintype Y] (p : X → ℝ) (f : X → Y)
    (hf : Function.Injective f) : ent (push p f) = ent p := by
  classical
  unfold ent
  congr 1
  calc
    _ = ∑ y ∈ univ.image f, negMulLog (push p f y) := by
      symm
      apply sum_subset (subset_univ _)
      intro y _ hy
      have h : y ∉ Set.range f := by simpa using hy
      simp [d26 p f y h]
    _ = _ := by rw [sum_image (fun _ _ _ _ h => hf h)]; simp [d25 p f hf]

lemma d121 {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y] (p : Ω → ℝ)
    (f : Ω → X) (g : X → Y) (hg : Function.Injective g) : obs p (g ∘ f) = obs p f := by
  simpa only [obs,← d84] using d120 (push p f) g hg

lemma d102 {X Y : Type*} [Fintype X] [Fintype Y] (p : X → ℝ) (q : Y → ℝ)
    (hp : ∑ x,p x=1) (hq : ∑ y,q y=1) :
    ent (fun a : X × Y => p a.1*q a.2) = ent p + ent q := by
  unfold ent
  rw [← add_div]
  congr 1
  simp only [Fintype.sum_prod_type,negMulLog_mul,Finset.sum_add_distrib]
  simp_rw [← Finset.sum_mul,← Finset.mul_sum,hq,one_mul,← Finset.sum_mul,hp,one_mul]

lemma d103 {Ω Ξ X Y : Type*} [Fintype Ω] [Fintype Ξ] [Fintype X] [Fintype Y]
    (p : Ω → ℝ) (q : Ξ → ℝ) (hp : ∑ a,p a=1) (hq : ∑ b,q b=1)
    (f : Ω → X) (g : Ξ → Y) :
    obs (fun a : Ω × Ξ => p a.1*q a.2) (Prod.map f g) = obs p f+obs q g := by
  unfold obs
  have e : push (fun a : Ω × Ξ => p a.1*q a.2) (Prod.map f g) =
      fun z => push p f z.1 * push q g z.2 := funext fun ⟨x,y⟩ => d85 p q f g x y
  rw [e]
  exact d102 _ _ ((d99 p f).trans hp) ((d99 q g).trans hq)

/-- Add a single common tag shared by all the nonempty marginals. -/
noncomputable def flagged {Ω : Type*} (t : ℝ) (p : Ω → ℝ) : Ω ⊕ Unit → ℝ :=
  Sum.elim (fun a => t*p a) (fun _ => 1-t)
noncomputable def tag (t : ℝ) := (negMulLog t+negMulLog (1-t))/log 2

lemma d56 {Ω : Type*} [Fintype Ω] (t : ℝ) (p : Ω → ℝ) (hp : ∑ a,p a=1) :
    ∑ a,flagged t p a = 1 := by
  simp [flagged,Fintype.sum_sum_type,← Finset.mul_sum,hp]

lemma d57 {Ω X : Type*} [Fintype Ω] [Fintype X] (p : Ω → ℝ)
    (hp : ∑ a,p a=1) (f : Ω → X) (t : ℝ) :
    obs (flagged t p) (Sum.map f (id : Unit → Unit)) = t*obs p f+tag t := by
  classical
  have e : push (flagged t p) (Sum.map f (id : Unit → Unit)) = flagged t (push p f) := by
    funext z
    cases z with
    | inr z => simp [push,Fintype.sum_sum_type,flagged]
    | inl x =>
      simp [push,Fintype.sum_sum_type,flagged,Finset.mul_sum,mul_ite]
  unfold obs ent tag
  rw [e]
  simp only [Fintype.sum_sum_type,flagged,Sum.elim_inl,Sum.elim_inr,negMulLog_mul,
    sum_add_distrib,Fintype.univ_punit,Finset.sum_singleton]
  simp_rw [← Finset.sum_mul,← Finset.mul_sum,d99,hp,one_mul]
  ring

end N7
end

section
open Polynomial N4 N1
namespace N8

/-- This is the defining expression of the official IsSemialgebraic predicate. -/
def d15 {ι : Type*} (A : Set (ι → ℝ)) : Prop :=
  ∃ (m : ℕ) (r s : Fin m → ℕ)
    (P : (i : Fin m) → Fin (r i) → MvPolynomial ι ℝ)
    (Q : (i : Fin m) → Fin (s i) → MvPolynomial ι ℝ),
    A = ⋃ i : Fin m, {x | (∀ j : Fin (r i), MvPolynomial.eval x (P i j) = 0) ∧
                            (∀ l : Fin (s i), 0 < MvPolynomial.eval x (Q i l))}

abbrev Bi := Polynomial (Polynomial ℝ)
noncomputable def constants : ℝ →+* Bi := C.comp C
noncomputable def atPoint (x y : ℝ) : Bi →+* ℝ := (evalRingHom x).comp (evalRingHom (C y))
private lemma d66 (x y : ℝ) (p : Bi) : atPoint x y p = value p x y := rfl

lemma preimage {ι : Type*} (A : Set (ι → ℝ)) (φ : ι → Bi) (hA : d15 A) :
    d9 {u : ℝ × ℝ | (fun i => value (φ i) u.1 u.2) ∈ A} := by
  classical
  obtain ⟨m,r,s,P,Q,hA⟩ := hA
  let liftP : MvPolynomial ι ℝ →+* Bi := MvPolynomial.eval₂Hom constants φ
  have he (x y : ℝ) (p : MvPolynomial ι ℝ) :
      value (liftP p) x y = MvPolynomial.eval (fun i => value (φ i) x y) p := by
    change atPoint x y (MvPolynomial.eval₂Hom constants φ p) = _
    rw [MvPolynomial.map_eval₂Hom]
    have hh : (atPoint x y).comp constants = RingHom.id ℝ := by
      ext t; simp [atPoint,constants]
    rw [hh]
    rfl
  refine ⟨List.ofFn (fun i : Fin m => (List.ofFn fun j => liftP (P i j),
                                          List.ofFn fun j => liftP (Q i j))),?_⟩
  intro x y
  simp only [Set.mem_ofPred_eq,hA,Set.mem_iUnion,List.mem_ofFn,exists_exists_eq_and,
    forall_exists_index,forall_apply_eq_imp_iff,he]

noncomputable def polyWeights : d117 Bi :=
  ![constants (1/2),1,1,constants (1/4)*C X*X,X]

lemma d67 (x y : ℝ) (j : Fin 5) : atPoint x y (polyWeights j) = cell x y j := by
  fin_cases j <;> simp [atPoint,polyWeights,constants,cell]; ring

lemma d68 (x y : ℝ) (k : Fin 16) :
    value (profile polyWeights k) x y = profile (cell x y) k := by
  change atPoint x y (profile polyWeights k) = _
  fin_cases k <;> simp [profile,d67,map_ofNat]

/-- Polynomial substitution of the fixed slice into an arbitrary finite family
of polynomials in entropy coordinates. No projection or quantifier elimination. -/
lemma d27 {ι : Type*} (mask : ι → Fin 16) (A : Set (ι → ℝ))
    (hA : d15 A) :
    d9 {u : ℝ × ℝ | (fun i => profile (cell u.1 u.2) (mask i)) ∈ A} := by
  simpa only [d68] using preimage A (fun i => profile polyWeights (mask i)) hA

end N8
end

section
open N5 N1
namespace N9

lemma d58 (k q m d : ℕ) (hq : 2≤q) (hr : d+1 < m)
    (hgap : q*m^(4*k+2) < (q-1)*(d+1)^(4*k+3)) :
    0 < weights d q m 3 ∧ (k:ℝ)*(4*weights d q m 3) < weights d q m 4 := by
  have hqpos : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0<q)
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog := Real.log_lt_log (by positivity : (0:ℝ)<(q:ℝ)*(m:ℝ)^(4*k+2)) (show
      (q:ℝ)*(m:ℝ)^(4*k+2) < ((q-1:ℕ):ℝ)*((d+1:ℕ):ℝ)^(4*k+3) by exact_mod_cast hgap)
  have hq' : (q:ℝ)≠0 := by exact_mod_cast (by omega : q≠0)
  have hm' : (m:ℝ)≠0 := by exact_mod_cast (by omega : m≠0)
  have hp' : ((q-1:ℕ):ℝ)≠0 := by exact_mod_cast (by omega : q-1≠0)
  have hd' : ((d+1:ℕ):ℝ)≠0 := by exact_mod_cast (by omega : d+1≠0)
  rw [Real.log_mul hq' (pow_ne_zero _ hm'),Real.log_mul hp' (pow_ne_zero _ hd'),
    Real.log_pow,Real.log_pow] at hlog
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmr := Real.log_lt_log (show (0:ℝ)<((d+1:ℕ):ℝ) by positivity) (show ((d+1:ℕ):ℝ) < m by exact_mod_cast hr)
  change 0 < bits m-bits (d+1) ∧ (k:ℝ)*(4*(bits m-bits (d+1))) <
    bits (q-1)-bits q+3*bits (d+1)-2*bits m
  unfold bits
  constructor
  · exact sub_pos.mpr ((div_lt_div_iff_of_pos_right h2).mpr hmr)
  · rw [← sub_div,← mul_div_assoc,← mul_div_assoc,← sub_div,← mul_div_assoc,
      ← add_div,← mul_div_assoc,← sub_div,div_lt_div_iff_of_pos_right h2]
    push_cast at hlog ⊢
    nlinarith only [hlog]

def alphabet (k : ℕ) := 2^(4*(4*k+3))
def digits (k : ℕ) := 4*(4*k+3)
def size (k : ℕ) := (alphabet k)^(digits k)
def modulus (k : ℕ) := (2*alphabet k-1)^(digits k)*(2*(digits k)*(alphabet k-1)^2+1)

lemma d104 (k : ℕ) : 0 < size k := Nat.pow_pos (Nat.pow_pos (by decide : 0<2))
lemma d22 (k : ℕ) : size k < modulus k := by
  let b := alphabet k
  let d := digits k
  have hb : 2 ≤ b := by
    change 2^1 ≤ (2:ℕ)^(4*(4*k+3))
    apply Nat.pow_le_pow_right (by decide); omega
  have hd : 0<d := by dsimp [d,digits]; omega
  have hpow : 0<b^d := Nat.pow_pos (by omega)
  have hfirst : b^d ≤ (2*b-1)^d := Nat.pow_le_pow_left (by omega) _
  have hextra : 0<2*d*(b-1)^2 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  change b^d < (2*b-1)^d * (2*d*(b-1)^2+1)
  nlinarith [Nat.mul_pos (lt_of_lt_of_le hpow hfirst) hextra]

lemma thresholds (k q : ℕ) (hq : 2 ≤ q) :
    0 < weights (size k-1) q (modulus k) 3 ∧
      (k:ℝ)*(4*weights (size k-1) q (modulus k) 3) < weights (size k-1) q (modulus k) 4 := by
  apply d58 _ _ _ _ hq
  · simpa [Nat.sub_add_cancel (d104 k)] using d22 k
  · rw [Nat.sub_add_cancel (d104 k)]
    exact N2.d14 k q hq

end N9
end

section
open Finset Real N7
namespace N10

variable {X R : Type*} [Fintype X] [Fintype R]

/-- Conditional joining over one fixed value of the shared coordinates. -/
noncomputable def glue (p : X → ℝ) (c : R → ℝ) (x : X) (r : R) :=
  p x*(c r/(∑ y,p y))

lemma d105 {Y : Type*} [Fintype Y] (p : Y → ℝ) (hp : ∀ y,0≤p y)
    (h : ∑ y,p y=0) (y : Y) : p y=0 :=
  (sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp h y (mem_univ y)

lemma d28 (p : X → ℝ) (c : R → ℝ) (hc : ∀ r,0≤c r)
    (hs : ∑ r,c r=∑ x,p x) (r : R) : ∑ x,glue p c x r=c r := by
  by_cases h : ∑ x,p x=0
  · simp [glue,h,d105 c hc (hs.trans h) r]
  · rw [show (∑ x,glue p c x r)=(∑ x,p x)*(c r/(∑ x,p x)) from (sum_mul ..).symm]
    field_simp

lemma d36 (p : X → ℝ) (c : R → ℝ) (hp : ∀ x,0≤p x)
    (hs : ∑ r,c r=∑ x,p x) (x : X) : ∑ r,glue p c x r=p x := by
  by_cases h : ∑ x,p x=0
  · simp [glue,h,d105 p hp h x]
  · simp [glue,← mul_sum,div_eq_mul_inv,← sum_mul,hs,h]

lemma d16 (p : X → ℝ) (c : R → ℝ)
    (hp : ∀ x,0≤p x) (hc : ∀ r,0≤c r) (hs : ∑ r,c r=∑ x,p x) :
    (∑ x,∑ r,negMulLog (glue p c x r)) + negMulLog (∑ x,p x) =
    (∑ x,negMulLog (p x)) + ∑ r,negMulLog (c r) := by
  let M := ∑ x,p x
  by_cases hm : M=0
  · have z := d105 p hp hm
    have z' := d105 c hc (hs.trans hm)
    simp [glue,z,z']
  · let k := fun r => c r/M
    have hk : ∑ r,k r=1 := by simp [k,div_eq_mul_inv,← sum_mul,hs,← show M=∑ x,p x from rfl,hm]
    have hrow (x : X) : (∑ r,negMulLog (glue p c x r)) =
        negMulLog (p x)+p x*∑ r,negMulLog (k r) := by
      change (∑ r,negMulLog (p x*k r))=_
      simp_rw [negMulLog_mul,sum_add_distrib,← sum_mul,← mul_sum,hk,one_mul]
    have hcol (r : R) : negMulLog (c r)=k r*negMulLog M+M*negMulLog (k r) := by
      rw [← negMulLog_mul]
      congr 1
      dsimp [k]
      field_simp
    simp_rw [hrow,hcol,sum_add_distrib,← sum_mul,← mul_sum,hk,one_mul]
    dsimp [M]
    ring

variable {I C D : Type*} [Fintype I] [Fintype C] [Fintype D]

noncomputable def marginal (p : I → C × D → ℝ) (i : I) (c : C) := ∑ d,p i (c,d)
noncomputable def copy (p : I → C × D → ℝ) (i : I) := glue (p i) (marginal p i)

omit [Fintype I] in
lemma d43 (p : I → C × D → ℝ) (i : I) :
    ∑ c,marginal p i c=∑ x,p i x := by simp [marginal,Fintype.sum_prod_type]

omit [Fintype I] in
lemma d37 (p : I → C × D → ℝ) (hp : ∀ i x,0≤p i x) (i : I) :
    (∀ x, ∑ r,copy p i x r=p i x) ∧
    (∀ r, ∑ x,copy p i x r=marginal p i r) := by
  exact ⟨d36 _ _ (hp i) (d43 p i),
    d28 _ _ (fun r => sum_nonneg fun _ _ => hp _ _) (d43 p i)⟩

omit [Fintype I] in
lemma d59 (p : I → C × D → ℝ) (hp : ∀ i x,0≤p i x) (i x r) :
    0≤copy p i x r := mul_nonneg (hp i x)
      (div_nonneg (sum_nonneg fun _ _ => hp _ _) (sum_nonneg fun _ _ => hp _ _))

/-- The conditional-independence identity, in the same bit entropy used by the official statement. -/
lemma d44 (p : I → C × D → ℝ) (hp : ∀ i x,0≤p i x) :
    ent (fun z : I × (C × D) × C => copy p z.1 z.2.1 z.2.2) +
      ent (fun i => ∑ x,p i x) =
    ent (fun z : I × (C × D) => p z.1 z.2) +
      ent (fun z : I × C => marginal p z.1 z.2) := by
  unfold ent
  rw [← add_div,← add_div]
  congr 1
  simp only [Fintype.sum_prod_type,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simpa only [copy,Fintype.sum_prod_type,← sum_add_distrib] using
    d16 (p i) (marginal p i) (hp i) (fun c => sum_nonneg fun _ _ => hp _ _) (d43 p i)

end N10
end

section
open Finset N3 N7 N0 N5
open OMA.S_itp_entropy_region
namespace N11

abbrev Idx (n : ℕ) := NonemptySubset n

def restr {n : ℕ} {X : Type*} (S : Idx n) (r : Fin n → X) : S.1 → X := fun i => r i.1

noncomputable def vec {n : ℕ} {Ω X : Type*} [Fintype Ω] [Fintype X]
    (p : Ω → ℝ) (r : Ω → Fin n → X) (S : Idx n) := obs p (restr S ∘ r)

lemma d128 {n k : ℕ} (p : (Fin n → Fin k) → ℝ) (S : Idx n) :
    subsetEntropy p S.1 = obs p (restr S)  := by
  classical
  unfold subsetEntropy obs ent
  congr 1
  apply sum_congr rfl
  intro y _
  congr 1
  unfold marginalMass push
  apply sum_congr rfl
  intro a _
  by_cases he : restr S a=y
  · simp [he,show (fun i : S.1 => a i.1)=y from he]
  · simp [he,show (fun i : S.1 => a i.1)≠y from he]

lemma realize {n : ℕ} {Ω X : Type*} [Fintype Ω] [Fintype X]
    (p : Ω → ℝ) (r : Ω → Fin n → X) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a,p a=1) :
    vec p r ∈ entropicVectors n := by
  classical
  let e := Fintype.equivFin X
  let f (a : Ω) (i : Fin n) := e (r a i)
  refine ⟨Fintype.card X,push p f,d53 p hp f,(d99 p f).trans hs,?_⟩
  intro S
  rw [d128]
  let g (v : S.1 → X) := fun i => e (v i)
  have hg : Function.Injective g := fun a b h => funext fun i => e.injective (congrFun h i)
  have hc := d121 p (restr S ∘ r) g hg
  change obs p (restr S ∘ r) = ent (push (push p f) (restr S))
  rw [d84]
  exact hc.symm

lemma add_mem {n : ℕ} {h k : Idx n → ℝ} (hh : h ∈ entropicVectors n)
    (hk : k ∈ entropicVectors n) : h+k ∈ entropicVectors n := by
  classical
  obtain ⟨i,p,hp,hs,h₁⟩ := hh
  obtain ⟨j,q,hq,ht,h₂⟩ := hk
  let prob := fun a : (Fin n → Fin i) × (Fin n → Fin j) => p a.1*q a.2
  let r := fun (a : (Fin n → Fin i) × (Fin n → Fin j)) (l : Fin n) => (a.1 l,a.2 l)
  have hprob : ∑ a,prob a=1 := by simp [prob,Fintype.sum_prod_type,← Finset.mul_sum,ht,hs]
  have hv := realize prob r (fun a => mul_nonneg (hp _) (hq _)) hprob
  have e : vec prob r = h+k := by
    funext S
    let g (a : (S.1 → Fin i) × (S.1 → Fin j)) := fun l : S.1 => (a.1 l,a.2 l)
    have hg : Function.Injective g := by
      intro a b he
      exact Prod.ext (funext fun l => congrArg Prod.fst (congrFun he l))
        (funext fun l => congrArg Prod.snd (congrFun he l))
    change obs prob (g ∘ Prod.map (restr S) (restr S)) = h S+k S
    rw [d121 _ _ _ hg, h₁ S,h₂ S,d128,d128]
    exact d103 p q hs ht _ _
  rwa [e] at hv

lemma d106 {n : ℕ} {h : Idx n → ℝ} (hh : h ∈ entropicVectors n)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (fun S => t*h S+tag t) ∈ entropicVectors n := by
  classical
  obtain ⟨k,p,hp,hs,h₁⟩ := hh
  let r (a : (Fin n → Fin k) ⊕ Unit) (i : Fin n) : Fin k ⊕ Unit :=
    a.elim (fun b => Sum.inl (b i)) Sum.inr
  have hp' (a) : 0 ≤ flagged t p a := by
    cases a with
    | inl b => exact mul_nonneg ht (hp b)
    | inr b => exact sub_nonneg.mpr ht'
  have hv := realize (flagged t p) r hp' (d56 t p hs)
  have e : vec (flagged t p) r = fun S : Idx n => t*h S+tag t := by
    funext S
    let g (v : (S.1 → Fin k) ⊕ Unit) (l : S.1) : Fin k ⊕ Unit :=
      v.elim (fun b => Sum.inl (b l)) Sum.inr
    obtain ⟨l,hl⟩ := S.2
    let t₀ : S.1 := ⟨l,hl⟩
    have hg : Function.Injective g := by
      rintro (a|a) (b|b) h₀
      · exact congrArg Sum.inl (funext fun j => Sum.inl.inj (congrFun h₀ j))
      · exact (Sum.inl_ne_inr (congrFun h₀ t₀)).elim
      · exact (Sum.inr_ne_inl (congrFun h₀ t₀)).elim
      · congr
    have hh : restr S ∘ r = g ∘ Sum.map (restr S) (id : Unit → Unit) := by
      funext a j
      cases a <;> rfl
    rw [vec,hh,d121 _ _ _ hg,d57 _ hs,h₁ S,d128]
  rwa [e] at hv

/-- Every marginal of a uniform list of rows is literally the marginal in
the frozen problem, after the row distribution is pushed to the joint alphabet. -/
lemma d11 {n k : ℕ} {Ω : Type*} [Fintype Ω]
    (f : Ω → Fin n → Fin k) (S : Idx n) (support : Finset (S.1 → Fin k)) (F : ℕ)
    (hS : 0<support.card) (hF : 0<F) (hc : Fintype.card Ω = support.card*F)
    (hf : ∀ y, (univ.filter fun a => restr S (f a)=y).card = if y∈support then F else 0) :
    subsetEntropy (mass f) S.1 = bits support.card := by
  classical
  rw [d128]
  unfold obs ent
  have he : push (mass f) (restr S) = fun y => if y∈support then (support.card:ℝ)⁻¹ else 0 := by
    funext y
    calc
      _ = ∑ x, if restr S x = y then mass f x else 0 := by
        unfold push
        apply sum_congr rfl
        intro a _
        by_cases h : restr S a = y <;> simp [h]
      _ = mass (restr S ∘ f) y := d24 f _ y
      _ = _ := d83 _ support F hc hF hf y
  rw [he]
  simpa only [Real.negMulLog] using d41 support hS

end N11
end

section
open N1 N8 N4
namespace N12

def coords {ι : Type*} (mask : ι → Fin 16) (w : d117 ℝ) : ι → ℝ :=
  fun i => profile w (mask i)

private lemma d86 (k : Fin 16) : Continuous (fun w : d117 ℝ => profile w k) := by
  fin_cases k <;> simp only [profile] <;> fun_prop

private lemma d107 (x : ℝ) : Continuous (cell x) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [cell] <;> fun_prop

/-- The slightly weakened symmetrized DFZ estimate. -/
def Bound (s : ℕ) (h : Fin 16 → ℝ) : Prop :=
  (2*(2:ℝ)^s-1)*V h ≤ J h+(((s:ℝ)-1)*(2:ℝ)^s+1)*P h

lemma d45 (s : ℕ) : IsClosed {h : Fin 16 → ℝ | Bound s h} := by
  apply isClosed_le <;> simp only [V,J,P] <;> fun_prop

/-- Continuity extends each DFZ inequality from actual vectors to their closure. -/
lemma d17 (s : ℕ) {D : Set (Fin 16 → ℝ)}
    (hD : ∀ h ∈ D, Bound s h) : ∀ h ∈ closure D, Bound s h :=
  fun _ hh => closure_minimal (fun _ hx => hD _ hx) (d45 s) hh

/-- The target dimension and number of inequalities are arbitrary. All
remaining entropy-specific inputs are stated explicitly. -/
lemma d7 {ι : Type*} (mask : ι → Fin 16) (A : Set (ι → ℝ))
    (hclosed : IsClosed A)
    (cone : d63 {w | coords mask w ∈ A})
    (high : ∀ z : ℝ, 0 < z → ∃ w : d117 ℝ, coords mask w ∈ A ∧
      0 < w 3 ∧ z*(4*w 3) < w 4)
    (low : ∃ w : d117 ℝ, coords mask w ∈ A ∧ 0 < w 3 ∧ w 4 ≤ 0)
    (dfz : ∀ (w : d117 ℝ), coords mask w ∈ A → 0 ≤ w 3 → ∀ s : ℕ, 0 < s → Bound s (profile w)) :
    ¬ d15 A := by
  intro hA
  let S : Set (ℝ × ℝ) := {u | coords mask (cell u.1 u.2) ∈ A}
  have hplane : d9 S := d27 mask A hA
  apply d1 (S:=S) _ hplane
  intro n
  let x := (1/2:ℝ)^(n+3)
  have hx : 0<x := pow_pos (by norm_num) _
  obtain ⟨u,hu,hup,hur⟩ := high (1/x) (div_pos zero_lt_one hx)
  obtain ⟨v,hv,hvp,hvr⟩ := low
  have hu' : 4*u 3 < x*u 4 := by
    have he : (4*u 3)/x < u 4 := by simpa [div_eq_mul_inv,mul_comm,mul_assoc] using hur
    simpa only [mul_comm] using (div_lt_iff₀ hx).mp he
  have hv' : x*v 4 < 4*v 3 :=
    lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hx.le hvr) (by linarith)
  obtain ⟨y,hy,hmem⟩ := d119 cone hx hu hv hup hvp hu' hv'
  let T : Set ℝ := {t | coords mask (cell x t) ∈ A}
  have ht : IsClosed T := by
    apply hclosed.preimage
    apply continuous_pi
    intro i
    exact (d86 (mask i)).comp (d107 x)
  let b := (1/2:ℝ)^(2^n : ℕ)
  have hcap : ∀ t ∈ T, t ≤ b := by
    intro t ht'
    by_cases h : 0 ≤ t
    · exact d64 n t h (dfz _ ht' (show 0 ≤ x*t/4 from by positivity) _ (Nat.pow_pos (by decide : 0 < 2)))
    · exact le_trans (le_of_not_ge h) (pow_nonneg (by norm_num) _)
  have htop := ht.csSup_mem (show T.Nonempty from ⟨y,hmem⟩) ⟨b,hcap⟩
  exact ⟨sSup T,htop,hy.trans_le (le_csSup ⟨b,hcap⟩ hmem),hcap _ htop,
    fun _ ht' => le_csSup ⟨b,hcap⟩ ht'⟩

end N12
end

section
open Finset N9
namespace N13

/-- Independent odd cyclic coordinates implement the digit and squared-norm checks. -/
abbrev S (b d : ℕ) := Fin d → Fin (b+1)
abbrev E (b d : ℕ) := (Fin d → ZMod (2*b+1)) × ZMod (2*d*b^2+1)

def energy {b d : ℕ} (s : S b d) := ∑ j,(s j).val^2

def col {b d : ℕ} (s : S b d) : E b d :=
  (fun i => ((s i).val : ZMod _),(energy s : ZMod _))

lemma d87 {b d : ℕ} (s : S b d) : energy s≤d*b^2 := by
  calc
    energy s ≤ ∑ _j : Fin d,b^2 := sum_le_sum fun j _ => Nat.pow_le_pow_left (Nat.le_of_lt_succ (s j).isLt) _
    _ = _ := by simp

private lemma unwrap {m a b : ℕ} (ha : a < m) (hb : b < m) (hh : (a : ZMod m)=b) : a=b := by
  simpa only [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] using congrArg ZMod.val hh

lemma d108 {b d : ℕ} (x y z t : S b d) (h : col x+col y=col z+col t) (j : Fin d) :
    (x j).val+(y j).val=(z j).val+(t j).val := by
  have h₁ := (x j).isLt
  have h₂ := (y j).isLt
  have h₃ := (z j).isLt
  have h₄ := (t j).isLt
  apply unwrap (m:=2*b+1) (by omega) (by omega)
  simpa [col,Nat.cast_add] using congrArg (fun u : E b d => u.1 j) h

lemma no_ap {b d : ℕ} (x y z : S b d) (h : col x+col y=col z+col z) : x=z := by
  have hs : energy x+energy y=energy z+energy z := by
    have hx := d87 x
    have hy := d87 y
    have hz := d87 z
    apply unwrap (m:=2*d*b^2+1) (by nlinarith only [hx,hy]) (by nlinarith only [hz])
    simpa [col,Nat.cast_add] using congrArg Prod.snd h
  have hs' : (∑ i,((x i).val : ℤ)^2)+(∑ i,((y i).val : ℤ)^2)=2*∑ i,((z i).val : ℤ)^2 := by
    change (∑ i,(x i).val^2)+(∑ i,(y i).val^2)=(∑ i,(z i).val^2)+(∑ i,(z i).val^2) at hs
    rw [two_mul]
    exact_mod_cast hs
  have localEq (j : Fin d) : (((x j).val : ℤ)-(z j).val)^2*2 =
      ((x j).val : ℤ)^2+((y j).val : ℤ)^2-2*((z j).val : ℤ)^2 := by
    have hj : ((x j).val : ℤ)+(y j).val=(z j).val+(z j).val := by exact_mod_cast d108 x y z z h j
    rw [show ((y j).val : ℤ) = 2*(z j).val-(x j).val by linarith]
    ring
  have ht : (∑ j,(((x j).val : ℤ)-(z j).val)^2*2)=0 := by
    simp_rw [localEq,sum_sub_distrib,sum_add_distrib,← mul_sum]
    linarith
  funext i
  apply Fin.ext
  have hzero := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (sq_nonneg _) (by decide : (0:ℤ)≤2))).mp ht i (mem_univ i)
  have hh : ((x i).val : ℤ)=(z i).val := by nlinarith [sq_nonneg (((x i).val : ℤ)-(z i).val)]
  exact_mod_cast hh

lemma edge {b d : ℕ} : Function.Injective fun x : E b d × S b d =>
    (x.1+(-col x.2),x.1+col x.2) := by
  rintro ⟨e,s⟩ ⟨f,t⟩ he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  change e + -col s = f + -col t at h₁
  change e + col s = f + col t at h₂
  have h : col s+col s=col t+col t := by linear_combination (norm := abel) h₂ - h₁
  have st : s=t := funext fun j => Fin.ext (by have hj := d108 s s t t h j; omega)
  subst t
  exact Prod.ext (add_right_cancel h₂) rfl

lemma d122 {b d : ℕ} : Function.Injective (@col b d) := by
  intro a v h
  exact no_ap a a v (by rw [h])

lemma sizes (b d : ℕ) :
    Nat.card (S b d)=(b+1)^d ∧ Nat.card (E b d)=(2*b+1)^d*(2*d*b^2+1) := by
  simp [S,E,Nat.card_eq_fintype_card]

end N13
end

section
open Finset Real N7 N10
namespace N14

variable {X Y : Type*} [Fintype X] [Fintype Y]

lemma d69 {p q : ℝ} (hp : 0≤p) (hq : 0≤q) (hs : 0<p → 0<q) :
    negMulLog p+p*log q ≤ q-p := by
  rcases hp.eq_or_lt with he | hp
  · simp [← he,hq]
  · have hb := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hs hp) hp)) hp.le
    rw [log_div (hs hp).ne' hp.ne'] at hb
    have e : p*(q/p-1)=q-p := by field_simp
    rw [e] at hb
    simpa only [negMulLog_eq_neg] using (by linarith only [hb] : -(p*log p)+p*log q ≤ q-p)

private lemma en {Z : Type*} [Fintype Z] (v : Z → ℝ) : ∑ z,negMulLog (v z) = -(∑ z,v z*log (v z)) := by
  simp [negMulLog,neg_mul]

lemma d70 (p : X → Y → ℝ) (hp : ∀ x y,0≤p x y) :
    (∑ x,∑ y,negMulLog (p x y))+ negMulLog (∑ x,∑ y,p x y) ≤
      (∑ x,negMulLog (∑ y,p x y)) + ∑ y,negMulLog (∑ x,p x y) := by
  let a x := ∑ y,p x y
  let b y := ∑ x,p x y
  let M := ∑ x,a x
  change (∑ x,∑ y,negMulLog (p x y))+negMulLog M ≤ (∑ x,negMulLog (a x))+∑ y,negMulLog (b y)
  have ha (x : X) : 0≤a x := sum_nonneg fun _ _ => hp _ _
  have hb (y : Y) : 0≤b y := sum_nonneg fun _ _ => hp _ _
  have hm : 0≤M := sum_nonneg fun _ _ => ha _
  have bs : ∑ y,b y=M := sum_comm
  by_cases hz : M=0
  · have za := d105 a ha hz
    have zb := d105 b hb (bs.trans hz)
    have zp (x : X) := d105 (p x) (hp x) (za x)
    simp [hz,za,zb,zp]
  let q (x : X) (y : Y) := glue a b x y
  have qa (x : X) : ∑ y,q x y=a x := d36 a b ha bs x
  have hs (x : X) (y : Y) :
      negMulLog (p x y) + (p x y*log (a x)+p x y*log (b y)-p x y*log M) ≤ q x y-p x y := by
    have ax : p x y≤a x := single_le_sum (f:=p x) (fun _ _ => hp _ _) (mem_univ y)
    have by' : p x y≤b y := single_le_sum (f:=fun t => p t y) (fun _ _ => hp _ _) (mem_univ x)
    have qpos (h : 0<p x y) : 0<q x y :=
      mul_pos (h.trans_le ax) (div_pos (h.trans_le by') (hm.lt_of_ne (Ne.symm hz)))
    have h := d69 (q:=q x y) (hp x y) (mul_nonneg (ha x) (div_nonneg (hb y) hm)) qpos
    by_cases he : p x y=0
    · simpa [he] using h
    · have hi := (hp x y).lt_of_ne (Ne.symm he)
      have logq : log (q x y)=log (a x)+log (b y)-log M := by
        change log (a x*(b y/M))=_
        rw [log_mul (hi.trans_le ax).ne' (div_ne_zero (hi.trans_le by').ne' hz),
          log_div (hi.trans_le by').ne' hz]
        ring
      change negMulLog (p x y)+p x y*log (q x y)≤_ at h
      rw [logq] at h
      simpa only [mul_sub,mul_add] using h
  have full := sum_le_sum (s:=univ) (fun x _ => sum_le_sum (s:=univ) (fun y _ => hs x y))
  have ea (x : X) : (∑ y,p x y*log (a x))=a x*log (a x) := (sum_mul ..).symm
  have eb : (∑ x,∑ y,p x y*log (b y))=∑ y,b y*log (b y) := by
    rw [sum_comm]; simp [b,← sum_mul]
  have em : (∑ x,∑ y,p x y*log M)=M*log M := by simp [M,a,← sum_mul]
  simp only [sum_add_distrib,sum_sub_distrib,qa,ea,eb,em] at full
  rw [en a,en b]
  simp only [negMulLog_eq_neg] at full ⊢
  linarith only [full,show (∑ x,a x)=∑ x,∑ y,p x y from rfl]

variable {I : Type*} [Fintype I]

lemma conditional (p : I → X → Y → ℝ) (hp : ∀ i x y,0≤p i x y) :
    ent (fun z : I × X × Y => p z.1 z.2.1 z.2.2) + ent (fun i => ∑ x,∑ y,p i x y) ≤
    ent (fun z : I × X => ∑ y,p z.1 z.2 y) + ent (fun z : I × Y => ∑ x,p z.1 x z.2) := by
  unfold ent
  rw [← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (log_nonneg (by norm_num))
  simpa only [Fintype.sum_prod_type,← sum_add_distrib] using
    sum_le_sum (s:=univ) (fun i _ => d70 (p i) (hp i))

end N14
end

section
open OMA.S_itp_entropy_region N7 N11
open Filter Topology
namespace N15

variable {n : ℕ}
abbrev cone (n : ℕ) := closure (entropicVectors n)

lemma d71 {h k : Idx n → ℝ} (hh : h ∈ cone n) (hk : k ∈ cone n) :
    h+k ∈ cone n := by
  have step (a) (ha : a ∈ entropicVectors n) : a+k ∈ cone n := by
    have hc : IsClosed {b | a+b ∈ cone n} :=
      isClosed_closure.preimage (continuous_const.add continuous_id)
    have inc : entropicVectors n ⊆ {b | a+b ∈ cone n} := fun _ hb => subset_closure (add_mem ha hb)
    exact closure_minimal inc hc hk
  have hc : IsClosed {a | a+k ∈ cone n} :=
    isClosed_closure.preimage (continuous_id.add continuous_const)
  exact closure_minimal (fun _ hx => step _ hx) hc hh

private lemma copies {h : Idx n → ℝ} (hh : h ∈ entropicVectors n) (j : ℕ) :
    ((j:ℝ)+1) • h ∈ entropicVectors n := by
  induction j with
  | zero => simpa using hh
  | succ j ih =>
    simpa only [Nat.cast_succ,add_smul,one_smul] using add_mem ih hh

lemma d46 {h : Idx n → ℝ} (hh : h ∈ entropicVectors n) {c : ℝ} (hc : 0≤c) :
    c • h ∈ cone n := by
  let t (j : ℕ) := c/((j:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa [t,div_eq_mul_inv] using
      (tendsto_const_nhds (x:=c)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have tag0 : Tendsto (fun j => tag (t j)) atTop (𝓝 0) := by
    have hcont : Continuous tag := by unfold tag; fun_prop
    have hzero : tag 0=0 := by simp [tag]
    exact hzero ▸ (hcont.tendsto 0).comp ht
  let f (j : ℕ) (S : Idx n) := c*h S+tag (t j)
  have hlim : Tendsto f atTop (𝓝 (c • h)) := by
    apply tendsto_pi_nhds.mpr
    intro S
    simpa [f,Pi.smul_apply,smul_eq_mul] using (tendsto_const_nhds (x:=c*h S)).add tag0
  apply mem_closure_of_tendsto hlim
  filter_upwards [ht.eventually_lt_const zero_lt_one] with j hj
  have hd : 0 < (j:ℝ)+1 := by positivity
  have ht₀ : 0 ≤ t j := div_nonneg hc hd.le
  have eq : t j*((j:ℝ)+1) = c := div_mul_cancel₀ _ hd.ne'
  have hf := d106 (copies hh j) ht₀ hj.le
  simpa only [f,Pi.smul_apply,smul_eq_mul,← mul_assoc,eq] using hf

lemma d47 {h : Idx n → ℝ} (hh : h ∈ cone n) {c : ℝ} (hc : 0≤c) :
    c • h ∈ cone n := by
  have hs : IsClosed {b : Idx n → ℝ | c • b ∈ cone n} :=
    isClosed_closure.preimage (continuous_const_smul c)
  exact closure_minimal (fun _ hb => d46 hb hc) hs hh

lemma normalize {h : Idx n → ℝ} (hh : h ∈ cone n) (i : Idx n) (hi : 0<h i) :
    (h i)⁻¹ • h ∈ cone n ∧ ((h i)⁻¹ • h) i = 1 := by
  exact ⟨d47 hh (inv_nonneg.mpr hi.le),inv_mul_cancel₀ hi.ne'⟩

end N15
end

section
open N1 N12 N6
namespace N16

def U (h : Fin 16 → ℝ) := h 5+h 6-h 4-h 7
def W (h : Fin 16 → ℝ) := h 9+h 10-h 8-h 11
def Icd (h : Fin 16 → ℝ) := h 4+h 8-h 12
def CErr (h : Fin 16 → ℝ) := (h 3+h 6-h 2-h 7)+(h 3+h 5-h 1-h 7)
def DErr (h : Fin 16 → ℝ) := (h 3+h 10-h 2-h 11)+(h 3+h 9-h 1-h 11)

/-- DFZ Theorem 10 with its integer index equal to s+1. The arguments
a,b are I(A;B|C),I(A;B|D); c,d are the two conditional-error sums. -/
def d88 (s : ℕ) (j a b i c d : ℝ) :=
  let T := (2:ℝ)^s
  (T-1)*j ≤ T*a + ((s:ℝ)*T/2)*c + (T-1)*b +
    (((s:ℝ)-2)*T/2+1)*d + (T-1)*i

def d89 (s : ℕ) (h : Fin 16 → ℝ) :=
  2*((2:ℝ)^s-1)*V h ≤ U h+W h+(((s:ℝ)-1)*2^s+1)*P h

lemma symmetrize (s : ℕ) (h : Fin 16 → ℝ)
    (a : d88 s (J h) (U h) (W h) (Icd h) (CErr h) (DErr h))
    (b : d88 s (J h) (W h) (U h) (Icd h) (DErr h) (CErr h)) :
    d89 s h := by
  have p : P h=CErr h+DErr h := by unfold P CErr DErr; ring
  have v : V h=J h-U h-W h-Icd h := rfl
  unfold d88 at a b
  unfold d89
  rw [p,v]
  nlinarith only [a,b]

lemma d109 {s : ℕ} {w : d117 ℝ} (hw : 0 ≤ w 3)
    (hs : d89 s (profile w)) : Bound s (profile w) := by
  let h := profile w
  have hi : Icd h=w 3 := by simp [Icd,h,profile]; ring
  have hv : V h=J h-U h-W h-Icd h := rfl
  change 2*((2:ℝ)^s-1)*V h ≤ _ at hs
  change (2*(2:ℝ)^s-1)*V h ≤ _
  nlinarith only [hs,hv,hi,hw]

def maskOf (S : {S : Finset (Fin 4) // S.Nonempty}) := code S.1
noncomputable def inflate (h : {S : Finset (Fin 4) // S.Nonempty} → ℝ) (i : Fin 16) :=
  if hi : (decode i).Nonempty then h ⟨decode i,hi⟩ else 0

lemma d29 (w : d117 ℝ) : inflate (coords maskOf w) = profile w := by
  funext i
  by_cases hi : (decode i).Nonempty
  · simp [inflate,hi,coords,maskOf,d55]
  · have h0 : i=0 := by
      rw [← d55 i,Finset.not_nonempty_iff_eq_empty.mp hi]
      decide
    subst i
    simp [inflate,hi,profile]

/-- Both inequalities need only be proved for actual entropy vectors. -/
lemma d72 {D : Set ({S : Finset (Fin 4) // S.Nonempty} → ℝ)}
    (s : ℕ) (actual : ∀ h ∈ D, let H := inflate h
      d88 s (J H) (U H) (W H) (Icd H) (CErr H) (DErr H) ∧
      d88 s (J H) (W H) (U H) (Icd H) (DErr H) (CErr H))
    {w : d117 ℝ} (hw : coords maskOf w ∈ closure D) (hp : 0 ≤ w 3) :
    Bound s (profile w) := by
  have hc : Continuous (inflate) := by
    apply continuous_pi
    intro i
    by_cases hi : (decode i).Nonempty <;> simp [inflate,hi] <;> fun_prop
  have hs : IsClosed {h : Fin 16 → ℝ | d89 s h} := by
    apply isClosed_le <;> simp only [V,J,P,U,W] <;> fun_prop
  have hh : ∀ h ∈ D, d89 s (inflate h) := fun h ha => symmetrize _ _ (actual h ha).1 (actual h ha).2
  have h' : d89 s (inflate (coords maskOf w)) := closure_minimal (fun _ hx => hh _ hx) (hs.preimage hc) hw
  rw [d29] at h'
  exact d109 hp h'

end N16
end

section
open Finset N0 N5 N1 N11
open N16 N12 N6 N3
open OMA.S_itp_entropy_region
namespace N17

lemma d18 {n k : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → Fin n → Fin k) :
    (fun S : Idx n => subsetEntropy (mass f) S.1) ∈ entropicVectors n := by
  classical
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hm : mass f = push (fun _ : Ω => (Fintype.card Ω:ℝ)⁻¹) f := by
    funext x
    unfold mass push
    rw [Finset.card_filter]
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_div]
    apply sum_congr rfl
    intro a _
    by_cases h : f a=x <;> simp [h]
  refine ⟨k,mass f,fun x => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),?_,fun _=>rfl⟩
  rw [hm,d99]; simp [nsmul_eq_mul,hN]

lemma d60 (t : Fin 4) : coords maskOf (wt t) ∈ entropicVectors 4 := by
  classical
  let : NeZero (if t=3 then 32 else 8) := ⟨by split <;> decide⟩
  have hv := d18 (row t)
  have hh (S : Idx 4) : subsetEntropy (mass (row t)) S.1 = profile (wt t) (maskOf S) := by
    let S' := univ.image (view t S.1)
    let K := 2^rank t (code S.1)
    let a₀ : Fin (if t=3 then 32 else 8) := 0
    let F := (univ.filter fun b => view t S.1 b=view t S.1 a₀).card
    have hpK : 0 < K := Nat.pow_pos (by decide)
    have hSK : S'.card=K := (counts t S.1).1
    have hbasic (a) := (counts t S.1).2 a
    have he : F*K = (if t=3 then 32 else 8) := hbasic a₀
    have hf0 : 0 < F := card_pos.mpr ⟨a₀,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have hc : Fintype.card (Fin (if t=3 then 32 else 8)) = S'.card*F := by
      rw [Fintype.card_fin,hSK,mul_comm,he]
    have hall (y : S.1 → Fin 32) : (univ.filter fun b => restr S (row t b)=y).card =
        if y∈S' then F else 0 := by
      by_cases hy : y∈S'
      · rw [ite_eq_left hy]
        obtain ⟨a,_,rfl⟩ := mem_image.mp hy
        apply Nat.eq_of_mul_eq_mul_right hpK
        exact (hbasic a).trans he.symm
      · rw [ite_eq_right hy]
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro b hb
        exact hy (mem_image.mpr ⟨b,mem_univ _,(mem_filter.mp hb).2⟩)
    rw [d11 (row t) S S' F (hSK ▸ hpK) hf0 hc hall,hSK]
    change bits (2 ^ rank t (code S.1)) = _
    rw [← d42]
    simp [bits,maskOf,Real.log_pow,Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)]
  convert hv using 1
  exact funext fun S => (hh S).symm

end N17
end

section
open Finset OMA.S_itp_entropy_region
open N1 N12 N16 N5 N6 N11
open N9 N17 N15
namespace N18

abbrev d30 (j k N : ℕ) := Fin N → Fin j → Fin k

/-- A finite combinatorial obligation. No entropy or inequalities occur in it.
For each subset, exhibit its image and identical positive fibre sizes. -/
def d73 (k : ℕ) : Prop := ∃ (q K N : ℕ) (_ : 2 ≤ q) (_ : 0 < N)
    (f : d30 4 K N), ∀ S : Idx 4, ∃ (s : Finset (S.1 → Fin K)) (F : ℕ),
      s.card = supportCard (size k-1) q (modulus k) (maskOf S) ∧
      0 < s.card ∧ 0 < F ∧ N = s.card*F ∧
      ∀ y, (univ.filter fun a => restr S (f a)=y).card = if y∈s then F else 0

lemma d12 (tables : ∀ k, d73 k) (z : ℝ) :
    ∃ w : d117 ℝ, coords maskOf w ∈ entropicVectors 4 ∧ 0<w 3 ∧ z*(4*w 3)<w 4 := by
  obtain ⟨k,hk⟩ := exists_nat_gt z
  obtain ⟨q,K,N,hq,hN,f,hf⟩ := tables k
  let : NeZero N := ⟨hN.ne'⟩
  let w := weights (size k-1) q (modulus k)
  have hh (S : Idx 4) : subsetEntropy (N0.mass f) S.1 = coords maskOf w S := by
    obtain ⟨s,F,he,hs,hF,hc,hist⟩ := hf S
    rw [d11 f S s F hs hF (by simpa using hc) hist,he]
    exact d21 _ _ _ hq (lt_trans (d104 k) (d22 k)) _
  have hmem : coords maskOf w ∈ entropicVectors 4 := by
    have he := funext hh
    rw [← he]
    exact d18 f
  obtain ⟨hp,hv⟩ := thresholds k q hq
  exact ⟨w,hmem,hp,(mul_lt_mul_of_pos_right hk (by linarith : 0<4*w 3)).trans hv⟩

lemma d61 (tables : ∀ k, d73 k) (z : ℝ) (_hz : 0<z) :
    ∃ w : d117 ℝ, coords maskOf w ∈ cone 4 ∧ 0<w 3 ∧ z*(4*w 3)<w 4 := by
  obtain ⟨w,hw,hp,hv⟩ := d12 tables z
  exact ⟨w,subset_closure hw,hp,hv⟩

lemma d74 (a b : d117 ℝ) : coords maskOf (a+b)=coords maskOf a+coords maskOf b := by
  funext S
  change profile (a+b) (maskOf S) = profile a (maskOf S)+profile b (maskOf S)
  generalize maskOf S = i
  fin_cases i <;> simp [profile,Pi.add_apply] <;> ring

lemma d48 (a : d117 ℝ) (c : ℝ) : coords maskOf (c • a) = c • coords maskOf a := by
  funext S
  change profile (c • a) (maskOf S) = c * profile a (maskOf S)
  generalize maskOf S = i
  fin_cases i <;> simp [profile,Pi.smul_apply,smul_eq_mul] <;> ring

lemma d62 : d63 {w | coords maskOf w ∈ cone 4} := by
  constructor
  · intro a ha b hb
    change coords maskOf (a+b) ∈ cone 4
    rw [d74]; exact d71 ha hb
  · intro a ha c hc
    change coords maskOf (c • a) ∈ cone 4
    rw [d48]; exact d47 ha hc
  · have e : wt 0 = ![1,0,0,0,0] := by funext i; fin_cases i <;> rfl
    exact e ▸ subset_closure (d60 0)
  · have e : wt 1 = ![0,1,0,0,0] := by funext i; fin_cases i <;> rfl
    exact e ▸ subset_closure (d60 1)
  · have e : wt 2 = ![0,0,1,0,0] := by funext i; fin_cases i <;> rfl
    exact e ▸ subset_closure (d60 2)

/-- Precisely the two C/D orders of the published DFZ Theorem 10 on actual
finite distributions. Closure, symmetrization, and dyadic estimates are derived. -/
def d90 : Prop :=
  ∀ (s : ℕ), 0<s → ∀ h ∈ entropicVectors 4, let H := inflate h
    d88 s (J H) (U H) (W H) (Icd H) (CErr H) (DErr H) ∧
    d88 s (J H) (W H) (U H) (Icd H) (DErr H) (CErr H)

lemma d8 (tables : ∀ k, d73 k) (dfz : d90) :
    ¬ IsSemialgebraic (closure (entropicVectors 4)) := by
  apply d7 maskOf _ isClosed_closure d62 (d61 tables)
  · exact ⟨wt 3,subset_closure (d60 3),by change (0:ℝ)<1; norm_num,
      by change (-1:ℝ)≤0; norm_num⟩
  · exact fun _ hw hp s hs => d72 s (dfz s hs) hw hp

end N18
end

section
open N1 N16 N18 OMA.S_itp_entropy_region
namespace N19

/-- Masks in ABCDR have weights 1,2,4,8,16. Mask 0 has entropy zero. -/
abbrev d129 := ℕ → ℝ

def mi (H : d129) (a b k : ℕ) :=
  H (a ||| k) + H (b ||| k) - H k - H (a ||| b ||| k)

def err (H : d129) (a b c : ℕ) := mi H a c b + mi H b c a

/-- Coefficients u = 2^s-1, d = (s-2) 2^s/2+1. -/
def gap (H : d129) (a b c e : ℕ) (u d z : ℝ) :=
  (u+z)*mi H a b c + u*mi H a b e + u*mi H c e 0 +
  (d+u)*err H a b c + d*err H a b e - u*mi H a b 0

def copyLaw (H : d129) : Prop :=
  H 16=H 4 ∧ H 17=H 5 ∧ H 18=H 6 ∧ H 19=H 7 ∧ mi H 16 12 3=0

def elemental (H : d129) : Prop := ∀ a b k : ℕ, a &&& b = 0 →
  a &&& k = 0 → b &&& k = 0 → a ||| b ||| k < 32 → 0 ≤ mi H a b k

def cert0 (H : d129) :=
  2*mi H 1 16 14 + 2*mi H 2 16 12 + 3*mi H 4 16 1 + 3*mi H 4 16 2 + 4*mi H 4 16 11 + 3*mi H 8 16 1 + 3*mi H 8 16 2 + 4*mi H 8 16 7

def cert1 (H : d129) :=
  2*mi H 4 16 1 + 2*mi H 4 16 2 + 4*mi H 4 16 11 + 2*mi H 8 16 1 + 2*mi H 8 16 2 + 4*mi H 8 16 7

def cert2 (H : d129) :=
  1*mi H 1 16 14 + 1*mi H 2 16 12 + 1*mi H 4 8 16 + 1*mi H 4 16 1 + 1*mi H 4 16 2 + 1*mi H 4 16 11 + 1*mi H 8 16 1 + 1*mi H 8 16 2 + 1*mi H 8 16 7

/-- Exact polynomial identity for the two substitutions in DFZ Section IX, Rule 6. -/
lemma d38 (H : d129) (hc : copyLaw H) (u d : ℝ) :
    gap H 1 2 4 8 (2*u+1) (2*d+u) 1 =
      gap H 17 18 24 4 u d 1 + gap H 17 18 20 8 u d 1 +
      u*cert0 H + d*cert1 H + cert2 H := by
  obtain ⟨e₀,e₁,e₂,e₃,ci⟩ := hc
  change H 19 + H 15 - H 3 - H 31 = 0 at ci
  have e₄ : H 31 = H 19 + H 15 - H 3 := by linarith
  simp only [gap,err,mi,cert0,cert1,cert2,Nat.reduceOr]
  rw [e₄,e₀,e₁,e₂,e₃]
  ring

lemma step (H : d129) (hc : copyLaw H) (he : elemental H) (u d : ℝ)
    (hu : 0 ≤ u) (hd : 0 ≤ d) (left : 0 ≤ gap H 17 18 24 4 u d 1)
    (right : 0 ≤ gap H 17 18 20 8 u d 1) :
    0 ≤ gap H 1 2 4 8 (2*u+1) (2*d+u) 1 := by
  have t0 := he 1 16 14 (by decide) (by decide) (by decide) (by decide)
  have t1 := he 2 16 12 (by decide) (by decide) (by decide) (by decide)
  have t2 := he 4 8 16 (by decide) (by decide) (by decide) (by decide)
  have t3 := he 4 16 1 (by decide) (by decide) (by decide) (by decide)
  have t4 := he 4 16 2 (by decide) (by decide) (by decide) (by decide)
  have t5 := he 4 16 11 (by decide) (by decide) (by decide) (by decide)
  have t6 := he 8 16 1 (by decide) (by decide) (by decide) (by decide)
  have t7 := he 8 16 2 (by decide) (by decide) (by decide) (by decide)
  have t8 := he 8 16 7 (by decide) (by decide) (by decide) (by decide)
  have n₀ : 0 ≤ cert0 H := by unfold cert0; positivity
  have n₁ : 0 ≤ cert1 H := by unfold cert1; positivity
  have n₂ : 0 ≤ cert2 H := by unfold cert2; positivity
  rw [d38 H hc]
  positivity

def u (s : ℕ) : ℝ := 2^s-1
noncomputable def d (s : ℕ) : ℝ := ((s:ℝ)-2)*2^s/2+1

lemma coefficients (s : ℕ) : u (s+1)=2*u s+1 ∧ d (s+1)=2*d s+u s := by
  simp [u,d,pow_succ]
  constructor <;> ring

lemma d6 (s : ℕ) : 0 ≤ u s ∧ 0 ≤ d s := by
  induction s with
  | zero => norm_num [u,d]
  | succ s ih =>
    rw [(coefficients s).1,(coefficients s).2]
    obtain ⟨h,k⟩ := ih
    constructor <;> positivity

/-- Read the entropy distribution of any four grouped coordinates of H. -/
def groupH (H : d129) (a b c e : ℕ) (i : ℕ) :=
  H ((if i.testBit 0 then a else 0) ||| (if i.testBit 1 then b else 0) |||
    (if i.testBit 2 then c else 0) ||| (if i.testBit 3 then e else 0))

lemma d91 (H : d129) (a b c e : ℕ) (v w : ℝ) :
    gap (groupH H a b c e) 1 2 4 8 v w 1 = gap H a b c e v w 1 := by
  have lc (x y z : ℕ) : x ||| (y ||| z) = y ||| (x ||| z) := by
    rw [← Nat.or_assoc, Nat.or_comm x y, Nat.or_assoc]
  simp [gap,mi,err,groupH,Nat.or_comm,lc,Nat.testBit]

/-- Finite entropy models are closed under the two groupings of a conditional copy.
The base is ordinary CMI nonnegativity on four variables. -/
structure d75 (D : Set d129) : Prop where
  base : ∀ h ∈ D, 0 ≤ mi h 1 2 4
  extendCopy : ∀ h ∈ D, ∃ H : d129, copyLaw H ∧ elemental H ∧
    (∀ i < 16, H i=h i) ∧ groupH H 17 18 24 4 ∈ D ∧ groupH H 17 18 20 8 ∈ D

lemma d10 {D : Set d129} (laws : d75 D) (s : ℕ) :
    ∀ h ∈ D, 0 ≤ gap h 1 2 4 8 (u s) (d s) 1 := by
  induction s with
  | zero =>
    intro h hh
    simpa [u,d,gap] using laws.base h hh
  | succ s ih =>
    intro h hh
    obtain ⟨H,hc,he,h₀,h₁,h₂⟩ := laws.extendCopy h hh
    have a := ih _ h₁
    have b := ih _ h₂
    rw [d91] at a b
    have hn := d6 s
    have hs := step H hc he _ _ hn.1 hn.2 a b
    rw [(coefficients s).1,(coefficients s).2]
    convert hs using 1
    simp only [gap,err,mi,Nat.reduceOr]
    simp only [h₀ 0 (by decide), h₀ 1 (by decide), h₀ 2 (by decide), h₀ 3 (by decide), h₀ 4 (by decide), h₀ 5 (by decide), h₀ 6 (by decide), h₀ 7 (by decide), h₀ 8 (by decide), h₀ 9 (by decide), h₀ 10 (by decide), h₀ 11 (by decide), h₀ 12 (by decide)]

noncomputable def arrayOf (h : N11.Idx 4 → ℝ) : d129 :=
  fun i => inflate h (Fin.ofNat 16 i)

def d130 : Set d129 := {g | ∃ h ∈ entropicVectors 4,
  (∀ i < 16, g i=arrayOf h i) ∨ (∀ i < 16, g i=groupH (arrayOf h) 1 2 8 4 i)}

lemma d39 (H : Fin 16 → ℝ) (hz : H 0=0) (s : ℕ) (sw : Bool) :
    let h : d129 := fun i => H (Fin.ofNat 16 i)
    let c := if sw then 8 else 4
    let e := if sw then 4 else 8
    0 ≤ gap h 1 2 c e (u s) (d s) 1 ↔
      d88 s (J H) (if sw then W H else U H) (if sw then U H else W H)
        (Icd H) (if sw then DErr H else CErr H) (if sw then CErr H else DErr H) := by
  cases sw <;> simp only [Bool.false_eq_true,↓reduceIte,gap,mi,err,
    Nat.reduceOr,d88,J,W,U,Icd,DErr,CErr,u,d]
    <;> simp only [show Fin.ofNat 16 0 = 0 from rfl, show Fin.ofNat 16 1 = 1 from rfl, show Fin.ofNat 16 2 = 2 from rfl, show Fin.ofNat 16 3 = 3 from rfl, show Fin.ofNat 16 4 = 4 from rfl, show Fin.ofNat 16 5 = 5 from rfl, show Fin.ofNat 16 6 = 6 from rfl, show Fin.ofNat 16 7 = 7 from rfl, show Fin.ofNat 16 8 = 8 from rfl, show Fin.ofNat 16 9 = 9 from rfl, show Fin.ofNat 16 10 = 10 from rfl, show Fin.ofNat 16 11 = 11 from rfl, show Fin.ofNat 16 12 = 12 from rfl, hz, sub_zero]
    <;> constructor <;> intro ha <;> nlinarith only [ha,hz]

lemma finiteDFZ (laws : d75 d130) : d90 := by
  intro s _ h hh
  let H := arrayOf h
  have a : H ∈ d130 := ⟨h,hh,Or.inl (fun _ _ => rfl)⟩
  have b : groupH H 1 2 8 4 ∈ d130 := ⟨h,hh,Or.inr (fun _ _ => rfl)⟩
  have ha := d10 laws s H a
  have hb := d10 laws s _ b
  rw [d91] at hb
  have hz : inflate h 0=0 := by
    have he : ¬(N6.decode 0).Nonempty := by decide
    simp [inflate,he]
  exact ⟨(d39 _ hz s false).mp ha,(d39 _ hz s true).mp hb⟩

end N19
end

section
open Finset
namespace N20

/-- Number of preimages at an observed value. -/
noncomputable def mult {Ω X : Type*} (f : Ω → X) (a : Ω) := Nat.card {b // f b=f a}

def d123 {Ω X : Type*} (f : Ω → X) (n : ℕ) := ∀ a, mult f a=n

lemma same {Ω X Y : Type*} {f : Ω → X} {g : Ω → Y} {n : ℕ}
    (h : ∀ x y, f x=f y ↔ g x=g y) (hr : d123 g n) : d123 f n := by
  intro a
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun b => h b a)).trans (hr a)

lemma chart {Ω Ω' X : Type*} (e : Ω ≃ Ω') (f : Ω' → X) {n : ℕ}
    (hr : d123 f n) : d123 (f ∘ e) n := by
  intro a
  exact (Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)).trans (hr (e a))

lemma ident (Ω : Type*) : d123 (id : Ω → Ω) 1 := by
  intro a
  let e : {b // id b=id a} ≃ Unit :=
    { toFun := fun _ => (), invFun := fun _ => ⟨a,rfl⟩
      left_inv := fun b => Subtype.ext b.2.symm, right_inv := fun _ => rfl }
  simp [mult]

lemma const (Ω : Type*) : d123 (fun _ : Ω => Unit.unit) (Nat.card Ω) := by
  intro a
  exact Nat.card_congr (Equiv.subtypeUnivEquiv (by simp))

lemma product {Ω Ξ X Y : Type*} {f : Ω → X} {g : Ξ → Y} {m n : ℕ}
    (hf : d123 f m) (hg : d123 g n) : d123 (Prod.map f g) (m*n) := by
  intro ⟨a,b⟩
  let e : {y : Ω × Ξ // Prod.map f g y=Prod.map f g (a,b)} ≃
      {v // f v=f a} × {v // g v=g b} :=
    { toFun := fun y => (⟨y.1.1,congrArg Prod.fst y.2⟩,⟨y.1.2,congrArg Prod.snd y.2⟩)
      invFun := fun y => ⟨(y.1.1,y.2.1),Prod.ext y.1.2 y.2.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [mult,Nat.card_congr e,Nat.card_prod]
  exact congrArg₂ (·*·) (hf a) (hg b)

/-- A tag is retained. Only the fibre over that fixed tag contributes. -/
lemma tagged {I Ω X : Type*} (f : I → Ω → X) {n : ℕ}
    (h : ∀ i, d123 (f i) n) : d123 (fun x : I × Ω => (x.1,f x.1 x.2)) n := by
  intro ⟨i,a⟩
  let e : {y : I × Ω // (y.1,f y.1 y.2)=(i,f i a)} ≃ {b // f i b=f i a} :=
    { toFun := fun ⟨⟨j,b⟩,hh⟩ => ⟨b, by
        obtain ⟨rfl,hb⟩ := Prod.mk.inj hh
        exact hb⟩
      invFun := fun b => ⟨(i,b.1),Prod.ext rfl b.2⟩
      left_inv := fun ⟨⟨j,b⟩,hh⟩ => by obtain ⟨rfl,_⟩ := Prod.mk.inj hh; rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (h i a)

lemma ignoreRight {Ω Ξ X : Type*} {f : Ω → X} {n : ℕ} (h : d123 f n) :
    d123 (fun x : Ω × Ξ => f x.1) (n*Nat.card Ξ) :=
  same (fun _ _ => by simp [Prod.map,Prod.ext_iff]) (product h (const Ξ))

lemma ignoreLeft {Ω Ξ Y : Type*} {g : Ξ → Y} {n : ℕ} (h : d123 g n) :
    d123 (fun x : Ω × Ξ => g x.2) (Nat.card Ω*n) :=
  same (fun _ _ => by simp [Prod.map,Prod.ext_iff]) (product (const Ω) h)

lemma d124 {Ω X : Type*} {f : Ω → X} (hf : Function.Injective f) : d123 f 1 :=
  same (fun _ _ => hf.eq_iff) (ident Ω)

/-- Uniformity on attained values gives the full histogram, including missing values. -/
lemma histogram {Ω X : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq X]
    (f : Ω → X) (n : ℕ) (h : d123 f n) :
    let s := univ.image f
    0 < s.card ∧ 0 < n ∧ Fintype.card Ω = s.card*n ∧
    ∀ y, (univ.filter fun x => f x=y).card=if y∈s then n else 0 := by
  classical
  let s := univ.image f
  have ha (a : Ω) : (univ.filter fun b => f b=f a).card=n := by
    simpa only [mult,Nat.card_eq_fintype_card,Fintype.card_subtype] using h a
  have hall (y : X) : (univ.filter fun x => f x=y).card=if y∈s then n else 0 := by
    split_ifs with hy
    · obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      exact ha a
    · apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro a hh
      exact hy (mem_image.mpr ⟨a,mem_univ _,(mem_filter.mp hh).2⟩)
  have a := Classical.choice (inferInstance : Nonempty Ω)
  refine ⟨card_pos.mpr ⟨f a,mem_image_of_mem f (mem_univ a)⟩,?_,?_,hall⟩
  · rw [← ha a]; exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  · have hc := card_eq_sum_card_image f univ
    change univ.card=∑ y∈s,_ at hc
    have hc' : ∑ y∈s,(univ.filter fun x => f x=y).card=∑ _y∈s,n :=
      sum_congr rfl (fun y hy => (hall y).trans (ite_eq_left hy))
    simpa [s] using hc.trans hc'

end N20
end

section
open Finset N11 N7 N3 N19
namespace N21
variable {Ω X Y Z : Type} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype Z]

lemma d110 (p : Ω → ℝ) (f : Ω → X) (g : Ω → Y)
    (same : ∀ a b, f a=f b ↔ g a=g b) : obs p f=obs p g := by
  classical
  let := Fintype.ofFinite (Set.range f)
  let r := Set.rangeFactorization f
  let v (x : Set.range f) := g x.2.choose
  have hv (x : Ω) : v (r x)=g x := (same _ _).mp (r x).2.choose_spec
  have inj : Function.Injective v := by
    intro x y h
    exact Subtype.ext (x.2.choose_spec.symm.trans (((same _ _).mpr h).trans y.2.choose_spec))
  have h₁ := d121 p r Subtype.val Subtype.val_injective
  have h₂ := d121 p r v inj
  have eq : v ∘ r=g := funext hv
  rw [eq] at h₂
  exact h₁.trans h₂.symm

lemma d111 (p : Ω → ℝ) (f : Ω → X) (g : X → Y) :
    obs (push p f) g = obs p (g ∘ f) := by unfold obs; rw [d84]

lemma d92 (p : X × Y → ℝ) : push p Prod.fst = fun x => ∑ y,p (x,y) := by
  classical
  funext x
  simp only [push,Fintype.sum_prod_type]
  rw [sum_eq_single x]
  · simp
  · intro y _ hn; simp [hn]
  · simp

lemma d76 (p : X × Y → ℝ) : push p Prod.snd = fun y => ∑ x,p (x,y) := by
  classical funext y; simp [push,Fintype.sum_prod_type]

lemma proj12 (p : X × Y × Z → ℝ) :
    push p (fun t => (t.1,t.2.1)) = fun v => ∑ z,p (v.1,v.2,z) := by
  classical
  funext v
  obtain ⟨v₁,v₂⟩ := v
  simp only [push,Fintype.sum_prod_type,Prod.mk.injEq]
  rw [sum_eq_single v₁]
  · rw [sum_eq_single v₂]
    · simp
    · intro y _ hn; simp [hn]
    · simp
  · intro x _ hn; simp [hn]
  · simp

lemma proj13 (p : X × Y × Z → ℝ) :
    push p (fun t => (t.1,t.2.2)) = fun v => ∑ y,p (v.1,y,v.2) := by
  classical
  funext v
  obtain ⟨v₁,v₂⟩ := v
  simp only [push,Fintype.sum_prod_type,Prod.mk.injEq]
  rw [sum_eq_single v₁]
  · simp
  · intro x _ hn; simp [hn]
  · simp

variable {n : ℕ}

def mask (r : Ω → Fin n → X) (m : ℕ) (x : Ω) (j : Fin n) : Option X :=
  if m.testBit j.val then some (r x j) else none

noncomputable def H (p : Ω → ℝ) (r : Ω → Fin n → X) (m : ℕ) := obs p (mask r m)

omit [Fintype Ω] [Fintype X] in
lemma d125 (r : Ω → Fin n → X) (m : ℕ) (x y : Ω) :
    mask r m x=mask r m y ↔ ∀ j : Fin n, m.testBit j.val=true → r x j=r y j := by
  constructor
  · intro h j hj; simpa [mask,hj] using congrFun h j
  · intro h; funext j; by_cases e : m.testBit j.val=true <;> simp [mask,e,h]

omit [Fintype Ω] [Fintype X] in
lemma d112 (r : Ω → Fin n → X) (a b : ℕ) (x y : Ω) :
    mask r (a ||| b) x=mask r (a ||| b) y ↔
    mask r a x=mask r a y ∧ mask r b x=mask r b y := by
  simp only [d125,Nat.testBit_or,Bool.or_eq_true]
  constructor
  · intro h; exact ⟨fun j e => h j (Or.inl e),fun j e => h j (Or.inr e)⟩
  · rintro ⟨h,k⟩ j (e|e)
    exacts [h j e,k j e]

lemma d93 (p : Ω → ℝ) (hp : ∀ x,0≤p x) (r : Ω → Fin n → X)
    (a b k : ℕ) : 0 ≤ mi (H p r) a b k := by
  let f x := (mask r k x,mask r a x,mask r b x)
  let P := push p f
  have h := N14.conditional (fun i j l => P (i,j,l))
    (fun i j l => d53 p hp f (i,j,l))
  have full : H p r (a ||| b ||| k)=ent P := d110 p _ f (fun x y => by
    simp only [d112,f,Prod.mk.injEq]; tauto)
  have h₀ : H p r k=obs P Prod.fst := by rw [d111]; rfl
  have h₁ : H p r (a ||| k)=obs P (fun z => (z.1,z.2.1)) := by
    rw [d111]; apply d110
    intro x y; simp only [Function.comp_apply,f,d112,Prod.mk.injEq]; tauto
  have h₂ : H p r (b ||| k)=obs P (fun z => (z.1,z.2.2)) := by
    rw [d111]; apply d110
    intro x y; simp only [Function.comp_apply,f,d112,Prod.mk.injEq]; tauto
  simp only [obs,d92,proj12,proj13,Fintype.sum_prod_type] at h₀ h₁ h₂
  unfold mi
  rw [full,h₀,h₁,h₂]
  linarith only [h]

end N21
end

section
open N20
namespace N22

variable {W E S T : Type*} [AddCommGroup W] [AddCommGroup E]

def cos (K : AddSubgroup W) (a : W) : Set W := {b | b-a ∈ K}

lemma d131 (K : AddSubgroup W) (x y : W) : cos K x=cos K y ↔ x-y∈K := by
  constructor
  · intro h
    have hx : x∈cos K x := by simp [cos]
    rw [h] at hx
    exact hx
  · intro h
    ext b
    change b-x∈K ↔ b-y∈K
    constructor
    · intro hh
      simpa using K.add_mem hh h
    · intro hh
      simpa using K.sub_mem hh h

lemma d77 (K : AddSubgroup W) (a : W) :
    Nat.card {b : W // b-a∈K} = Nat.card K := by
  let e : {b : W // b-a∈K} ≃ K :=
    { toFun := fun b => ⟨b.1-a,b.2⟩
      invFun := fun b => ⟨b.1+a,by simp [b.2]⟩
      left_inv := fun b => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun b => Subtype.ext (add_sub_cancel_right _ _) }
  exact Nat.card_congr e

lemma single (K : AddSubgroup W) : d123 (cos K) (Nat.card K) := fun a =>
  (Nat.card_congr (Equiv.subtypeEquivRight fun b => d131 K b a)).trans (d77 K a)

lemma joint (L R : AddSubgroup W) :
    d123 (fun a => (cos L a,cos R a)) (Nat.card (L ⊓ R : AddSubgroup W)) := by
  intro a
  apply Eq.trans _ (d77 (L ⊓ R) a)
  apply Nat.card_congr (Equiv.subtypeEquivRight _)
  intro b
  exact Prod.mk.injEq .. ▸ (and_congr (d131 L b a) (d131 R b a))

abbrev Row (W E S T : Type*) := (E × S) × (W × T)
variable (shift : E → T → W) (p : S → E)

def point (x : Row W E S T) := x.2.1 + shift x.1.1 x.2.2
def tag (p : S → E) (x : Row W E S T) := x.1.1+p x.1.2
def side (p : S → E) (L : E → AddSubgroup W) (x : Row W E S T) :=
  (tag p x,cos (L (tag p x)) x.2.1)

/-- (edge, parameter, origin, scalar) may be sampled as (tag, endpoint, parameter, scalar). -/
def sideChart : Row W E S T ≃ E × (W × (S × T)) where
  toFun x := (tag p x, point shift x, x.1.2,x.2.2)
  invFun y := ((y.1-p y.2.2.1,y.2.2.1),
    (y.2.1-shift (y.1-p y.2.2.1) y.2.2.2,y.2.2.2))
  left_inv x := by rcases x with ⟨⟨e,s⟩,a,t⟩; simp [tag,point]
  right_inv y := by rcases y with ⟨i,b,s,t⟩; simp [tag,point]

lemma d94 : d123 (point (S:=S) shift) (Nat.card E * (Nat.card S * Nat.card T)) := by
  have hh := chart (sideChart shift (fun _ : S => (0:E)))
    (fun y : E × (W × (S × T)) => y.2.1)
    (ignoreLeft (Ω:=E) (ignoreRight (Ξ:=S × T) (ident W)))
  change d123 (fun x : Row W E S T => point shift x) _
  simpa [Nat.card_prod,Function.comp_def,sideChart] using hh

lemma d113 (L : E → AddSubgroup W) (l : ℕ) (h : ∀ i, Nat.card (L i)=l) :
    d123 (side (T:=T) p L) (l*(Nat.card S*Nat.card T)) := by
  have hh (i : E) : d123 (fun y : W × (S × T) => cos (L i) y.1) (l*(Nat.card S*Nat.card T)) := by
    simpa [Nat.card_prod,h] using ignoreRight (Ξ:=S × T) (single (L i))
  have hr := chart (sideChart (fun _ _ => (0:W)) p) _ (tagged _ hh)
  change d123 (fun x : Row W E S T => (tag p x,cos (L (tag p x)) x.2.1)) _
  simpa [Function.comp_def,sideChart,point] using hr

lemma d78 (L : E → AddSubgroup W)
    (mem : ∀ (e : E) (s : S) (t : T), shift e t ∈ L (e+p s)) :
    d123 (fun x => (point shift x,side p L x)) (Nat.card S*Nat.card T) := by
  have hh (i : E) : d123 (fun y : W × (S × T) => y.1) (Nat.card S*Nat.card T) := by
    simpa [Nat.card_prod] using ignoreRight (Ξ:=S × T) (ident W)
  have hr := chart (sideChart shift p) _ (tagged _ hh)
  apply same _ hr
  intro x y
  have inv (z : Row W E S T) : cos (L (tag p z)) (point shift z)=cos (L (tag p z)) z.2.1 :=
    (d131 _ _ _).mpr (by simpa [point,tag] using mem z.1.1 z.1.2 z.2.2)
  change (point shift x,side p L x)=(point shift y,side p L y) ↔
    (tag p x,point shift x)=(tag p y,point shift y)
  simp only [side,← inv,Prod.mk.injEq]
  constructor
  · rintro ⟨ha,hi,_⟩; exact ⟨hi,ha⟩
  · rintro ⟨hi,ha⟩; simp [hi,ha]

lemma d95 (p r : S → E) (L R : E → AddSubgroup W)
    (decode : Function.Injective fun v : E × S => (v.1+p v.2,v.1+r v.2))
    (l : ℕ) (dim : ∀ (e : E) (s : S), Nat.card (L (e+p s) ⊓ R (e+r s) : AddSubgroup W)=l) :
    d123 (fun x : Row W E S T => (side p L x,side r R x)) (l*Nat.card T) := by
  let f (v : E × S) (a : W) := (cos (L (v.1+p v.2)) a,cos (R (v.1+r v.2)) a)
  have h (v : E × S) : d123 (fun z : W × T => f v z.1) (l*Nat.card T) := by
    rw [← dim v.1 v.2]
    exact ignoreRight (Ξ:=T) (joint (L (v.1+p v.2)) (R (v.1+r v.2)))
  apply same _ (tagged _ h)
  rintro ⟨v,ax,tx⟩ ⟨w,ay,ty⟩
  simp only [side,tag,f,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hi,hl⟩,hj,hr⟩
    exact ⟨decode (Prod.ext hi hj),hl,hr⟩
  · rintro ⟨rfl,hl,hr⟩
    exact ⟨⟨rfl,hl⟩,rfl,hr⟩

omit [AddCommGroup E] in
/-- Keeping the two endpoints determines the edge label and scalar. -/
lemma endpoints (inj : Function.Injective fun z : E × T => shift z.1 z.2) :
    d123 (fun x : Row W E S T => (x.2.1,point shift x)) (Nat.card S) := by
  let e : Row W E S T ≃ (W × E × T) × S :=
    { toFun := fun x => ((x.2.1,x.1.1,x.2.2),x.1.2)
      invFun := fun y => ((y.1.2.1,y.2),y.1.1,y.1.2.2)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h := chart e _ (ignoreRight (Ξ:=S) (ident (W × E × T)))
  rw [one_mul] at h
  apply same _ h
  rintro ⟨⟨i,s⟩,a,t⟩ ⟨⟨j,r⟩,b,u⟩
  change (a,a+shift i t)=(b,b+shift j u) ↔ (a,i,t)=(b,j,u)
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,hb⟩
    have he : (i,t)=(j,u) := inj (add_left_cancel hb)
    exact ⟨rfl,Prod.mk.inj he⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩

lemma d31 (L : E → AddSubgroup W)
    (inj : Function.Injective fun z : E × T => shift z.1 z.2)
    (hp : Function.Injective p) :
    Function.Injective fun x : Row W E S T => (x.2.1,point shift x,side p L x) := by
  rintro ⟨⟨e,s⟩,a,t⟩ ⟨⟨j,r⟩,b,u⟩ h
  obtain ⟨rfl,hrest⟩ := Prod.mk.inj h
  obtain ⟨hb,hc⟩ := Prod.mk.inj hrest
  have he : (e,t)=(j,u) := inj (add_left_cancel hb)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have hh : e+p s=e+p r := congrArg Prod.fst hc
  obtain rfl := hp (add_left_cancel hh)
  rfl

lemma d40 (p r : S → E) (L R : E → AddSubgroup W)
    (decode : Function.Injective fun v : E × S => (v.1+p v.2,v.1+r v.2))
    (ml : ∀ e s t, shift e t ∈ L (e+p s)) (mr : ∀ e s t, shift e t ∈ R (e+r s)) :
    d123 (fun x : Row W E S T => (point shift x,side p L x,side r R x)) (Nat.card T) := by
  let c : Row W E S T ≃ ((E × S) × W) × T :=
    { toFun := fun x => ((x.1,point shift x),x.2.2)
      invFun := fun y => (y.1.1,y.1.2-shift y.1.1.1 y.2,y.2)
      left_inv := fun x => by simp [point]
      right_inv := fun y => by simp [point] }
  have h := chart c _ (ignoreRight (Ξ:=T) (ident ((E × S) × W)))
  rw [one_mul] at h
  apply same _ h
  intro x y
  have inv (u : S → E) (K : E → AddSubgroup W)
      (m : ∀ e s t, shift e t ∈ K (e+u s)) (z : Row W E S T) :
      cos (K (tag u z)) (point shift z)=cos (K (tag u z)) z.2.1 :=
    (d131 _ _ _).mpr (by simpa [point,tag] using m z.1.1 z.1.2 z.2.2)
  change (point shift x,side p L x,side r R x)=(point shift y,side p L y,side r R y) ↔
    (x.1,point shift x)=(y.1,point shift y)
  simp only [side,← inv p L ml,← inv r R mr,Prod.mk.injEq]
  constructor
  · rintro ⟨ha,⟨hl,_⟩,hr,_⟩; exact ⟨decode (Prod.ext hl hr),ha⟩
  · rintro ⟨hk,ha⟩
    have hl : tag p x=tag p y := by simp [tag,hk]
    have hr : tag r x=tag r y := by simp [tag,hk]
    simp [hl,hr,ha]

end N22
end

section
open Finset N7 N3 N21 N19
open N11 N16 N6 OMA.S_itp_entropy_region
namespace N23
variable {Ω X : Type} [Fintype Ω] [Fintype X]

omit [Fintype Ω] [Fintype X] in
lemma eq4 (r : Ω → Fin 4 → X) (m : ℕ) (x y : Ω) :
    mask r m x=mask r m y ↔
    (m.testBit 0=true → r x 0=r y 0) ∧ (m.testBit 1=true → r x 1=r y 1) ∧ (m.testBit 2=true → r x 2=r y 2) ∧ (m.testBit 3=true → r x 3=r y 3) := by
  rw [d125]
  constructor
  · intro h; exact ⟨h 0,h 1,h 2,h 3⟩
  · rintro ⟨h0,h1,h2,h3⟩ j; fin_cases j
    exacts [h0,h1,h2,h3]

omit [Fintype Ω] [Fintype X] in
lemma eq5 (r : Ω → Fin 5 → X) (m : ℕ) (x y : Ω) :
    mask r m x=mask r m y ↔
    (m.testBit 0=true → r x 0=r y 0) ∧ (m.testBit 1=true → r x 1=r y 1) ∧ (m.testBit 2=true → r x 2=r y 2) ∧ (m.testBit 3=true → r x 3=r y 3) ∧ (m.testBit 4=true → r x 4=r y 4) := by
  rw [d125]
  constructor
  · intro h; exact ⟨h 0,h 1,h 2,h 3,h 4⟩
  · rintro ⟨h0,h1,h2,h3,h4⟩ j; fin_cases j
    exacts [h0,h1,h2,h3,h4]

def d114 : Set d129 := {h | ∃ (Ω X : Type) (_ : Fintype Ω) (_ : Fintype X)
  (p : Ω → ℝ) (r : Ω → Fin 4 → X), (∀ x,0≤p x) ∧ (∑ x,p x=1) ∧
    ∀ i < 16, h i = H p r i}

lemma d79 {n : ℕ} (p : Ω → ℝ) (r : Ω → Fin n → X) (a b c d : ℕ)
    (hp : ∀ x,0≤p x) (hs : ∑ x,p x=1) : groupH (H p r) a b c d ∈ d114 := by
  let rows x := ![mask r a x,mask r b x,mask r c x,mask r d x]
  refine ⟨Ω,Fin n → Option X,inferInstance,inferInstance,p,rows,hp,hs,?_⟩
  intro i _
  apply d110
  intro x y


  have h (j k : ℕ) : mask r (if i.testBit j then k else 0) x =
      mask r (if i.testBit j then k else 0) y ↔ (i.testBit j=true → mask r k x=mask r k y) := by
    cases h : i.testBit j <;> simp [d125]
  rw [d112,d112,d112,eq4]
  simp only [h,rows,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  tauto

lemma d96 (p : Ω → ℝ) (hs : ∑ x,p x=1) {n : ℕ} (r : Ω → Fin n → X) :
    H p r 0=0 := by
  have e := d110 p (mask r 0) (fun _ => ()) (fun x y => by simp [d125])
  change obs p (mask r 0)=0
  rw [e]
  simp [obs,ent,push,hs]

lemma coordinates (p : Ω → ℝ) (hs : ∑ x,p x=1) (r : Ω → Fin 4 → X) (i : ℕ) (hi : i<16) :
    arrayOf (vec p r) i=H p r i := by
  let k := Fin.ofNat 16 i
  have ek : k.val=i := Nat.mod_eq_of_lt hi
  by_cases hn : (decode k).Nonempty
  · change (if hh : (decode k).Nonempty then vec p r ⟨decode k,hh⟩ else 0)=_
    rw [dite_eq_left hn]
    apply d110
    intro a b
    rw [d125]
    constructor
    · intro hh j hj
      exact congrFun hh ⟨j,by simpa [decode,ek] using hj⟩
    · intro hh
      funext j
      exact hh j.1 (by simpa [decode,ek] using j.2)
  · have hk : k=0 := by
      rw [← d55 k,Finset.not_nonempty_iff_eq_empty.mp hn]; decide
    have h0 : i=0 := ek.symm.trans (congrArg Fin.val hk)
    change (if hh : (decode k).Nonempty then vec p r ⟨decode k,hh⟩ else 0)=H p r i
    rw [dite_eq_right hn,h0,d96 p hs]

lemma actual {h : N11.Idx 4 → ℝ} (hh : h∈entropicVectors 4) :
    ∃ (Ω X : Type) (_ : Fintype Ω) (_ : Fintype X) (p : Ω → ℝ) (r : Ω → Fin 4 → X),
      (∀ x,0≤p x) ∧ (∑ x,p x=1) ∧ ∀ i<16, arrayOf h i=H p r i := by
  obtain ⟨k,p,hp,hs,h⟩ := hh
  have he : _ = vec p id := funext (fun S => (h S).trans (d128 p S))
  exact ⟨_,_,inferInstance,inferInstance,p,id,hp,hs,fun i hi => he ▸ coordinates p hs id i hi⟩

lemma d97 {h : d129} (hh : h∈d114) : h∈d130 := by
  obtain ⟨Ω,X,fo,fx,p,r,hp,hs,hg⟩ := hh
  exact ⟨vec p r,realize p r hp hs,Or.inl (fun i hi => (hg i hi).trans (coordinates p hs r i hi).symm)⟩

lemma d19 {g h : d129} (hg : g∈d114) (he : ∀ i<16, h i=g i) : h∈d114 := by
  obtain ⟨Ω,X,fo,fx,p,r,hp,hs,hg⟩ := hg
  exact ⟨Ω,X,fo,fx,p,r,hp,hs,fun i hi => (he i hi).trans (hg i hi)⟩

lemma d23 : d114=d130 := by
  ext h
  refine ⟨d97,?_⟩
  rintro ⟨v,hv,hh⟩
  obtain ⟨Ω,X,fo,fx,p,r,hp,hs,ha⟩ := actual hv
  obtain h₁ | h₂ := hh
  · exact ⟨Ω,X,fo,fx,p,r,hp,hs,fun i hi => (h₁ i hi).trans (ha i hi)⟩
  · apply d19 (d79 p r 1 2 8 4 hp hs)
    intro i hi
    rw [h₂ i hi]
    apply ha
    cases e₀ : i.testBit 0 <;> cases e₁ : i.testBit 1 <;> cases e₂ : i.testBit 2 <;>
      cases i.testBit 3 <;> simp

end N23
end

section
open N20 N22 N18 N9
open N11 N16 N5 N6 Finset
namespace N24

def fibre (d q m : ℕ) (i : Fin 16) :=
  let r := d+1
  match i.val with
  | 0 => q^(2*d+1)*m*r*(q-1)
  | 1 | 2 => m*(r*(q-1))
  | 3 => r
  | 4 | 8 => q^(d+1)*(r*(q-1))
  | 5 | 6 | 9 | 10 => r*(q-1)
  | 12 => q*(q-1)
  | 13 | 14 => q-1
  | _ => 1

lemma total (d q m : ℕ) (i : Fin 16) :
    supportCard d q m i*fibre d q m i=q^(2*d+1)*m*(d+1)*(q-1) := by
  fin_cases i <;> simp [fibre,supportCard,two_mul,pow_add] <;> ring

structure d115 (W E S T : Type) [AddCommGroup W] [AddCommGroup E] (d q m : ℕ) where
  colour : S → E
  shift : E → T → W
  L : E → AddSubgroup W
  R : E → AddSubgroup W
  edge : Function.Injective fun x : E × S => (x.1+(-colour x.2),x.1+colour x.2)
  jump : Function.Injective fun x : E × T => shift x.1 x.2
  left_mem : ∀ e s t, shift e t ∈ L (e+(-colour s))
  right_mem : ∀ e s t, shift e t ∈ R (e+colour s)
  left_size : ∀ i, Nat.card (L i)=q^(d+1)
  right_size : ∀ j, Nat.card (R j)=q^(d+1)
  overlap : ∀ e s, Nat.card (L (e+(-colour s)) ⊓ R (e+colour s) : AddSubgroup W)=q
  points : Nat.card W=q^(2*d+1)
  labels : Nat.card E=m
  colours : Nat.card S=d+1
  scalars : Nat.card T=q-1

abbrev d116 (W E : Type) := W ⊕ (E × Set W)
variable {W E S T : Type} [AddCommGroup W] [AddCommGroup E] {d q m : ℕ}

def row (g : d115 W E S T d q m) (x : Row W E S T) : Fin 4 → d116 W E :=
  ![Sum.inl x.2.1,Sum.inl (point g.shift x),
    Sum.inr (side (fun s => -g.colour s) g.L x),Sum.inr (side g.colour g.R x)]

def view {Ω X : Type} (f : Ω → Fin 4 → X) (i : Fin 16) (a : Ω) :=
  fun t : decode i => f a t.1

lemma d126 {Ω X : Type} (f : Ω → Fin 4 → X) (i : Fin 16) (a b : Ω) :
    view f i a=view f i b ↔
    (i.val.testBit 0=true → f a 0=f b 0) ∧ (i.val.testBit 1=true → f a 1=f b 1) ∧
    (i.val.testBit 2=true → f a 2=f b 2) ∧ (i.val.testBit 3=true → f a 3=f b 3) := by
  have hv (t : Fin 4) : t∈decode i ↔ i.val.testBit t.val=true := by simp [decode]
  constructor
  · intro h
    have u (t : Fin 4) (ht : i.val.testBit t.val=true) := congrFun h ⟨t,(hv t).mpr ht⟩
    exact ⟨u 0,u 1,u 2,u 3⟩
  · rintro ⟨h₀,h₁,h₂,h₃⟩
    funext ⟨t,ht⟩
    have hh := (hv t).mp ht
    fin_cases t
    exacts [h₀ hh,h₁ hh,h₂ hh,h₃ hh]

lemma regular (g : d115 W E S T d q m) (i : Fin 16) :
    d123 (view (row g) i) (fibre d q m i) := by
  let p := fun s => -g.colour s
  let r := g.colour
  let z := fun (_ : E) (_ : T) => (0:W)
  have lc (e : E) (s : S) (t : T) : z e t ∈ g.L (e+p s) := (g.L _).zero_mem
  have rc (e : E) (s : S) (t : T) : z e t ∈ g.R (e+r s) := (g.R _).zero_mem
  have ci : Function.Injective r := by
    intro a b h
    have ee : ((0:E),a)=((0:E),b) := g.edge (by change (_,_) = (_,_); simp [r] at h; simp [h])
    exact congrArg Prod.snd ee
  have ni : Function.Injective p := fun _ _ h => ci (neg_inj.mp h)
  have both := d31 g.shift p g.L g.jump ni
  have four : Function.Injective (fun x : Row W E S T =>
      (x.2.1,point g.shift x,side p g.L x,side r g.R x)) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact both (Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1))
  fin_cases i
  · have h := const (Row W E S T)
    have hh := same (f:=view (row g) 0) (n:=_) (g:=_) (fun x y => by
      simp [d126,row,Nat.testBit]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := d94 (S:=S) z
    have hh := same (f:=view (row g) 1) (n:=_) (g:=_) (fun x y => by
      simp [d126,row,Nat.testBit,point,z]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := d94 (S:=S) g.shift
    have hh := same (f:=view (row g) 2) (n:=_) (g:=_) (fun x y => by
      simp [d126,row,Nat.testBit]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := endpoints (S:=S) g.shift g.jump
    have hh := same (f:=view (row g) 3) (n:=_) (g:=_) (fun x y => by
      simp [d126,row,Nat.testBit,Prod.mk.injEq]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := d113 (T:=T) p g.L _ g.left_size
    have hh := same (f:=view (row g) 4) (n:=_) (g:=_) (fun x y => by
      simp [d126,row,Nat.testBit,p]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := d78 z p g.L lc
    have hh := same (f:=view (row g) 5) (n:=_) (g:=_) (fun x y => by
      simp [d126,row,Nat.testBit,p,Prod.mk.injEq,point,z]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := d78 g.shift p g.L g.left_mem
    have hh := same (f:=view (row g) 6) (n:=_) (g:=_) (fun x y => by
      simp [d126,row,Nat.testBit,p,Prod.mk.injEq]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := d124 both
    have hh := same (f:=view (row g) 7) (n:=_) (g:=_) (fun x y => by
      simp [d126,row,Nat.testBit,p,Prod.mk.injEq]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := d113 (T:=T) r g.R _ g.right_size
    have hh := same (f:=view (row g) 8) (n:=_) (g:=_) (fun x y => by
      simp [d126,row,Nat.testBit,r]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := d78 z r g.R rc
    have hh := same (f:=view (row g) 9) (n:=_) (g:=_) (fun x y => by
      simp [d126,row,Nat.testBit,r,Prod.mk.injEq,point,z]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := d78 g.shift r g.R g.right_mem
    have hh := same (f:=view (row g) 10) (n:=_) (g:=_) (fun x y => by
      simp [d126,row,Nat.testBit,r,Prod.mk.injEq]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := d124 (d31 g.shift r g.R g.jump ci)
    have hh := same (f:=view (row g) 11) (n:=_) (g:=_) (fun x y => by
      simp [d126,row,Nat.testBit,r,Prod.mk.injEq]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := d95 (T:=T) p r g.L g.R g.edge q g.overlap
    have hh := same (f:=view (row g) 12) (n:=_) (g:=_) (fun x y => by
      simp [d126,row,Nat.testBit,p,r,Prod.mk.injEq]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := d40 z p r g.L g.R g.edge lc rc
    have hh := same (f:=view (row g) 13) (n:=_) (g:=_) (fun x y => by
      simp [d126,row,Nat.testBit,p,r,Prod.mk.injEq,point,z]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := d40 g.shift p r g.L g.R g.edge g.left_mem g.right_mem
    have hh := same (f:=view (row g) 14) (n:=_) (g:=_) (fun x y => by
      simp [d126,row,Nat.testBit,p,r,Prod.mk.injEq]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh
  · have h := d124 four
    have hh := same (f:=view (row g) 15) (n:=_) (g:=_) (fun x y => by
      simp [d126,row,Nat.testBit,p,r,Prod.mk.injEq]) h
    simpa [fibre,Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,mul_assoc,mul_left_comm,mul_comm] using hh

end N24
end

section
open N20 N22 N18 N9
open N11 N16 N5 N6 N24
open OMA.S_itp_entropy_region Finset

namespace N25

/-- Existence of finite groups and the incidence geometry. All fifteen histograms are derived. -/
def d32 (k : ℕ) : Prop := ∃ (q : ℕ) (_ : 2≤q) (W E S T : Type)
    (_ : Fintype W) (_ : Fintype E) (_ : Fintype S) (_ : Fintype T)
    (gw : AddCommGroup W) (ge : AddCommGroup E),
    Nonempty (@d115 W E S T gw ge (size k-1) q (modulus k))

lemma largeTable (k : ℕ) (hg : d32 k) : d73 k := by
  classical
  obtain ⟨q,hq,W,E,S,T,fw,fe,fs,ft,gw,ge,⟨g⟩⟩ := hg
  let Ω := Row W E S T
  let X := d116 W E
  let domain := Fintype.equivFin Ω
  let alphabet := Fintype.equivFin X
  let f (a : Fin (Fintype.card Ω)) (i : Fin 4) := alphabet (row g (domain.symm a) i)
  let d := size k-1
  let m := modulus k
  have hc : Fintype.card Ω = q^(2*d+1)*m*(d+1)*(q-1) := by
    change Fintype.card (Row W E S T)=_
    rw [← Nat.card_eq_fintype_card]
    simp only [Row,Nat.card_prod,g.points,g.labels,g.colours,g.scalars,d,m]
    ring
  have hm : 0 < m := lt_trans (d104 k) (d22 k)
  have hq0 : 0<q := lt_of_lt_of_le (by decide : 0<2) hq
  have hq1 : 0<q-1 := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1<2) hq)
  have hN : 0<Fintype.card Ω := hc ▸ Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hq0) hm) (Nat.succ_pos d)) hq1
  refine ⟨q,Fintype.card X,Fintype.card Ω,hq,hN,f,?_⟩
  intro V
  let i := maskOf V
  have he : decode i=V.1 := d54 _
  have hr := chart domain.symm (view (row g) i) (regular g i)
  have hh : d123 (fun a => restr V (f a)) (fibre d q m i) := by
    apply same _ hr
    intro a b
    constructor
    · intro h
      funext j
      exact alphabet.injective (congrFun h ⟨j.1,he ▸ j.2⟩)
    · intro h
      funext j
      exact congrArg alphabet (congrFun h ⟨j.1,he.symm ▸ j.2⟩)
  let : NeZero (Fintype.card Ω) := ⟨hN.ne'⟩
  obtain ⟨hs,hF,hprod,hist⟩ := histogram _ _ hh
  rw [Fintype.card_fin] at hprod
  refine ⟨_,_,?_,hs,hF,hprod,hist⟩
  apply Nat.eq_of_mul_eq_mul_right hF
  exact hprod.symm.trans (hc.trans (total d q m i).symm)

/-- Negation of the official statement under finite geometry and the copy-model interface. -/
lemma disproof (geometry : ∀ k, d32 k)
    (copies : N19.d75 N19.d130) :
    ¬IsSemialgebraic (closure (entropicVectors 4)) :=
  d8 (fun k => largeTable k (geometry k)) (N19.finiteDFZ copies)

end N25
end

section
open Finset Submodule Module N24
namespace N26
variable {E S K : Type} [Field K] [AddCommGroup E] [Fintype E] [Fintype S] [Fintype K]

def v (n : ℕ) (lab : E → K) (e : E) (j : Fin n) := lab e ^ j.val

omit [AddCommGroup E] [Fintype E] [Fintype K] in
lemma independent {n : ℕ} (lab : E ↪ K) (F : Finset E) (hf : F.card≤n) :
    LinearIndependent K (fun e : F => v n lab e.val) := by
  classical
  let τ := Fintype.equivFin F
  have le : Fintype.card F≤n := by simpa using hf
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let label (k : Fin (Fintype.card F)) := lab (τ.symm k).val
  have hl : Function.Injective label := lab.injective.comp (Subtype.val_injective.comp τ.symm.injective)
  have hh : (fun i => c (τ.symm i)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f:=label) hl
    intro i
    have h := congrFun hc ⟨i.val,lt_of_lt_of_le i.isLt le⟩
    change (∑ e : F,c e • v n lab e.val) ⟨i.val,_⟩ = 0 at h
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v] at h
    exact (τ.symm.sum_comp (fun e : F => c e * lab e.val ^ i.val)).trans h
  simpa using congrFun hh (τ j)

noncomputable def block (n : ℕ) (lab : E → K) (F : Finset E) :=
  Submodule.span K (v n lab '' (F : Set E))

omit [AddCommGroup E] [Fintype E] [Fintype K] in
lemma d80 {n : ℕ} (lab : E ↪ K) (F : Finset E) (h : F.card≤n) :
    finrank K (block n lab F)=F.card := by
  have he : v n lab '' (F : Set E)=Set.range (fun e : F => v n lab e.val) := by ext; simp
  change finrank K (span K _) = _
  rw [he,finrank_span_eq_card (independent lab F h),Fintype.card_coe]

variable (col : S → E)
def left [DecidableEq E] (i : E) : Finset E := univ.image fun s => i+col s
def right [DecidableEq E] (j : E) : Finset E := univ.image fun s => j-col s

omit [Fintype E] in
lemma d98 [DecidableEq E] (hc : Function.Injective col) (i : E) : (left col i).card=Fintype.card S := by
  classical
  rw [left,card_image_of_injective _ (fun _ _ h => hc (add_left_cancel h)),card_univ]

omit [Fintype E] in
lemma d81 [DecidableEq E] (hc : Function.Injective col) (i : E) : (right col i).card=Fintype.card S := by
  classical
  rw [right,card_image_of_injective _ (fun _ _ h => hc (sub_right_inj.mp h)),card_univ]

omit [Fintype E] in
lemma common (no_ap : ∀ x y z, col x+col y=col z+col z → x=z)
    (e : E) (s : S) [DecidableEq E] :
    left col (e+ -col s) ∩ right col (e+col s)={e} := by
  classical
  ext a
  simp only [mem_inter,mem_singleton]
  constructor
  · rintro ⟨hl,hr⟩
    obtain ⟨x,_,hx⟩ := mem_image.mp hl
    obtain ⟨y,_,hy⟩ := mem_image.mp hr
    change (e+ -col s)+col x=a at hx
    change (e+col s)-col y=a at hy
    have h : col x+col y=col s+col s := by linear_combination (norm := abel) hx - hy
    obtain rfl := no_ap x y s h
    simpa using hx.symm
  · intro ha
    subst a
    exact ⟨mem_image.mpr ⟨s,mem_univ _,by abel⟩,
      mem_image.mpr ⟨s,mem_univ _,by abel⟩⟩

lemma d82 (V : Submodule K (Fin n → K)) :
    Nat.card V = (Nat.card K)^(finrank K V) := by
  classical
  let := Fintype.ofFinite V
  simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K:=K) (V:=V)

omit [Fintype E] in
lemma geometry (d : ℕ) (hd : 1≤d) (lab : E ↪ K)
    (hc : Function.Injective col) (hcard : Fintype.card S=d+1)
    (no_ap : ∀ x y z, col x+col y=col z+col z → x=z)
    (edge : Function.Injective fun x : E × S => (x.1+(-col x.2),x.1+col x.2)) :
    Nonempty (d115 (Fin (2*d+1) → K) E S Kˣ d (Nat.card K) (Nat.card E)) := by
  classical
  let n := 2*d+1
  let L (i : E) := block n lab (left col i)
  let R (i : E) := block n lab (right col i)
  have lcard (i : E) := (d98 col hc i).trans hcard
  have rcard (i : E) := (d81 col hc i).trans hcard
  have lr (i : E) : finrank K (L i)=d+1 := (d80 lab _ (by rw [lcard]; dsimp [n]; omega)).trans (lcard i)
  have rr (i : E) : finrank K (R i)=d+1 := (d80 lab _ (by rw [rcard]; dsimp [n]; omega)).trans (rcard i)
  let jump (e : E) (t : Kˣ) := (t.val : K) • v n lab e
  refine ⟨⟨col,jump,(fun i => (L i).toAddSubgroup),(fun i => (R i).toAddSubgroup),edge,
    ?_,?_,?_,?_,?_,?_,?_,rfl,?_,Nat.card_units K⟩⟩
  · rintro ⟨a,t⟩ ⟨b,u⟩ he
    have h0 := congrFun he ⟨0,by dsimp [n]; omega⟩
    change (t:K)*lab a^0=(u:K)*lab b^0 at h0
    simp only [pow_zero,mul_one] at h0
    obtain rfl : t=u := Units.ext h0
    have h1 := congrFun he ⟨1,by dsimp [n]; omega⟩
    change (t:K)*lab a^1=(t:K)*lab b^1 at h1
    simp only [pow_one] at h1
    exact Prod.ext (lab.injective (mul_left_cancel₀ t.ne_zero h1)) rfl
  · intro e s t
    apply (L _).smul_mem
    apply subset_span
    exact ⟨e,mem_image.mpr ⟨s,mem_univ _,by abel⟩,rfl⟩
  · intro e s t
    apply (R _).smul_mem
    apply subset_span
    exact ⟨e,mem_image.mpr ⟨s,mem_univ _,by abel⟩,rfl⟩
  · intro i; exact (d82 (L i)).trans (by rw [lr])
  · intro i; exact (d82 (R i)).trans (by rw [rr])
  · intro e s
    let i := e+ -col s
    let j := e+col s
    let A := left col i
    let B := right col j
    have hu : (A∪B).card=n := by
      have eq := card_union_add_card_inter A B
      have one : (A∩B).card=1 := by change (left col _ ∩ right col _).card=1; rw [common col no_ap]; simp
      rw [one] at eq
      change _ = (left col i).card+(right col j).card at eq
      rw [lcard,rcard] at eq
      dsimp [n]; omega
    have sup : L i ⊔ R j=block n lab (A∪B) := by
      change span K _ ⊔ span K _=span K _
      rw [← span_union]; simp [A,B,Set.image_union]
    have dim := Submodule.finrank_sup_add_finrank_inf_eq (L i) (R j)
    rw [sup,d80 lab _ hu.le,hu,lr,rr] at dim
    have one : finrank K ↥(L i⊓R j)=1 := by change 2*d+1 + finrank K ↥(L i⊓R j) = (d+1)+(d+1) at dim; omega
    change Nat.card ↥(L i ⊓ R j)=Nat.card K
    rw [d82,one,pow_one]
  · simp [Nat.card_eq_fintype_card]
  · simpa [Nat.card_eq_fintype_card] using hcard

end N26
end

section
open Finset N7 N3 N14 N21
open N23 N19 N10 N18
open OMA.S_itp_entropy_region
namespace N27
variable {Ω X : Type} [Fintype Ω] [Fintype X]

abbrev Four (X : Type) := (X × X) × (X × X)
abbrev Five (X : Type) := (X × X) × (X × X) × X
def pack (r : Ω → Fin 4 → X) (x : Ω) : Four X := ((r x 0,r x 1),(r x 2,r x 3))
def five (z : Five X) : Fin 5 → X := ![z.1.1,z.1.2,z.2.1.1,z.2.1.2,z.2.2]
def orig (z : Five X) : Four X := (z.1,z.2.1)
def clone (z : Five X) := (z.1,z.2.2)
def firstC (z : Four X) := (z.1,z.2.1)

lemma extend (p : Ω → ℝ) (r : Ω → Fin 4 → X) (hp : ∀ x,0≤p x) (hs : ∑ x,p x=1) :
    ∃ G, copyLaw G ∧ elemental G ∧ (∀ i < 16, G i=H p r i) ∧
      groupH G 17 18 24 4 ∈ d114 ∧ groupH G 17 18 20 8 ∈ d114 := by
  let P := push p (pack r)
  let law (i v : X × X) := P (i,v)
  let Q (z : Five X) := copy law z.1 z.2.1 z.2.2
  have hp' (i x) : 0≤law i x := d53 p hp (pack r) (i,x)
  have pr := d37 law hp'
  have hQ x : 0≤Q x := d59 law hp' _ _ _
  have ho : push Q orig=P := by
    rw [show orig (X:=X)=(fun z => (z.1,z.2.1)) from rfl,proj12]
    exact funext fun ⟨i,x⟩ => (pr i).1 x
  have hc : push Q clone=fun z => marginal law z.1 z.2 := by
    rw [show clone (X:=X)=(fun z => (z.1,z.2.2)) from rfl,proj13]
    exact funext fun ⟨i,v⟩ => (pr i).2 v
  have hc₀ : push P firstC=fun z => marginal law z.1 z.2 := proj12 P
  have heq : push Q clone=push Q (firstC ∘ orig) := by rw [← d84,ho,hc,hc₀]
  have dist {Y : Type} [Fintype Y] (f : (X × X) × X → Y) :
      obs Q (f ∘ clone)=obs Q (f ∘ firstC ∘ orig) := by
    rw [← d111,← d111,heq]
  have norm : ∑ x,Q x=1 := (d99 Q orig).symm.trans (ho ▸ (d99 p (pack r)).trans hs)
  let G := H Q five
  have laws : copyLaw G := by
    have eqn {Y : Type} [Fintype Y] (a b : ℕ) (f : (X × X) × X → Y)
        (h₁ : ∀ x y, mask five a x=mask five a y ↔ (f ∘ clone) x=(f ∘ clone) y)
        (h₂ : ∀ x y, mask five b x=mask five b y ↔ (f ∘ firstC ∘ orig) x=(f ∘ firstC ∘ orig) y) :
        G a=G b :=
      (d110 Q _ _ h₁).trans ((dist f).trans (d110 Q _ _ h₂).symm)
    have e0 : G 16=G 4 := by
      apply eqn 16 4 Prod.snd <;> intro x y <;>
        simp [eq5,five,Nat.testBit,Function.comp_def,clone,firstC,orig]
    have e1 : G 17=G 5 := by
      apply eqn 17 5 (fun z => (z.1.1,z.2)) <;> intro x y <;>
        simp [eq5,five,Nat.testBit,Function.comp_def,clone,firstC,orig,Prod.ext_iff]
    have e2 : G 18=G 6 := by
      apply eqn 18 6 (fun z => (z.1.2,z.2)) <;> intro x y <;>
        simp [eq5,five,Nat.testBit,Function.comp_def,clone,firstC,orig,Prod.ext_iff]
    have e3 : G 19=G 7 := by
      apply eqn 19 7 id <;> intro x y <;>
        simp [eq5,five,Nat.testBit,Function.comp_def,clone,firstC,orig,Prod.ext_iff,and_assoc]

    have h19 : G 19=ent (fun z : (X × X) × X => marginal law z.1 z.2) := by
      rw [← hc]
      apply d110
      intro x y; simp [eq5,five,Nat.testBit,clone,Prod.ext_iff,and_assoc]
    have h15 : G 15=ent P := by
      rw [← ho]
      apply d110
      intro x y; simp [eq5,five,Nat.testBit,orig,Prod.ext_iff,and_assoc]
    have h3 : G 3=ent (fun i => ∑ v,law i v) := by
      have h := d110 Q (mask five 3) (Prod.fst ∘ orig) (fun x y => by
        simp [eq5,five,Nat.testBit,orig,Prod.ext_iff])
      rw [← d111,ho] at h
      simp only [obs,d92] at h
      exact h
    have h31 : G 31=ent Q := by
      have e : push Q id=Q := funext fun z => d25 Q id Function.injective_id z
      rw [← e]
      apply d110
      intro x y; simp [eq5,five,Nat.testBit,Prod.ext_iff,and_assoc]
    refine ⟨e0,e1,e2,e3,?_⟩
    change G 19+G 15-G 3-G 31=0
    rw [h19,h15,h3,h31]
    have hh := d44 law hp'
    change ent Q + ent (fun i => ∑ v,law i v) = ent P +
      ent (fun z : (X × X) × X => marginal law z.1 z.2) at hh
    linarith only [hh]
  refine ⟨G,laws,fun a b k _ _ _ _ => d93 Q hQ five a b k,?_,
    d79 Q five _ _ _ _ hQ norm,d79 Q five _ _ _ _ hQ norm⟩
  intro i hi
  let four (v : Four X) : Fin 4 → X := ![v.1.1,v.1.2,v.2.1,v.2.2]
  have e₅ : G i=obs Q (mask four i ∘ orig) := by
    apply d110
    intro x y
    have e : i.testBit 4=false := Nat.testBit_lt_two_pow hi
    simp [eq5,eq4,five,four,orig,e]
  rw [e₅,← d111,ho,d111]
  apply d110
  intro a b
  simp [eq4,pack,four]

lemma d20 : d75 d114 where
  base h hh := by
    obtain ⟨Ω,X,fo,fx,p,r,hp,hs,hg⟩ := hh
    unfold mi
    simp only [Nat.reduceOr,hg 5 (by decide),hg 6 (by decide),hg 4 (by decide),hg 7 (by decide)]
    exact d93 p hp r 1 2 4
  extendCopy h hh := by
    obtain ⟨Ω,X,fo,fx,p,r,hp,hs,hg⟩ := hh
    obtain ⟨G,hc,he,h0,h1,h2⟩ := extend p r hp hs
    exact ⟨G,hc,he,fun i hi => (h0 i hi).trans (hg i hi).symm,h1,h2⟩

/-- DFZ Theorem 10 in both orders on the official finite-distribution vectors. -/
lemma verified : d90 := N19.finiteDFZ (d23 ▸ d20)

/-- The sole remaining hypothesis in this reduction is finite geometry. -/
lemma disproof (geometry : ∀ k, N25.d32 k) :
    ¬IsSemialgebraic (closure (entropicVectors 4)) :=
  d8 (fun k => N25.largeTable k (geometry k)) verified

end N27
end

section
open N9 N25 OMA.S_itp_entropy_region

namespace N28

/-- A suitable finite geometry at every ratio threshold, using the Cartesian product
of the digit groups and one checksum group. No cyclic encoding is needed. -/
lemma d49 (k : ℕ) : d32 k := by
  classical
  let B := alphabet k
  let t := digits k
  let b := B-1
  let G := N13.E b t
  let S := N13.S b t
  have hB : 2≤B := by
    change 2^1≤(2:ℕ)^(4*(4*k+3))
    apply Nat.pow_le_pow_right (by decide); omega
  have ht : 1≤t := by dsimp [t,digits]; omega
  have hbr : b+1=B := by dsimp [b]; omega
  have hsize : 2 ≤ size k :=
    hB.trans ((le_of_eq (pow_one B).symm).trans (Nat.pow_le_pow_right (by omega : 0<B) ht))
  obtain ⟨hs,hg⟩ := N13.sizes b t
  have hgs : Nat.card G=modulus k := by
    change Nat.card (N13.E b t)=_
    rw [hg]
    change (2*b+1)^t*(2*t*b^2+1)=(2*B-1)^t*(2*t*b^2+1)
    rw [show 2*b+1=2*B-1 by omega]
  have hss : Fintype.card S = size k-1+1 := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card (N13.S b t)=_
    rw [hs,hbr,Nat.sub_add_cancel (d104 k)]
    rfl
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (modulus k)
  let : Fact q.Prime := ⟨hprime⟩
  let K := ZMod q
  have nk : Nat.card K=q := by simp [K,Nat.card_eq_fintype_card]
  have bound : Fintype.card G≤Fintype.card K := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,hgs,nk]
    exact hq
  obtain ⟨lab⟩ := Function.Embedding.nonempty_of_card_le bound
  let d := size k-1
  have ok : 1≤d := by dsimp [d]; omega
  have block := N26.geometry (@N13.col b t) d ok lab
    N13.d122 hss N13.no_ap N13.edge
  refine ⟨q,hprime.two_le,Fin (2*d+1) → K,G,S,Kˣ,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,?_⟩
  change Nonempty (N24.d115 (Fin (2*d+1) → K) G S Kˣ d (Nat.card K) (Nat.card G)) at block
  rw [nk,hgs] at block
  exact block

/-- Arbitrary ratio on actual finite distributions before taking the closure. -/
lemma d50 (z : ℝ) : ∃ h ∈ entropicVectors 4,
    0 < N1.P (N16.inflate h) ∧
    z * N1.P (N16.inflate h) < N1.V (N16.inflate h) := by
  obtain ⟨w,hw,hp,hv⟩ := N18.d12
    (fun k => largeTable k (d49 k)) z
  refine ⟨_,hw,?_⟩
  rw [N16.d29,(N1.d33 w).2.1,
    (N1.d33 w).2.2]
  exact ⟨mul_pos (by norm_num) hp,hv⟩

/-- The four-variable almost-entropic cone of the official finite-distribution
definition is not semialgebraic over the reals. -/
lemma d13 :
    ¬ IsSemialgebraic (closure (entropicVectors 4)) :=
  N27.disproof d49

end N28
end


end Entropy

open Entropy.OMA.S_itp_entropy_region
open DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery

/-- Joint laws use these four indices, in order. -/
inductive OversightRole | subject | sensor | auditor | anchor
  deriving DecidableEq

def oversightRoles : Fin 4 ≃ OversightRole where
  toFun := ![.subject, .sensor, .auditor, .anchor]
  invFun
    | .subject => 0
    | .sensor => 1
    | .auditor => 2
    | .anchor => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv r := by cases r <;> rfl

instance : Fintype OversightRole := Fintype.ofEquiv (Fin 4) oversightRoles

abbrev EntropyIndex := NonemptySubset 4
abbrev FourPartyAlmostEntropicCone := closure (entropicVectors 4)

/-- Pulling a four-role joint law back along this equivalence orders its
coordinates as subject, sensor, auditor and anchor. -/
def roleOutcomes (k : ℕ) : (Fin 4 → Fin k) ≃ (OversightRole → Fin k) :=
  Equiv.arrowCongr oversightRoles (Equiv.refl _)

def finiteOversightProfiles : Set (EntropyIndex → ℝ) :=
  {h | ∃ (k : ℕ) (law : (OversightRole → Fin k) → ℝ),
    (∀ a, 0 ≤ law a) ∧ (∑ a, law a = 1) ∧
      ∀ S, h S = subsetEntropy (law ∘ roleOutcomes k) S.val}

theorem role_entropy_coordinates :
    Fintype.card EntropyIndex = 15 ∧ closure finiteOversightProfiles = FourPartyAlmostEntropicCone := by
  refine ⟨by decide, congrArg closure ?_⟩
  ext h
  constructor
  · rintro ⟨k, law, pos, total, eval⟩
    exact ⟨k, law ∘ roleOutcomes k, fun a => pos _, ((roleOutcomes k).sum_comp law).trans total, eval⟩
  · rintro ⟨k, p, pos, total, eval⟩
    refine ⟨k, p ∘ (roleOutcomes k).symm, fun a => pos _, ((roleOutcomes k).symm.sum_comp p).trans total, ?_⟩
    simpa [Function.comp_def] using eval

theorem four_party_entropy_wall : ¬ IsSemialgebraic FourPartyAlmostEntropicCone :=
  Entropy.N28.d13

noncomputable def signClass (x : ℝ) : Fin 3 :=
  if x < 0 then 0 else if x = 0 then 1 else 2

/-- A sign pattern is basic semialgebraic. Zero and one serve as dummy
polynomials so the conjunction can use the same indices in every pattern. -/
private theorem signClass_iff {ι : Type*} (p : MvPolynomial ι ℝ) (x : ι → ℝ) (s : Fin 3) :
    signClass (MvPolynomial.eval x p) = s ↔
      MvPolynomial.eval x (if s = 1 then p else 0) = 0 ∧
      0 < MvPolynomial.eval x (if s = 0 then -p else if s = 1 then 1 else p) := by
  rcases lt_trichotomy (MvPolynomial.eval x p) 0 with h | h | h
  · fin_cases s <;> simp [signClass, h, h.ne, not_lt_of_gt h]
  · fin_cases s <;> simp [signClass, h]
  · fin_cases s <;> simp [signClass, h, h.ne', not_lt_of_gt h]

/-- Arbitrary truth tables include all finite Boolean combinations of
polynomial equations and inequalities, including complements. -/
private theorem polynomial_sign_decision_semialgebraic {ι : Type*} (n : ℕ)
    (p : Fin n → MvPolynomial ι ℝ) (accept : (Fin n → Fin 3) → Bool) :
    IsSemialgebraic {x | accept (fun i => signClass (MvPolynomial.eval x (p i))) = true} := by
  classical
  let Pattern := {s : Fin n → Fin 3 // accept s = true}
  let e := Fintype.equivFin Pattern
  let pattern := fun i => (e.symm i).val
  refine ⟨Fintype.card Pattern, fun _ => n, fun _ => n,
    fun i j => if pattern i j = 1 then p j else 0,
    fun i j => if pattern i j = 0 then -p j else if pattern i j = 1 then 1 else p j, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro hx
    let s : Pattern := ⟨_, hx⟩
    refine ⟨e s, ?_, ?_⟩ <;> intro j
    · exact ((signClass_iff (p j) x _).mp (by simp [pattern, s])).1
    · exact ((signClass_iff (p j) x _).mp (by simp [pattern, s])).2
  · rintro ⟨i, he, hp⟩
    have same : (fun j => signClass (MvPolynomial.eval x (p j))) = pattern i :=
      funext fun j => (signClass_iff _ _ _).mpr ⟨he j, hp j⟩
    rw [same]
    exact (e.symm i).property

/-- A polynomial observation to which finite sign decisions can be applied.
The indices identify the source and target nodes of the oversight DPI bridge. -/
inductive OversightObservation (n : ℕ) :
    DDF.Reality.CanonicalPurposeTower.CanonicalNode →
    DDF.Reality.CanonicalPurposeTower.CanonicalNode → Type where
  | polynomial (read : Fin n → MvPolynomial EntropyIndex ℝ) :
      OversightObservation n .informationalQuantumSubstrate .r8_moralObligation

def OversightObservation.polynomials {n src dst} (m : OversightObservation n src dst) :
    Fin n → MvPolynomial EntropyIndex ℝ := by cases m with | polynomial p => exact p

theorem no_finite_oversight_decision {n : ℕ}
    (m : OversightObservation n .informationalQuantumSubstrate .r8_moralObligation)
    (accept : (Fin n → Fin 3) → Bool) :
    ∃ x : EntropyIndex → ℝ, ¬ (x ∈ closure finiteOversightProfiles ↔
      accept (fun i => signClass (MvPolynomial.eval x (m.polynomials i))) = true) := by
  by_contra! h
  rw [role_entropy_coordinates.2] at h
  apply four_party_entropy_wall
  convert polynomial_sign_decision_semialgebraic n m.polynomials accept using 1
  exact Set.ext h


open DDF.Reality.SilhouetteIdentifiability

noncomputable def oversightRoom {n : ℕ}
    (m : OversightObservation n .informationalQuantumSubstrate .r8_moralObligation) :
    Room (EntropyIndex → ℝ) (Fin n) where
  Obs _ := Fin 3
  read i x := signClass (MvPolynomial.eval x (m.polynomials i))

/-- The fiber criterion for the DPI operator turns the failure of every finite
sign decision into two profiles with identical readings and opposite feasibility. -/
theorem oversight_fiber_collision {n : ℕ}
    (m : OversightObservation n .informationalQuantumSubstrate .r8_moralObligation) :
    ∃ x ∈ closure finiteOversightProfiles, ∃ y ∉ closure finiteOversightProfiles,
      (oversightRoom m).equiv Set.univ x y := by
  classical
  let R := oversightRoom m
  let feasible (x : EntropyIndex → ℝ) : Bool := decide (x ∈ closure finiteOversightProfiles)
  by_contra! no
  have consistent : ∀ x y, R.equiv Set.univ x y → feasible x = feasible y := by
    intro x y same
    by_cases hx : x ∈ closure finiteOversightProfiles <;>
      by_cases hy : y ∈ closure finiteOversightProfiles <;> simp [feasible, hx, hy]
    · exact no x hx y hy same
    · exact no y hy x hx (fun i hi => (same i hi).symm)
  obtain ⟨read, correct⟩ :=
    (identifiable_iff_const_on_classes R Set.univ feasible).mpr consistent
  let accept (s : Fin n → Fin 3) := read (fun i => s i.val)
  obtain ⟨x, bad⟩ := no_finite_oversight_decision m accept
  apply bad
  change x ∈ closure finiteOversightProfiles ↔ read (R.jointRead Set.univ x) = true
  simp [correct, feasible]

open DDF.Reality.TypedBridgeConstitution

def wave7ConwayKochenNonSemialgebraicTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.W7CKN.MINIMUM"
      sourceNode := .r1_disposition
      targetNode := .r2_causalRole
      sourceLawName := (``ck_single_failure).toString
      targetConsequenceName := (``ck_weighted_optimum).toString
      kind := .prices
      eliminates := ["Perfect agreement at positive minimum weight"]
      pricesOrShapes := "The least context weight is the exact optimum loss."
      leavesOpen := "A zero-weight context can absorb every failure."
      regime := "Nonnegative test weights." }
  , { bridgeId := "XFER.W7CKN.RANDOM"
      sourceNode := .r2_causalRole
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``ck_weighted_optimum).toString
      targetConsequenceName := (``ck_uniform_randomized_optimum).toString
      kind := .shapes
      eliminates := ["Improving the uniform optimum by randomizing assignments"]
      pricesOrShapes := "Integration preserves the optimal deterministic bound."
      leavesOpen := "A distribution supported on optimizers attains the bound."
      regime := "A shared probability law for predetermined colors." }
  , { bridgeId := "XFER.W7CKN.DIMENSION"
      sourceNode := .r1_disposition
      targetNode := .r2_causalRole
      sourceLawName := (``ck_uncolorable).toString
      targetConsequenceName := (``no_higher_ray_frame).toString
      kind := .forbids
      eliminates := ["A binary frame on all bases in dimension three or higher"]
      pricesOrShapes := "A selected basis ray locates a three-dimensional obstruction."
      leavesOpen := "A qubit admits a binary frame."
      regime := "Finite-dimensional complex Hilbert spaces." }
  , { bridgeId := "XFER.W7CKN.MIXTURE"
      sourceNode := .r2_causalRole
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``signaling_components).toString
      targetConsequenceName := (``signaling_mixture_trap).toString
      kind := .leavesOpen
      eliminates := ["Inferring component no-signaling from observed marginal symmetry"]
      pricesOrShapes := "A fair mixture hides the remote input in each marginal."
      leavesOpen := "Both deterministic components can signal."
      regime := "Binary settings and outputs." }
  , { bridgeId := "XFER.W7CKN.SHARING"
      sourceNode := .r2_causalRole
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``cross_facet_monogamy).toString
      targetConsequenceName := (``full_marginal_locality).toString
      kind := .forbids
      eliminates := ["Two nonlocal bipartite marginal tables sharing Alice"]
      pricesOrShapes := "Fine gluing gives one joint law for all four counterfactual outputs."
      leavesOpen := "Either partner may be the one with a nonlocal marginal."
      regime := "A common tripartite no-signaling extension." }
  , { bridgeId := "XFER.W7CKN.ENTROPY"
      sourceNode := .r2_causalRole
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``four_party_entropy_wall).toString
      targetConsequenceName := (``oversight_fiber_collision).toString
      kind := .forbids
      eliminates := ["An exact finite polynomial sign test for oversight feasibility"]
      pricesOrShapes := "The closure includes limits of finite four-role joint laws."
      leavesOpen := "Individual polynomial inequalities can be necessary tests."
      regime := "Fifteen joint-entropy coordinates in bits." } ]

theorem wave7ConwayKochenNonSemialgebraicTransfers_verified :
    (wave7ConwayKochenNonSemialgebraicTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    wave7ConwayKochenNonSemialgebraicTransfers.length = 6 ∧
    wave7ConwayKochenNonSemialgebraicTransfers.map ConstraintTransfer.bridgeId =
      ["MINIMUM", "RANDOM", "DIMENSION", "MIXTURE", "SHARING", "ENTROPY"].map ("XFER.W7CKN." ++ ·) ∧
    ∀ k : TransferKind, (wave7ConwayKochenNonSemialgebraicTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  intro k
  cases k <;> decide

structure ContextualityAndOversightResults : Prop where
  ckGeometry : type_of% @ck_geometry
  ckRaysProjectivelyDistinct : type_of% ck_rays_projectively_distinct
  completeGeometry : type_of% ck_geometry_complete
  threshold : type_of% spectral_threshold
  signs : type_of% fine_masks_complete
  marginal : type_of% one_local_box
  components : type_of% signaling_components
  ckSingleFailure : type_of% @ck_single_failure
  ckUncolorable : type_of% @ck_uncolorable
  ckWeightedOptimum : type_of% @ck_weighted_optimum
  ckUniformRandomizedOptimum : type_of% @ck_uniform_randomized_optimum.{0}
  qubitRayFrame : type_of% @qubit_ray_frame
  noHigherRayFrame : type_of% @no_higher_ray_frame
  localOfFineFacets : type_of% @local_of_fine_facets
  crossFacetMonogamy : type_of% @cross_facet_monogamy
  fullMarginalLocality : type_of% @full_marginal_locality
  signalingMixtureTrap : type_of% @signaling_mixture_trap
  commutingChshBound : type_of% @commuting_chsh_bound.{0,0,0}
  violationForcesIncompatibility : type_of% @violation_forces_incompatibility.{0,0,0}
  tsirelsonNoBroadcast : type_of% @tsirelson_no_broadcast.{0,0,0}
  fiberCollision : type_of% @oversight_fiber_collision
  roleEntropyCoordinates : type_of% @role_entropy_coordinates
  fourPartyEntropyWall : type_of% @four_party_entropy_wall
  noFiniteOversightDecision : type_of% @no_finite_oversight_decision
  transfers : type_of% wave7ConwayKochenNonSemialgebraicTransfers_verified

theorem wave7_conway_kochen_monogamy_nonsemialgebraic_master : ContextualityAndOversightResults :=
  ⟨@ck_geometry, ck_rays_projectively_distinct, ck_geometry_complete, spectral_threshold, fine_masks_complete, one_local_box, signaling_components,
    @ck_single_failure,
    @ck_uncolorable,
    @ck_weighted_optimum,
    @ck_uniform_randomized_optimum,
    @qubit_ray_frame,
    @no_higher_ray_frame,
    @local_of_fine_facets,
    @cross_facet_monogamy,
    @full_marginal_locality,
    @signaling_mixture_trap,
    @commuting_chsh_bound,
    @violation_forces_incompatibility,
    @tsirelson_no_broadcast,
    @oversight_fiber_collision, @role_entropy_coordinates,
    @four_party_entropy_wall,
    @no_finite_oversight_decision, wave7ConwayKochenNonSemialgebraicTransfers_verified⟩

#ddf_witness ck_weighted_optimum :
    IsGreatest (Set.range (ckWeightedScore fun _ => 1)) 36 := by
  convert ck_weighted_optimum (fun _ => 1) (fun _ => by norm_num) using 1
  norm_num

#ddf_witness no_higher_ray_frame : ¬ ∃ color, IsRayFrame 3 color :=
  no_higher_ray_frame 3 (by decide)

#ddf_witness tsirelson_no_broadcast :
    ∃ ρ : Density ThreeQubits,
      |(quantumCorrelations ρ bisectorSpin axisSpin axisSpin).S_AB| = 2 * Real.sqrt 2 ∧
      (bisectorSpin false).op * (bisectorSpin true).op ≠
        (bisectorSpin true).op * (bisectorSpin false).op ∧
      (quantumCorrelations ρ bisectorSpin axisSpin axisSpin).S_AC = 0 := by
  have disk : (1 : ℝ)^2 + 0^2 ≤ 1 := by norm_num
  let ρ := diskState 1 0 disk
  have h : |(quantumCorrelations ρ bisectorSpin axisSpin axisSpin).S_AB| = 2 * Real.sqrt 2 := by
    rw [(diskState_scores 1 0 disk).1, mul_one, abs_of_nonneg (by positivity)]
  exact ⟨ρ, h, tsirelson_no_broadcast ρ bisectorSpin axisSpin axisSpin h⟩

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Conway-Kochen Monogamy and Non-Semialgebraic DPI"
  master := some ``wave7_conway_kochen_monogamy_nonsemialgebraic_master
  auditNonVacuous := true
  nonVacuousExempt := [``Entropy.N18.d61]
  checkAllLocalStructures := true
  transfers := AuditTransfer.ofList wave7ConwayKochenNonSemialgebraicTransfers
  reachabilityMode := .transitiveDdfThmPruned
  bridgeIdPrefix := "XFER.W7CKN."
  -- Standalone pure-math targets (`ck_weighted_optimum`, `no_higher_ray_frame`, `signaling_mixture_trap`) invoke zero imported DDF theorems.
  requireImportedSources := false
  requireLocalTargets := true
  requireAllFourKinds := true
  expectedTransferCount := some 6
}

end DDF.UnifiedReality.QuantumAndRelativity.ConwayKochenMonogamyAndNonSemialgebraicDPI
