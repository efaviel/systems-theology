import DDF.Epistemology
import DDF.Foundations.InformationAndCoding
import DDF.Foundations.DynamicalSystemsAndControl
import DDF.Reality.TruthEncounterAndEpistemicLight
import DDF.Reality.LayeredCategories
import DDF.FrontierDiscovery.AuditedCascadeInfiniteScheduleZeroOneLaw
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mathematics, Information, and Intelligibility

- **Purpose:** Formal models of mathematical structures, cooling-rate dynamics, Shannon mutual information vs. single-outcome entropy change, and channel interpretation boundaries.
- **Claims and Loci Covered:** Chapter 5 (`c05-finite-minds`, `c05-information`); Appendix B Claims `18` and `25`.
- **Formal Boundaries:** Coordinate and rate laws characterize mathematical structures; connecting an abstract channel symbol to a physical referent requires an explicit external interpretation rule.
- **Connected Hinges and Frontier Modules:** `DDF.FrontierDiscovery.AuditedCascadeInfiniteScheduleZeroOneLaw` (`powersOfTwo_learning`); bridged with `DDF.UnifiedReality.DomainSynthesisBridges.CombinatoricsAndProofPowerBridge` in `DDF.Bridge.CorpusToReality`.
-/

namespace DDF.MathematicsAndInformation

open Filter
open scoped BigOperators Topology
open DDF.Foundations

/-- The three interior angles in Euclidean space sum to 180 degrees. -/
theorem euclidean_angle_sum_degrees (a b c : EuclideanSpace ℝ (Fin 2)) (hab : b ≠ a) :
    (EuclideanGeometry.angle a b c + EuclideanGeometry.angle b c a +
      EuclideanGeometry.angle c a b) / Real.pi * 180 = 180 := by
  rw [EuclideanGeometry.angle_add_angle_add_angle_eq_pi c hab, div_self Real.pi_ne_zero, one_mul]

noncomputable abbrev octantVertex (i : Fin 3) := EuclideanSpace.single i (1 : ℝ)

/-- The oriented side from coordinate axis i to its cyclic successor. -/
noncomputable def octantSide (i : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.cos t • octantVertex i + Real.sin t • octantVertex (i + 1)

/-- Along a quarter circle between distinct axes the initial tangent points toward
the other vertex, and the entire curve lies on the unit sphere. -/
theorem octant_arc_initial_tangent (i j : Fin 3) (hij : i ≠ j) :
    let arc := fun t : ℝ => Real.cos t • octantVertex i + Real.sin t • octantVertex j
    HasDerivAt arc (octantVertex j) 0 ∧ ∀ t, ‖arc t‖ = 1 := by
  refine ⟨?_, fun t => ?_⟩
  · simpa [Pi.add_def] using ((Real.hasDerivAt_cos 0).smul_const (octantVertex i)).add
      ((Real.hasDerivAt_sin 0).smul_const (octantVertex j))
  · let v := Real.cos t • octantVertex i + Real.sin t • octantVertex j
    have h := real_inner_self_eq_norm_sq v
    simp only [v, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      octantVertex, EuclideanSpace.inner_single_left, PiLp.single_apply] at h
    simp [hij, hij.symm] at h
    change ‖v‖ = 1
    nlinarith [Real.sin_sq_add_cos_sq t, norm_nonneg v]

/-- At a coordinate vertex of the spherical octant, the two outgoing
great-circle tangents are the other two unit axes. -/
theorem octant_tangent_angle {i j : Fin 3} (hij : i ≠ j) :
    InnerProductGeometry.angle (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) = Real.pi / 2 := by
  apply (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp
  simp [EuclideanSpace.inner_single_left, hij]

/-- The vertices and oriented sides of one spherical triangle. On each side the
spherical distance (the central angle) equals elapsed arc length. At the next
vertex, reverse the incoming tangent before taking the interior angle. -/
theorem spherical_octant_triangle :
    Function.Injective octantVertex ∧ ∀ i : Fin 3,
      octantSide i 0 = octantVertex i ∧ octantSide i (Real.pi / 2) = octantVertex (i + 1) ∧
      (∀ t, ‖octantSide i t‖ = 1) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ Real.pi / 2 →
        InnerProductGeometry.angle (octantSide i s) (octantSide i t) = t - s) ∧
      HasDerivAt (octantSide i) (octantVertex (i + 1)) 0 ∧
      HasDerivAt (octantSide i) (-octantVertex i) (Real.pi / 2) ∧
      InnerProductGeometry.angle (-(deriv (octantSide i) (Real.pi / 2)))
        (deriv (octantSide (i + 1)) 0) = Real.pi / 2 := by
  have next : ∀ i : Fin 3, i ≠ i + 1 := by decide
  have side (i : Fin 3) := octant_arc_initial_tangent i (i + 1) (next i)
  refine ⟨EuclideanSpace.orthonormal_single.linearIndependent.injective, fun i => ?_⟩
  have finish : HasDerivAt (octantSide i) (-octantVertex i) (Real.pi / 2) := by
    unfold octantSide
    simpa [Pi.add_def] using
      ((Real.hasDerivAt_cos (Real.pi / 2)).smul_const (octantVertex i)).add
        ((Real.hasDerivAt_sin (Real.pi / 2)).smul_const (octantVertex (i + 1)))
  refine ⟨by simp [octantSide], by simp [octantSide], (side i).2,
    ?_, (side i).1, finish, ?_⟩
  · intro s t hs hst ht
    have inner : inner ℝ (octantSide i s) (octantSide i t) = Real.cos (t - s) := by
      simp [octantSide, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, EuclideanSpace.inner_single_left, next i, (next i).symm,
        Real.cos_sub]
    have unit (u : ℝ) : ‖octantSide i u‖ = 1 := (side i).2 u
    rw [InnerProductGeometry.angle, inner, unit s, unit t, one_mul, div_one]
    exact Real.arccos_cos (sub_nonneg.mpr hst) (by linarith [Real.pi_pos])
  · have start : HasDerivAt (octantSide (i + 1)) (octantVertex (i + 1 + 1)) 0 :=
      (side (i + 1)).1
    rw [finish.deriv, start.deriv, neg_neg]
    exact octant_tangent_angle ((by decide : ∀ k : Fin 3, k ≠ k + 1 + 1) i)

def quarterTurn (z : ℝ × ℝ) : ℝ × ℝ := (-z.2, z.1)

theorem quarterTurn_twice (x y : ℝ) : quarterTurn^[2] (x, y) = (-x, -y) := rfl

theorem quarterTurn_four (x y : ℝ) : quarterTurn^[4] (x, y) = (x, y) := by
  change (- -x, - -y) = (x, y)
  simp

/-- The four rotations are distinct as maps, as witnessed by one unit-axis point. -/
theorem four_distinct_rotations :
    Function.Injective (fun n : Fin 4 => quarterTurn^[n.val] (1, 0)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [Function.iterate_succ, quarterTurn] at h

/-- The four distinct rotations compose by addition of their indices modulo four. -/
theorem quarterTurn_comp (i j : Fin 4) :
    quarterTurn^[(i + j).val] = quarterTurn^[i.val] ∘ quarterTurn^[j.val] := by
  rw [← Function.iterate_add]
  funext z
  have period : Function.IsPeriodicPt quarterTurn 4 z := quarterTurn_four z.1 z.2
  exact period.iterate_mod_apply (i.val + j.val)

/-- Any invertible re-encoding carries every iterate to the corresponding transformed point. -/
theorem quarterTurn_reencoded {Coordinates : Type*} (e : (ℝ × ℝ) ≃ Coordinates)
    (n : ℕ) (z : ℝ × ℝ) :
    (fun c => e (quarterTurn (e.symm c)))^[n] (e z) = e (quarterTurn^[n] z) := by
  have commutes : Function.Semiconj e quarterTurn (fun c => e (quarterTurn (e.symm c))) :=
    fun x => by simp
  exact ((commutes.iterate_right n) z).symm

noncomputable abbrev excess := DynamicalSystemsAndControl.decay

theorem excess_hasDerivAt (initial k t : ℝ) :
    HasDerivAt (excess initial k) (-k * excess initial k t) t :=
  DynamicalSystemsAndControl.hasDerivAt_decay initial k t

/-- The initial reading selects one solution of the constant-coefficient law. -/
theorem excess_unique {f : ℝ → ℝ} {initial k : ℝ} (hInitial : f 0 = initial)
    (hRate : ∀ t, HasDerivAt f (-k * f t) t) (t : ℝ) : f t = excess initial k t := by
  rw [← hInitial]
  exact DynamicalSystemsAndControl.decay_unique_on_convex (convex_univ)
    (Set.mem_univ 0) (fun s _ => (hRate s).hasDerivWithinAt) (Set.mem_univ t)

theorem excess_pos_iff (initial k t : ℝ) : 0 < excess initial k t ↔ 0 < initial := by
  simp [excess, DynamicalSystemsAndControl.decay, Real.exp_pos]

theorem excess_falls {initial k : ℝ} (hHot : 0 < initial) (hRate : 0 < k) :
    StrictAnti (excess initial k) :=
  DynamicalSystemsAndControl.strictAnti_decay hHot hRate

theorem excess_rises {initial k : ℝ} (hCold : initial < 0) (hRate : 0 < k) :
    StrictMono (excess initial k) := by
  intro s t hst
  exact mul_lt_mul_of_neg_left (Real.exp_lt_exp.mpr
    (mul_lt_mul_of_neg_left hst (neg_lt_zero.mpr hRate))) hCold

theorem excess_tends_to_zero (initial : ℝ) {k : ℝ} (hRate : 0 < k) :
    Tendsto (excess initial k) atTop (𝓝 0) :=
  DynamicalSystemsAndControl.tendsto_decay_atTop initial hRate

theorem excess_at_time_constant (initial : ℝ) {k : ℝ} (hRate : 0 < k) :
    excess initial k (1 / k) = initial / Real.exp 1 := by
  simpa only [one_div] using DynamicalSystemsAndControl.decay_at_inv_rate initial hRate.ne'

/-- A nonzero initial excess makes the e-folding time identifiable. At thermal
equilibrium every reading equals zero, including the proposed threshold. -/
theorem excess_eq_efold_iff {initial k t : ℝ} (hRate : 0 < k) :
    excess initial k t = initial / Real.exp 1 ↔ initial = 0 ∨ t = 1 / k := by
  rw [← excess_at_time_constant initial hRate]
  simp only [excess, DynamicalSystemsAndControl.decay, mul_eq_mul_left_iff, Real.exp_eq_exp, neg_ne_zero.mpr hRate.ne',
    false_or, or_comm]

/-- The least factor of the product plus one is a new prime, even for the empty list. -/
theorem new_prime (s : Finset ℕ) (hPrimes : ∀ p ∈ s, Nat.Prime p) :
    ∃ q, Nat.Prime q ∧ q ∣ (∏ p ∈ s, p) + 1 ∧ q ∉ s := by
  let n := ∏ p ∈ s, p
  have hn : 0 < n := Finset.prod_pos fun p hp => (hPrimes p hp).pos
  have hq : Nat.Prime (n + 1).minFac := Nat.minFac_prime (by omega)
  refine ⟨_, hq, Nat.minFac_dvd _, fun hmem => ?_⟩
  have hd : (n + 1).minFac ∣ n := Finset.dvd_prod_of_mem id hmem
  exact hq.not_dvd_one ((Nat.dvd_add_iff_right hd).2 (Nat.minFac_dvd _))

theorem prime_above (n : ℕ) : ∃ p > n, Nat.Prime p := Nat.exists_infinite_primes (n + 1)

/-- Every listed prime sees remainder one. The new number itself can be composite. -/
theorem product_succ_mod (s : Finset ℕ) {p : ℕ} (hp : p ∈ s) (hPrime : p.Prime) :
    ((∏ i ∈ s, i) + 1) % p = 1 := by
  have hd : p ∣ ∏ i ∈ s, i := Finset.dvd_prod_of_mem id hp
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt hPrime.one_lt]

theorem composite_product_succ :
    Nat.Prime 5 ∧ Nat.Prime 7 ∧ 5 * 7 + 1 = 6 * 6 ∧ ¬ (5 * 7 + 1).Prime := by decide

open scoped Pointwise

/-- The displayed doubling inequality gives an upper bound on the ratio.
For a nonempty additive subgroup the least such bound is exactly one. -/
theorem doubling_bound {G : Type*} [AddGroup G] [DecidableEq G]
    (a : Finset G) (ha : a.Nonempty) (K : ℝ) :
    (↑(a + a).card ≤ K * (a.card : ℝ)) ↔ (a + a).card / (a.card : ℝ) ≤ K :=
  (div_le_iff₀ (Nat.cast_pos.mpr ha.card_pos)).symm

theorem subgroup_doubling {G : Type*} [AddGroup G] [DecidableEq G]
    (a : Finset G) (hZero : 0 ∈ a) (hClosed : ∀ x ∈ a, ∀ y ∈ a, x + y ∈ a) :
    a + a = a ∧ (a + a).card / (a.card : ℝ) = 1 := by
  have heq : a + a = a := by
    ext x
    constructor
    · intro hx
      obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp hx
      exact hClosed b hb c hc
    · intro hx
      exact Finset.mem_add.mpr ⟨x, hx, 0, hZero, add_zero x⟩
  exact ⟨heq, by rw [heq, div_self (Nat.cast_ne_zero.mpr
    (Finset.card_ne_zero.mpr ⟨0, hZero⟩))]⟩

/-- Even for singletons in the binary group, knowing the covering subspace
does not identify which translate covers the data. -/
theorem covering_subspace_does_not_identify_translate :
    ∃ (a b h : Finset (Fin 2)), a + a = h ∧ b + b = h ∧ a ≠ b ∧
      a + h = a ∧ b + h = b := by
  exact ⟨{0}, {1}, {0}, by decide⟩

/-- The coefficient test for a bilinear certificate. Checking the basis
triples once certifies the algorithm for all pairs of input vectors. -/
theorem bilinear_certificate {I J T : Type*} [Fintype I] [Fintype J] [Fintype T]
    {F : Type*} [CommRing F] (u : T → I → F) (v : T → J → F) (w : T → F)
    (target : I → J → F) (hCoeff : ∀ i j, ∑ r, u r i * v r j * w r = target i j)
    (a : I → F) (b : J → F) :
    (∑ r, (∑ i, u r i * a i) * (∑ j, v r j * b j) * w r) =
    ∑ i, ∑ j, target i j * a i * b j := by
  simp only [← hCoeff, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => enter [2, r]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- The certificate's third index is (column, row). Matching all basis triples
therefore computes the usual matrix product with 48 products of input forms. -/
theorem matrix_four_certificate {F : Type*} [CommRing F]
    (u v w : Fin 48 → Fin 4 × Fin 4 → F)
    (hCoeff : ∀ a b c : Fin 4 × Fin 4, ∑ r, u r a * v r b * w r c =
      if a.1 = c.2 ∧ b.2 = c.1 ∧ b.1 = a.2 then 1 else 0)
    (A B : Matrix (Fin 4) (Fin 4) F) (i k : Fin 4) :
    (∑ r, (∑ a, u r a * A a.1 a.2) * (∑ b, v r b * B b.1 b.2) * w r (k, i)) =
      (A * B) i k := by
  rw [bilinear_certificate u v (fun r => w r (k, i)) _ (fun a b => hCoeff a b (k, i))]
  simp [Fintype.sum_prod_type, Matrix.mul_apply, ite_and, ite_mul, Finset.sum_ite_irrel]

/-! ## Published 48-product certificate for complex matrix multiplication

The three arrays are from `decomposition_444` in Google DeepMind's
`alphaevolve_results/mathematical_results.ipynb` at commit
`4226acbf237ff9ad10ba7673a2af127a2d8a5971`. Each line is one row, in the
notebook's order. The decomposition gives an upper bound of 48 on tensor rank.
Each hexadecimal digit encodes one coefficient, with product
0 at the left and product 47 at the right. If twice the published coefficient
is `a + b i`, its digit is `(a + 1) + 4 (b + 1)`. Thus digit 5 encodes zero.
-/

namespace AlphaEvolve

def leftRows : Array ℕ := #[
  0xaa51a59a188655954a95590545518a565615565402a95826,
  0xa54405501526a2459a95a15565a185a45995012105565259,
  0x55665255455108689542045012a655a1a142012155542559,
  0x585450651054554a159a51824a595256219a5151508405a1,
  0x2a5985406a8455654a9551251554005654455954a8265a29,
  0x2514255a652482151a95a9559504050459658409a5595056,
  0x559652551559289215420652600155018198840955510556,
  0x5856509568565590159a590a12565856a96056515aa985a6,
  0x20518560402655654a9551251554aa545465595608245021,
  0x2594255a458682959a95095595a4a5065145260905595a56,
  0x55165855155928129562a4524aa955012992260955510556,
  0x52545a1562565590151a510a98545256096a56595aa185a4,
  0x2254254860a155651845548595540251596551598a2450a9,
  0x2511855265012a1568452655152405895645260685515a56,
  0x5599505595568090659a89586a2955868490260655590556,
  0x5a59589542515598656854a018545059a662545452a18586]

def rightRows : Array ℕ := #[
  0x455145546551495951515514555555465595559156961546,
  0x59a556055995554565151455996969559451495595555155,
  0x555965554955615569595496596959545551495595545165,
  0x595566564999655155151596595955655455495954545155,
  0x455565566551414961595514555555445615511556159565,
  0x590156a55915555555151655194961551559455995545956,
  0x555145554955695549515696594951565559495595545945,
  0x595546544919655155151596595955655455495954545955,
  0x655565545555696161195414155155455455511554951565,
  0x59a956a56119555555559555514569541591455915565156,
  0x555945555159415549915596914559555591495515565145,
  0x595546565115455955559696915555645695495956565155,
  0x155695595555945656665969655455955555554459616599,
  0x562559251644559515556555541514596144145565555655,
  0x555415555654165514445541441554555544145565595615,
  0x565519515645155455556141445555195145145651595655]

def outputRows : Array ℕ := #[
  0x915554556958556109055555159965951565614215444516,
  0x445554551152551989055555456415654595644095691541,
  0x19555955165a559406855555459645151515141845194519,
  0x1155565599585511a1a55555651665959515464215614591,
  0x156056654552499951a56545955141559045545599516551,
  0x654256659558644151a59545655696556215515514569556,
  0x959051959550994654254595655461559a95595561546556,
  0x954054651552494959054565455441551a95595591546556,
  0x554654551559611145494954149655941669614155594556,
  0x556454554551466945491159416955644491644155541551,
  0x551659556559116445446156469955161414141955564559,
  0x556956554554616195996654661955919111464655564551,
  0x915915466944556519155465655969515995565611445119,
  0x445945441146551599155665155414515945595496695644,
  0x195915191616559516955415955649515145515449195114,
  0x115695449949551561655145155669545445515119615194]

private def packedRow (rows : Array ℕ) (p : Fin 4 × Fin 4) : ℕ :=
  rows[4 * p.1.val + p.2.val]!

private def doubledEntry (row r : ℕ) : GaussianInt :=
  let digit := (row >>> (4 * (47 - r))) % 16
  ⟨(digit % 4 : ℕ) - (1 : ℤ), (digit / 4 : ℕ) - (1 : ℤ)⟩

/-- The row coordinate in the output factor is (column, row). -/
noncomputable def entry (rows : Array ℕ) (r : Fin 48) (p : Fin 4 × Fin 4) : ℂ :=
  GaussianInt.toComplex (doubledEntry (packedRow rows p) r.val) / 2

/-- Exact partial sum at three fixed rows, using twice each published factor. -/
private def contraction (u v w : ℕ) : ℕ → GaussianInt
  | 0 => 0
  | n + 1 => contraction u v w n + doubledEntry u n * doubledEntry v n * doubledEntry w n

private theorem contraction_eq_sum (u v w n : ℕ) :
    contraction u v w n =
      ∑ r : Fin n, doubledEntry u r.val * doubledEntry v r.val * doubledEntry w r.val := by
  induction n with
  | zero => simp [contraction]
  | succ n ih => rw [contraction, ih, Fin.sum_univ_castSucc]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Check all 16 cubed basis triples by kernel reduction in the Gaussian integers.
The three doublings multiply each tensor coefficient by eight. -/
private theorem checkedCoefficients :
    ∀ i j k l m n : Fin 4,
      contraction (packedRow leftRows (i, j)) (packedRow rightRows (k, l))
          (packedRow outputRows (m, n)) 48 =
        if i = n ∧ l = m ∧ k = j then 8 else 0 := by
  decide +kernel

theorem coefficients (a b c : Fin 4 × Fin 4) :
    ∑ r, entry leftRows r a * entry rightRows r b * entry outputRows r c =
      if a.1 = c.2 ∧ b.2 = c.1 ∧ b.1 = a.2 then 1 else 0 := by
  have h := checkedCoefficients a.1 a.2 b.1 b.2 c.1 c.2
  rw [contraction_eq_sum] at h
  have hc := congrArg GaussianInt.toComplex h
  simp only [map_sum, map_mul] at hc
  calc
    _ = (∑ r : Fin 48, GaussianInt.toComplex (doubledEntry (packedRow leftRows a) r.val) *
          GaussianInt.toComplex (doubledEntry (packedRow rightRows b) r.val) *
          GaussianInt.toComplex (doubledEntry (packedRow outputRows c) r.val)) / 8 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun _ _ => by unfold entry; ring)
    _ = _ := by rw [hc]; split <;> norm_num [map_ofNat]

/-- The published factors compute every entry of the complex matrix product. -/
theorem matrix_four (A B : Matrix (Fin 4) (Fin 4) ℂ) (i k : Fin 4) :
    (∑ r, (∑ a, entry leftRows r a * A a.1 a.2) *
      (∑ b, entry rightRows r b * B b.1 b.2) * entry outputRows r (k, i)) = (A * B) i k :=
  matrix_four_certificate _ _ _ coefficients A B i k

end AlphaEvolve

/-- A normalized mass function on a finite alphabet. -/
@[ext] structure Source (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

/-- The chapter's function-valued source API presents the same finite laws as
the standard simplex used by the information kernel. -/
theorem Source.isProbabilityOn {α : Type*} [Fintype α] (p : Source α) :
    InformationAndCoding.IsProbabilityOn Finset.univ p.mass :=
  ⟨fun x _ => p.nonneg x, p.total⟩

def Source.ofMass {α : Type*} [Fintype α] (p : α → ℝ)
    (hp : InformationAndCoding.IsProbabilityOn Finset.univ p) : Source α :=
  ⟨p, fun x => hp.1 x (Finset.mem_univ x), hp.2⟩

noncomputable def Source.toKernel {α : Type*} [Fintype α] (p : Source α) :
    InformationAndCoding.Source α := InformationAndCoding.Source.ofMass p.mass p.isProbabilityOn

@[simp] theorem Source.toKernel_mass {α : Type*} [Fintype α] (p : Source α) :
    p.toKernel.mass = p.mass := InformationAndCoding.Source.mass_ofMass _ _

noncomputable abbrev bitTerm := InformationAndCoding.entropyTerm

noncomputable def entropy {α : Type*} [Fintype α] (p : Source α) : ℝ :=
  InformationAndCoding.entropy Finset.univ p.mass

theorem entropy_formula {α : Type*} [Fintype α] (p : Source α) :
    entropy p = -(∑ i, p.mass i * Real.logb 2 (p.mass i)) := by
  simp [entropy, InformationAndCoding.entropy, InformationAndCoding.entropyTerm_eq,
    Finset.sum_neg_distrib]

theorem entropy_nonneg {α : Type*} [Fintype α] (p : Source α) : 0 ≤ entropy p :=
  InformationAndCoding.entropy_nonneg p.isProbabilityOn

noncomputable def uniform (α : Type*) [Fintype α] [Nonempty α] : Source α :=
  Source.ofMass _ (InformationAndCoding.uniformMass_isProbabilityOn Finset.univ_nonempty)

theorem uniform_entropy (α : Type*) [Fintype α] [Nonempty α] :
    entropy (uniform α) = Real.logb 2 (Fintype.card α) :=
  InformationAndCoding.entropy_uniform Finset.univ_nonempty

theorem uniform_maximizes {α : Type*} [Fintype α] [Nonempty α] (p : Source α) :
    entropy p ≤ entropy (uniform α) :=
  InformationAndCoding.uniform_maximizes p.isProbabilityOn Finset.univ_nonempty

noncomputable def pointSource {α : Type*} [Fintype α] [DecidableEq α] (a : α) : Source α :=
  Source.ofMass _ ((InformationAndCoding.pointMass_isProbabilityOn_iff _ a).mpr (Finset.mem_univ a))

theorem fixed_symbol_entropy {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    entropy (pointSource a) = 0 := InformationAndCoding.entropy_pointMass _ a

theorem fair_bit_entropy : entropy (uniform Bool) = 1 := by
  rw [uniform_entropy]
  norm_num [Real.logb_self_eq_one]

theorem uniform_byte_entropy : entropy (uniform (Fin 256)) = 8 := by
  rw [uniform_entropy]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.logb_pow]
  norm_num [Real.logb_self_eq_one]

/-- Mutual information from the two marginals and their joint mass table. -/
noncomputable def tableInformation {α β : Type*} [Fintype α] [Fintype β]
    (j : α → β → ℝ) : ℝ :=
  InformationAndCoding.mutualInformation (Function.uncurry j)

theorem tableInformation_formula {α β : Type*} [Fintype α] [Fintype β] (j : α → β → ℝ) :
    tableInformation j =
      (∑ x, bitTerm (∑ y, j x y)) + (∑ y, bitTerm (∑ x, j x y)) -
      ∑ x, ∑ y, bitTerm (j x y) := by
  simp only [tableInformation, InformationAndCoding.mutualInformation,
    InformationAndCoding.conditionalEntropy, InformationAndCoding.entropy,
    InformationAndCoding.firstMarginal, InformationAndCoding.secondMarginal,
    Fintype.sum_prod_type, Function.uncurry_apply_pair, bitTerm]
  ring

theorem information_symmetric {α β : Type*} [Fintype α] [Fintype β] (j : α → β → ℝ) :
    tableInformation j = tableInformation (fun y x => j x y) :=
  (InformationAndCoding.mutualInformation_swap (Function.uncurry j)).symm

/-- A finite channel has a single-use capacity-achieving input law. Each input
symbol has its own fixed, normalized row of transition probabilities. -/
theorem finite_channel_attains_maximum {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    (rows : α → Source β) :
    ∃ best : Source α, ∀ p : Source α,
      tableInformation (fun x y => p.mass x * (rows x).mass y) ≤
      tableInformation (fun x y => best.mass x * (rows x).mass y) := by
  obtain ⟨best, hbest⟩ := InformationAndCoding.finite_channel_attains_maximum
    (fun x => (rows x).toKernel)
  refine ⟨Source.ofMass best.mass best.isProbabilityOn, fun p => ?_⟩
  change InformationAndCoding.mutualInformation
      (InformationAndCoding.channelJoint p.mass (fun x => (rows x).mass)) ≤
    InformationAndCoding.mutualInformation
      (InformationAndCoding.channelJoint best.mass (fun x => (rows x).mass))
  simpa only [Source.toKernel_mass] using hbest p.toKernel

/-! ## Independent flips of a binary input -/

structure FlipRate where
  prob : ℝ
  nonneg : 0 ≤ prob
  le_one : prob ≤ 1

theorem FlipRate.mem_unit (q : FlipRate) : q.prob ∈ Set.Icc 0 1 := ⟨q.nonneg, q.le_one⟩

noncomputable def transition (q : FlipRate) := InformationAndCoding.bscRow q.prob

noncomputable def joint (p : Source Bool) (q : FlipRate) : Source (Bool × Bool) :=
  Source.ofMass _ (InformationAndCoding.bscJoint_isProbabilityOn p.isProbabilityOn q.mem_unit)

noncomputable def output (p : Source Bool) (q : FlipRate) : Source Bool :=
  Source.ofMass _ (InformationAndCoding.secondMarginal_isProbabilityOn (joint p q).isProbabilityOn)

private theorem uniform_bool_mass : (uniform Bool).mass = InformationAndCoding.fairBit := by
  funext x
  norm_num [uniform, Source.ofMass, InformationAndCoding.uniformMass, InformationAndCoding.fairBit]

theorem fair_output (q : FlipRate) : output (uniform Bool) q = uniform Bool := by
  apply Source.ext
  change InformationAndCoding.secondMarginal (InformationAndCoding.bscJoint (uniform Bool).mass _) =
    (uniform Bool).mass
  rw [uniform_bool_mass, InformationAndCoding.secondMarginal_fair_bscJoint]

noncomputable def posteriorMass (p : Source Bool) (q : FlipRate) :=
  InformationAndCoding.posteriorMass (joint p q).mass

/-- Expected entropy of the input posterior, with zero weight on null outputs. -/
noncomputable def conditionalEntropy (p : Source Bool) (q : FlipRate) : ℝ :=
  InformationAndCoding.posteriorEntropy (joint p q).mass

theorem conditionalEntropy_eq_kernel (p : Source Bool) (q : FlipRate) :
    conditionalEntropy p q =
      InformationAndCoding.conditionalEntropy (InformationAndCoding.bscJoint p.mass q.prob) :=
  InformationAndCoding.posteriorEntropy_eq_conditionalEntropy (joint p q).isProbabilityOn

theorem fair_posterior (q : FlipRate) (x y : Bool) :
    posteriorMass (uniform Bool) q x y = transition q x y := by
  change InformationAndCoding.posteriorMass (InformationAndCoding.bscJoint (uniform Bool).mass _) x y = _
  rw [uniform_bool_mass]
  exact InformationAndCoding.posterior_fair_bscJoint _ _ _

noncomputable def noiseEntropy (q : FlipRate) : ℝ := InformationAndCoding.binaryEntropy q.prob

theorem fair_conditional (q : FlipRate) :
    conditionalEntropy (uniform Bool) q = noiseEntropy q := by
  rw [conditionalEntropy_eq_kernel, uniform_bool_mass]
  exact InformationAndCoding.conditionalEntropy_fair_bscJoint _

noncomputable def mutualInformation (p : Source Bool) (q : FlipRate) : ℝ :=
  InformationAndCoding.mutualInformation (InformationAndCoding.bscJoint p.mass q.prob)

theorem binary_information_from_table (p : Source Bool) (q : FlipRate) :
    mutualInformation p q = tableInformation (fun x y => (joint p q).mass (x, y)) := rfl

/-- With a normalized joint law, zero information is exactly pointwise independence,
including when a marginal vanishes. -/
theorem tableInformation_eq_zero_iff {α β : Type*} [Fintype α] [Fintype β]
    (p : Source (α × β)) :
    tableInformation (fun x y => p.mass (x, y)) = 0 ↔
      ∀ z, p.mass z = InformationAndCoding.firstMarginal p.mass z.1 *
        InformationAndCoding.secondMarginal p.mass z.2 :=
  InformationAndCoding.mutualInformation_eq_zero_iff p.isProbabilityOn

theorem joint_entropy (p : Source Bool) (q : FlipRate) :
    entropy (joint p q) = entropy p + noiseEntropy q :=
  InformationAndCoding.entropy_bscJoint p.isProbabilityOn q.prob

/-- Conditioning the received bit on the sent bit gives the noise entropy
for every prior. Swapping the coordinates makes this direction explicit. -/
theorem received_entropy_given_input (p : Source Bool) (q : FlipRate) :
    InformationAndCoding.conditionalEntropy ((joint p q).mass ∘ Prod.swap) = noiseEntropy q := by
  have swap := InformationAndCoding.entropy_relabel (Equiv.prodComm Bool Bool) (joint p q).mass
  change InformationAndCoding.entropy Finset.univ ((joint p q).mass ∘ Prod.swap) =
    entropy (joint p q) at swap
  rw [InformationAndCoding.conditionalEntropy, swap, joint_entropy]
  change _ - InformationAndCoding.entropy Finset.univ
    (InformationAndCoding.firstMarginal (InformationAndCoding.bscJoint p.mass q.prob)) = _
  rw [InformationAndCoding.firstMarginal_bscJoint]
  change entropy p + noiseEntropy q - entropy p = _
  ring

/-- The reverse chain rule, including output symbols with probability zero. -/
theorem posterior_chain_rule (p : Source Bool) (q : FlipRate) :
    entropy (joint p q) = entropy (output p q) + conditionalEntropy p q := by
  rw [conditionalEntropy_eq_kernel]
  change _ = _ + (entropy (joint p q) - entropy (output p q))
  ring

theorem information_eq_input_sub_conditional (p : Source Bool) (q : FlipRate) :
    mutualInformation p q = entropy p - conditionalEntropy p q := by
  rw [conditionalEntropy_eq_kernel, mutualInformation, InformationAndCoding.mutualInformation,
    InformationAndCoding.firstMarginal_bscJoint]
  rfl

theorem information_eq_output_sub_noise (p : Source Bool) (q : FlipRate) :
    mutualInformation p q = entropy (output p q) - noiseEntropy q :=
  InformationAndCoding.mutualInformation_bscJoint p.isProbabilityOn q.prob

theorem fair_information (q : FlipRate) :
    mutualInformation (uniform Bool) q = 1 - conditionalEntropy (uniform Bool) q := by
  rw [information_eq_input_sub_conditional, fair_bit_entropy]

/-- The single-use maximum over all input laws with the same channel rows. -/
theorem channel_capacity (q : FlipRate) :
    IsGreatest (Set.range (fun p => mutualInformation p q)) (1 - noiseEntropy q) := by
  obtain ⟨⟨mass, hp, attains⟩, bound⟩ := InformationAndCoding.bsc_capacity q.mem_unit
  refine ⟨⟨Source.ofMass mass hp, attains⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact bound ⟨p.mass, p.isProbabilityOn, rfl⟩

noncomputable def quarterFlip : FlipRate := ⟨1 / 4, by norm_num, by norm_num⟩

theorem quarter_conditional_exact :
    conditionalEntropy (uniform Bool) quarterFlip =
      -(3 / 4) * Real.logb 2 (3 / 4) - (1 / 4) * Real.logb 2 (1 / 4) := by
  rw [fair_conditional, noiseEntropy, InformationAndCoding.binaryEntropy_eq]
  norm_num [quarterFlip, InformationAndCoding.entropyTerm_eq]
  ring

theorem quarter_conditional_bounds :
    0.8112775 < conditionalEntropy (uniform Bool) quarterFlip ∧
      conditionalEntropy (uniform Bool) quarterFlip < 0.8112782 := by
  rw [fair_conditional]
  exact InformationAndCoding.binaryEntropy_quarter_bounds_sharp

theorem quarter_information_bounds :
    0.1887218 < mutualInformation (uniform Bool) quarterFlip ∧
      mutualInformation (uniform Bool) quarterFlip < 0.1887225 := by
  rw [mutualInformation, uniform_bool_mass]
  exact InformationAndCoding.quarter_flip_information_bounds_sharp

theorem quarter_capacity_bounds {c : ℝ}
    (hc : IsGreatest (Set.range (fun p => mutualInformation p quarterFlip)) c) :
    0.1887218 < c ∧ c < 0.1887225 := by
  rw [hc.unique (channel_capacity quarterFlip), ← fair_conditional, ← fair_information]
  exact quarter_information_bounds

/-- Both printed values are strictly within half a unit of the last printed decimal. -/
theorem quarter_rounding :
    |conditionalEntropy (uniform Bool) quarterFlip - 0.811| < 0.0005 ∧
      |mutualInformation (uniform Bool) quarterFlip - 0.189| < 0.0005 := by
  obtain ⟨h₁, h₂⟩ := quarter_conditional_bounds
  obtain ⟨h₃, h₄⟩ := quarter_information_bounds
  constructor <;> apply abs_lt.mpr <;> constructor <;> linarith

/-- A fair bit with one-sided errors. A zero is transmitted faithfully and
a one is equally likely to arrive as either symbol. -/
noncomputable def oneSidedJoint : Source (Bool × Bool) where
  mass z := if z.1 then 1 / 4 else if z.2 then 0 else 1 / 2
  nonneg z := by obtain ⟨x, y⟩ := z; cases x <;> cases y <;> norm_num
  total := by norm_num [Fintype.sum_prod_type]

/-- Keeping the same prior and overall flip frequency while dropping independence
changes the mutual information. The marginal error count alone is insufficient. -/
theorem marginal_flip_rate_is_insufficient :
    (∀ x, ∑ y, oneSidedJoint.mass (x, y) = 1 / 2) ∧
    oneSidedJoint.mass (true, false) + oneSidedJoint.mass (false, true) = 1 / 4 ∧
    mutualInformation (uniform Bool) quarterFlip <
      tableInformation (fun x y => oneSidedJoint.mass (x, y)) := by
  refine ⟨fun x => ?_, by norm_num [oneSidedJoint], ?_⟩
  · cases x <;> norm_num [oneSidedJoint]
  · have half : bitTerm (1 / 2) = 1 / 2 := by
      norm_num [bitTerm, InformationAndCoding.entropyTerm_eq, Real.logb_div, Real.logb_self_eq_one]
    have quarter : bitTerm (1 / 4) = 1 / 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      simp [bitTerm, InformationAndCoding.entropyTerm_eq, Real.logb_pow, Real.logb_self_eq_one]
      norm_num
    have info : tableInformation (fun x y => oneSidedJoint.mass (x, y)) =
        conditionalEntropy (uniform Bool) quarterFlip - 1 / 2 := by
      rw [fair_conditional]
      rw [tableInformation_formula, noiseEntropy, InformationAndCoding.binaryEntropy_eq]
      change _ = bitTerm (1 / 4) + bitTerm (1 - 1 / 4) - 1 / 2
      norm_num [oneSidedJoint, half, quarter, show bitTerm 0 = 0 by
        simp [bitTerm, InformationAndCoding.entropyTerm_eq]]
      ring
    have lower := quarter_conditional_bounds.1
    rw [info, fair_information]
    linarith

/-- With a biased input, a particular received bit can increase uncertainty.
The entropy reduction in mutual information averages over received symbols. -/
theorem a_posterior_can_have_more_entropy :
    ∃ p : Source Bool, (output p quarterFlip).mass true = 3 / 8 ∧
      (∀ x, posteriorMass p quarterFlip x true = (uniform Bool).mass x) ∧
      entropy p < entropy (uniform Bool) := by
  let p : Source Bool := {
    mass := fun x => if x then 1 / 4 else 3 / 4
    nonneg := fun x => by cases x <;> norm_num
    total := by norm_num }
  have hout : (output p quarterFlip).mass true = 3 / 8 := by
    norm_num [p, output, joint, Source.ofMass, InformationAndCoding.secondMarginal,
      InformationAndCoding.bscJoint, InformationAndCoding.channelJoint, InformationAndCoding.bscRow, quarterFlip]
  refine ⟨p, hout, ?_, ?_⟩
  · intro x
    change (joint p quarterFlip).mass (x, true) / (output p quarterFlip).mass true = _
    rw [hout]
    cases x <;> norm_num [p, joint, Source.ofMass, quarterFlip, uniform_bool_mass,
      InformationAndCoding.bscJoint, InformationAndCoding.channelJoint, InformationAndCoding.bscRow,
      InformationAndCoding.fairBit]
  · have hp : entropy p = conditionalEntropy (uniform Bool) quarterFlip := by
      rw [fair_conditional]
      rw [entropy, InformationAndCoding.entropy_bool_eq p.total]
      rfl
    rw [hp, fair_bit_entropy]
    linarith [quarter_conditional_bounds.2]

theorem noiseless_information :
    mutualInformation (uniform Bool) ⟨0, by norm_num, by norm_num⟩ = 1 := by
  rw [fair_information, fair_conditional]
  norm_num [noiseEntropy, InformationAndCoding.binaryEntropy]

theorem fair_noise_information :
    mutualInformation (uniform Bool) ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := by
  rw [fair_information, fair_conditional]
  rw [noiseEntropy, InformationAndCoding.binaryEntropy_half, sub_self]

/-- Deterministically inverting every bit is also perfectly informative. -/
theorem inverted_information :
    mutualInformation (uniform Bool) ⟨1, by norm_num, by norm_num⟩ = 1 := by
  rw [fair_information, fair_conditional]
  norm_num [noiseEntropy, InformationAndCoding.binaryEntropy]

/-- A fair external bit supplies X. The two arguments of a response are that
external bit and the supplied X. Under observation they coincide. An intervention
can replace X while leaving the external bit alone. -/
theorem common_cause_and_direct_copy :
    ∃ direct common : Bool → Bool → Bool,
      (∀ u, direct u u = common u u) ∧
      (∀ x y : Bool, (∑ u : Bool, if (u, direct u u) = (x, y) then (1 / 2 : ℝ) else 0) =
        (joint (uniform Bool) ⟨0, by norm_num, by norm_num⟩).mass (x, y)) ∧
      (∑ u : Bool, if direct u false then (1 / 2 : ℝ) else 0) = 0 ∧
      (∑ u : Bool, if common u false then (1 / 2 : ℝ) else 0) = 1 / 2 := by
  refine ⟨fun _ x => x, fun u _ => u, fun _ => rfl, ?_, by simp, by simp⟩
  intro x y
  cases x <;> cases y <;> norm_num [joint, Source.ofMass, uniform_bool_mass,
    InformationAndCoding.bscJoint, InformationAndCoding.channelJoint, InformationAndCoding.bscRow,
    InformationAndCoding.fairBit]

/-! ## What a representation preserves -/

/-- Agreement on an observation class determines a target exactly when the
target is constant on each class. A readout is needed only on attainable data. -/
theorem readout_exists_iff {World Data Answer : Type*} (observe : World → Data)
    (target : World → Answer) :
    (∃ readout : Set.range observe → Answer,
      ∀ w, readout ⟨observe w, w, rfl⟩ = target w) ↔
    ∀ a b, observe a = observe b → target a = target b := by
  exact InformationAndCoding.readout_exists_iff observe target

theorem exact_reading_can_leave_interior_open :
    ∃ a b : Bool × Bool, a.1 = b.1 ∧ a.2 ≠ b.2 := by
  exact ⟨(true, true), (true, false), rfl, by decide⟩

/-- An initial observation cannot distinguish two different constant cooling rates. -/
theorem agreement_at_initial_time_is_insufficient :
    excess 1 1 0 = excess 1 2 0 ∧ excess 1 2 1 < excess 1 1 1 := by
  simp [excess, DynamicalSystemsAndControl.decay]

structure ShannonEntropy where
  bits : ℝ
  nonneg : 0 ≤ bits

noncomputable def shannon {α : Type*} [Fintype α] (p : Source α) : ShannonEntropy :=
  ⟨entropy p, entropy_nonneg p⟩

structure DescriptionLength where
  bits : ℕ
  deriving DecidableEq

abbrev Describable {α : Type*} (haltsWith : List Bool → α → Prop) (a : α) : Prop :=
  ∃ n, ∃ code : List Bool, code.length = n ∧ haltsWith code a

/-- Programs are binary strings. The machine relation specifies halting with output. -/
noncomputable def shortestDescription {α : Type*} (haltsWith : List Bool → α → Prop)
    (a : α) (describable : Describable haltsWith a) :
    DescriptionLength := by
  classical
  exact ⟨Nat.find describable⟩

theorem shortest_le_working_program {α : Type*} (haltsWith : List Bool → α → Prop)
    {a : α} {code : List Bool} (works : haltsWith code a) :
    (shortestDescription haltsWith a ⟨_, code, rfl, works⟩).bits ≤ code.length := by
  classical
  exact Nat.find_min' _ ⟨code, rfl, works⟩

/-- On a machine that implements this decoder with a fixed header, a successful
payload bounds the description length after charging the header once. -/
theorem shortest_le_payload_add_decoder {α : Type*} {machine : List Bool → α → Prop}
    (header : List Bool) (decode : List Bool → Option α)
    (implements : ∀ p a, decode p = some a → machine (header ++ p) a)
    {payload : List Bool} {a : α} (works : decode payload = some a) (h : Describable machine a) :
    (shortestDescription machine a h).bits ≤ payload.length + header.length := by
  simpa only [List.length_append, Nat.add_comm] using
    shortest_le_working_program machine (implements payload a works)

theorem shortest_is_attained {α : Type*} {machine : List Bool → α → Prop} {a : α}
    (h : Describable machine a) :
    ∃ p, p.length = (shortestDescription machine a h).bits ∧ machine p a := by
  classical
  exact Nat.find_spec h

/-- A second presentation of the same machine requires a fixed header on each program. -/
def prefixedMachine {α : Type*} (header : List Bool) (machine : List Bool → α → Prop)
    (tape : List Bool) (a : α) : Prop :=
  ∃ p, tape = header ++ p ∧ machine p a

theorem prefixed_describable {α : Type*} (header : List Bool) {machine : List Bool → α → Prop}
    {a : α} (h : Describable machine a) : Describable (prefixedMachine header machine) a := by
  obtain ⟨_, p, _, hp⟩ := h
  exact ⟨_, header ++ p, rfl, p, rfl, hp⟩

/-- The output is unchanged and its exact shortest program grows by the header length.
This also applies when the original language is universal. -/
theorem prefixed_description_length {α : Type*} (header : List Bool)
    {machine : List Bool → α → Prop} {a : α} (h : Describable machine a) :
    (shortestDescription _ a (prefixed_describable header h)).bits =
      header.length + (shortestDescription machine a h).bits := by
  apply le_antisymm
  · obtain ⟨p, hlen, hp⟩ := shortest_is_attained h
    have works : prefixedMachine header machine (header ++ p) a := ⟨p, rfl, hp⟩
    simpa only [List.length_append, hlen] using shortest_le_working_program _ works
  · obtain ⟨_, hlen, p, rfl, hp⟩ := shortest_is_attained (prefixed_describable header h)
    rw [← hlen, List.length_append]
    exact Nat.add_le_add_left (shortest_le_working_program _ hp) _

/-- A nonnegative energy value in joules. Physical conclusions require a balance law. -/
structure ResetCost where
  joules : ℝ
  nonneg : 0 ≤ joules

/-- The single-bit thermal benchmark follows once a physical model supplies
the memory entropy change and a bath entropy balance at positive temperature. -/
theorem reset_heat_lower_bound (cost : ResetCost) (deltaS boltzmann temperature : ℝ)
    (hTemperature : 0 < temperature) (hMemory : deltaS = -boltzmann * Real.log 2)
    (hBalance : 0 ≤ deltaS + cost.joules / temperature) :
    boltzmann * temperature * Real.log 2 ≤ cost.joules := by
  rw [hMemory] at hBalance
  have h : boltzmann * Real.log 2 ≤ cost.joules / temperature := by linarith
  simpa [mul_right_comm] using (le_div_iff₀ hTemperature).mp h

inductive SemanticReference where
  | inlet
  | outlet
  deriving DecidableEq

structure Meaning where
  valve : SemanticReference
  reportsOpen : Bool
  deriving DecidableEq

inductive TruthValue where
  | holds
  | fails
  deriving DecidableEq

def truthIn (world : SemanticReference → Bool) (m : Meaning) : TruthValue :=
  if world m.valve = m.reportsOpen then .holds else .fails

/-- A context supplies the referent of a correctly decoded status bit. -/
structure ValveCode where
  source : Source Bool
  interpret : Bool → Meaning

def ValveCode.denotation (c : ValveCode) (b : Bool) : Set (SemanticReference → Bool) :=
  {w | w (c.interpret b).valve = (c.interpret b).reportsOpen}

theorem valve_truth_iff (c : ValveCode) (w : SemanticReference → Bool) (b : Bool) :
    truthIn w (c.interpret b) = .holds ↔
      DDF.Reality.TruthEncounterAndEpistemicLight.ObjectiveTruth w (c.denotation b) := by
  simp [truthIn, ValveCode.denotation, DDF.Reality.TruthEncounterAndEpistemicLight.ObjectiveTruth]

open CategoryTheory DDF.Reality.LayeredCategories

def ValveCode.language (c : ValveCode) : InterpretedLanguage (SemanticReference → Bool) :=
  ⟨alternatingSignals, fun w b => w ∈ c.denotation b⟩

/-- A change of token coordinates lifts to a semantic isomorphism between valve codes
exactly when it preserves the set of physical worlds in which each token holds. -/
theorem valve_syntax_iso_lifts_iff (a b : ValveCode) (e : alternatingSignals ≅ alternatingSignals) :
    (∃ f : a.language ≅ b.language, (meaningToSyntax _).mapIso f = e) ↔
      ∀ t, b.denotation (e.hom t) = a.denotation t := by
  refine ((semanticLayer (SemanticReference → Bool)).lift_iso_iff
    (X := a.language) (Y := b.language) e).trans ?_
  constructor
  · intro h t
    exact Set.ext (fun w => h.1 w t)
  · intro h
    refine ⟨fun w t => Set.ext_iff.mp (h t) w, fun w t => ?_⟩
    have back := congrArg (fun f : alternatingSignals ⟶ alternatingSignals => f t) e.inv_hom_id
    change e.hom (e.inv t) = t at back
    change w ∈ a.denotation (e.inv t) ↔ w ∈ b.denotation t
    rw [← h (e.inv t), back]

/-- The carrier distribution, observed bit, and physical world are shared. -/
theorem same_entropy_different_reference_and_truth :
    ∃ (a b : ValveCode) (w : SemanticReference → Bool),
      a.source = b.source ∧ 0 < a.source.mass true ∧
      shannon a.source = shannon b.source ∧ (shannon a.source).bits = 1 ∧
      (a.interpret true).valve ≠ (b.interpret true).valve ∧
      a.interpret true ≠ b.interpret true ∧
      truthIn w (a.interpret true) = .holds ∧ truthIn w (b.interpret true) = .fails := by
  refine ⟨⟨uniform Bool, fun bit => ⟨.inlet, bit⟩⟩,
    ⟨uniform Bool, fun bit => ⟨.outlet, bit⟩⟩, (· == .inlet),
    rfl, by change 0 < (uniform Bool).mass true; rw [uniform_bool_mass]; norm_num [InformationAndCoding.fairBit],
    rfl, fair_bit_entropy, by decide, by decide, rfl, rfl⟩

/-- Changing the valve state can reverse truth while preserving the message and its meaning. -/
theorem fixed_meaning_different_truth :
    ∃ (m : Meaning) (w v : SemanticReference → Bool),
      truthIn w m = .holds ∧ truthIn v m = .fails :=
  ⟨⟨.inlet, true⟩, fun _ => true, fun _ => false, rfl, rfl⟩

/-- A logical reset with a freely assigned cost. The specification places no
constraint on this label beyond nonnegativity. -/
structure ResetDevice where
  reset : Bool → Bool
  resetsToFalse : ∀ b, reset b = false
  cost : ResetCost

/-- Logical independence: every nonnegative cost label fits the very same
reset operation. No implementation or measurement enters this witness. -/
theorem reset_cost_unconstrained (c : ResetCost) :
    ∃ d : ResetDevice, d.reset = (fun _ => false) ∧ d.cost = c :=
  ⟨⟨fun _ => false, fun _ => rfl, c⟩, rfl, rfl⟩

/-- Two distinct assignments allowed by the logical reset specification. -/
theorem same_reset_different_cost :
    ∃ a b : ResetDevice, a.reset = b.reset ∧ a.cost.joules < b.cost.joules := by
  obtain ⟨a, ha, ca⟩ := reset_cost_unconstrained ⟨1, by norm_num⟩
  obtain ⟨b, hb, cb⟩ := reset_cost_unconstrained ⟨2, by norm_num⟩
  exact ⟨a, b, ha.trans hb.symm, by rw [ca, cb]; norm_num⟩

/-- An injective binary encoder cannot send every length-n word to a shorter word,
even if the decoder knows n and each output length. -/
theorem cannot_shorten_every_word (n : ℕ) (encode : (Fin n → Bool) →
    (Σ k : Fin n, Fin k.val → Bool)) : ¬ Function.Injective encode := by
  intro hinj
  have size := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_sigma] at size
  have count (m : ℕ) : (∑ k : Fin m, 2 ^ k.val) + 1 = 2 ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc, pow_succ]
      omega
  have := count n
  omega

def majority (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

theorem repetition_code (b : Bool) :
    majority b b b = b ∧ majority (!b) b b = b ∧ majority b (!b) b = b ∧
    majority b b (!b) = b ∧ majority (!b) (!b) b ≠ b := by
  cases b <;> decide

theorem stationary_source_can_send_false_report :
    ∃ (c : ValveCode) (w : SemanticReference → Bool) (b : Bool),
      (shannon c.source).bits = 0 ∧ c.source.mass b = 1 ∧
      transition ⟨0, by norm_num, by norm_num⟩ b b = 1 ∧
      truthIn w (c.interpret b) = .fails := by
  refine ⟨⟨pointSource true, fun bit => ⟨.inlet, bit⟩⟩, fun _ => false, true,
    fixed_symbol_entropy true, by simp [pointSource, Source.ofMass],
    by simp [transition, InformationAndCoding.bscRow], rfl⟩

theorem byte_example : (0b01000001 : ℕ) = 65 ∧ 'A'.toNat = 65 ∧ 'B'.toNat = 66 := by
  decide

end DDF.MathematicsAndInformation
