import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.QuarterBound
import Mathlib.Combinatorics.Hall.Finite
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.AmbientCaps
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.DeckGraphs.LongPathScore

/-! The asymptotic four-set forcing threshold, with all finite source
and common-satellite certificates supplied. -/

namespace FCProjection

open Filter
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.TripleConcentration

/-- A semantic statement about actual deficient extensions. The same
choice of ranks and retained triples controls the tie and deficit terms. -/
theorem nonfc_stability {n : ℕ} (G : Family (Fin n)) (hu : FourUniform G)
    (extn : HasDeficientExtension G) :
    ∃ (l : Fin n → ℕ) (C : Fin n → Family (Fin n)),
      (∀ x, C x ⊆ orderedFiber G (heavy G 11289599) l x) ∧
      (∀ x, 2*(C x).card ≤ (earlier l x).card) ∧
      4*G.card+n+tiedPairs l+2*(∑ x, deficit l C x) ≤ n^2+4*finiteError n := by
  have nf := (poonen_nonFC_iff_strict_separator G).2
    ((deficient_extension_iff_strict_separator G).1 extn)
  exact stability_of_caps G hu nf DeckGraphs.longPathScore (FCPositive.Ambient.caps G nf)

/-- A tail estimate for the number of destinations with a given shortfall. -/
theorem deficit_tail {n : ℕ} (l : Fin n → ℕ) (C : Fin n → Family (Fin n)) (d : ℕ) :
    (Finset.univ.filter (fun x => d ≤ deficit l C x)).card*d ≤ ∑ x, deficit l C x := by
  let S := Finset.univ.filter (fun x => d ≤ deficit l C x)
  calc
    _ = ∑ _x ∈ S, d := by simp [S]
    _ ≤ ∑ x ∈ S, deficit l C x := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem fcFour_finite {n : ℕ} :
    4*fcFour n+n ≤ n^2+4*finiteError n+4 := by
  have hn : n ≤ n^2 := Nat.le_self_pow (by decide) n
  have h : 4*fcFour n ≤ (n^2+4*finiteError n-n)+4 := by
    apply FCAsym.fcFour_scaled_of_nonfc
    intro G hu nf
    obtain ⟨_,_,_,_,eq⟩ := stability_of_caps G hu nf DeckGraphs.longPathScore
      (FCPositive.Ambient.caps G nf)
    omega
  omega

theorem nonfc_quarter {n : ℕ} (G : Family (Fin n)) (hu : FourUniform G)
    (nf : PoonenNonFC G) :
    4*G.card+n ≤ n^2+4*finiteError n :=
  nonfc_quarter_of_caps G hu nf DeckGraphs.longPathScore (FCPositive.Ambient.caps G nf)

/-- Two-sided, finite linear error with the actual forcing threshold. -/
theorem fcFour_linear_error (n : ℕ) (hn : 0 < n) :
    |4*(fcFour n : ℤ) - (n : ℤ)^2| ≤ (4*(perPoint : ℤ)+4)*n := by
  have lo := FCAsym.fcFour_lower n
  have hi := fcFour_finite (n := n)
  unfold finiteError perPoint at hi
  unfold perPoint
  have eq : ((n^2 : ℕ) : ℤ) = (n : ℤ)^2 := by simp
  rw [abs_le]
  constructor <;> push_cast <;> omega

theorem fcFour_tendsto_quarter :
    Tendsto (fun n : ℕ => (fcFour n : ℝ)/(n : ℝ)^2) atTop (nhds ((1 : ℝ)/4)) :=
  fcFour_quarter_of_caps DeckGraphs.longPathScore (fun G nf => FCPositive.Ambient.caps G nf)


open Finset

/-- A block is counted when its last point enters a decreasing weight order. -/
def lastCount {n : ℕ} (G : Family (Fin n)) (w : Fin n → ℕ) (x : Fin n) : ℕ :=
  (G.filter fun g => x ∈ g ∧ g.erase x ⊆ earlier w x).card

private theorem lastCount_total {n : ℕ} (G : Family (Fin n)) (w : Fin n → ℕ) :
    (∑ x, lastCount G w x) ≤ G.card := by
  let R := fun (x : Fin n) (g : Finset (Fin n)) => x ∈ g ∧ g.erase x ⊆ earlier w x
  have cap (g : Finset (Fin n)) : (univ.filter fun x => R x g).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨mx,sx⟩ := (mem_filter.mp hx).2
    obtain ⟨my,sy⟩ := (mem_filter.mp hy).2
    by_contra h
    exact lt_asymm (mem_filter.mp (sx (mem_erase.mpr ⟨Ne.symm h,my⟩))).2
      (mem_filter.mp (sy (mem_erase.mpr ⟨h,mx⟩))).2
  calc
    _ = ∑ g ∈ G, (univ.filter fun x => R x g).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ ≤ ∑ _g ∈ G, 1 := sum_le_sum fun g _ => cap g
    _ = G.card := by simp

private theorem refinement {n : ℕ} (l : Fin n → ℕ) :
    ∃ w : Fin n → ℕ, Function.Injective w ∧ ∀ x, earlier l x ⊆ earlier w x := by
  let w := fun x : Fin n => l x * n + x.val
  have inc (x y : Fin n) (h : l x < l y) : w x < w y := by
    have a := Nat.mul_le_mul_right n (show l x + 1 ≤ l y by omega)
    rw [Nat.add_mul,one_mul] at a
    unfold w
    omega
  refine ⟨w,?_,fun x _ h => mem_filter.mpr ⟨mem_univ _,inc x _ (mem_filter.mp h).2⟩⟩
  intro x y eq
  rcases lt_trichotomy (l x) (l y) with h|h|h
  · exact ((inc _ _ h).ne eq).elim
  · unfold w at eq
    rw [h] at eq
    exact Fin.ext (Nat.add_left_cancel eq)
  · exact ((inc _ _ h).ne eq.symm).elim

/-- One decreasing order gives both the total absolute error and the two
directional bounds for every subset of destinations simultaneously. -/
theorem fcFour_subset_profile {n : ℕ} (G : Family (Fin n)) (hu : FourUniform G)
    (extn : HasDeficientExtension G) :
    ∃ w : Fin n → ℕ, Function.Injective w ∧
      2*(∑ x, Nat.dist (2*lastCount G w x) (earlier w x).card) + 4*G.card + n
        ≤ n^2 + 8*finiteError n ∧
      ∀ S : Finset (Fin n),
        2 * (∑ x ∈ S, lastCount G w x) ≤ (∑ x ∈ S, (earlier w x).card) + 2 * finiteError n ∧
        2 * (∑ x ∈ S, (earlier w x).card) + 4 * G.card + n ≤
          4 * (∑ x ∈ S, lastCount G w x) + n^2 + 4 * finiteError n := by
  obtain ⟨l,C,sub,half,total⟩ := nonfc_stability G hu extn
  obtain ⟨w,inj,inc⟩ := refinement l
  have count (x : Fin n) : (C x).card ≤ lastCount G w x := by
    unfold lastCount
    apply card_le_card_of_injOn (fun T => insert x T)
    · intro T h
      obtain ⟨hs,he⟩ := (mem_filter.mp (sub x h)).2
      obtain ⟨out,bl⟩ := (mem_filter.mp hs).2
      apply mem_filter.mpr
      rw [erase_insert out]
      exact ⟨bl,mem_insert_self _ _,he.trans (inc x)⟩
    · intro T ht U hU eq
      have a := (mem_filter.mp (mem_filter.mp (sub x ht)).2.1).2.1
      have b := (mem_filter.mp (mem_filter.mp (sub x hU)).2.1).2.1
      simpa only [erase_insert a,erase_insert b] using congrArg (fun S => S.erase x) eq
  have capacity (x : Fin n) : 2 * (C x).card ≤ (earlier w x).card :=
    (half x).trans (card_le_card (inc x))
  have step (x : Fin n) :
      Nat.dist (2*lastCount G w x) (earlier w x).card + 4*(C x).card ≤
      2*lastCount G w x + (earlier w x).card := by
    have h := capacity x
    have := count x
    unfold Nat.dist
    omega
  have budget := sum_le_sum (s := univ) (fun x _ => step x)
  simp only [sum_add_distrib, ← mul_sum] at budget
  have eq : (∑ x, deficit l C x) + 2*(∑ x, (C x).card) = ∑ x, (earlier l x).card := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => Nat.sub_add_cancel (half x)
  have old := earlier_sum l
  have neww := earlier_sum w
  have raw := lastCount_total G w
  unfold tiedPairs at total
  have covered : G.card ≤ (∑ x, (C x).card) + finiteError n := by omega
  refine ⟨w, inj, by omega, ?_⟩
  intro S
  -- On S use one pointwise bound, and on its complement use the other.
  rw [← sum_add_sum_compl S] at covered neww raw
  constructor
  · have inside := sum_le_sum (s := S) fun x _ => capacity x
    have outside := sum_le_sum (s := Sᶜ) fun x _ => count x
    rw [← mul_sum] at inside
    omega
  · have inside := sum_le_sum (s := S) fun x _ => count x
    have outside := sum_le_sum (s := Sᶜ) fun x _ => capacity x
    rw [← mul_sum] at outside
    omega

/-- One ordering controls the entire sequence of induced prefix sizes.
The left sum is the absolute error in twice the number of blocks entering
at each point, relative to its zero-based position. -/
theorem last_point_profile {n : ℕ} (G : Family (Fin n)) (hu : FourUniform G)
    (extn : HasDeficientExtension G) :
    ∃ w : Fin n → ℕ, Function.Injective w ∧
      2*(∑ x, Nat.dist (2*lastCount G w x) (earlier w x).card) + 4*G.card + n
        ≤ n^2 + 8*finiteError n := by
  obtain ⟨w, inj, bound, _⟩ := fcFour_subset_profile G hu extn
  exact ⟨w, inj, bound⟩

open Finset in
/-- In a cleaned last-point family we can assign two actual points to
each triple, without reusing a point anywhere in that family. -/
theorem assign_two_points {α : Type} [Fintype α] [DecidableEq α]
    {A : Finset (Finset α)} (triples : ∀ T ∈ A, T.card = 3)
    (degree : ∀ x, FCAsym.deg A x ≤ 2)
    (absent : ∀ M ∈ sourceModels, ¬ M.Occurs A) :
    ∃ f : (↥A × Fin 2) → α, Function.Injective f ∧ ∀ z, f z ∈ z.1.val := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun z : ↥A × Fin 2 => z.1.val)).mp
  intro s
  let B := s.image (fun z => z.1.val)
  have sub : B ⊆ A := by
    intro T ht
    obtain ⟨z, _, rfl⟩ := mem_image.mp ht
    exact z.1.property
  have bound : s.card ≤ 2 * B.card := by
    have h : s.card ≤ (B ×ˢ (univ : Finset (Fin 2))).card := by
      apply card_le_card_of_injOn (fun z => (z.1.val, z.2))
      · intro z hz
        exact mem_product.mpr ⟨mem_image_of_mem _ hz, mem_univ _⟩
      · intro z _ w _ eq
        exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (congrArg (fun p : Finset α × Fin 2 => p.2) eq)
    simpa [card_product, Nat.mul_comm] using h
  apply bound.trans
  apply half_of_no_sources (fun T hT => triples T (sub hT))
  · intro T hT x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hT
    exact mem_biUnion.mpr ⟨z, hz, hx⟩
  · intro x
    apply le_trans _ (degree x)
    exact card_le_card (filter_subset_filter _ sub)
  · intro M hM occ
    exact absent M hM (M.occurs_mono sub occ)

/-- Sum of the integral capacities of the zero-based positions. -/
private theorem sum_half_positions (n : ℕ) :
    4 * (∑ j ∈ range n, j / 2) + n + 2 * (n / 2) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_sq, mul_one, one_pow]
    omega

/-- With ties broken, the earlier-set cardinalities are distinct positions below n. -/
private theorem integral_capacity {n : ℕ} (w : Fin n → ℕ) (inj : Function.Injective w)
    (C : Fin n → Family (Fin n)) (half : ∀ x, 2 * (C x).card ≤ (earlier w x).card) :
    (∑ x, (C x).card) ≤ ∑ j ∈ range n, j / 2 := by
  let pos := fun x => (earlier w x).card
  have rev {x y : Fin n} (h : w x < w y) : pos y < pos x := by
    apply card_lt_card
    have sub : earlier w y ⊆ earlier w x := fun z hz =>
      mem_filter.mpr ⟨mem_univ z, h.trans (mem_filter.mp hz).2⟩
    exact (ssubset_iff_of_subset sub).mpr ⟨y, mem_filter.mpr ⟨mem_univ _, h⟩, by simp [earlier]⟩
  have distinct : Function.Injective pos := by
    intro x y eq
    rcases lt_trichotomy (w x) (w y) with h | h | h
    · exact ((rev h).ne eq.symm).elim
    · exact inj h
    · exact ((rev h).ne eq).elim
  have within : univ.image pos ⊆ range n := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := mem_image.mp hj
    have sub : earlier w x ⊂ univ :=
      (ssubset_iff_of_subset (subset_univ _)).mpr ⟨x, mem_univ _, by simp [earlier]⟩
    simpa only [mem_range, pos, card_univ, Fintype.card_fin] using card_lt_card sub
  calc
    _ ≤ ∑ x, pos x / 2 := sum_le_sum fun x _ => by
      have h := half x
      unfold pos
      omega
    _ = ∑ j ∈ univ.image pos, j / 2 := by rw [sum_image distinct.injOn]
    _ ≤ _ := sum_le_sum_of_subset within

/-- At every odd position one earlier point is necessarily left unpaired. -/
theorem fcFour_parity {n : ℕ} :
    4 * fcFour n + n + 2 * (n / 2) ≤ n ^ 2 + 4 * finiteError n + 4 := by
  have bound : 4 * fcFour n ≤ 4 * ((∑ j ∈ range n, j / 2) + finiteError n) + 4 := by
    apply FCAsym.fcFour_scaled_of_nonfc
    intro G hu nf
    obtain ⟨l, C, _, half, total⟩ := stability_of_caps G hu nf DeckGraphs.longPathScore
      (FCPositive.Ambient.caps G nf)
    have retained : G.card ≤ (∑ x, (C x).card) + finiteError n := by
      have eq : (∑ x, deficit l C x) + 2 * (∑ x, (C x).card) = ∑ x, (earlier l x).card := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => Nat.sub_add_cancel (half x)
      have order := earlier_sum l
      unfold tiedPairs at total
      omega
    obtain ⟨w, inj, inc⟩ := refinement l
    have cap := integral_capacity w inj C fun x => (half x).trans (card_le_card (inc x))
    exact Nat.mul_le_mul_left 4 (retained.trans (Nat.add_le_add_right cap _))
  have eq := sum_half_positions n
  omega

end FCProjection
