import DDF.FrontierDiscovery.QuantifiedModalOntologyAndHigherOrderCollapse
import DDF.Reality.GroundingObservations
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

/-!
# When the modal classifier needs a joint term

The motivating question comes from the sparse infeasibility certificates
in https://github.com/openai/math/blob/main/lean/docs/380.md and DDF's
finite rational silhouette theorem. This proof uses only DDF and Mathlib.

R, E, S, D stand for rigidity, expansion, shrinkage and distinct accessibility.
At E = S = 1 the consistent points are exactly the two off-diagonal corners.
They have the same coordinate sums as the two inconsistent corners.
A threshold on separate scores cannot distinguish these two pairs.

Every quadratic score on the bits is A(R,E,S) + B(D,E,S) + k R D.
We allow arbitrary functions A and B, so the obstruction covers more than
quadratics. An exact classifier with larger scores for consistent profiles
forces k < 0. A single pair product R D suffices. The more specific question
about allowing a Godlike being with contingent creation has a linear test.
These results concern consistency and possibility in the stated DDF model.
-/

open DDF.FrontierDiscovery.QuantifiedModalOntologyAndHigherOrderCollapse

namespace DDF.Reality.SwitchSeparation

def bit (b : Bool) : ℤ := if b then 1 else 0

def score (s : Switches) : ℤ :=
  bit s.expands + bit s.shrinks + bit s.rigid + 3 * bit s.distinct -
    4 * bit s.rigid * bit s.distinct

theorem score_iff (s : Switches) : s.Consistent ↔ 2 < score s := by
  rw [s.consistent_iff]
  rcases s with ⟨r,e,u,d⟩
  cases r <;> cases e <;> cases u <;> cases d <;> decide

theorem contingent_iff (s : Switches) :
    s.Allows Model.GodlikeWithContingentCreation ↔
      bit s.rigid + bit s.expands < bit s.distinct := by
  rw [s.allows_mixed_iff]
  rcases s with ⟨r,e,u,d⟩
  cases r <;> cases e <;> cases u <;> cases d <;> decide

def joint (A B : Bool → Bool → Bool → ℝ) (k : ℝ) (s : Switches) : ℝ :=
  A s.rigid s.expands s.shrinks + B s.distinct s.expands s.shrinks +
    (if s.rigid && s.distinct then k else 0)

/-- The signed sum of the four corners cancels all separate terms. -/
theorem interaction_negative (A B : Bool → Bool → Bool → ℝ) (k t : ℝ)
    (h : ∀ s : Switches, s.Consistent ↔ t < joint A B k s) : k < 0 := by
  have rule (s : Switches) : s.Admissible ↔ t < joint A B k s :=
    s.consistent_iff.symm.trans (h s)
  have h01 := (rule ⟨false,true,true,true⟩).mp (by decide)
  have h10 := (rule ⟨true,true,true,false⟩).mp (by decide)
  have h00 := le_of_not_gt (mt (rule ⟨false,true,true,false⟩).mpr (by decide))
  have h11 := le_of_not_gt (mt (rule ⟨true,true,true,true⟩).mpr (by decide))
  simp [joint] at h01 h10 h00 h11
  linarith

theorem no_separate_score (A B : Bool → Bool → Bool → ℝ) (t : ℝ) :
    ¬ ∀ s : Switches, s.Consistent ↔
        t < A s.rigid s.expands s.shrinks + B s.distinct s.expands s.shrinks := by
  intro h
  exact (lt_irrefl (0 : ℝ)) (interaction_negative A B 0 t (by simpa [joint] using h))

/-- Dropping the single rigid consistent profile makes a linear test exact. -/
theorem only_one_miss (s : Switches) :
    (s.Consistent ↔ bit s.rigid < bit s.distinct) ↔ s ≠ ⟨true,true,true,false⟩ := by
  rw [s.consistent_iff]
  rcases s with ⟨r,e,u,d⟩
  cases r <;> cases e <;> cases u <;> cases d <;> decide

open GroundingObservations

/-- Coordinates in the order R, E, S, D. -/
def profile (u : Finset (Fin 4)) : Switches :=
  ⟨decide (0 ∈ u), decide (1 ∈ u), decide (2 ∈ u), decide (3 ∈ u)⟩

def consistentBit (u : Finset (Fin 4)) : ℤ :=
  if (profile u).Admissible then 1 else 0

def contingentBit (u : Finset (Fin 4)) : ℤ :=
  if (profile u).Admissible ∧ (profile u).expands = false then 1 else 0

theorem bit_semantics (u : Finset (Fin 4)) :
    (consistentBit u = 1 ↔ (profile u).Consistent) ∧
    (contingentBit u = 1 ↔ (profile u).Allows Model.GodlikeWithContingentCreation) := by
  simp [consistentBit, contingentBit, Switches.consistent_iff, Switches.allows_mixed_iff]

private theorem alt_consistent :
    alternating (fun u => (consistentBit u : ℝ)) = -1 := by
  have e : (∑ u : Finset (Fin 4), consistentBit u * (-1 : ℤ)^u.card) = -1 := by decide
  simpa [alternating, Int.cast_sum] using congrArg (fun z : ℤ => (z : ℝ)) e

private theorem alt_contingent :
    alternating (fun u => (contingentBit u : ℝ)) = 0 := by
  have e : (∑ u : Finset (Fin 4), contingentBit u * (-1 : ℤ)^u.card) = 0 := by decide
  simpa [alternating, Int.cast_sum] using congrArg (fun z : ℤ => (z : ℝ)) e

/-- Two laws agreeing on every triple of switches can differ by at most
one eighth in the mass of consistent profiles. Contingent possibility
has zero ambiguity at that observation level. -/
theorem matched_triples {p q : Finset (Fin 4) → ℝ}
    (hp : Law p) (hq : Law q) (h : Matches p q) :
    |mean (fun u => (consistentBit u : ℝ)) p - mean (fun u => (consistentBit u : ℝ)) q| ≤ 1/8 ∧
    mean (fun u => (contingentBit u : ℝ)) p = mean (fun u => (contingentBit u : ℝ)) q := by
  refine ⟨?_, (determined_iff _).mpr alt_contingent p q hp hq h⟩
  have b := mean_bound (fun u => (consistentBit u : ℝ)) hp hq h
  rw [alt_consistent] at b
  norm_num at b ⊢
  exact b

theorem matched_triples_sharp :
    ∃ p q : Finset (Fin 4) → ℝ, Law p ∧ Law q ∧ Matches p q ∧
      |mean (fun u => (consistentBit u : ℝ)) p - mean (fun u => (consistentBit u : ℝ)) q| = 1/8 := by
  refine ⟨parity 1, parity (-1), parity_extremes.1, parity_extremes.2, parity_matches, ?_⟩
  rw [mean_sharp, alt_consistent]
  norm_num

/-! ## Conditioning on consistency changes the identification problem -/

abbrev Cell := Finset (Fin 4)
abbrev Table := Cell → ℝ

noncomputable def consistentMass (p : Table) : ℝ := mean (fun u => (consistentBit u : ℝ)) p

noncomputable def contingentMass (p : Table) : ℝ := mean (fun u => (contingentBit u : ℝ)) p

/-- Used only with a positive mass of consistent profiles. -/
noncomputable def contingentShare (p : Table) : ℝ := contingentMass p / consistentMass p

theorem contingent_cells (p : Table) :
    contingentMass p = p {3} + p {2,3} := by
  have h : ∀ u : Cell, contingentBit u =
      (if u = {3} then 1 else 0) + (if u = {2,3} then 1 else 0) := by decide
  simp [contingentMass, mean, h, add_mul, Finset.sum_add_distrib]

theorem consistent_cells (p : Table) :
    consistentMass p = contingentMass p + p {1,3} + p {1,2,3} + p {0,1,2} := by
  have h : ∀ u : Cell, consistentBit u = contingentBit u + (if u = {1,3} then 1 else 0) +
      (if u = {1,2,3} then 1 else 0) + (if u = {0,1,2} then 1 else 0) := by decide
  simp [consistentMass, contingentMass, mean, h, add_mul, Finset.sum_add_distrib]

/-- The extra consistent cell {1,3} of even parity has to fund the whole
change in the denominator when the even cells lose weight. -/
theorem denominator_reserve {p q : Table} (hp : Law p) (hq : Law q) (h : Matches p q) :
    contingentMass p + (consistentMass q - consistentMass p) ≤ consistentMass p := by
  have d : consistentMass p - consistentMass q = -1 * (p ∅ - q ∅) := by
    rw [consistentMass, consistentMass, mean_difference _ h, alt_consistent]
  have cell := (matches_iff p q).mp h {1,3}
  rw [show ({1,3} : Cell).card = 2 by decide] at cell
  norm_num at cell
  linarith only [d, cell, consistent_cells p, hp.1 {1,2,3}, hp.1 {0,1,2}, hq.1 {1,3}]

private theorem share_algebra {x a b : ℝ}
    (hx : 0 ≤ x) (ha : 0 < a) (hab : a ≤ b) (cost : x + (b - a) ≤ a) :
    |x / a - x / b| ≤ 3 - 2 * Real.sqrt 2 := by
  have hb := ha.trans_le hab
  have hd : 0 ≤ b - a := sub_nonneg.mpr hab
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have k : 3 - 2 * Real.sqrt 2 = 1 / (3 + 2 * Real.sqrt 2) := by
    rw [eq_div_iff (by positivity)]
    nlinarith
  have lower : (x + (b - a)) * (x + 2 * (b - a)) ≤ a * b :=
    mul_le_mul cost (by linarith) (by positivity) ha.le
  have square := sq_nonneg (x - Real.sqrt 2 * (b - a))
  have identity := congrArg (fun t : ℝ => t * (b - a)^2) hs
  rw [k, abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left hx ha hab)),
      div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [lower, square, identity]

private theorem ordered_share_bound {p q : Table} (hp : Law p) (hq : Law q)
    (h : Matches p q) (pos : 0 < consistentMass p) (le : consistentMass p ≤ consistentMass q) :
    |contingentShare p - contingentShare q| ≤ 3 - 2 * Real.sqrt 2 := by
  have c : contingentMass p = contingentMass q := (matched_triples hp hq h).2
  rw [contingentShare, contingentShare, ← c]
  exact share_algebra (by rw [contingent_cells]; exact add_nonneg (hp.1 _) (hp.1 _))
    pos le (denominator_reserve hp hq h)

theorem contingent_share_bound {p q : Table} (hp : Law p) (hq : Law q)
    (h : Matches p q) (pp : 0 < consistentMass p) (pq : 0 < consistentMass q) :
    |contingentShare p - contingentShare q| ≤ 3 - 2 * Real.sqrt 2 := by
  rcases le_total (consistentMass p) (consistentMass q) with le | le
  · exact ordered_share_bound hp hq h pp le
  · rw [abs_sub_comm]
    exact ordered_share_bound hq hp (fun i S hi => (h i S hi).symm) pq le

/-- Start with eight units spread over one parity class. Give the same
extra weight to the contingent profile D in both tables and normalize. -/
noncomputable def boosted (p : Table) : Table :=
  fun u => (8 * p u + if u = {3} then Real.sqrt 2 - 1 else 0) / (7 + Real.sqrt 2)

private theorem boosted_law {p : Table} (hp : Law p) : Law (boosted p) := by
  constructor
  · intro u
    have pos : 0 ≤ Real.sqrt 2 - 1 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    apply div_nonneg _ (by positivity)
    exact add_nonneg (mul_nonneg (by norm_num) (hp.1 u)) (by split <;> simp_all)
  · unfold boosted
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, ← div_eq_mul_inv,
      div_eq_iff (by positivity : (7 : ℝ) + Real.sqrt 2 ≠ 0)]
    simp
    ring

private theorem boosted_matches {p q : Table} (h : Matches p q) :
    Matches (boosted p) (boosted q) := by
  intro i u hi
  unfold boosted
  rw [← add_div, ← add_div]
  congr 1
  linarith only [h i u hi]

private theorem boosted_masses (c : ℝ) :
    contingentMass (boosted (parity c)) = Real.sqrt 2 / (7 + Real.sqrt 2) ∧
    consistentMass (boosted (parity c)) = (Real.sqrt 2 + (3-c)/2) / (7 + Real.sqrt 2) := by
  rw [consistent_cells, contingent_cells]
  have h₁ : ({1,2,3} : Cell) ≠ {3} := by decide
  have h₂ : ({0,1,2} : Cell) ≠ {3} := by decide
  constructor <;> norm_num [boosted, parity, h₁, h₂] <;> ring

/-- The extremizers share a common atom. The two unmodified parity laws
already maximize the raw consistency gap but miss this larger conditional gap. -/
theorem contingent_share_sharp :
    ∃ p q : Table, Law p ∧ Law q ∧ Matches p q ∧
      0 < consistentMass p ∧ 0 < consistentMass q ∧
      |contingentShare p - contingentShare q| = 3 - 2 * Real.sqrt 2 := by
  refine ⟨boosted (parity 1), boosted (parity (-1)), boosted_law parity_extremes.1,
    boosted_law parity_extremes.2, boosted_matches parity_matches, ?_⟩
  simp only [contingentShare, (boosted_masses 1).1, (boosted_masses 1).2,
    (boosted_masses (-1)).1, (boosted_masses (-1)).2]
  norm_num
  refine ⟨by positivity, by positivity, ?_⟩
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hk : 0 ≤ 3 - 2 * Real.sqrt 2 := by nlinarith
  convert abs_of_nonneg hk using 2
  field_simp
  ring_nf
  nlinarith [congrArg (fun t : ℝ => t * Real.sqrt 2) hs]

/-! ## Which collections of marginal tables suffice? -/

/-- A panel records all joint answers on each requested set of switches.
Allow every score of the retained answers, including each cell indicator. -/
def SamePanel (masks : Set Cell) (p q : Table) : Prop :=
  ∀ m ∈ masks, ∀ f : Table,
    mean (fun u => f (u ∩ m)) p = mean (fun u => f (u ∩ m)) q

def Determines (masks : Set Cell) (target : Table → ℝ) : Prop :=
  ∀ p q, Law p → Law q → SamePanel masks p q → target p = target q

private def toggle (i : Fin 4) (u : Cell) : Cell :=
  if i ∈ u then u.erase i else insert i u

/-- Pairing each cell with its opposite on one omitted coordinate cancels
the discrepancy for every function of the observed answers. -/
private theorem mask_eq {m : Cell} {p q : Table} {i : Fin 4} (missing : i ∉ m)
    (edge : ∀ u, p u + p (toggle i u) = q u + q (toggle i u)) (f : Table) :
    mean (fun u => f (u ∩ m)) p = mean (fun u => f (u ∩ m)) q := by
  have inv : Function.Involutive (toggle i) := by
    intro u
    by_cases hi : i ∈ u <;> simp [toggle, hi]
  let swap : Cell ≃ Cell := ⟨toggle i, toggle i, inv, inv⟩
  have fixed (u : Cell) : toggle i u ∩ m = u ∩ m := by
    ext j
    by_cases hj : j = i
    · simp [hj, missing]
    · by_cases hi : i ∈ u <;> simp [toggle, hi, hj]
  let g (u : Cell) := f (u ∩ m) * p u - f (u ∩ m) * q u
  have eq : (∑ u, g u) = ∑ u, -g u := by
    refine (Equiv.sum_comp swap g).symm.trans (Finset.sum_congr rfl ?_)
    intro u _
    change g (toggle i u) = -g u
    unfold g
    rw [fixed]
    linarith only [congrArg (fun t => f (u ∩ m) * t) (edge u)]
  rw [Finset.sum_neg_distrib] at eq
  apply sub_eq_zero.mp
  unfold mean
  rw [← Finset.sum_sub_distrib]
  change ∑ u, g u = 0
  linarith

private theorem full_eq {masks : Set Cell} {p q : Table}
    (full : Finset.univ ∈ masks) (h : SamePanel masks p q) (f : Table) :
    mean f p = mean f q := by
  simpa using h _ full f

theorem proper_masks {masks : Set Cell} {p q : Table}
    (proper : Finset.univ ∉ masks) (h : Matches p q) : SamePanel masks p q := by
  intro m hm f
  obtain ⟨i, hi⟩ : ∃ i : Fin 4, i ∉ m := by
    by_contra! all
    exact proper ((Finset.eq_univ_of_forall all) ▸ hm)
  apply mask_eq hi _ f
  intro u
  by_cases e : i ∈ u
  · have eq := h i (u.erase i) (Finset.notMem_erase i u)
    rw [Finset.insert_erase e] at eq
    simp only [toggle, ite_eq_left e]
    linarith
  · simpa [toggle, e] using h i u e

theorem consistency_panel_iff (masks : Set Cell) :
    Determines masks consistentMass ↔ Finset.univ ∈ masks := by
  constructor
  · intro det
    by_contra proper
    obtain ⟨p,q,hp,hq,h,dist⟩ := matched_triples_sharp
    change |consistentMass p - consistentMass q| = _ at dist
    rw [det p q hp hq (proper_masks proper h)] at dist
    norm_num at dist
  · exact fun full _ _ _ _ h => full_eq full h _

theorem share_panel_iff (masks : Set Cell) :
    (∀ p q, Law p → Law q → SamePanel masks p q →
      0 < consistentMass p → 0 < consistentMass q → contingentShare p = contingentShare q) ↔
      Finset.univ ∈ masks := by
  constructor
  · intro det
    by_contra proper
    obtain ⟨p,q,hp,hq,h,pp,pq,dist⟩ := contingent_share_sharp
    rw [det p q hp hq (proper_masks proper h) pp pq, sub_self, abs_zero] at dist
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  · intro full p q _ _ h _ _
    exact congrArg₂ (· / ·) (full_eq full h _) (full_eq full h _)

/-- The three decisive coordinates for contingent possibility are R, E and D. -/
def red : Cell := {0,1,3}

/-- Even and odd trades on the face S = 0. -/
private def faceBit (b : Bool) (u : Cell) : ℤ :=
  if 2 ∉ u ∧ decide (u.card % 2 = 0) = b then 1 else 0

private noncomputable def face (b : Bool) : Table :=
  fun u => (faceBit b u : ℝ) * (1/4)

private theorem face_law (b : Bool) : Law (face b) := by
  constructor
  · intro u
    unfold face faceBit
    split <;> norm_num
  · have sum : (∑ u, faceBit b u) = 4 := by cases b <;> decide
    have realSum : (∑ u, (faceBit b u : ℝ)) = 4 := by exact_mod_cast sum
    unfold face
    rw [← Finset.sum_mul, realSum]
    norm_num

/-- Any family that never sees R, E and D together admits this same pair.
Both tables have just four occupied cells, all with shrinkage off. -/
theorem missed_red_gap {masks : Set Cell} (miss : ¬ ∃ m ∈ masks, red ⊆ m) :
    ∃ p q, Law p ∧ Law q ∧ SamePanel masks p q ∧
      |contingentMass p - contingentMass q| = 1/4 := by
  refine ⟨face true, face false, face_law _, face_law _, ?_, ?_⟩
  · have opposite : ∀ i ∈ red, ∀ u,
        faceBit true u + faceBit true (toggle i u) =
        faceBit false u + faceBit false (toggle i u) := by decide
    intro m hm f
    have notSub : ¬ red ⊆ m := fun sub => miss ⟨m, hm, sub⟩
    obtain ⟨i, hi, absent⟩ := Finset.not_subset.mp notSub
    apply mask_eq absent _ f
    intro u
    unfold face
    rw [← add_mul, ← add_mul, ← Int.cast_add, ← Int.cast_add, opposite i hi u]
  · rw [contingent_cells, contingent_cells]
    norm_num [face, faceBit]

theorem contingency_panel_iff (masks : Set Cell) :
    Determines masks contingentMass ↔ ∃ m ∈ masks, red ⊆ m := by
  constructor
  · intro det
    by_contra miss
    obtain ⟨p,q,hp,hq,h,dist⟩ := missed_red_gap miss
    rw [det p q hp hq h] at dist
    norm_num at dist
  · rintro ⟨m, hm, sub⟩ p q _ _ h
    have keep : ∀ v : Cell, red ⊆ v → ∀ u, contingentBit (u ∩ v) = contingentBit u := by
      decide
    simpa only [contingentMass, keep m sub] using h m hm (fun u => (contingentBit u : ℝ))

/-! ## A minimax estimate from three pairs -/

/-- Score a pair by its agreements with R = E = 0, D = 1. Two agreements
score two, one scores minus one, and no agreement scores zero. -/
def pairScore (i j : Fin 4) (u : Cell) : ℤ :=
  let a : ℤ := if (i ∈ u) ↔ (i = 3) then 1 else 0
  let b : ℤ := if (j ∈ u) ↔ (j = 3) then 1 else 0
  4 * a * b - a - b

noncomputable def pairMean (i j : Fin 4) (p : Table) : ℝ :=
  mean (fun u => (pairScore i j (u ∩ {i,j}) : ℝ)) p

noncomputable def estimate (p : Table) : ℝ :=
  (1 + pairMean 0 1 p + pairMean 0 3 p + pairMean 1 3 p) / 8

/-- Only the three indicated pair marginals are used by this estimator. -/
theorem estimate_eq {p q : Table} {masks : Set Cell} (h : SamePanel masks p q)
    (pairs : ∀ v ∈ ([{0,1},{0,3},{1,3}] : List Cell), ∃ m ∈ masks, v ⊆ m) :
    estimate p = estimate q := by
  have eq (i j : Fin 4) (sub : ∃ m ∈ masks, ({i,j} : Cell) ⊆ m) :
      pairMean i j p = pairMean i j q := by
    obtain ⟨m, hm, hs⟩ := sub
    simpa only [pairMean, Finset.inter_assoc, Finset.inter_eq_right.mpr hs] using
      h m hm (fun u => (pairScore i j (u ∩ {i,j}) : ℝ))
  rw [estimate, estimate, eq 0 1 (pairs _ (by simp)), eq 0 3 (pairs _ (by simp)),
    eq 1 3 (pairs _ (by simp))]

theorem estimate_bound {p : Table} (hp : Law p) :
    |contingentMass p - estimate p| ≤ 1/8 := by
  let err (u : Cell) : ℤ :=
    8 * contingentBit u - pairScore 0 1 (u ∩ {0,1}) - pairScore 0 3 (u ∩ {0,3}) -
      pairScore 1 3 (u ∩ {1,3})
  have bounds : ∀ u, 0 ≤ err u ∧ err u ≤ 2 := by decide
  have h₁ : 0 ≤ ∑ u, (err u : ℝ) * p u :=
    Finset.sum_nonneg fun u _ => mul_nonneg (by exact_mod_cast (bounds u).1) (hp.1 u)
  have h₂ : (∑ u, (err u : ℝ) * p u) ≤ ∑ u, 2 * p u :=
    Finset.sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast (bounds u).2) (hp.1 u)
  rw [← Finset.mul_sum, hp.2] at h₂
  simp only [err, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, ← Finset.mul_sum] at h₁ h₂
  unfold contingentMass estimate pairMean mean
  rw [abs_le]
  constructor <;> linarith

/-- Even a nonlinear decoder of all proper projections missing RED cannot
reduce the worst-case error below one eighth. -/
theorem estimate_optimal {masks : Set Cell} (miss : ¬ ∃ m ∈ masks, red ⊆ m)
    (decode : Table → ℝ) (blind : Determines masks decode) :
    ∃ p, Law p ∧ 1/8 ≤ |contingentMass p - decode p| := by
  obtain ⟨p,q,hp,hq,h,dist⟩ := missed_red_gap miss
  by_cases bad : 1/8 ≤ |contingentMass p - decode p|
  · exact ⟨p, hp, bad⟩
  · refine ⟨q, hq, ?_⟩
    rw [blind p q hp hq h] at bad
    have gap := abs_sub_le (contingentMass p) (decode q) (contingentMass q)
    rw [abs_sub_comm (decode q) (contingentMass q), dist] at gap
    linarith

/-! ## One additional aggregate after all four triples are known -/

/-- The alternating sum gives the exact amplification of a discrepancy
in consistency mass by any new scalar observation. -/
theorem summary_discrepancy (f : Table) {p q : Table} (h : Matches p q) :
    |mean f p - mean f q| = |alternating f| * |consistentMass p - consistentMass q| := by
  rw [consistentMass, consistentMass, mean_difference _ h, mean_difference _ h, alt_consistent]
  rw [abs_mul, abs_mul, abs_neg, abs_one, one_mul]

/-- A summary with nonzero alternating sum recovers the entire law.
If the alternating sum vanishes, even the conditional share remains ambiguous. -/
theorem summary_recovery_iff (f : Table) :
    (∀ p q : Table, Law p → Law q → Matches p q → mean f p = mean f q →
      0 < consistentMass p → 0 < consistentMass q → contingentShare p = contingentShare q) ↔
      alternating f ≠ 0 := by
  constructor
  · intro recover zero
    obtain ⟨p,q,hp,hq,h,pp,pq,dist⟩ := contingent_share_sharp
    have eq := (determined_iff f).mpr zero p q hp hq h
    rw [recover p q hp hq h eq pp pq, sub_self, abs_zero] at dist
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  · intro nonzero p q _ _ h same _ _
    have diff := mean_difference f h
    rw [same, sub_self] at diff
    have base := (mul_eq_zero.mp diff.symm).resolve_left nonzero
    have eq : p = q := by
      funext u
      apply sub_eq_zero.mp
      rw [(matches_iff p q).mp h u, base, mul_zero]
    rw [eq]

/-- No score taking values in the unit interval can amplify a hidden
consistency difference by a factor greater than eight. -/
theorem unit_summary_bound (f : Table) (unit : ∀ u, 0 ≤ f u ∧ f u ≤ 1) :
    |alternating f| ≤ 8 := by
  have range (p : Table) (hp : Law p) : 0 ≤ mean f p ∧ mean f p ≤ 1 := by
    constructor
    · exact Finset.sum_nonneg fun u _ => mul_nonneg (unit u).1 (hp.1 u)
    · calc
        mean f p ≤ ∑ u, p u := Finset.sum_le_sum fun u _ => by
          simpa using mul_le_mul_of_nonneg_right (unit u).2 (hp.1 u)
        _ = 1 := hp.2
  have even := range _ parity_extremes.1
  have odd := range _ parity_extremes.2
  have b : |mean f (parity 1) - mean f (parity (-1))| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  rw [mean_sharp] at b
  norm_num at b
  linarith

/-- An observer need only record whether an even number of switches is on.
This question attains the unit-range optimum without asking for a modal verdict. -/
theorem parity_summary_optimal :
    ∃ f : Table, (∀ u, f u = 0 ∨ f u = 1) ∧ |alternating f| = 8 ∧
      ∀ p q : Table, Matches p q →
        |mean f p - mean f q| = 8 * |consistentMass p - consistentMass q| := by
  let b (u : Cell) : ℤ := if u.card % 2 = 0 then 1 else 0
  let f : Table := fun u => (b u : ℝ)
  have h : |alternating f| = 8 := by
    have e : (∑ u, b u * (-1 : ℤ)^u.card) = 8 := by decide
    have a : alternating f = 8 := by
      simpa [alternating, f, Int.cast_sum] using congrArg (fun z : ℤ => (z : ℝ)) e
    rw [a]
    norm_num
  refine ⟨f, ?_, h, ?_⟩
  · intro u
    unfold f b
    split <;> simp
  · intro p q hpq
    rw [summary_discrepancy f hpq, h]

/-- The exact pairwise discrepancy bound matches the two four-cell
laws of missed_red_gap whenever no observed table contains RED. -/
theorem pairwise_gap_bound {p q : Table} {masks : Set Cell}
    (hp : Law p) (hq : Law q) (h : SamePanel masks p q)
    (pairs : ∀ v ∈ ([{0,1},{0,3},{1,3}] : List Cell), ∃ m ∈ masks, v ⊆ m) :
    |contingentMass p - contingentMass q| ≤ 1/4 := by
  have bound := abs_sub_le (contingentMass p) (estimate p) (contingentMass q)
  have ep := estimate_bound hp
  rw [estimate_eq h pairs] at ep bound
  rw [abs_sub_comm (estimate q) (contingentMass q)] at bound
  linarith only [ep, estimate_bound hq, bound]

end DDF.Reality.SwitchSeparation
