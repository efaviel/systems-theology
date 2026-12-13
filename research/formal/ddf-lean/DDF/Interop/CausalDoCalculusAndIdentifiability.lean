import DDF.Meta.KernelHygieneAndVacuityAudit
import DDF.Foundations.CausalGraphsAndProvenance
import DDF.Foundations.ProbabilityAndBayesianInference

/-!
# Finite causal models and adjustment

A probability law on exogenous states and local deterministic equations on a ranked
graph determine a law on endogenous assignments. Surgery retains the exogenous state
and replaces the equation at one vertex by a constant. For independent local noises,
separation in the ancestral moral graph after cutting outgoing treatment arrows implies
counterfactual exchangeability and identifies the effect from the observed law.

For three ordered variables, the assignment mechanism can use all upstream noise.
An independent outcome noise source makes the response stable under selection
within a baseline stratum. Overlap is required only on strata of positive mass.
-/

namespace DDF.Interop.CausalDoCalculusAndIdentifiability

open DDF.Foundations.CausalGraphsAndProvenance
open scoped BigOperators

noncomputable section

/-- A probability law given by its real point masses. -/
structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ w, 0 ≤ weight w
  total : ∑ w, weight w = 1

namespace FiniteLaw

variable {Ω E A : Type*} [Fintype Ω] [Fintype E] [Fintype A]

def prob (μ : FiniteLaw Ω) (P : Ω → Prop) : ℝ := by
  classical exact ∑ w, if P w then μ.weight w else 0

theorem prob_congr (μ : FiniteLaw Ω) {P Q : Ω → Prop} (h : ∀ w, P w ↔ Q w) :
    μ.prob P = μ.prob Q := congrArg μ.prob (funext fun w => propext (h w))

theorem prob_nonneg (μ : FiniteLaw Ω) (P : Ω → Prop) : 0 ≤ μ.prob P := by
  classical
  exact Finset.sum_nonneg fun w _ => ite_nonneg (μ.nonneg w) le_rfl

theorem prob_mono (μ : FiniteLaw Ω) {P Q : Ω → Prop} (h : ∀ w, P w → Q w) :
    μ.prob P ≤ μ.prob Q := by
  classical
  unfold prob
  apply Finset.sum_le_sum
  intro w _
  by_cases hp : P w
  · simp [hp, h w hp]
  · by_cases hq : Q w <;> simp [hp, hq, μ.nonneg]

/-- Split an event into disjoint fibers, including fibers with zero mass. -/
theorem partition (μ : FiniteLaw Ω) (f : Ω → A) (P : Ω → Prop) :
    μ.prob P = ∑ a, μ.prob (fun w => f w = a ∧ P w) := by
  classical
  simp only [prob]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : P w <;> simp [h]

def map (μ : FiniteLaw Ω) (f : Ω → A) : FiniteLaw A where
  weight a := μ.prob (fun w => f w = a)
  nonneg a := μ.prob_nonneg _
  total := by
    have h := (μ.partition f (fun _ => True)).symm
    simp only [and_true] at h
    simpa [prob, μ.total] using h

/-- Independent sampling of two finite noise sources. -/
def prod (μ : FiniteLaw Ω) (ν : FiniteLaw E) : FiniteLaw (Ω × E) where
  weight w := μ.weight w.1 * ν.weight w.2
  nonneg w := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, ν.total, μ.total]

theorem rectangle (μ : FiniteLaw Ω) (ν : FiniteLaw E) (P : Ω → Prop) (Q : E → Prop) :
    (μ.prod ν).prob (fun w => P w.1 ∧ Q w.2) = μ.prob P * ν.prob Q := by
  classical
  simp only [prob, prod, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro e _
  by_cases hp : P u <;> by_cases hq : Q e <;> simp [hp, hq]

theorem first_marginal (μ : FiniteLaw Ω) (ν : FiniteLaw E) (P : Ω → Prop) :
    (μ.prod ν).prob (fun w => P w.1) = μ.prob P := by
  have h := μ.rectangle ν P (fun _ => True)
  simp only [and_true] at h
  simpa [prob, ν.total] using h

open scoped Classical in
/-- The coordinates can have different finite noise spaces and point masses. -/
def independentProduct {V : Type*} [Fintype V] {U : V → Type*} [∀ i, Fintype (U i)]
    (μ : ∀ i, FiniteLaw (U i)) : FiniteLaw (∀ i, U i) where
  weight w := ∏ i, (μ i).weight (w i)
  nonneg w := Finset.prod_nonneg fun i _ => (μ i).nonneg (w i)
  total := by rw [← Fintype.prod_sum]; simp [FiniteLaw.total]

private theorem prob_reindex (μ : FiniteLaw Ω) (e : Ω ≃ Ω) (P Q : Ω → Prop)
    (mass : ∀ w, μ.weight w = μ.weight (e w)) (events : ∀ w, P w ↔ Q (e w)) :
    μ.prob P = μ.prob Q := by
  classical
  apply Fintype.sum_equiv e
  intro w
  by_cases hp : P w <;> simp [hp, ← events w, ← mass w]

section Measures

open MeasureTheory ProbabilityTheory

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Read a finite discrete probability measure through its singleton masses. -/
def ofMeasure : FiniteLaw Ω where
  weight w := μ.real {w}
  nonneg _ := ENNReal.toReal_nonneg
  total := by simp

theorem prob_ofMeasure (P : Ω → Prop) : (ofMeasure μ).prob P = μ.real {w | P w} := by
  classical
  rw [prob, ← Finset.sum_filter]
  change (∑ w ∈ Finset.univ.filter P, μ.real {w}) = _
  simp

/-- The finite-table conditional agrees with conditioning the original measure. -/
theorem conditional_ofMeasure (s t : Set Ω) (hs : MeasurableSet s) :
    (ofMeasure μ).prob (fun w => w ∈ s ∧ w ∈ t) / (ofMeasure μ).prob (· ∈ s) =
      (μ[t | s]).toReal := by
  rw [prob_ofMeasure, prob_ofMeasure, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv]
  exact div_eq_inv_mul _ _

end Measures

/-- The multiplication form of conditional independence of two events inside a stratum. -/
def IndependentWithin (μ : FiniteLaw Ω) (S T Y : Ω → Prop) : Prop :=
  μ.prob (fun w => (S w ∧ T w) ∧ Y w) * μ.prob S =
    μ.prob (fun w => S w ∧ T w) * μ.prob (fun w => S w ∧ Y w)

theorem IndependentWithin.stratum_mass {μ : FiniteLaw Ω} {S T Y : Ω → Prop}
    (h : μ.IndependentWithin S T Y) (support : μ.prob S ≠ 0 → μ.prob (fun w => S w ∧ T w) ≠ 0) :
    μ.prob (fun w => S w ∧ Y w) =
      μ.prob (fun w => (S w ∧ T w) ∧ Y w) / μ.prob (fun w => S w ∧ T w) * μ.prob S := by
  by_cases hz : μ.prob S = 0
  · rw [hz, mul_zero]
    exact le_antisymm ((μ.prob_mono fun w (hw : S w ∧ Y w) => hw.1).trans hz.le)
      (μ.prob_nonneg _)
  · rw [div_mul_eq_mul_div, eq_div_iff (support hz), mul_comm]
    exact h.symm

end FiniteLaw

/-- Equations may share noise. Each equation sees only the values at its parents. -/
structure SCM (V A Ω : Type*) [Fintype V] [Fintype A] [Fintype Ω] where
  graph : RankedDAG V
  noise : FiniteLaw Ω
  rule : Ω → ∀ i, graph.Rule A i

namespace SCM

variable {V A Ω B : Type*} [Fintype V] [Fintype A] [Fintype Ω]

def run (M : SCM V A Ω) (w : Ω) : V → A := M.graph.evaluate (M.rule w)

/-- Every solution at a given noise state equals the recursively evaluated assignment. -/
theorem run_eq_solution (M : SCM V A Ω) (w : Ω) (s : V → A)
    (hs : ∀ i, M.rule w i (fun p => s p.val) = s i) : M.run w = s := by
  funext i
  induction i using M.graph.wellFounded.induction with
  | h i ih =>
    change M.graph.evaluate (M.rule w) i = s i
    rw [RankedDAG.evaluate, ← hs i]
    congr 1
    exact funext fun p => ih p.val p.property

def event (M : SCM V A Ω) (P : (V → A) → Prop) : ℝ := M.noise.prob (fun w => P (M.run w))

/-- The law of any finite-valued observation, including the entire assignment. -/
def distribution [Fintype B] (M : SCM V A Ω) (f : (V → A) → B) : FiniteLaw B :=
  M.noise.map (fun w => f (M.run w))

theorem event_partition [Fintype B] (M : SCM V A Ω) (f : (V → A) → B)
    (P : (V → A) → Prop) : M.event P = ∑ b, M.event (fun s => f s = b ∧ P s) :=
  M.noise.partition _ _

private theorem event_partition_right [Fintype B] (M : SCM V A Ω) (f : (V → A) → B)
    (P : (V → A) → Prop) : M.event P = ∑ b, M.event (fun s => P s ∧ f s = b) :=
  (M.event_partition f P).trans (Finset.sum_congr rfl fun _ _ => M.noise.prob_congr fun _ => and_comm)

def mutilate (G : RankedDAG V) (target : V) : RankedDAG V where
  edges p i := G.edges p i ∧ i ≠ target
  rank := G.rank
  rank_lt p i h := G.rank_lt p i h.1

/-- Cut all arrows into the target. Away from it, every original parent is still available. -/
def doAt (M : SCM V A Ω) (target : V) (value : A) : SCM V A Ω where
  graph := mutilate M.graph target
  noise := M.noise
  rule w i parents := by
    classical
    exact if hi : i = target then value
      else M.rule w i (fun p => parents ⟨p.val, p.property, hi⟩)

theorem run_do_eq_solution (M : SCM V A Ω) (w : Ω) (target : V) (value : A)
    (s : V → A) (fixed : s target = value)
    (other : ∀ i, i ≠ target → M.rule w i (fun p => s p.val) = s i) :
    (M.doAt target value).run w = s := by
  apply run_eq_solution
  intro i
  by_cases hi : i = target
  · subst i
    simpa [doAt] using fixed.symm
  · simpa [doAt, hi] using other i hi

/-- On a state already receiving the assigned treatment, surgery preserves every outcome. -/
theorem consistency (M : SCM V A Ω) (w : Ω) {target : V} {value : A}
    (observed : M.run w target = value) : (M.doAt target value).run w = M.run w := by
  apply run_do_eq_solution _ _ _ _ _ observed
  intro i _
  unfold run
  conv_rhs => rw [RankedDAG.evaluate]

/-- Pathwise invariance of all non-descendants, even with dependent exogenous noise. -/
theorem run_do_of_not_reachable (M : SCM V A Ω) (w : Ω) (target : V) (value : A) (i : V)
    (outside : ¬ M.graph.Reach target i) : (M.doAt target value).run w i = M.run w i := by
  induction i using M.graph.wellFounded.induction with
  | h i ih =>
    have hi : i ≠ target := fun e => outside (e ▸ Relation.ReflTransGen.refl)
    unfold run
    conv_lhs => rw [RankedDAG.evaluate]
    conv_rhs => rw [RankedDAG.evaluate]
    simp only [doAt, dite_eq_right hi]
    congr 1
    exact funext fun p => ih p.val p.property (fun path => outside (path.tail p.property))

/-- Standardization over any finite stratification that is stable under surgery. -/
theorem adjustment_of_exchangeability [Fintype B] (M : SCM V A Ω) (f : (V → A) → B)
    (target outcome : V) (x y : A)
    (stable : ∀ w, f ((M.doAt target x).run w) = f (M.run w))
    (exchangeable : ∀ z, M.noise.IndependentWithin (fun w => f (M.run w) = z)
      (fun w => M.run w target = x) (fun w => (M.doAt target x).run w outcome = y))
    (overlap : ∀ z, M.event (fun s => f s = z) ≠ 0 →
      M.event (fun s => f s = z ∧ s target = x) ≠ 0) :
    (M.doAt target x).event (fun s => s outcome = y) =
      ∑ z, M.event (fun s => (f s = z ∧ s target = x) ∧ s outcome = y) /
        M.event (fun s => f s = z ∧ s target = x) * M.event (fun s => f s = z) := by
  rw [(M.doAt target x).event_partition f]
  apply Finset.sum_congr rfl
  intro z _
  have recorded : M.noise.prob (fun w => (f (M.run w) = z ∧ M.run w target = x) ∧
        (M.doAt target x).run w outcome = y) =
      M.event (fun s => (f s = z ∧ s target = x) ∧ s outcome = y) := by
    apply M.noise.prob_congr
    intro w
    apply and_congr_right
    rintro ⟨_, treated⟩
    rw [M.consistency w treated]
  rw [← recorded, event]
  simp only [stable]
  exact (exchangeable z).stratum_mass (overlap z)

/-- Adjustment on an arbitrary ranked graph given exchangeability within baseline strata. -/
theorem backdoor_of_exchangeability (M : SCM V A Ω) (baseline target outcome : V) (x y : A)
    (outside : ¬ M.graph.Reach target baseline)
    (exchangeable : ∀ z, M.noise.IndependentWithin (fun w => M.run w baseline = z)
      (fun w => M.run w target = x) (fun w => (M.doAt target x).run w outcome = y))
    (overlap : ∀ z, M.event (fun s => s baseline = z) ≠ 0 →
      M.event (fun s => s baseline = z ∧ s target = x) ≠ 0) :
    (M.doAt target x).event (fun s => s outcome = y) =
      ∑ z, M.event (fun s => (s baseline = z ∧ s target = x) ∧ s outcome = y) /
        M.event (fun s => s baseline = z ∧ s target = x) * M.event (fun s => s baseline = z) :=
  M.adjustment_of_exchangeability (fun s => s baseline) target outcome x y
    (fun w => M.run_do_of_not_reachable w target x baseline outside) exchangeable overlap

end SCM

/-- Restriction of an assignment to the measured covariates, including the empty set. -/
def stratum {V A : Type*} (covars : Finset V) (s : V → A) : covars → A := fun i => s i

namespace GraphSeparation

variable {V : Type*} (G : RankedDAG V) (covars : Finset V) (left right : V)

/-- Only ancestors of the endpoints or the conditioning set enter the moral graph. -/
def Ancestral (i : V) : Prop :=
  ∃ j, (j = left ∨ j = right ∨ j ∈ covars) ∧ G.Reach i j

private theorem ancestral_parent {i p : V} (hi : Ancestral G covars left right i)
    (hp : G.edges p i) : Ancestral G covars left right p := by
  obtain ⟨j, hj, path⟩ := hi
  exact ⟨j, hj, path.head hp⟩

/-- A child and all its parents form one clique in the moral graph. -/
def Family (p i : V) : Prop := p = i ∨ G.edges p i

/-- Undirected moral adjacency after removing conditioned vertices. -/
def MoralStep (p q : V) : Prop :=
  p ∉ covars ∧ q ∉ covars ∧
    ∃ i, Ancestral G covars left right i ∧ Family G p i ∧ Family G q i

/-- The ancestral moral graph formulation of d-separation for two endpoints. -/
structure Separated : Prop where
  left_free : left ∉ covars
  right_free : right ∉ covars
  blocked : ¬ Relation.ReflTransGen (MoralStep G covars left right) left right

/-- Delete arrows leaving the treatment, retaining the natural assignment equation there. -/
def cutOutgoing (target : V) : RankedDAG V where
  edges p i := G.edges p i ∧ p ≠ target
  rank := G.rank
  rank_lt p i h := G.rank_lt p i h.1

/-- Pre-treatment covariates must block the paths surviving the outgoing-arrow cut. -/
structure BackdoorCriterion (G : RankedDAG V) (covars : Finset V) (target outcome : V) : Prop where
  pre : ∀ i ∈ covars, ¬ G.Reach target i
  separated : Separated (cutOutgoing G target) covars target outcome

private abbrev Connected (p : V) :=
  Relation.ReflTransGen (MoralStep G covars left right) left p

/-- Take an equation's noise from the left sample if its family touches the left component.
This also assigns the noise of a conditioned child to the side containing its free parents. -/
private def keep (i : V) : Prop :=
  ∃ p, Family G p i ∧ p ∉ covars ∧ Connected G covars left right p

private theorem keep_iff {i p : V} (hi : Ancestral G covars left right i)
    (hp : Family G p i) (free : p ∉ covars) :
    keep G covars left right i ↔ Connected G covars left right p := by
  constructor
  · rintro ⟨q, hq, qfree, path⟩
    exact path.tail ⟨qfree, free, i, hi, hq, hp⟩
  · exact fun path => ⟨p, hp, free, path⟩

end GraphSeparation

/-- A finite Markovian structural causal model. Each equation can consult only its own
noise coordinate and its declared parents. -/
structure MarkovianSCM (V A : Type*) [Fintype V] [Fintype A] (U : V → Type*)
    [∀ i, Fintype (U i)] where
  graph : RankedDAG V
  localLaw : ∀ i, FiniteLaw (U i)
  equation : ∀ i, U i → graph.Rule A i

namespace MarkovianSCM

open GraphSeparation
open scoped Classical

variable {V A : Type*} [Fintype V] [Fintype A] {U : V → Type*} [∀ i, Fintype (U i)]
    (M : MarkovianSCM V A U)

def scm : SCM V A (∀ i, U i) where
  graph := M.graph
  noise := FiniteLaw.independentProduct M.localLaw
  rule w i := M.equation i (w i)

private theorem run_eqn (w : ∀ i, U i) (i : V) :
    M.scm.run w i = M.equation i (w i) (fun p => M.scm.run w p.val) := by
  unfold SCM.run
  rw [RankedDAG.evaluate]
  rfl

private def splice (side : V → Prop) (u v : ∀ i, U i) : ∀ i, U i :=
  fun i => if side i then u i else v i

private def swapSamples (side : V → Prop) :
    ((∀ i, U i) × (∀ i, U i)) ≃ ((∀ i, U i) × (∀ i, U i)) :=
  let swap := fun (w : (∀ i, U i) × (∀ i, U i)) =>
    (splice side w.1 w.2, splice side w.2 w.1)
  have inv : Function.Involutive swap := by
    intro w
    apply Prod.ext <;> funext i <;> by_cases h : side i <;> simp [swap, splice, h]
  ⟨swap, swap, inv, inv⟩

private theorem swap_mass (side : V → Prop) (w : (∀ i, U i) × (∀ i, U i)) :
    (M.scm.noise.prod M.scm.noise).weight w =
      (M.scm.noise.prod M.scm.noise).weight (swapSamples side w) := by
  change (∏ i, _) * (∏ i, _) = (∏ i, _) * (∏ i, _)
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : side i <;> simp [swapSamples, splice, h, mul_comm]

private theorem run_splice (covars : Finset V) (l r : V) (u v : ∀ i, U i)
    (same : stratum covars (M.scm.run u) = stratum covars (M.scm.run v))
    (i : V) (hi : Ancestral M.graph covars l r i) :
    M.scm.run (splice (keep M.graph covars l r) u v) i =
      if keep M.graph covars l r i then M.scm.run u i else M.scm.run v i := by
  let side := keep M.graph covars l r
  change M.scm.run (splice side u v) i = if side i then _ else _
  induction i using M.graph.wellFounded.induction with
  | h i ih =>
    have parent (p : {p // M.graph.edges p i}) :
        M.scm.run (splice side u v) p.val =
          if side i then M.scm.run u p.val else M.scm.run v p.val := by
      have ha := ancestral_parent _ _ _ _ hi p.property
      rw [ih p.val p.property ha]
      by_cases fixed : p.val ∈ covars
      · have eqv := congrFun same ⟨p.val, fixed⟩
        change M.scm.run u p.val = M.scm.run v p.val at eqv
        simp [eqv]
      · have eqSide : side p.val ↔ side i :=
          (keep_iff _ _ _ _ ha (Or.inl rfl) fixed).trans
            (keep_iff _ _ _ _ hi (Or.inr p.property) fixed).symm
        simp only [eqSide]
    rw [M.run_eqn]
    by_cases hside : side i
    · simp only [splice, ite_eq_left hside]
      rw [M.run_eqn]
      exact congrArg (M.equation i (u i)) (funext fun p => (parent p).trans (ite_eq_left hside))
    · simp only [splice, ite_eq_right hside]
      rw [M.run_eqn]
      exact congrArg (M.equation i (v i)) (funext fun p => (parent p).trans (ite_eq_right hside))

/-- The finite global Markov property on an individual stratum, including null strata.
On two draws agreeing there, swapping the noises across the separator preserves mass,
fixes the left observation and exchanges the right observations. -/
theorem independentWithin_of_separated (covars : Finset V) (l r : V)
    (sep : Separated M.graph covars l r) (z : covars → A) (x y : A) :
    M.scm.noise.IndependentWithin (fun w => stratum covars (M.scm.run w) = z)
      (fun w => M.scm.run w l = x) (fun w => M.scm.run w r = y) := by
  let side := keep M.graph covars l r
  have hl : side l := ⟨l, Or.inl rfl, sep.left_free, .refl⟩
  have hr : ¬ side r :=
    fun h => sep.blocked ((keep_iff _ _ _ _ ⟨r, Or.inr (Or.inl rfl), .refl⟩
      (Or.inl rfl) sep.right_free).mp h)
  have splice_obs (u v : ∀ i, U i) (hu : stratum covars (M.scm.run u) = z)
      (hv : stratum covars (M.scm.run v) = z) :
      stratum covars (M.scm.run (splice side u v)) = z ∧
      M.scm.run (splice side u v) l = M.scm.run u l ∧
      M.scm.run (splice side u v) r = M.scm.run v r := by
    have spliceAt := M.run_splice covars l r u v (hu.trans hv.symm)
    refine ⟨?_, (spliceAt l ⟨l, Or.inl rfl, .refl⟩).trans (ite_eq_left hl),
      (spliceAt r ⟨r, Or.inr (Or.inl rfl), .refl⟩).trans (ite_eq_right hr)⟩
    funext i
    change M.scm.run _ i.val = z i
    rw [spliceAt i.val ⟨i.val, Or.inr (Or.inr i.property), .refl⟩]
    split <;> first | exact congrFun hu i | exact congrFun hv i
  unfold FiniteLaw.IndependentWithin
  rw [← FiniteLaw.rectangle, ← FiniteLaw.rectangle]
  apply FiniteLaw.prob_reindex _ (swapSamples side) _ _ (M.swap_mass side)
  intro w
  constructor
  · rintro ⟨⟨⟨hu, hx⟩, hy⟩, hv⟩
    obtain ⟨su, lx, _⟩ := splice_obs _ _ hu hv
    obtain ⟨sv, _, ry⟩ := splice_obs _ _ hv hu
    exact ⟨⟨su, lx.trans hx⟩, sv, ry.trans hy⟩
  · rintro ⟨⟨hu, hx⟩, hv, hy⟩
    let e := swapSamples (U := U) side
    have ⟨su, lx, yr⟩ := splice_obs (e w).1 (e w).2 hu hv
    have sv := (splice_obs (e w).2 (e w).1 hv hu).1
    have inv : e (e w) = w := e.left_inv w
    change stratum covars (M.scm.run (e (e w)).1) = z at su
    change stratum covars (M.scm.run (e (e w)).2) = z at sv
    change M.scm.run (e (e w)).1 l = _ at lx
    change M.scm.run (e (e w)).1 r = _ at yr
    rw [inv] at su sv lx yr
    exact ⟨⟨⟨su, lx.trans hx⟩, yr.trans hy⟩, sv⟩

/-- Feed a fixed value to every child of the treatment while retaining its natural value
at the treatment vertex. This puts observed selection and the potential outcome in one DAG. -/
def fixOutgoing (target : V) (x : A) : MarkovianSCM V A U where
  graph := cutOutgoing M.graph target
  localLaw := M.localLaw
  equation i u parents := M.equation i u fun p =>
    if h : p.val = target then x else parents ⟨p.val, p.property, h⟩

private theorem fixOutgoing_run_observed (target : V) (x : A) (w : ∀ i, U i) (i : V)
    (outside : ¬ M.graph.Pos target i) :
    (M.fixOutgoing target x).scm.run w i = M.scm.run w i := by
  induction i using M.graph.wellFounded.induction with
  | h i ih =>
    rw [(M.fixOutgoing target x).run_eqn, M.run_eqn]
    apply congrArg (M.equation i (w i))
    funext p
    have ne : p.val ≠ target := fun eq => outside (.single (eq ▸ p.property))
    simp only [fixOutgoing, dite_eq_right ne]
    exact ih p.val p.property (fun path => outside (path.tail p.property))

private theorem fixOutgoing_run_surgical (target : V) (x : A) (w : ∀ i, U i) (i : V)
    (ne : i ≠ target) :
    (M.fixOutgoing target x).scm.run w i = (M.scm.doAt target x).run w i := by
  have fixed : (M.scm.doAt target x).run w target = x := by
    unfold SCM.run
    rw [RankedDAG.evaluate]
    simp [SCM.doAt]
  induction i using M.graph.wellFounded.induction with
  | h i ih =>
    rw [(M.fixOutgoing target x).run_eqn]
    conv_rhs => unfold SCM.run; rw [RankedDAG.evaluate]
    simp only [SCM.doAt, dite_eq_right ne]
    apply congrArg (M.equation i (w i))
    funext p
    by_cases hp : p.val = target
    · simp only [fixOutgoing, dite_eq_left hp]
      change x = (M.scm.doAt target x).run w p.val
      rw [hp, fixed]
    · simp only [fixOutgoing, dite_eq_right hp]
      exact ih p.val p.property hp

/-- Graphical exchangeability of the natural treatment and the surgical outcome.
The hypotheses concern only paths in the graph. -/
theorem exchangeability_of_backdoor (covars : Finset V) (target outcome : V)
    (criterion : BackdoorCriterion M.graph covars target outcome) (z : covars → A) (x y : A) :
    M.scm.noise.IndependentWithin (fun w => stratum covars (M.scm.run w) = z)
      (fun w => M.scm.run w target = x)
      (fun w => (M.scm.doAt target x).run w outcome = y) := by
  have base (w : ∀ i, U i) :
      stratum covars ((M.fixOutgoing target x).scm.run w) = stratum covars (M.scm.run w) :=
    funext fun i => M.fixOutgoing_run_observed target x w i.val
      (fun path => criterion.pre i.val i.property path.to_reflTransGen)
  have distinct : outcome ≠ target := by
    rintro rfl
    exact criterion.separated.blocked .refl
  have h := (M.fixOutgoing target x).independentWithin_of_separated covars target outcome
    criterion.separated z x y
  have noise : (M.fixOutgoing target x).scm.noise = M.scm.noise := rfl
  simpa only [noise, base, M.fixOutgoing_run_observed target x _ target (M.graph.acyclic target),
    M.fixOutgoing_run_surgical target x _ outcome distinct] using h

/-- Observational adjustment for any finite graphical backdoor set, with overlap required
only on populated covariate strata at the particular treatment value being identified. -/
theorem graphical_backdoor_adjustment (covars : Finset V) (target outcome : V)
    (criterion : BackdoorCriterion M.graph covars target outcome) (x y : A)
    (overlap : ∀ z, M.scm.event (fun s => stratum covars s = z) ≠ 0 →
      M.scm.event (fun s => stratum covars s = z ∧ s target = x) ≠ 0) :
    (M.scm.doAt target x).event (fun s => s outcome = y) =
      ∑ z, M.scm.event (fun s => (stratum covars s = z ∧ s target = x) ∧ s outcome = y) /
        M.scm.event (fun s => stratum covars s = z ∧ s target = x) *
        M.scm.event (fun s => stratum covars s = z) := by
  apply M.scm.adjustment_of_exchangeability (stratum covars) target outcome x y _ _ overlap
  · exact fun w => funext fun i =>
      M.scm.run_do_of_not_reachable w target x i.val (criterion.pre i.val i.property)
  · exact fun z => M.exchangeability_of_backdoor covars target outcome criterion z x y

/-- The joint table of the covariates, treatment and outcome identifies the surgical risk
across different graphs and noise spaces. Other vertices need not be observed. -/
theorem graphical_identifiable {U' : V → Type*} [∀ i, Fintype (U' i)]
    (N : MarkovianSCM V A U') (covars : Finset V) (target outcome : V)
    (cm : BackdoorCriterion M.graph covars target outcome)
    (cn : BackdoorCriterion N.graph covars target outcome)
    (same : ∀ z t b, M.scm.event (fun s => (stratum covars s = z ∧ s target = t) ∧ s outcome = b) =
      N.scm.event (fun s => (stratum covars s = z ∧ s target = t) ∧ s outcome = b)) (x y : A)
    (overlap : ∀ z, M.scm.event (fun s => stratum covars s = z) ≠ 0 →
      M.scm.event (fun s => stratum covars s = z ∧ s target = x) ≠ 0) :
    (M.scm.doAt target x).event (fun s => s outcome = y) =
      (N.scm.doAt target x).event (fun s => s outcome = y) := by
  have cells (z : covars → A) (t : A) :
      M.scm.event (fun s => stratum covars s = z ∧ s target = t) =
      N.scm.event (fun s => stratum covars s = z ∧ s target = t) := by
    rw [M.scm.event_partition_right (fun s => s outcome),
      N.scm.event_partition_right (fun s => s outcome)]
    simp only [same]
  have priors (z : covars → A) :
      M.scm.event (fun s => stratum covars s = z) = N.scm.event (fun s => stratum covars s = z) := by
    rw [M.scm.event_partition_right (fun s => s target), N.scm.event_partition_right (fun s => s target)]
    simp only [cells]
  rw [M.graphical_backdoor_adjustment covars target outcome cm x y overlap,
    N.graphical_backdoor_adjustment covars target outcome cn x y
      (by simpa only [← priors, ← cells] using overlap)]
  simp only [same, cells, priors]

end MarkovianSCM

/-- The roles are in temporal order. In the adjustment theorem they are Z, X and Y. -/
inductive Site | first | second | outcome deriving DecidableEq

instance : Fintype Site where
  elems := {.first, .second, .outcome}
  complete i := by cases i <;> simp

private def siteRank : Site → ℕ | .first => 0 | .second => 1 | .outcome => 2

/-- Both diagrams contain the chain. A two-input response adds the first-to-outcome edge. -/
def orderedGraph (direct : Prop) : RankedDAG Site where
  edges
    | .first, .second | .second, .outcome => True
    | .first, .outcome => direct
    | _, _ => False
  rank := siteRank
  rank_lt p i h := by cases p <;> cases i <;> first | contradiction | decide

inductive Response (A E : Type*)
  | mediated (f : A → E → A)
  | both (f : A → A → E → A)

namespace Response

variable {A E : Type*}

def direct : Response A E → Prop | .mediated _ => False | .both _ => True

def apply : Response A E → A → A → E → A
  | .mediated f, _, x, e => f x e
  | .both f, z, x, e => f z x e

def rule (r : Response A E) (e : E) : (orderedGraph r.direct).Rule A .outcome := by
  cases r with
  | mediated f => exact fun p => f (p ⟨.second, trivial⟩) e
  | both f => exact fun p => f (p ⟨.first, trivial⟩) (p ⟨.second, trivial⟩) e

end Response

/-- Upstream noise determines baseline and assignment. Outcome noise is sampled independently. -/
structure OrderedModel (A U E : Type*) [Fintype A] [Fintype U] [Fintype E] where
  upstream : FiniteLaw U
  residual : FiniteLaw E
  baseline : U → A
  assign : A → U → A
  response : Response A E

namespace OrderedModel

variable {A U E : Type*} [Fintype A] [Fintype U] [Fintype E] (M : OrderedModel A U E)

def scm : SCM Site A (U × E) where
  graph := orderedGraph M.response.direct
  noise := M.upstream.prod M.residual
  rule w
    | .first => fun _ => M.baseline w.1
    | .second => fun p => M.assign (p ⟨.first, trivial⟩) w.1
    | .outcome => M.response.rule w.2

def values (z x y : A) : Site → A | .first => z | .second => x | .outcome => y

def trajectory (z x : A) (e : E) : Site → A := values z x (M.response.apply z x e)

private theorem response_trajectory (z x : A) (e : E) :
    M.response.rule e (fun p => M.trajectory z x e p.val) = M.trajectory z x e .outcome := by
  unfold trajectory
  cases M.response <;> rfl

theorem observational_run (w : U × E) :
    M.scm.run w = M.trajectory (M.baseline w.1) (M.assign (M.baseline w.1) w.1) w.2 := by
  apply SCM.run_eq_solution
  intro i
  cases i with
  | first | second => rfl
  | outcome => exact M.response_trajectory _ _ _

theorem do_second_run (x : A) (w : U × E) :
    (M.scm.doAt .second x).run w = M.trajectory (M.baseline w.1) x w.2 := by
  refine SCM.run_do_eq_solution M.scm w .second x _ rfl ?_
  intro i hi
  cases i with
  | first => rfl
  | second => exact (hi rfl).elim
  | outcome => exact M.response_trajectory _ _ _

theorem do_first_run (z : A) (w : U × E) :
    (M.scm.doAt .first z).run w = M.trajectory z (M.assign z w.1) w.2 := by
  refine SCM.run_do_eq_solution M.scm w .first z _ rfl ?_
  intro i hi
  cases i with
  | first => exact (hi rfl).elim
  | second => rfl
  | outcome => exact M.response_trajectory _ _ _

/-- Observational mass of a baseline stratum. -/
def prior (z : A) : ℝ := M.scm.event (fun s => s .first = z)

def cell (z x : A) : ℝ := M.scm.event (fun s => s .first = z ∧ s .second = x)

def joint (z x y : A) : ℝ :=
  M.scm.event (fun s => (s .first = z ∧ s .second = x) ∧ s .outcome = y)

/-- Observational conditional probability on a supported treatment-stratum cell. -/
def conditional (z x y : A) : ℝ := M.joint z x y / M.cell z x

/-- Marginal observational risk given the treatment alone. -/
def crude (x y : A) : ℝ := (∑ z, M.joint z x y) / (∑ z, M.cell z x)

theorem crude_eq_event_ratio (x y : A) :
    M.crude x y = M.scm.event (fun s => s .second = x ∧ s .outcome = y) /
      M.scm.event (fun s => s .second = x) := by
  rw [M.scm.event_partition (fun s => s .first) (fun s => s .second = x ∧ s .outcome = y),
    M.scm.event_partition (fun s => s .first) (fun s => s .second = x)]
  simp only [crude, joint, cell, and_assoc]

/-- Probability of a response under a fixed input pair and fresh outcome noise. -/
def kernel (z x y : A) : ℝ := M.residual.prob (fun e => M.response.apply z x e = y)

def doRisk (x y : A) : ℝ := (M.scm.doAt .second x).event (fun s => s .outcome = y)

def doJoint (z x y : A) : ℝ :=
  (M.scm.doAt .second x).event (fun s => s .first = z ∧ s .outcome = y)

def doConditional (z x y : A) : ℝ :=
  M.doJoint z x y / (M.scm.doAt .second x).event (fun s => s .first = z)

theorem prior_mass (z : A) : M.prior z = M.upstream.prob (fun u => M.baseline u = z) := by
  unfold prior SCM.event
  simp only [M.observational_run]
  exact M.upstream.first_marginal M.residual (fun u => M.baseline u = z)

theorem cell_mass (z x : A) :
    M.cell z x = M.upstream.prob (fun u => M.baseline u = z ∧ M.assign (M.baseline u) u = x) := by
  unfold cell SCM.event
  simp only [M.observational_run]
  exact M.upstream.first_marginal M.residual
    (fun u => M.baseline u = z ∧ M.assign (M.baseline u) u = x)

/-- Selection on observed baseline and exposure leaves the independent residual law intact. -/
theorem joint_factorization (z x y : A) : M.joint z x y = M.cell z x * M.kernel z x y := by
  rw [cell_mass]
  unfold joint SCM.event kernel
  rw [← FiniteLaw.rectangle]
  apply FiniteLaw.prob_congr
  intro w
  rw [M.observational_run]
  apply and_congr_right
  rintro ⟨rfl, rfl⟩
  rfl

/-- Treatment surgery retains the baseline distribution and the response mechanism. -/
theorem do_joint_factorization (z x y : A) : M.doJoint z x y = M.prior z * M.kernel z x y := by
  rw [prior_mass]
  unfold doJoint SCM.event kernel
  rw [← FiniteLaw.rectangle]
  apply FiniteLaw.prob_congr
  intro w
  rw [M.do_second_run]
  apply and_congr_right
  rintro rfl
  rfl

theorem do_baseline_invariant (z x : A) :
    (M.scm.doAt .second x).event (fun s => s .first = z) = M.prior z := by
  unfold prior SCM.event
  simp only [M.observational_run, M.do_second_run]
  rfl

theorem conditional_eq_kernel {z x : A} (y : A) (support : M.cell z x ≠ 0) :
    M.conditional z x y = M.kernel z x y := by
  rw [conditional, joint_factorization, mul_div_cancel_left₀ _ support]

theorem doConditional_eq_kernel {z : A} (x y : A) (support : M.prior z ≠ 0) :
    M.doConditional z x y = M.kernel z x y := by
  rw [doConditional, do_joint_factorization, do_baseline_invariant, mul_div_cancel_left₀ _ support]

/-- Truncated factorization computes the surgical marginal even when overlap fails. -/
theorem doRisk_eq_sum (x y : A) : M.doRisk x y = ∑ z, M.prior z * M.kernel z x y := by
  calc
    M.doRisk x y = ∑ z, M.doJoint z x y := (M.scm.doAt .second x).event_partition _ _
    _ = _ := Finset.sum_congr rfl fun z _ => M.do_joint_factorization z x y

/-- Only strata represented in the population need observations at the chosen treatment. -/
def Overlap (x : A) : Prop := ∀ z, M.prior z ≠ 0 → M.cell z x ≠ 0

/-- Backdoor adjustment from observational conditionals and pre-treatment stratum weights. -/
theorem backdoor_adjustment (x y : A) (overlap : M.Overlap x) :
    M.doRisk x y = ∑ z, M.conditional z x y * M.prior z := by
  rw [doRisk_eq_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : M.prior z = 0
  · simp [hz]
  · rw [M.conditional_eq_kernel y (overlap z hz), mul_comm]

theorem cell_eq_sum_joint (z x : A) : M.cell z x = ∑ y, M.joint z x y := by
  simpa only [cell, joint, and_comm (a := _ = _) (b := _ ∧ _)] using
    M.scm.event_partition (fun s => s .outcome) (fun s => s .first = z ∧ s .second = x)

theorem prior_eq_sum_cell (z : A) : M.prior z = ∑ x, M.cell z x := by
  unfold prior
  rw [M.scm.event_partition (fun s => s .second)]
  apply Finset.sum_congr rfl
  intro x _
  exact M.scm.noise.prob_congr fun _ => and_comm

/-- Observationally indistinguishable models may use different latent spaces.
Overlap in one transfers to the other, identifying the surgical outcome law. -/
theorem identifiable {U' E' : Type*} [Fintype U'] [Fintype E'] (N : OrderedModel A U' E')
    (same : ∀ z x y, M.joint z x y = N.joint z x y) (x y : A) (overlap : M.Overlap x) :
    M.doRisk x y = N.doRisk x y := by
  have cells (z t : A) : M.cell z t = N.cell z t := by
    simp only [cell_eq_sum_joint, same]
  have priors (z : A) : M.prior z = N.prior z := by simp only [prior_eq_sum_cell, cells]
  have overlapN : N.Overlap x := fun z hz => by
    rw [← cells]
    exact overlap z (priors z ▸ hz)
  simp only [M.backdoor_adjustment x y overlap, N.backdoor_adjustment x y overlapN,
    conditional, same, cells, priors]

end OrderedModel

namespace Examples

open OrderedModel

def coin (p : ℝ) (hp : p ∈ Set.Icc 0 1) : FiniteLaw Bool where
  weight b := if b then p else 1 - p
  nonneg b := by cases b <;> simp [hp.1, hp.2]
  total := by simp

private def fair := coin (1 / 2) (by constructor <;> norm_num)
private def biased := coin (3 / 4) (by constructor <;> norm_num)

open GraphSeparation

/-- Conditioning on the first vertex blocks the fork when the direct arrow is present.
The same covariate set also works on the chain. -/
theorem ordered_backdoor (direct : Prop) :
    BackdoorCriterion (orderedGraph direct) {.first} .second .outcome := by
  constructor
  · intro i hi path
    obtain rfl := Finset.mem_singleton.mp hi
    have pos := ((orderedGraph direct).pos_iff_reach_ne .second .first).2 ⟨path, by decide⟩
    exact (by decide : ¬ 1 < 0) ((orderedGraph direct).rank_lt_of_path pos)
  · refine ⟨by decide, by decide, ?_⟩
    have isolated {j : Site} (path : Relation.ReflTransGen
        (MoralStep (cutOutgoing (orderedGraph direct) .second) {.first} .second .outcome) .second j) :
        j = .second := by
      induction path with
      | refl => rfl
      | @tail p q _ step ih =>
        obtain ⟨_, free, i, _, hp, hq⟩ := step
        rw [ih] at hp
        have eq : i = .second := hp.elim Eq.symm (fun e => (e.2 rfl).elim)
        subst i
        rcases hq with eq | ⟨edge, _⟩
        · exact eq
        · cases q with
          | first => exact (free (Finset.mem_singleton_self _)).elim
          | second => rfl
          | outcome => exact edge.elim
    intro path
    exact (by decide : Site.outcome ≠ .second) (isolated path)

/-- The open fork survives the outgoing-arrow cut if the baseline is omitted. -/
theorem fork_requires_adjustment :
    ¬ BackdoorCriterion (orderedGraph True) ∅ .second .outcome := by
  intro h
  apply h.separated.blocked
  have step (v : Site) (hv : (orderedGraph True).edges .first v)
      (endpoint : v = .second ∨ v = .outcome) :
      Ancestral (cutOutgoing (orderedGraph True) .second) ∅ .second .outcome v ∧
      Family (cutOutgoing (orderedGraph True) .second) .first v :=
    ⟨⟨v, endpoint.imp_right Or.inl, .refl⟩, Or.inr ⟨hv, by decide⟩⟩
  obtain ⟨atX, parentX⟩ := step .second trivial (Or.inl rfl)
  obtain ⟨atY, parentY⟩ := step .outcome trivial (Or.inr rfl)
  exact (Relation.ReflTransGen.single
    (show MoralStep (cutOutgoing (orderedGraph True) .second) ∅ .second .outcome .second .first from
      ⟨by simp, by simp, .second, atX, Or.inl rfl, parentX⟩)).tail
    ⟨by simp, by simp, .outcome, atY, parentY, Or.inl rfl⟩

/-- Both models on the same chain observe the same two fair bits. The outcome equation
either copies the treatment parent or reads the treatment's exogenous bit directly. -/
def sharedNoiseChain (copyParent : Bool) : SCM Site Bool (Bool × Bool) where
  graph := orderedGraph False
  noise := fair.prod fair
  rule w
    | .first => fun _ => w.1
    | .second => fun _ => w.2
    | .outcome => fun p => if copyParent then p ⟨.second, trivial⟩ else w.2

private theorem shared_observed (b : Bool) (w : Bool × Bool) :
    (sharedNoiseChain b).run w = values w.1 w.2 w.2 := by
  apply SCM.run_eq_solution
  intro i
  cases i <;> cases b <;> rfl

private theorem shared_surgical (b x : Bool) (w : Bool × Bool) :
    ((sharedNoiseChain b).doAt .second x).run w = values w.1 x (if b then x else w.2) := by
  refine SCM.run_do_eq_solution (sharedNoiseChain b) w .second x
    (values w.1 x (if b then x else w.2)) rfl ?_
  intro i ne
  cases i with
  | first => rfl
  | second => exact (ne rfl).elim
  | outcome => rfl

/-- With shared exogenous noise the declared chain passes the graphical test and has full
overlap, yet agreement on every observational event fails to identify the effect. -/
theorem nonidentifiable_with_shared_noise :
    BackdoorCriterion (sharedNoiseChain false).graph {.first} .second .outcome ∧
    (∀ P, (sharedNoiseChain true).event P = (sharedNoiseChain false).event P) ∧
    (∀ z x, (sharedNoiseChain false).event (fun s => s .first = z ∧ s .second = x) = 1 / 4) ∧
    ((sharedNoiseChain true).doAt .second true).event (fun s => s .outcome = true) = 1 ∧
    ((sharedNoiseChain false).doAt .second true).event (fun s => s .outcome = true) = 1 / 2 := by
  refine ⟨ordered_backdoor False, ?_, ?_, ?_⟩
  · intro P
    simp only [SCM.event, shared_observed]
    rfl
  · intro z x
    simp only [SCM.event, shared_observed]
    cases z <;> cases x <;>
      norm_num [values, sharedNoiseChain, FiniteLaw.prob, FiniteLaw.prod, fair, coin,
        Fintype.sum_prod_type, Fintype.sum_bool]
  · simp only [SCM.event, shared_surgical]
    norm_num [values, SCM.doAt, sharedNoiseChain, FiniteLaw.prob, FiniteLaw.prod, fair, coin,
      Fintype.sum_prod_type, Fintype.sum_bool]

/-- In either baseline stratum, selection reveals the shared bit that also determines
the potential outcome. The exchangeability premise fails before any division by cell mass. -/
theorem shared_noise_breaks_exchangeability (z : Bool) :
    ¬ (sharedNoiseChain false).noise.IndependentWithin
      (fun w => (sharedNoiseChain false).run w .first = z)
      (fun w => (sharedNoiseChain false).run w .second = true)
      (fun w => ((sharedNoiseChain false).doAt .second true).run w .outcome = true) := by
  simp only [FiniteLaw.IndependentWithin, shared_observed, shared_surgical]
  cases z <;> norm_num [values, sharedNoiseChain, FiniteLaw.prob, FiniteLaw.prod, fair, coin,
    Fintype.sum_prod_type, Fintype.sum_bool]

/-- A high baseline improves prognosis. Treatment is more frequent at the low baseline.
The two independent response bits generate risks in increments of one quarter. -/
def simpson : OrderedModel Bool (Bool × Bool) (Bool × Bool) where
  upstream := fair.prod biased
  residual := fair.prod fair
  baseline := Prod.fst
  assign z u := if u.2 then !z else z
  response := .both (fun z x e => if z then x || e.1 || e.2 else x && e.1 && e.2)

private theorem simpson_prior (z : Bool) : simpson.prior z = 1 / 2 := by
  rw [prior_mass]
  cases z <;> norm_num [simpson, FiniteLaw.prob, FiniteLaw.prod, fair, biased, coin,
    Fintype.sum_prod_type, Fintype.sum_bool]

private theorem simpson_cell (z x : Bool) :
    simpson.cell z x = if z = x then 1 / 8 else 3 / 8 := by
  rw [cell_mass]
  cases z <;> cases x <;> norm_num [simpson, FiniteLaw.prob, FiniteLaw.prod, fair, biased, coin,
    Fintype.sum_prod_type, Fintype.sum_bool]

private theorem simpson_response (z x : Bool) :
    simpson.kernel z x true = if z then (if x then 1 else 3 / 4) else (if x then 1 / 4 else 0) := by
  cases z <;> cases x <;> norm_num [kernel, simpson, Response.apply, FiniteLaw.prob, FiniteLaw.prod,
    fair, coin, Fintype.sum_prod_type, Fintype.sum_bool]

theorem simpson_overlap (x : Bool) : simpson.Overlap x := by
  intro z _
  rw [simpson_cell]
  split <;> norm_num

/-- Exact observed risks and exact marginal risks in the two surgically modified graphs. -/
theorem simpson_rates :
    simpson.crude true true = 7 / 16 ∧ simpson.crude false true = 9 / 16 ∧
    simpson.doRisk true true = 5 / 8 ∧ simpson.doRisk false true = 3 / 8 := by
  norm_num [crude, joint_factorization, doRisk_eq_sum, Fintype.sum_bool,
    simpson_prior, simpson_cell, simpson_response]

/-- The pooled association reverses the causal order. Both observational and interventional
comparisons within each baseline stratum agree with the marginal causal order. -/
theorem simpson_reversal :
    simpson.crude true true < simpson.crude false true ∧
    simpson.doRisk false true < simpson.doRisk true true ∧
    ∀ z, simpson.conditional z false true < simpson.conditional z true true ∧
      simpson.doConditional z false true < simpson.doConditional z true true := by
  obtain ⟨ot, of', dt, df⟩ := simpson_rates
  refine ⟨by rw [ot, of']; norm_num, by rw [dt, df]; norm_num, ?_⟩
  intro z
  have prior_ne : simpson.prior z ≠ 0 := by rw [simpson_prior]; norm_num
  simp only [conditional_eq_kernel _ _ (simpson_overlap _ z prior_ne),
    doConditional_eq_kernel _ _ _ prior_ne, simpson_response]
  cases z <;> norm_num

/-- A randomized treatment, a noisy mediator and an outcome that copies the mediator.
The graph is the chain first to second to outcome. -/
def mediator : OrderedModel Bool (Bool × Bool) Bool where
  upstream := fair.prod biased
  residual := fair
  baseline := Prod.fst
  assign t u := if u.2 then t else !t
  response := .mediated (fun m _ => m)

/-- The total effect here uses surgery on the first variable, the randomized treatment. -/
def treatmentRisk (t : Bool) : ℝ :=
  (mediator.scm.doAt .first t).event (fun s => s .outcome = true)

/-- Standardizing on the post-treatment mediator uses its pooled observational frequencies. -/
def mediatorAdjusted (t : Bool) : ℝ :=
  ∑ m, mediator.conditional t m true * (∑ a, mediator.cell a m)

private theorem mediator_cell (t m : Bool) :
    mediator.cell t m = if t = m then 3 / 8 else 1 / 8 := by
  rw [cell_mass]
  cases t <;> cases m <;> norm_num [mediator, FiniteLaw.prob, FiniteLaw.prod, fair, biased, coin,
    Fintype.sum_prod_type, Fintype.sum_bool]

theorem mediator_cells_positive (t m : Bool) : 0 < mediator.cell t m := by
  rw [mediator_cell]
  split <;> norm_num

private theorem mediator_conditional (t m : Bool) :
    mediator.conditional t m true = if m then 1 else 0 := by
  rw [conditional_eq_kernel _ _ (mediator_cells_positive t m).ne']
  cases m <;> norm_num [kernel, mediator, Response.apply, FiniteLaw.prob, fair, coin, Fintype.sum_bool]

theorem mediator_adjusted_risk (t : Bool) : mediatorAdjusted t = 1 / 2 := by
  norm_num [mediatorAdjusted, Fintype.sum_bool, mediator_conditional, mediator_cell]

theorem mediator_total_risk (t : Bool) : treatmentRisk t = if t then 3 / 4 else 1 / 4 := by
  unfold treatmentRisk SCM.event
  simp only [mediator.do_first_run]
  cases t <;> norm_num [trajectory, values, mediator, Response.apply, SCM.doAt, scm,
    FiniteLaw.prob, FiniteLaw.prod, fair, biased, coin, Fintype.sum_prod_type, Fintype.sum_bool]

/-- Adjustment erases the entire mediated risk difference despite full cell support. -/
theorem post_treatment_mediator_bias :
    treatmentRisk true - treatmentRisk false = 1 / 2 ∧
    mediatorAdjusted true - mediatorAdjusted false = 0 ∧
    mediatorAdjusted true < treatmentRisk true ∧ treatmentRisk false < mediatorAdjusted false := by
  norm_num [mediator_total_risk, mediator_adjusted_risk]

/-- With deterministic assignment, both responses agree on the observational diagonal.
The switch chooses which input controls the off-diagonal response. -/
def diagonal (copyTreatment : Bool) : OrderedModel Bool Bool Bool where
  upstream := fair
  residual := fair
  baseline := id
  assign z _ := z
  response := .both (fun z x _ => if copyTreatment then x else z)

/-- Dropping overlap permits the same entire observational law and different causal risks. -/
theorem nonidentifiable_without_overlap :
    (∀ z x y, (diagonal true).joint z x y = (diagonal false).joint z x y) ∧
    ¬ (diagonal true).Overlap true ∧
    (diagonal true).doRisk true true = 1 ∧ (diagonal false).doRisk true true = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro z x y
    unfold joint SCM.event
    simp only [observational_run]
    rfl
  · intro overlap
    have base : (diagonal true).prior false ≠ 0 := by
      norm_num [prior_mass, diagonal, fair, coin, FiniteLaw.prob, Fintype.sum_bool]
    have missing := overlap false base
    norm_num [cell_mass, diagonal, fair, coin, FiniteLaw.prob, Fintype.sum_bool] at missing
  · norm_num [doRisk_eq_sum, prior_mass, kernel, diagonal, Response.apply, fair, coin,
      FiniteLaw.prob, Fintype.sum_bool]

end Examples

#ddf_audit_axioms
#ddf_audit_axioms OrderedModel.backdoor_adjustment MarkovianSCM.exchangeability_of_backdoor
  MarkovianSCM.graphical_identifiable Examples.nonidentifiable_with_shared_noise

end

end DDF.Interop.CausalDoCalculusAndIdentifiability
