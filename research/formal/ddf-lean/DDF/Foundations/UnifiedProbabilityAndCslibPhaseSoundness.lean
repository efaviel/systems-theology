import Cslib.Logics.LinearLogic.CLL.Basic
import Cslib.Logics.LinearLogic.CLL.PhaseSemantics.Basic
import DDF.Foundations.NonFungibleMatchingAndPhase
import DDF.Foundations.FiniteProbabilityAndTilting
import DDF.Foundations.FrechetCouplingAndCommonShock
import DDF.Foundations.InformationAndCoding
import DDF.Reality.CanonicalPurposeTower
import DDF.Reality.SilhouetteIdentifiability
import DDF.FrontierDiscovery.AdversarialErrorCouplingEigenThreshold
import DDF.FrontierDiscovery.AumannWassersteinDisagreementBound
import DDF.FrontierDiscovery.LatentCopyNonMonotoneUnanimityTestimony
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# General Cslib Phase-Space Soundness, Unified Finite Probability Spine, and Sharp Informative Aumann-Wasserstein Attainment

This module establishes three foundational results:

1. **General Soundness for Cslib `PhaseSpace` and Completeness Boundary**:
   Proves the general soundness theorem for `Cslib.Logic.CLL.PhaseSpace` across every rule of
   Cslib's one-sided classical linear logic sequent calculus (identity, cut, multiplicatives,
   additives, units, and all four exponential rules). Instantiates `PhaseSpace` on both the
   exact-zero integer charge monoid (`IntCharge`) and the nonnegative-ray integer monoid
   (`IntRay`), bridges directly to `DDF.Foundations.NonFungibleMatchingAndPhase.IntPhase`,
   derives `exactZero_charge_balance` and `nonnegRay_balance` as direct corollaries, and
   exhibits explicit universally charge-balanced yet unprovable sequents (including a classical
   tautology) via genuine countermodel phase spaces.

2. **Unified Finite Probability Carrier, Mathlib `PMF` and `Measure` Bridge, and Extremal
   Frechet-Hoeffding Coupling Spine**:
   Defines a single canonical finite probability law `UnifiedFinLaw`, establishes exact
   bidirectional equivalences with Mathlib `PMF`, `FiniteProbabilityAndTilting.FiniteLaw`,
   `FrechetCouplingAndCommonShock.FiniteLaw`, `InformationAndCoding.IsProbabilityOn`, and
   `InformationAndCoding.Source`, together with the exact rational sub-carrier embedding of
   `CanonicalPurposeTower.FinDist`. Lifts `SilhouetteIdentifiability.no_free_gain` and the
   Frechet-Hoeffding bounds into Mathlib `MeasureTheory.Measure` via `(toPMF μ).toMeasure`,
   and unifies the 2-event comonotone/countermonotone coupling constructions with the sharp
   `L`-event union and survival range `[max 0 (1 - ∑ e_i), 1 - max e_i]`.

3. **Sharpness of the Aumann-Wasserstein Disagreement Bound on Informative Partitions**:
   Constructs an explicit 6-world finite metric space with non-trivial, strictly refining
   knowledge partitions for both agents, non-constant private beliefs across components and
   distinct conditional distributions within the active common-knowledge component, attaining
   exact equality `|p - q| = W₁(μ|comp, ν|comp)` with strictly positive `W₁ > 0`.
-/

namespace DDF.Foundations.UnifiedProbabilityAndCslibPhaseSoundness

/-! ## Part 1: General Soundness Theorem for Cslib `PhaseSpace` and Completeness Boundary -/

section CslibPhaseSoundness

open Cslib.Logic.CLL
open Cslib.Logic.CLL.PhaseSpace
open Cslib.Logic.CLL.PhaseSpace.Fact
open scoped Pointwise
open scoped Cslib.Logic.CLL.PhaseSpace

section GeneralSoundness

variable {P : Type*} [PhaseSpace P]

instance factParComm : Std.Commutative (fun A B : PhaseSpace.Fact P => A ⅋ B) where
  comm A B := Fact.par_comm A B

instance factParAssoc : Std.Associative (fun A B : PhaseSpace.Fact P => A ⅋ B) where
  assoc _ _ _ := Fact.par_assoc

/-- Interpretation of a one-sided CLL sequent in an arbitrary Cslib `PhaseSpace`, obtained by
folding `⅋` over the multiset of interpreted formulas with unit `⊥`. -/
def interpSequent {Atom : Type*} (v : Atom → PhaseSpace.Fact P) (Γ : Sequent Atom) :
    PhaseSpace.Fact P :=
  (Γ.map (PhaseSpace.interpProp v)).fold (fun A B : PhaseSpace.Fact P => A ⅋ B) ⊥

@[simp]
theorem interpSequent_zero {Atom : Type*} (v : Atom → PhaseSpace.Fact P) :
    interpSequent v (0 : Sequent Atom) = ⊥ := rfl

@[simp]
theorem interpSequent_cons {Atom : Type*} (v : Atom → PhaseSpace.Fact P)
    (a : Proposition Atom) (Γ : Sequent Atom) :
    interpSequent v (a ::ₘ Γ) = (PhaseSpace.interpProp v a) ⅋ (interpSequent v Γ) := by
  simp [interpSequent]

@[simp]
theorem interpSequent_add {Atom : Type*} (v : Atom → PhaseSpace.Fact P)
    (Γ Δ : Sequent Atom) :
    interpSequent v (Γ + Δ) = (interpSequent v Γ) ⅋ (interpSequent v Δ) := by
  simpa [interpSequent, Fact.bot_par] using
    Multiset.fold_add (fun A B : PhaseSpace.Fact P => A ⅋ B) (⊥ : PhaseSpace.Fact P)
      (⊥ : PhaseSpace.Fact P) (Γ.map (PhaseSpace.interpProp v)) (Δ.map (PhaseSpace.interpProp v))

theorem neg_bang_eq_quest_neg (A : PhaseSpace.Fact P) : (!A)ᗮ = ʔ(Aᗮ) := by
  apply SetLike.coe_injective
  change (((A : Set P) ∩ PhaseSpace.I)⫠⫠⫠) = (((A : Set P)⫠⫠) ∩ PhaseSpace.I)⫠
  rw [PhaseSpace.triple_orth, ← A.eq]

theorem neg_quest_eq_bang_neg (A : PhaseSpace.Fact P) : (ʔA)ᗮ = !(Aᗮ) := by
  apply SetLike.coe_injective
  rfl

theorem top_oplus_eq (B : PhaseSpace.Fact P) : (⊤ ⊕ B : PhaseSpace.Fact P) = ⊤ := by
  apply SetLike.coe_injective
  change ((Set.univ : Set P) ∪ (B : Set P))⫠⫠ = Set.univ
  rw [Set.univ_union]
  exact (⊤ : PhaseSpace.Fact P).eq.symm

theorem oplus_top_eq (A : PhaseSpace.Fact P) : (A ⊕ ⊤ : PhaseSpace.Fact P) = ⊤ := by
  rw [Fact.plus_comm, top_oplus_eq]

/-- Phase-space interpretation commutes with syntactic CLL duality across all 12 constructors. -/
@[simp]
theorem interpProp_dual {Atom : Type*} (v : Atom → PhaseSpace.Fact P) (a : Proposition Atom) :
    PhaseSpace.interpProp v a.dual = (PhaseSpace.interpProp v a)ᗮ := by
  induction a with
  | atom x => rfl
  | atomDual x => simp [Proposition.dual, PhaseSpace.interpProp]
  | one => simp [Proposition.dual, PhaseSpace.interpProp]
  | zero => simp [Proposition.dual, PhaseSpace.interpProp]
  | top => simp [Proposition.dual, PhaseSpace.interpProp]
  | bot => simp [Proposition.dual, PhaseSpace.interpProp]
  | tensor a b iha ihb =>
    simp [Proposition.dual, PhaseSpace.interpProp, iha, ihb, Fact.neg_tensor]
  | parr a b iha ihb =>
    simp [Proposition.dual, PhaseSpace.interpProp, iha, ihb, Fact.neg_par]
  | oplus a b iha ihb =>
    simp [Proposition.dual, PhaseSpace.interpProp, iha, ihb, Fact.neg_plus]
  | «with» a b iha ihb =>
    simp [Proposition.dual, PhaseSpace.interpProp, iha, ihb, Fact.neg_with]
  | bang a iha =>
    simp [Proposition.dual, PhaseSpace.interpProp, iha, neg_bang_eq_quest_neg]
  | quest a iha =>
    simp [Proposition.dual, PhaseSpace.interpProp, iha, neg_quest_eq_bang_neg]

/-- Validity of `A ⅋ B` is equivalent to the inclusion `Aᗮ ≤ B`. -/
theorem isValid_parr_iff_neg_le {A B : PhaseSpace.Fact P} :
    (A ⅋ B).IsValid ↔ Aᗮ ≤ B := by
  rw [Fact.IsValid, Fact.par_of_linImpl, Fact.linImpl_iff_implies]
  constructor
  · intro h x hx
    simpa [one_mul] using h x hx
  · intro h x hx
    simpa [one_mul] using h hx

/-- Symmetric validity characterization: `1 ∈ A ⅋ B ↔ Bᗮ ≤ A`. -/
theorem isValid_parr_iff_neg_le_right {A B : PhaseSpace.Fact P} :
    (A ⅋ B).IsValid ↔ Bᗮ ≤ A := by
  rw [Fact.par_comm, isValid_parr_iff_neg_le]

/-- Validity of a fact `G` is equivalent to `(1 : Fact P) ≤ G`. -/
theorem isValid_iff_one_le {G : PhaseSpace.Fact P} :
    G.IsValid ↔ (1 : PhaseSpace.Fact P) ≤ G := by
  constructor
  · intro h1 m hm
    apply PhaseSpace.of_Fact
    intro r hr
    have hrbot : r ∈ (PhaseSpace.bot : Set P) := by
      have h1r : (1 : P) * r ∈ (PhaseSpace.bot : Set P) := by
        rw [mul_comm]
        exact hr 1 h1
      simpa [one_mul] using h1r
    exact hm r hrbot
  · intro hle
    exact hle PhaseSpace.one_mem_one

/-! ### Girard topolinear properties of `PhaseSpace.I`

The four lemmas below isolate the exact algebraic interface required for exponential soundness
(unit membership, inclusion in the unit fact, idempotence, and closure under multiplication).
They hold for Cslib's `PhaseSpace.I` and equally for the maximal idempotent submonoid of
`(1 : Fact P)`. -/

theorem one_mem_I : (1 : P) ∈ (PhaseSpace.I : Set P) := by
  refine ⟨?_, ?_⟩
  · change (1 : P) * 1 = 1
    exact one_mul 1
  · exact Set.mem_one.mpr rfl

theorem I_subset_one : (PhaseSpace.I : Set P) ⊆ ((1 : PhaseSpace.Fact P) : Set P) := by
  intro m hm
  have hm1 : m = 1 := Set.mem_one.mp hm.2
  subst hm1
  exact PhaseSpace.one_mem_one

theorem isIdempotent_of_mem_I {m : P} (hm : m ∈ (PhaseSpace.I : Set P)) : m * m = m :=
  hm.1

theorem mul_mem_I {x y : P} (hx : x ∈ (PhaseSpace.I : Set P)) (hy : y ∈ (PhaseSpace.I : Set P)) :
    x * y ∈ (PhaseSpace.I : Set P) := by
  have hx1 : x = 1 := Set.mem_one.mp hx.2
  have hy1 : y = 1 := Set.mem_one.mp hy.2
  subst hx1
  subst hy1
  simpa [one_mul] using (one_mem_I (P := P))

theorem le_quest (A : PhaseSpace.Fact P) : A ≤ ʔA := by
  intro m hm
  have hm' : m ∈ ((A : Set P)⫠⫠) := by
    rwa [← A.eq]
  exact PhaseSpace.orth_antitone Set.inter_subset_left hm'

private theorem coe_one_eq_biorth_singleton :
    ((1 : PhaseSpace.Fact P) : Set P) = ({(1 : P)} : Set P)⫠⫠ := by
  rw [PhaseSpace.coe_one, PhaseSpace.orth_one_eq_bot]

private theorem biorth_mul_biorth_eq (S T : Set P) :
    (S⫠⫠ * T⫠⫠)⫠⫠ = (S * T)⫠⫠ := by
  apply Set.Subset.antisymm
  · exact PhaseSpace.biorth_least_fact (S⫠⫠ * T⫠⫠)
      (by exact (PhaseSpace.triple_orth (S * T)⫠).symm)
      Fact.tensor_assoc_aux
  · exact PhaseSpace.orth_antitone <| PhaseSpace.orth_antitone <|
      Set.mul_subset_mul (PhaseSpace.orth_extensive S) (PhaseSpace.orth_extensive T)

/-- In any `PhaseSpace`, the dual of an all-`ʔ` context is the biorthogonal closure of a subset
of `PhaseSpace.I`. -/
theorem allQuest_neg_eq_biorth_of_subset_I {Atom : Type*} (v : Atom → PhaseSpace.Fact P)
    (Γ : Sequent Atom) (h : Γ.allQuest) :
    ∃ S : Set P, S ⊆ PhaseSpace.I ∧ (((interpSequent v Γ)ᗮ : PhaseSpace.Fact P) : Set P) = S⫠⫠ := by
  induction Γ using Multiset.induction_on with
  | empty =>
    refine ⟨{(1 : P)}, ?_, ?_⟩
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact one_mem_I
    · simp [interpSequent_zero, Fact.neg_bot]
  | cons a Γ ih =>
    simp only [Sequent.allQuest, Multiset.map_cons, Multiset.fold_cons_left,
      Bool.and_eq_true] at h
    obtain ⟨ha, hΓ⟩ := h
    cases a <;> try contradiction
    rename_i b
    obtain ⟨S, hSI, hS⟩ := ih hΓ
    let B := PhaseSpace.interpProp v b
    let T : Set P := (B : Set P)⫠ ∩ PhaseSpace.I
    refine ⟨T * S, ?_, ?_⟩
    · intro z hz
      rcases Set.mem_mul.mp hz with ⟨t, ht, s, hs, rfl⟩
      exact mul_mem_I ht.2 (hSI hs)
    · rw [interpSequent_cons, PhaseSpace.interpProp, Fact.neg_par]
      change (((ʔB)ᗮ : Set P) * ((interpSequent v Γ)ᗮ : Set P))⫠⫠ = (T * S)⫠⫠
      have hT : (((ʔB)ᗮ : PhaseSpace.Fact P) : Set P) = T⫠⫠ := rfl
      rw [hT, hS, biorth_mul_biorth_eq]

/-- **General Soundness Theorem for Cslib's `PhaseSpace`** (closing Cslib's upstream TODO):
for every `PhaseSpace P`, every valuation `v : Atom → Fact P`, and every derivation `Proof Γ`
in full one-sided classical linear logic (including cut, multiplicatives, additives, units, and
both exponentials), the unit `1 : P` belongs to `interpSequent v Γ`. -/
theorem phaseSpace_sound {Atom : Type*} (v : Atom → PhaseSpace.Fact P)
    {Γ : Sequent Atom} (p : Proof Γ) : (interpSequent v Γ).IsValid := by
  induction p with
  | @ax a =>
    have hpair : ({a, a.dual} : Sequent Atom) = a ::ₘ a.dual ::ₘ 0 := by
      simp [Multiset.insert_eq_cons]
    rw [hpair, interpSequent_cons, interpSequent_cons, interpSequent_zero, Fact.par_bot,
      interpProp_dual, isValid_parr_iff_neg_le]
  | cut _ _ ih₁ ih₂ =>
    rw [interpSequent_cons, isValid_parr_iff_neg_le_right] at ih₁
    rw [interpSequent_cons, interpProp_dual, isValid_parr_iff_neg_le, Fact.neg_neg] at ih₂
    rw [interpSequent_add, isValid_parr_iff_neg_le]
    exact ih₁.trans ih₂
  | one =>
    have hsingle : ({1} : Sequent Atom) = Proposition.one ::ₘ 0 := rfl
    rw [hsingle, interpSequent_cons, interpSequent_zero, Fact.par_bot]
    exact PhaseSpace.one_mem_one
  | bot _ ih =>
    rw [interpSequent_cons]
    simpa [PhaseSpace.interpProp, Fact.bot_par] using ih
  | parr _ ih =>
    rw [interpSequent_cons, interpSequent_cons] at ih
    rw [interpSequent_cons, PhaseSpace.interpProp, Fact.par_assoc]
    exact ih
  | tensor _ _ ih₁ ih₂ =>
    rw [interpSequent_cons, isValid_parr_iff_neg_le_right] at ih₁
    rw [interpSequent_cons, isValid_parr_iff_neg_le_right] at ih₂
    rw [interpSequent_cons, interpSequent_add, PhaseSpace.interpProp,
      isValid_parr_iff_neg_le_right, Fact.neg_par]
    exact Fact.tensor_le_tensor ih₁ ih₂
  | oplus₁ _ ih =>
    rw [interpSequent_cons, isValid_parr_iff_neg_le_right] at ih
    rw [interpSequent_cons, PhaseSpace.interpProp, isValid_parr_iff_neg_le_right]
    exact ih.trans Fact.le_plus_left
  | oplus₂ _ ih =>
    rw [interpSequent_cons, isValid_parr_iff_neg_le_right] at ih
    rw [interpSequent_cons, PhaseSpace.interpProp, isValid_parr_iff_neg_le_right]
    exact ih.trans Fact.le_plus_right
  | «with» _ _ ih₁ ih₂ =>
    rw [interpSequent_cons, isValid_parr_iff_neg_le_right] at ih₁ ih₂
    rw [interpSequent_cons, PhaseSpace.interpProp, isValid_parr_iff_neg_le_right]
    intro m hm
    exact ⟨ih₁ hm, ih₂ hm⟩
  | top =>
    rw [interpSequent_cons]
    change ((⊤ : PhaseSpace.Fact P) ⅋ interpSequent v _).IsValid
    rw [Fact.top_par]
    exact PhaseSpace.mem_top
  | quest _ ih =>
    rw [interpSequent_cons, isValid_parr_iff_neg_le_right] at ih
    rw [interpSequent_cons, PhaseSpace.interpProp, isValid_parr_iff_neg_le_right]
    exact ih.trans (le_quest _)
  | weaken _ ih =>
    rw [interpSequent_cons, PhaseSpace.interpProp, isValid_parr_iff_neg_le]
    have h1 : (1 : PhaseSpace.Fact P) ≤ interpSequent v _ := isValid_iff_one_le.mp ih
    change ((((PhaseSpace.interpProp v _ : PhaseSpace.Fact P) : Set P)⫠ ∩ PhaseSpace.I)⫠⫠) ⊆
      (interpSequent v _ : Set P)
    rw [PhaseSpace.dual_dual_subset_Fact_iff]
    exact Set.inter_subset_right.trans (I_subset_one.trans h1)
  | contract _ ih =>
    rw [interpSequent_cons, interpSequent_cons, ← Fact.par_assoc,
      isValid_parr_iff_neg_le, Fact.neg_par] at ih
    rw [interpSequent_cons, PhaseSpace.interpProp, isValid_parr_iff_neg_le]
    change ((((PhaseSpace.interpProp v _ : PhaseSpace.Fact P) : Set P)⫠ ∩ PhaseSpace.I)⫠⫠) ⊆
      (interpSequent v _ : Set P)
    rw [PhaseSpace.dual_dual_subset_Fact_iff]
    intro m hm
    have hmNeg : m ∈ ((ʔ(PhaseSpace.interpProp v _))ᗮ : PhaseSpace.Fact P) :=
      PhaseSpace.orth_extensive _ hm
    have hmm : m * m ∈ ((ʔ(PhaseSpace.interpProp v _))ᗮ ⊗ (ʔ(PhaseSpace.interpProp v _))ᗮ :
        PhaseSpace.Fact P) :=
      Fact.mul_subset_tensor (Set.mul_mem_mul hmNeg hmNeg)
    have hmem := ih hmm
    rwa [isIdempotent_of_mem_I hm.2] at hmem
  | @bang Γ a hq _ ih =>
    rw [interpSequent_cons, isValid_parr_iff_neg_le_right] at ih
    rw [interpSequent_cons, PhaseSpace.interpProp, isValid_parr_iff_neg_le_right]
    obtain ⟨S, hSI, hS⟩ := allQuest_neg_eq_biorth_of_subset_I v Γ hq
    change (((interpSequent v Γ)ᗮ : PhaseSpace.Fact P) : Set P) ⊆
      (((PhaseSpace.interpProp v a : PhaseSpace.Fact P) : Set P) ∩ PhaseSpace.I)⫠⫠
    rw [hS]
    have hSA : S ⊆ (PhaseSpace.interpProp v a : Set P) := by
      have hSub : S⫠⫠ ⊆ (PhaseSpace.interpProp v a : Set P) := hS ▸ ih
      exact (PhaseSpace.orth_extensive S).trans hSub
    exact PhaseSpace.orth_antitone <| PhaseSpace.orth_antitone <| Set.subset_inter hSA hSI

/-- Proof-irrelevant form of `phaseSpace_sound`. -/
theorem phaseSpace_sound_of_derivable {Atom : Type*} (v : Atom → PhaseSpace.Fact P)
    {Γ : Sequent Atom} (h : Nonempty (Proof Γ)) : (interpSequent v Γ).IsValid :=
  h.elim (phaseSpace_sound v)

end GeneralSoundness

/-! ### Integer Charge-Balance and Nonnegative-Ray `PhaseSpace` Instances -/

/-- Additive integers packaged as a multiplicative commutative monoid for Cslib `PhaseSpace`
instantiation with exact-zero pole `{0}`. -/
@[ext]
structure IntCharge where
  val : ℤ
  deriving DecidableEq

instance : CommMonoid IntCharge where
  one := ⟨0⟩
  mul x y := ⟨x.val + y.val⟩
  mul_assoc x y z := by ext; exact add_assoc x.val y.val z.val
  one_mul x := by ext; exact zero_add x.val
  mul_one x := by ext; exact add_zero x.val
  mul_comm x y := by ext; exact add_comm x.val y.val

/-- Cslib `PhaseSpace` on `IntCharge` with exact-zero pole `{⟨0⟩}`. -/
instance intChargePhaseSpace : PhaseSpace IntCharge where
  bot := {⟨0⟩}

private theorem intCharge_orth_empty : (∅ : Set IntCharge)⫠ = Set.univ := by simp

private theorem intCharge_orth_univ : (Set.univ : Set IntCharge)⫠ = ∅ := by
  ext m
  simp only [PhaseSpace.orthogonal_def, Set.mem_ofPred_eq, Set.mem_univ, true_implies,
    Set.mem_empty_iff_false, iff_false, not_forall]
  refine ⟨⟨1 - m.val⟩, ?_⟩
  change IntCharge.mk (m.val + (1 - m.val)) ≠ IntCharge.mk 0
  intro h
  have hv : m.val + (1 - m.val) = 0 := congrArg IntCharge.val h
  omega

private theorem intCharge_orth_singleton (z : ℤ) :
    ({⟨z⟩} : Set IntCharge)⫠ = {⟨-z⟩} := by
  ext m
  simp only [PhaseSpace.orthogonal_def, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
  change IntCharge.mk (m.val + z) = IntCharge.mk 0 ↔ m = IntCharge.mk (-z)
  constructor
  · intro h
    ext
    have hv : m.val + z = 0 := congrArg IntCharge.val h
    change m.val = -z
    omega
  · intro h
    subst h
    ext
    change -z + z = 0
    omega

private theorem intCharge_singleton_isFact (z : ℤ) :
    PhaseSpace.isFact ({⟨z⟩} : Set IntCharge) := by
  unfold PhaseSpace.isFact
  rw [intCharge_orth_singleton, intCharge_orth_singleton, _root_.neg_neg]

private theorem intCharge_I_eq : (PhaseSpace.I : Set IntCharge) = {⟨0⟩} := by
  ext m
  constructor
  · intro hm
    exact Set.mem_one.mp hm.2
  · intro hm
    rw [Set.mem_singleton_iff.mp hm]
    exact one_mem_I

/-- Principal singleton fact `{⟨z⟩}` in `IntCharge`. -/
def intChargeSingleton (z : ℤ) : PhaseSpace.Fact IntCharge :=
  ⟨{⟨z⟩}, intCharge_singleton_isFact z⟩

/-- Exact embedding of `NonFungibleMatchingAndPhase.IntPhase` into `PhaseSpace.Fact IntCharge`. -/
def toIntChargeFact : NonFungibleMatchingAndPhase.IntPhase → PhaseSpace.Fact IntCharge
  | .empty => 0
  | .elem z => intChargeSingleton z
  | .all => ⊤

theorem toIntChargeFact_neg (a : NonFungibleMatchingAndPhase.IntPhase) :
    toIntChargeFact a.neg = (toIntChargeFact a)ᗮ := by
  cases a with
  | empty => simp [NonFungibleMatchingAndPhase.IntPhase.neg, toIntChargeFact]
  | all => simp [NonFungibleMatchingAndPhase.IntPhase.neg, toIntChargeFact]
  | elem z =>
    apply SetLike.coe_injective
    change ({⟨-z⟩} : Set IntCharge) = ({⟨z⟩} : Set IntCharge)⫠
    exact (intCharge_orth_singleton z).symm

theorem toIntChargeFact_par (a b : NonFungibleMatchingAndPhase.IntPhase) :
    toIntChargeFact (NonFungibleMatchingAndPhase.IntPhase.par a b) =
      (toIntChargeFact a) ⅋ (toIntChargeFact b) := by
  cases a with
  | all => simp [NonFungibleMatchingAndPhase.IntPhase.par, toIntChargeFact]
  | empty =>
    cases b with
    | all => simp [NonFungibleMatchingAndPhase.IntPhase.par, toIntChargeFact]
    | empty =>
      apply SetLike.coe_injective
      change (Set.univ : Set IntCharge)⫠ =
        (((Set.univ : Set IntCharge)⫠⫠) * ((Set.univ : Set IntCharge)⫠⫠))⫠
      rw [intCharge_orth_univ, intCharge_orth_empty]
      have huniv : (Set.univ : Set IntCharge) * Set.univ = Set.univ := by
        ext m
        exact ⟨fun _ => trivial, fun _ => Set.mem_mul.mpr ⟨1, trivial, m, trivial, one_mul m⟩⟩
      rw [huniv, intCharge_orth_univ]
    | elem y =>
      apply SetLike.coe_injective
      change (Set.univ : Set IntCharge)⫠ =
        (((Set.univ : Set IntCharge)⫠⫠) * ({⟨y⟩} : Set IntCharge)⫠)⫠
      rw [intCharge_orth_univ, intCharge_orth_empty, intCharge_orth_singleton]
      have huniv : (Set.univ : Set IntCharge) * {⟨-y⟩} = Set.univ := by
        ext m
        refine ⟨fun _ => trivial, fun _ => ?_⟩
        refine Set.mem_mul.mpr ⟨⟨m.val + y⟩, trivial, ⟨-y⟩, rfl, ?_⟩
        ext
        change m.val + y + -y = m.val
        omega
      rw [huniv, intCharge_orth_univ]
  | elem x =>
    cases b with
    | all => simp [NonFungibleMatchingAndPhase.IntPhase.par, toIntChargeFact]
    | empty =>
      change toIntChargeFact .empty = (intChargeSingleton x) ⅋ (0 : PhaseSpace.Fact IntCharge)
      rw [Fact.par_comm]
      apply SetLike.coe_injective
      change (Set.univ : Set IntCharge)⫠ =
        (((Set.univ : Set IntCharge)⫠⫠) * ({⟨x⟩} : Set IntCharge)⫠)⫠
      rw [intCharge_orth_univ, intCharge_orth_empty, intCharge_orth_singleton]
      have huniv : (Set.univ : Set IntCharge) * {⟨-x⟩} = Set.univ := by
        ext m
        refine ⟨fun _ => trivial, fun _ => ?_⟩
        refine Set.mem_mul.mpr ⟨⟨m.val + x⟩, trivial, ⟨-x⟩, rfl, ?_⟩
        ext
        change m.val + x + -x = m.val
        omega
      rw [huniv, intCharge_orth_univ]
    | elem y =>
      apply SetLike.coe_injective
      change ({⟨x + y⟩} : Set IntCharge) = (({⟨x⟩} : Set IntCharge)⫠ * ({⟨y⟩} : Set IntCharge)⫠)⫠
      rw [intCharge_orth_singleton, intCharge_orth_singleton]
      have hmul : ({⟨-x⟩} : Set IntCharge) * ({⟨-y⟩} : Set IntCharge) = {⟨-(x + y)⟩} := by
        ext m
        simp only [Set.mem_mul, Set.mem_singleton_iff]
        constructor
        · rintro ⟨a, rfl, b, rfl, rfl⟩
          ext
          change -x + -y = -(x + y)
          omega
        · intro hm
          subst hm
          refine ⟨⟨-x⟩, rfl, ⟨-y⟩, rfl, ?_⟩
          ext
          change -x + -y = -(x + y)
          omega
      rw [hmul, intCharge_orth_singleton, _root_.neg_neg]

theorem toIntChargeFact_tensor (a b : NonFungibleMatchingAndPhase.IntPhase) :
    toIntChargeFact (NonFungibleMatchingAndPhase.IntPhase.tensor a b) =
      (toIntChargeFact a) ⊗ (toIntChargeFact b) := by
  rw [NonFungibleMatchingAndPhase.IntPhase.tensor, toIntChargeFact_neg, toIntChargeFact_par,
    toIntChargeFact_neg, toIntChargeFact_neg, Fact.tensor_of_par]

theorem toIntChargeFact_join_exactZero (a b : NonFungibleMatchingAndPhase.IntPhase) :
    toIntChargeFact (NonFungibleMatchingAndPhase.IntPhase.join .exactZero a b) =
      (toIntChargeFact a) ⊕ (toIntChargeFact b) := by
  cases a with
  | all =>
    change (⊤ : PhaseSpace.Fact IntCharge) = ⊤ ⊕ toIntChargeFact b
    exact (top_oplus_eq _).symm
  | empty =>
    cases b <;> simp [NonFungibleMatchingAndPhase.IntPhase.join, toIntChargeFact]
  | elem x =>
    cases b with
    | all =>
      change (⊤ : PhaseSpace.Fact IntCharge) = intChargeSingleton x ⊕ ⊤
      exact (oplus_top_eq _).symm
    | empty =>
      simp [NonFungibleMatchingAndPhase.IntPhase.join, toIntChargeFact]
    | elem y =>
      by_cases hxy : x = y
      · subst hxy
        have hjoin :
            NonFungibleMatchingAndPhase.IntPhase.join .exactZero (.elem x) (.elem x) = .elem x := by
          simp [NonFungibleMatchingAndPhase.IntPhase.join,
            NonFungibleMatchingAndPhase.IntPhase.joinVal]
        rw [hjoin]
        apply SetLike.coe_injective
        change ({⟨x⟩} : Set IntCharge) = (({⟨x⟩} : Set IntCharge) ∪ {⟨x⟩})⫠⫠
        rw [Set.union_self]
        exact intCharge_singleton_isFact x
      · apply SetLike.coe_injective
        have hjoin :
            NonFungibleMatchingAndPhase.IntPhase.join .exactZero (.elem x) (.elem y) = .all := by
          simp [NonFungibleMatchingAndPhase.IntPhase.join,
            NonFungibleMatchingAndPhase.IntPhase.joinVal, hxy]
        rw [hjoin]
        change (Set.univ : Set IntCharge) = (({⟨x⟩} : Set IntCharge) ∪ {⟨y⟩})⫠⫠
        have horth : (({⟨x⟩} : Set IntCharge) ∪ {⟨y⟩})⫠ = ∅ := by
          ext m
          simp only [PhaseSpace.orthogonal_def, Set.mem_ofPred_eq, Set.mem_union,
            Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_forall]
          by_cases hmx : m.val + x = 0
          · refine ⟨⟨y⟩, Or.inr rfl, ?_⟩
            change IntCharge.mk (m.val + y) ≠ IntCharge.mk 0
            intro h
            have hv : m.val + y = 0 := congrArg IntCharge.val h
            exact hxy (by omega)
          · refine ⟨⟨x⟩, Or.inl rfl, ?_⟩
            change IntCharge.mk (m.val + x) ≠ IntCharge.mk 0
            intro h
            have hv : m.val + x = 0 := congrArg IntCharge.val h
            exact hmx hv
        rw [horth, intCharge_orth_empty]

theorem toIntChargeFact_meet_exactZero (a b : NonFungibleMatchingAndPhase.IntPhase) :
    toIntChargeFact (NonFungibleMatchingAndPhase.IntPhase.meet .exactZero a b) =
      (toIntChargeFact a) & (toIntChargeFact b) := by
  rw [NonFungibleMatchingAndPhase.IntPhase.meet, toIntChargeFact_neg,
    toIntChargeFact_join_exactZero, toIntChargeFact_neg, toIntChargeFact_neg,
    Fact.with_eq_plus_dual]

theorem toIntChargeFact_quest_exactZero (a : NonFungibleMatchingAndPhase.IntPhase) :
    toIntChargeFact (NonFungibleMatchingAndPhase.IntPhase.quest .exactZero a) =
      ʔ(toIntChargeFact a) := by
  cases a with
  | empty =>
    apply SetLike.coe_injective
    change ({⟨0⟩} : Set IntCharge) = (((Set.univ : Set IntCharge)⫠⫠) ∩ PhaseSpace.I)⫠
    rw [intCharge_orth_univ, intCharge_orth_empty, Set.univ_inter, intCharge_I_eq,
      intCharge_orth_singleton, _root_.neg_zero]
  | all =>
    apply SetLike.coe_injective
    change (Set.univ : Set IntCharge) = ((Set.univ : Set IntCharge)⫠ ∩ PhaseSpace.I)⫠
    rw [intCharge_orth_univ, Set.empty_inter, intCharge_orth_empty]
  | elem x =>
    apply SetLike.coe_injective
    by_cases hx : x = 0
    · subst hx
      change ({⟨0⟩} : Set IntCharge) = (({⟨0⟩} : Set IntCharge)⫠ ∩ PhaseSpace.I)⫠
      rw [intCharge_orth_singleton, _root_.neg_zero, intCharge_I_eq, Set.inter_self,
        intCharge_orth_singleton, _root_.neg_zero]
    · have hq : NonFungibleMatchingAndPhase.IntPhase.quest .exactZero (.elem x) = .all := by
        simp [NonFungibleMatchingAndPhase.IntPhase.quest,
          NonFungibleMatchingAndPhase.IntPhase.questVal, hx]
      rw [hq]
      change (Set.univ : Set IntCharge) = (({⟨x⟩} : Set IntCharge)⫠ ∩ PhaseSpace.I)⫠
      rw [intCharge_orth_singleton, intCharge_I_eq]
      have hinter : ({⟨-x⟩} : Set IntCharge) ∩ {⟨0⟩} = ∅ := by
        ext m
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        have hv : -x = 0 := congrArg IntCharge.val (h1.symm.trans h2)
        exact hx (by omega)
      rw [hinter, intCharge_orth_empty]

theorem toIntChargeFact_bang_exactZero (a : NonFungibleMatchingAndPhase.IntPhase) :
    toIntChargeFact (NonFungibleMatchingAndPhase.IntPhase.bang .exactZero a) =
      !(toIntChargeFact a) := by
  rw [NonFungibleMatchingAndPhase.IntPhase.bang, toIntChargeFact_neg,
    toIntChargeFact_quest_exactZero, toIntChargeFact_neg, neg_quest_eq_bang_neg, Fact.neg_neg]

theorem toIntChargeFact_one :
    toIntChargeFact (.elem 0) = (1 : PhaseSpace.Fact IntCharge) := by
  apply SetLike.coe_injective
  change ({⟨0⟩} : Set IntCharge) = ({⟨0⟩} : Set IntCharge)⫠
  rw [intCharge_orth_singleton, _root_.neg_zero]

theorem toIntChargeFact_bot :
    toIntChargeFact (.elem 0) = (⊥ : PhaseSpace.Fact IntCharge) := rfl

theorem toIntChargeFact_isValid_iff (a : NonFungibleMatchingAndPhase.IntPhase) :
    (toIntChargeFact a).IsValid ↔ a.Valid .exactZero := by
  cases a with
  | empty =>
    change (1 : IntCharge) ∈ (Set.univ : Set IntCharge)⫠ ↔ False
    rw [intCharge_orth_univ]
    simp
  | all =>
    simp [toIntChargeFact, Fact.IsValid, NonFungibleMatchingAndPhase.IntPhase.Valid]
  | elem z =>
    change IntCharge.mk 0 ∈ ({IntCharge.mk z} : Set IntCharge) ↔ z = 0
    simp [eq_comm]

theorem interpProp_intCharge {K : Type*} (v : K → ℤ) (a : Proposition K) :
    PhaseSpace.interpProp (fun k => toIntChargeFact (.elem (v k))) a =
      toIntChargeFact (NonFungibleMatchingAndPhase.IntPhase.value .exactZero v a) := by
  induction a with
  | atom k => rfl
  | atomDual k =>
    simp [PhaseSpace.interpProp, NonFungibleMatchingAndPhase.IntPhase.value,
      ← toIntChargeFact_neg, NonFungibleMatchingAndPhase.IntPhase.neg]
  | one =>
    simp [PhaseSpace.interpProp, NonFungibleMatchingAndPhase.IntPhase.value, toIntChargeFact_one]
  | bot =>
    simp [PhaseSpace.interpProp, NonFungibleMatchingAndPhase.IntPhase.value, toIntChargeFact_bot]
  | zero => rfl
  | top => rfl
  | tensor a b iha ihb =>
    simp [PhaseSpace.interpProp, NonFungibleMatchingAndPhase.IntPhase.value, iha, ihb,
      toIntChargeFact_tensor]
  | parr a b iha ihb =>
    simp [PhaseSpace.interpProp, NonFungibleMatchingAndPhase.IntPhase.value, iha, ihb,
      toIntChargeFact_par]
  | oplus a b iha ihb =>
    simp [PhaseSpace.interpProp, NonFungibleMatchingAndPhase.IntPhase.value, iha, ihb,
      toIntChargeFact_join_exactZero]
  | «with» a b iha ihb =>
    simp [PhaseSpace.interpProp, NonFungibleMatchingAndPhase.IntPhase.value, iha, ihb,
      toIntChargeFact_meet_exactZero]
  | quest a iha =>
    simp [PhaseSpace.interpProp, NonFungibleMatchingAndPhase.IntPhase.value, iha,
      toIntChargeFact_quest_exactZero]
  | bang a iha =>
    simp [PhaseSpace.interpProp, NonFungibleMatchingAndPhase.IntPhase.value, iha,
      toIntChargeFact_bang_exactZero]

theorem interpSequent_intCharge {K : Type*} (v : K → ℤ) (Γ : Sequent K) :
    interpSequent (fun k => toIntChargeFact (.elem (v k))) Γ =
      toIntChargeFact (NonFungibleMatchingAndPhase.IntPhase.context .exactZero v Γ) := by
  induction Γ using Multiset.induction_on with
  | empty =>
    rw [interpSequent_zero, NonFungibleMatchingAndPhase.IntPhase.context_zero, toIntChargeFact_bot]
  | cons a Γ ih =>
    rw [interpSequent_cons, NonFungibleMatchingAndPhase.IntPhase.context_cons,
      interpProp_intCharge, ih, toIntChargeFact_par]

/-- Direct derivation of `IntPhase` exact-zero soundness from the general Cslib `PhaseSpace`
soundness theorem `phaseSpace_sound`. -/
theorem intPhase_sound_exactZero_of_phaseSpace {K : Type*} (v : K → ℤ) {Γ : Sequent K}
    (p : Proof Γ) : (NonFungibleMatchingAndPhase.IntPhase.context .exactZero v Γ).Valid .exactZero := by
  have h := phaseSpace_sound (P := IntCharge) (fun k => toIntChargeFact (.elem (v k))) p
  rw [interpSequent_intCharge, toIntChargeFact_isValid_iff] at h
  exact h

/-- Direct derivation of `exactZero_charge_balance` as a corollary of the general Cslib
`PhaseSpace` soundness theorem `phaseSpace_sound`. -/
theorem exactZero_charge_balance_of_phaseSpace {K : Type*} (v : K → ℤ) {Γ : Sequent K}
    (p : Proof Γ) {z : ℤ}
    (h : NonFungibleMatchingAndPhase.IntPhase.context .exactZero v Γ = .elem z) : z = 0 := by
  have hv := intPhase_sound_exactZero_of_phaseSpace v p
  rw [h] at hv
  exact hv

/-- Additive integers equipped with the nonnegative-ray pole `{x | 0 ≤ x.val}` as a Cslib
`PhaseSpace`. -/
@[ext]
structure IntRay where
  val : ℤ
  deriving DecidableEq

instance : CommMonoid IntRay where
  one := ⟨0⟩
  mul x y := ⟨x.val + y.val⟩
  mul_assoc x y z := by ext; exact add_assoc x.val y.val z.val
  one_mul x := by ext; exact zero_add x.val
  mul_one x := by ext; exact add_zero x.val
  mul_comm x y := by ext; exact add_comm x.val y.val

/-- Cslib `PhaseSpace` on `IntRay` with nonnegative-ray pole `{x | 0 ≤ x.val}`. -/
instance intRayPhaseSpace : PhaseSpace IntRay where
  bot := {x | 0 ≤ x.val}

private theorem intRay_orth_empty : (∅ : Set IntRay)⫠ = Set.univ := by simp

private theorem intRay_orth_univ : (Set.univ : Set IntRay)⫠ = ∅ := by
  ext m
  simp only [PhaseSpace.orthogonal_def, Set.mem_ofPred_eq, Set.mem_univ, true_implies,
    Set.mem_empty_iff_false, iff_false, not_forall]
  refine ⟨⟨-m.val - 1⟩, ?_⟩
  change ¬ (0 ≤ m.val + (-m.val - 1))
  omega

private theorem intRay_orth_ray (z : ℤ) :
    ({x : IntRay | z ≤ x.val} : Set IntRay)⫠ = {y : IntRay | -z ≤ y.val} := by
  ext m
  simp only [PhaseSpace.orthogonal_def, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h0 : 0 ≤ m.val + z := h ⟨z⟩ le_rfl
    omega
  · intro hm x hx
    change 0 ≤ m.val + x.val
    omega

private theorem intRay_orth_zero_singleton :
    ({⟨0⟩} : Set IntRay)⫠ = {u : IntRay | 0 ≤ u.val} := by
  ext m
  simp only [PhaseSpace.orthogonal_def, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
  change 0 ≤ m.val + 0 ↔ 0 ≤ m.val
  omega

private theorem intRay_ray_isFact (z : ℤ) :
    PhaseSpace.isFact ({x : IntRay | z ≤ x.val} : Set IntRay) := by
  unfold PhaseSpace.isFact
  rw [intRay_orth_ray, intRay_orth_ray, _root_.neg_neg]

private theorem intRay_I_eq : (PhaseSpace.I : Set IntRay) = {⟨0⟩} := by
  ext m
  constructor
  · intro hm
    exact Set.mem_one.mp hm.2
  · intro hm
    rw [Set.mem_singleton_iff.mp hm]
    exact one_mem_I

/-- Principal upper-ray fact `[z, ∞)` in `IntRay`. -/
def intRayFact (z : ℤ) : PhaseSpace.Fact IntRay :=
  ⟨{x : IntRay | z ≤ x.val}, intRay_ray_isFact z⟩

/-- Exact embedding of `NonFungibleMatchingAndPhase.IntPhase` (under `PoleMode.nonnegRay`) into
`PhaseSpace.Fact IntRay`. -/
def toIntRayFact : NonFungibleMatchingAndPhase.IntPhase → PhaseSpace.Fact IntRay
  | .empty => 0
  | .elem z => intRayFact z
  | .all => ⊤

theorem toIntRayFact_neg (a : NonFungibleMatchingAndPhase.IntPhase) :
    toIntRayFact a.neg = (toIntRayFact a)ᗮ := by
  cases a with
  | empty => simp [NonFungibleMatchingAndPhase.IntPhase.neg, toIntRayFact]
  | all => simp [NonFungibleMatchingAndPhase.IntPhase.neg, toIntRayFact]
  | elem z =>
    apply SetLike.coe_injective
    change ({x : IntRay | -z ≤ x.val} : Set IntRay) = ({x : IntRay | z ≤ x.val} : Set IntRay)⫠
    exact (intRay_orth_ray z).symm

theorem toIntRayFact_par (a b : NonFungibleMatchingAndPhase.IntPhase) :
    toIntRayFact (NonFungibleMatchingAndPhase.IntPhase.par a b) =
      (toIntRayFact a) ⅋ (toIntRayFact b) := by
  cases a with
  | all => simp [NonFungibleMatchingAndPhase.IntPhase.par, toIntRayFact]
  | empty =>
    cases b with
    | all => simp [NonFungibleMatchingAndPhase.IntPhase.par, toIntRayFact]
    | empty =>
      apply SetLike.coe_injective
      change (Set.univ : Set IntRay)⫠ =
        (((Set.univ : Set IntRay)⫠⫠) * ((Set.univ : Set IntRay)⫠⫠))⫠
      rw [intRay_orth_univ, intRay_orth_empty]
      have huniv : (Set.univ : Set IntRay) * Set.univ = Set.univ := by
        ext m
        exact ⟨fun _ => trivial, fun _ => Set.mem_mul.mpr ⟨1, trivial, m, trivial, one_mul m⟩⟩
      rw [huniv, intRay_orth_univ]
    | elem y =>
      apply SetLike.coe_injective
      change (Set.univ : Set IntRay)⫠ =
        (((Set.univ : Set IntRay)⫠⫠) * ({x : IntRay | y ≤ x.val} : Set IntRay)⫠)⫠
      rw [intRay_orth_univ, intRay_orth_empty, intRay_orth_ray]
      have huniv : (Set.univ : Set IntRay) * {u : IntRay | -y ≤ u.val} = Set.univ := by
        ext m
        refine ⟨fun _ => trivial, fun _ => ?_⟩
        refine Set.mem_mul.mpr ⟨⟨m.val + y⟩, trivial, ⟨-y⟩, show -y ≤ -y from le_rfl, ?_⟩
        ext
        change m.val + y + -y = m.val
        omega
      rw [huniv, intRay_orth_univ]
  | elem x =>
    cases b with
    | all => simp [NonFungibleMatchingAndPhase.IntPhase.par, toIntRayFact]
    | empty =>
      change toIntRayFact .empty = (intRayFact x) ⅋ (0 : PhaseSpace.Fact IntRay)
      rw [Fact.par_comm]
      apply SetLike.coe_injective
      change (Set.univ : Set IntRay)⫠ =
        (((Set.univ : Set IntRay)⫠⫠) * ({u : IntRay | x ≤ u.val} : Set IntRay)⫠)⫠
      rw [intRay_orth_univ, intRay_orth_empty, intRay_orth_ray]
      have huniv : (Set.univ : Set IntRay) * {u : IntRay | -x ≤ u.val} = Set.univ := by
        ext m
        refine ⟨fun _ => trivial, fun _ => ?_⟩
        refine Set.mem_mul.mpr ⟨⟨m.val + x⟩, trivial, ⟨-x⟩, show -x ≤ -x from le_rfl, ?_⟩
        ext
        change m.val + x + -x = m.val
        omega
      rw [huniv, intRay_orth_univ]
    | elem y =>
      apply SetLike.coe_injective
      change ({u : IntRay | x + y ≤ u.val} : Set IntRay) =
        (({u : IntRay | x ≤ u.val} : Set IntRay)⫠ * ({u : IntRay | y ≤ u.val} : Set IntRay)⫠)⫠
      rw [intRay_orth_ray, intRay_orth_ray]
      have hmul :
          ({u : IntRay | -x ≤ u.val} : Set IntRay) * ({u : IntRay | -y ≤ u.val} : Set IntRay) =
            {u : IntRay | -(x + y) ≤ u.val} := by
        ext m
        simp only [Set.mem_mul, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨a, ha, b, hb, rfl⟩
          change -(x + y) ≤ a.val + b.val
          omega
        · intro hm
          refine ⟨⟨-x⟩, show -x ≤ -x from le_rfl, ⟨m.val + x⟩, ?_, ?_⟩
          · change -y ≤ m.val + x
            omega
          · ext
            change -x + (m.val + x) = m.val
            omega
      rw [hmul, intRay_orth_ray, _root_.neg_neg]

theorem toIntRayFact_tensor (a b : NonFungibleMatchingAndPhase.IntPhase) :
    toIntRayFact (NonFungibleMatchingAndPhase.IntPhase.tensor a b) =
      (toIntRayFact a) ⊗ (toIntRayFact b) := by
  rw [NonFungibleMatchingAndPhase.IntPhase.tensor, toIntRayFact_neg, toIntRayFact_par,
    toIntRayFact_neg, toIntRayFact_neg, Fact.tensor_of_par]

theorem toIntRayFact_join_nonnegRay (a b : NonFungibleMatchingAndPhase.IntPhase) :
    toIntRayFact (NonFungibleMatchingAndPhase.IntPhase.join .nonnegRay a b) =
      (toIntRayFact a) ⊕ (toIntRayFact b) := by
  cases a with
  | all =>
    change (⊤ : PhaseSpace.Fact IntRay) = ⊤ ⊕ toIntRayFact b
    exact (top_oplus_eq _).symm
  | empty =>
    cases b <;> simp [NonFungibleMatchingAndPhase.IntPhase.join, toIntRayFact]
  | elem x =>
    cases b with
    | all =>
      change (⊤ : PhaseSpace.Fact IntRay) = intRayFact x ⊕ ⊤
      exact (oplus_top_eq _).symm
    | empty =>
      simp [NonFungibleMatchingAndPhase.IntPhase.join, toIntRayFact]
    | elem y =>
      apply SetLike.coe_injective
      change ({u : IntRay | min x y ≤ u.val} : Set IntRay) =
        (({u : IntRay | x ≤ u.val} : Set IntRay) ∪ {u : IntRay | y ≤ u.val})⫠⫠
      have hunion :
          (({u : IntRay | x ≤ u.val} : Set IntRay) ∪ {u : IntRay | y ≤ u.val}) =
            {u : IntRay | min x y ≤ u.val} := by
        ext u
        simp [min_le_iff]
      rw [hunion, intRay_orth_ray, intRay_orth_ray, _root_.neg_neg]

theorem toIntRayFact_meet_nonnegRay (a b : NonFungibleMatchingAndPhase.IntPhase) :
    toIntRayFact (NonFungibleMatchingAndPhase.IntPhase.meet .nonnegRay a b) =
      (toIntRayFact a) & (toIntRayFact b) := by
  rw [NonFungibleMatchingAndPhase.IntPhase.meet, toIntRayFact_neg,
    toIntRayFact_join_nonnegRay, toIntRayFact_neg, toIntRayFact_neg,
    Fact.with_eq_plus_dual]

theorem toIntRayFact_quest_nonnegRay (a : NonFungibleMatchingAndPhase.IntPhase) :
    toIntRayFact (NonFungibleMatchingAndPhase.IntPhase.quest .nonnegRay a) =
      ʔ(toIntRayFact a) := by
  cases a with
  | empty =>
    apply SetLike.coe_injective
    change ({u : IntRay | 0 ≤ u.val} : Set IntRay) =
      (((Set.univ : Set IntRay)⫠⫠) ∩ PhaseSpace.I)⫠
    rw [intRay_orth_univ, intRay_orth_empty, Set.univ_inter, intRay_I_eq,
      intRay_orth_zero_singleton]
  | all =>
    apply SetLike.coe_injective
    change (Set.univ : Set IntRay) = ((Set.univ : Set IntRay)⫠ ∩ PhaseSpace.I)⫠
    rw [intRay_orth_univ, Set.empty_inter, intRay_orth_empty]
  | elem x =>
    apply SetLike.coe_injective
    by_cases hx : 0 ≤ x
    · have hq : NonFungibleMatchingAndPhase.IntPhase.quest .nonnegRay (.elem x) = .elem 0 := by
        simp [NonFungibleMatchingAndPhase.IntPhase.quest,
          NonFungibleMatchingAndPhase.IntPhase.questVal, hx]
      rw [hq]
      change ({u : IntRay | 0 ≤ u.val} : Set IntRay) =
        (({u : IntRay | x ≤ u.val} : Set IntRay)⫠ ∩ PhaseSpace.I)⫠
      rw [intRay_orth_ray, intRay_I_eq]
      have hinter : ({u : IntRay | -x ≤ u.val} : Set IntRay) ∩ {⟨0⟩} = {⟨0⟩} := by
        ext m
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          and_iff_right_iff_imp]
        intro hm
        subst hm
        change -x ≤ 0
        omega
      rw [hinter, intRay_orth_zero_singleton]
    · have hq : NonFungibleMatchingAndPhase.IntPhase.quest .nonnegRay (.elem x) = .all := by
        simp [NonFungibleMatchingAndPhase.IntPhase.quest,
          NonFungibleMatchingAndPhase.IntPhase.questVal, hx]
      rw [hq]
      change (Set.univ : Set IntRay) =
        (({u : IntRay | x ≤ u.val} : Set IntRay)⫠ ∩ PhaseSpace.I)⫠
      rw [intRay_orth_ray, intRay_I_eq]
      have hinter : ({u : IntRay | -x ≤ u.val} : Set IntRay) ∩ {⟨0⟩} = ∅ := by
        ext m
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, rfl⟩
        change -x ≤ 0 at h1
        omega
      rw [hinter, intRay_orth_empty]

theorem toIntRayFact_bang_nonnegRay (a : NonFungibleMatchingAndPhase.IntPhase) :
    toIntRayFact (NonFungibleMatchingAndPhase.IntPhase.bang .nonnegRay a) =
      !(toIntRayFact a) := by
  rw [NonFungibleMatchingAndPhase.IntPhase.bang, toIntRayFact_neg,
    toIntRayFact_quest_nonnegRay, toIntRayFact_neg, neg_quest_eq_bang_neg, Fact.neg_neg]

theorem toIntRayFact_one :
    toIntRayFact (.elem 0) = (1 : PhaseSpace.Fact IntRay) := by
  apply SetLike.coe_injective
  change ({u : IntRay | 0 ≤ u.val} : Set IntRay) = ({u : IntRay | 0 ≤ u.val} : Set IntRay)⫠
  rw [intRay_orth_ray, _root_.neg_zero]

theorem toIntRayFact_bot :
    toIntRayFact (.elem 0) = (⊥ : PhaseSpace.Fact IntRay) := rfl

theorem toIntRayFact_isValid_iff (a : NonFungibleMatchingAndPhase.IntPhase) :
    (toIntRayFact a).IsValid ↔ a.Valid .nonnegRay := by
  cases a with
  | empty =>
    change (1 : IntRay) ∈ (Set.univ : Set IntRay)⫠ ↔ False
    rw [intRay_orth_univ]
    simp
  | all =>
    simp [toIntRayFact, Fact.IsValid, NonFungibleMatchingAndPhase.IntPhase.Valid]
  | elem z =>
    rfl

theorem interpProp_intRay {K : Type*} (v : K → ℤ) (a : Proposition K) :
    PhaseSpace.interpProp (fun k => toIntRayFact (.elem (v k))) a =
      toIntRayFact (NonFungibleMatchingAndPhase.IntPhase.value .nonnegRay v a) := by
  induction a with
  | atom k => rfl
  | atomDual k =>
    simp [PhaseSpace.interpProp, NonFungibleMatchingAndPhase.IntPhase.value,
      ← toIntRayFact_neg, NonFungibleMatchingAndPhase.IntPhase.neg]
  | one =>
    simp [PhaseSpace.interpProp, NonFungibleMatchingAndPhase.IntPhase.value, toIntRayFact_one]
  | bot =>
    simp [PhaseSpace.interpProp, NonFungibleMatchingAndPhase.IntPhase.value, toIntRayFact_bot]
  | zero => rfl
  | top => rfl
  | tensor a b iha ihb =>
    simp [PhaseSpace.interpProp, NonFungibleMatchingAndPhase.IntPhase.value, iha, ihb,
      toIntRayFact_tensor]
  | parr a b iha ihb =>
    simp [PhaseSpace.interpProp, NonFungibleMatchingAndPhase.IntPhase.value, iha, ihb,
      toIntRayFact_par]
  | oplus a b iha ihb =>
    simp [PhaseSpace.interpProp, NonFungibleMatchingAndPhase.IntPhase.value, iha, ihb,
      toIntRayFact_join_nonnegRay]
  | «with» a b iha ihb =>
    simp [PhaseSpace.interpProp, NonFungibleMatchingAndPhase.IntPhase.value, iha, ihb,
      toIntRayFact_meet_nonnegRay]
  | quest a iha =>
    simp [PhaseSpace.interpProp, NonFungibleMatchingAndPhase.IntPhase.value, iha,
      toIntRayFact_quest_nonnegRay]
  | bang a iha =>
    simp [PhaseSpace.interpProp, NonFungibleMatchingAndPhase.IntPhase.value, iha,
      toIntRayFact_bang_nonnegRay]

theorem interpSequent_intRay {K : Type*} (v : K → ℤ) (Γ : Sequent K) :
    interpSequent (fun k => toIntRayFact (.elem (v k))) Γ =
      toIntRayFact (NonFungibleMatchingAndPhase.IntPhase.context .nonnegRay v Γ) := by
  induction Γ using Multiset.induction_on with
  | empty =>
    rw [interpSequent_zero, NonFungibleMatchingAndPhase.IntPhase.context_zero, toIntRayFact_bot]
  | cons a Γ ih =>
    rw [interpSequent_cons, NonFungibleMatchingAndPhase.IntPhase.context_cons,
      interpProp_intRay, ih, toIntRayFact_par]

/-- Direct derivation of `nonnegRay_balance` as a corollary of the general Cslib `PhaseSpace`
soundness theorem `phaseSpace_sound`. -/
theorem nonnegRay_balance_of_phaseSpace {K : Type*} (v : K → ℤ) {Γ : Sequent K}
    (p : Proof Γ) {z : ℤ}
    (h : NonFungibleMatchingAndPhase.IntPhase.context .nonnegRay v Γ = .elem z) : z ≤ 0 := by
  have hv := phaseSpace_sound (P := IntRay) (fun k => toIntRayFact (.elem (v k))) p
  rw [interpSequent_intRay, toIntRayFact_isValid_iff, h] at hv
  exact hv

/-! ### Completeness Boundary: Charge-Balanced Yet Unprovable CLL Sequents -/

/-- Two-element multiplicative monoid `({true, false}, &&, true)` with pole `{false}`.
In this phase space, the monoid unit `1 = ⟨true⟩` does not lie in `⊥ = {⟨false⟩}`. -/
@[ext]
structure TwoPointPhase where
  val : Bool
  deriving DecidableEq

instance : CommMonoid TwoPointPhase where
  one := ⟨true⟩
  mul x y := ⟨x.val && y.val⟩
  mul_assoc x y z := by ext; exact Bool.and_assoc x.val y.val z.val
  one_mul x := by ext; exact Bool.true_and x.val
  mul_one x := by ext; exact Bool.and_true x.val
  mul_comm x y := by ext; exact Bool.and_comm x.val y.val

instance twoPointPhaseSpace : PhaseSpace TwoPointPhase where
  bot := {⟨false⟩}

theorem twoPointPhase_one_not_mem_bot :
    (1 : TwoPointPhase) ∉ (PhaseSpace.bot : Set TwoPointPhase) := by
  change TwoPointPhase.mk true ≠ TwoPointPhase.mk false
  decide

/-- The sequent `⊢ a ⊗ a⫠`, universally charge-balanced yet unprovable in CLL. -/
def balancedUnprovableSequent {Atom : Type*} (a : Atom) : Sequent Atom :=
  {Proposition.tensor (.atom a) (.atomDual a)}

/-- Under EVERY integer charge valuation and BOTH pole modes, `⊢ a ⊗ a⫠` has exact charge `0`. -/
theorem balancedUnprovableSequent_charge_zero {Atom : Type*} (m : NonFungibleMatchingAndPhase.PoleMode)
    (v : Atom → ℤ) (a : Atom) :
    NonFungibleMatchingAndPhase.IntPhase.context m v (balancedUnprovableSequent a) = .elem 0 := by
  have hsingle :
      balancedUnprovableSequent a = Proposition.tensor (.atom a) (.atomDual a) ::ₘ 0 := rfl
  rw [hsingle, NonFungibleMatchingAndPhase.IntPhase.context_cons,
    NonFungibleMatchingAndPhase.IntPhase.context_zero,
    NonFungibleMatchingAndPhase.IntPhase.par_unit]
  simp [NonFungibleMatchingAndPhase.IntPhase.value,
    NonFungibleMatchingAndPhase.IntPhase.tensor_elem]

/-- Countermodel proof via `TwoPointPhase` and `phaseSpace_sound`: `⊢ a ⊗ a⫠` is not provable
in Cslib CLL. -/
theorem balancedUnprovableSequent_not_provable {Atom : Type*} (a : Atom) :
    IsEmpty (Proof (balancedUnprovableSequent a)) := by
  refine ⟨fun p => ?_⟩
  have hval := phaseSpace_sound (P := TwoPointPhase) (fun _ => (⊥ : PhaseSpace.Fact TwoPointPhase)) p
  have hsingle :
      balancedUnprovableSequent a = Proposition.tensor (.atom a) (.atomDual a) ::ₘ 0 := rfl
  rw [hsingle, interpSequent_cons, interpSequent_zero, Fact.par_bot, PhaseSpace.interpProp,
    PhaseSpace.interpProp, PhaseSpace.interpProp, Fact.neg_bot, Fact.tensor_one] at hval
  exact twoPointPhase_one_not_mem_bot hval

/-- By contrast, `⊢ a ⅋ a⫠` carries the exact same integer charge `0` and IS provable. -/
theorem parrDualSequent_provable {Atom : Type*} (a : Atom) :
    Nonempty (Proof ({Proposition.parr (.atom a) (.atomDual a)} : Sequent Atom)) := by
  refine ⟨Proof.parr ?_⟩
  have hax : Proof ({Proposition.atom a, (Proposition.atom a).dual} : Sequent Atom) := Proof.ax
  have heq : ({Proposition.atom a, (Proposition.atom a).dual} : Sequent Atom) =
      Proposition.atom a ::ₘ Proposition.atomDual a ::ₘ 0 := by
    simp [Proposition.dual, Multiset.insert_eq_cons]
  exact heq ▸ hax

/-- A classical tautology `⊢ a ⅋ a⫠, b ⊗ b⫠` that is universally integer charge-balanced yet
still unprovable in CLL (exhibiting the absence of linear weakening). -/
def classicalTautologyBalancedSequent {Atom : Type*} (a b : Atom) : Sequent Atom :=
  {Proposition.parr (.atom a) (.atomDual a), Proposition.tensor (.atom b) (.atomDual b)}

theorem classicalTautologyBalancedSequent_charge_zero {Atom : Type*}
    (m : NonFungibleMatchingAndPhase.PoleMode) (v : Atom → ℤ) (a b : Atom) :
    NonFungibleMatchingAndPhase.IntPhase.context m v (classicalTautologyBalancedSequent a b) =
      .elem 0 := by
  have hpair :
      classicalTautologyBalancedSequent a b =
        Proposition.parr (.atom a) (.atomDual a) ::ₘ
          Proposition.tensor (.atom b) (.atomDual b) ::ₘ 0 := by
    simp [classicalTautologyBalancedSequent, Multiset.insert_eq_cons]
  rw [hpair, NonFungibleMatchingAndPhase.IntPhase.context_cons,
    NonFungibleMatchingAndPhase.IntPhase.context_cons,
    NonFungibleMatchingAndPhase.IntPhase.context_zero,
    NonFungibleMatchingAndPhase.IntPhase.par_unit]
  simp [NonFungibleMatchingAndPhase.IntPhase.value,
    NonFungibleMatchingAndPhase.IntPhase.par,
    NonFungibleMatchingAndPhase.IntPhase.tensor_elem]

theorem classicalTautologyBalancedSequent_not_provable {Atom : Type*} [DecidableEq Atom]
    {a b : Atom} (hab : a ≠ b) :
    IsEmpty (Proof (classicalTautologyBalancedSequent a b)) := by
  refine ⟨fun p => ?_⟩
  let val : Atom → PhaseSpace.Fact IntCharge := fun x => if x = b then 0 else 1
  have hval := phaseSpace_sound (P := IntCharge) val p
  have hpair :
      classicalTautologyBalancedSequent a b =
        Proposition.parr (.atom a) (.atomDual a) ::ₘ
          Proposition.tensor (.atom b) (.atomDual b) ::ₘ 0 := by
    simp [classicalTautologyBalancedSequent, Multiset.insert_eq_cons]
  rw [hpair, interpSequent_cons, interpSequent_cons, interpSequent_zero, Fact.par_bot] at hval
  simp only [PhaseSpace.interpProp, val, hab, ite_false, ite_true, Fact.neg_one, Fact.par_bot,
    Fact.zero_tensor] at hval
  have h10 : ((1 : PhaseSpace.Fact IntCharge) ⅋ (0 : PhaseSpace.Fact IntCharge)) = 0 := by
    rw [← toIntChargeFact_one]
    exact (toIntChargeFact_par (.elem 0) .empty).symm
  rw [h10] at hval
  have hfalse : (toIntChargeFact .empty).IsValid := hval
  rw [toIntChargeFact_isValid_iff] at hfalse
  exact hfalse

/-- **Completeness Boundary Theorem**: exact-zero integer charge balance is strictly necessary
for provability in Cslib CLL, yet strictly insufficient (even for classical tautologies). -/
theorem charge_balance_necessary_not_sufficient :
    (∀ {K : Type} (v : K → ℤ) {Γ : Sequent K} (_ : Proof Γ) {z : ℤ},
      NonFungibleMatchingAndPhase.IntPhase.context .exactZero v Γ = .elem z → z = 0) ∧
    (∃ Γ : Sequent Bool,
      (∀ v : Bool → ℤ, NonFungibleMatchingAndPhase.IntPhase.context .exactZero v Γ = .elem 0) ∧
      IsEmpty (Proof Γ)) ∧
    (∃ Γ : Sequent Bool,
      (∀ v : Bool → ℤ, NonFungibleMatchingAndPhase.IntPhase.context .exactZero v Γ = .elem 0) ∧
      IsEmpty (Proof Γ) ∧
      Γ = classicalTautologyBalancedSequent true false) :=
  ⟨fun v _ p _ h => exactZero_charge_balance_of_phaseSpace v p h,
   ⟨balancedUnprovableSequent true,
    fun v => balancedUnprovableSequent_charge_zero .exactZero v true,
    balancedUnprovableSequent_not_provable true⟩,
   ⟨classicalTautologyBalancedSequent true false,
    fun v => classicalTautologyBalancedSequent_charge_zero .exactZero v true false,
    classicalTautologyBalancedSequent_not_provable (by decide),
    rfl⟩⟩

end CslibPhaseSoundness

/-! ## Part 2: Unified Finite Probability Carrier, Mathlib `PMF`/`Measure` Bridge, and Extremal Coupling Spine -/

section UnifiedFiniteProbability

open scoped BigOperators ENNReal NNReal
open MeasureTheory

/-- Canonical finite probability law on a finite sample space `α`, serving as the unified hub
between Mathlib `PMF`, Mathlib `Measure`, and all finite probability carriers across DDF. -/
@[ext]
structure UnifiedFinLaw (α : Type*) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ a, 0 ≤ prob a
  sum_one : ∑ a, prob a = 1

namespace UnifiedFinLaw

section Core

variable {α : Type*} [Fintype α]

theorem le_one (μ : UnifiedFinLaw α) (a : α) : μ.prob a ≤ 1 :=
  μ.sum_one ▸ Finset.single_le_sum (fun i _ => μ.nonneg i) (Finset.mem_univ a)

/-- Probability mass of a decidable event `E : α → Prop`. -/
def eventProb (μ : UnifiedFinLaw α) (E : α → Prop) [DecidablePred E] : ℝ :=
  ∑ a, if E a then μ.prob a else 0

/-- Expectation `E_μ[X]` of a real observable `X : α → ℝ`. -/
def expectation (μ : UnifiedFinLaw α) (X : α → ℝ) : ℝ :=
  ∑ a, μ.prob a * X a

theorem eventProb_eq_sum_filter (μ : UnifiedFinLaw α) (E : α → Prop) [DecidablePred E] :
    μ.eventProb E = ∑ a ∈ Finset.univ.filter E, μ.prob a :=
  (Finset.sum_filter E μ.prob).symm

theorem eventProb_nonneg (μ : UnifiedFinLaw α) (E : α → Prop) [DecidablePred E] :
    0 ≤ μ.eventProb E :=
  Finset.sum_nonneg fun a _ => by by_cases h : E a <;> simp [h, μ.nonneg a]

theorem eventProb_le_one (μ : UnifiedFinLaw α) (E : α → Prop) [DecidablePred E] :
    μ.eventProb E ≤ 1 := by
  rw [eventProb_eq_sum_filter]
  calc
    ∑ a ∈ Finset.univ.filter E, μ.prob a
        ≤ ∑ a : α, μ.prob a :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset E Finset.univ)
            fun a _ _ => μ.nonneg a
    _ = 1 := μ.sum_one

theorem eventProb_compl (μ : UnifiedFinLaw α) (E : α → Prop) [DecidablePred E] :
    μ.eventProb (fun a => ¬ E a) = 1 - μ.eventProb E := by
  have hadd : μ.eventProb E + μ.eventProb (fun a => ¬ E a) = 1 := by
    unfold eventProb
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans μ.sum_one
    by_cases h : E a <;> simp [h]
  linarith

/-! ### Exact Bidirectional Bridge to Mathlib `PMF` -/

/-- Convert a `UnifiedFinLaw α` to Mathlib's `PMF α`. -/
noncomputable def toPMF (μ : UnifiedFinLaw α) : PMF α :=
  PMF.ofFintype (fun a => ENNReal.ofReal (μ.prob a)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => μ.nonneg a), μ.sum_one, ENNReal.ofReal_one]

@[simp]
theorem toPMF_apply (μ : UnifiedFinLaw α) (a : α) :
    μ.toPMF a = ENNReal.ofReal (μ.prob a) := rfl

/-- Convert a Mathlib `PMF α` on a finite type to `UnifiedFinLaw α`. -/
noncomputable def ofPMF (p : PMF α) : UnifiedFinLaw α where
  prob a := (p a).toReal
  nonneg _ := ENNReal.toReal_nonneg
  sum_one := by
    have hsum : ∑ a : α, p a = 1 := by
      simpa [tsum_fintype] using p.tsum_coe
    rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), hsum, ENNReal.toReal_one]

@[simp]
theorem ofPMF_prob (p : PMF α) (a : α) : (ofPMF p).prob a = (p a).toReal := rfl

@[simp]
theorem ofPMF_toPMF (μ : UnifiedFinLaw α) : ofPMF μ.toPMF = μ := by
  ext a
  simp [ofPMF, toPMF, ENNReal.toReal_ofReal (μ.nonneg a)]

@[simp]
theorem toPMF_ofPMF (p : PMF α) : (ofPMF p).toPMF = p := by
  ext a
  simp [ofPMF, toPMF, ENNReal.ofReal_toReal (p.apply_ne_top a)]

/-- Exact equivalence between `UnifiedFinLaw α` and Mathlib `PMF α` on any finite type. -/
noncomputable def equivPMF : UnifiedFinLaw α ≃ PMF α where
  toFun := toPMF
  invFun := ofPMF
  left_inv := ofPMF_toPMF
  right_inv := toPMF_ofPMF

/-! ### Exact Bidirectional Adapters for All Four Repo Probability Carriers -/

/-- Adapter from `FiniteProbabilityAndTilting.FiniteLaw ℝ α`. -/
def ofFiniteLaw (μ : DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw ℝ α) :
    UnifiedFinLaw α where
  prob := μ.prob
  nonneg := μ.nonneg
  sum_one := μ.sum_one

/-- Adapter to `FiniteProbabilityAndTilting.FiniteLaw ℝ α`. -/
def toFiniteLaw (μ : UnifiedFinLaw α) :
    DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw ℝ α where
  prob := μ.prob
  nonneg := μ.nonneg
  sum_one := μ.sum_one

/-- Exact equivalence between `UnifiedFinLaw α` and `FiniteProbabilityAndTilting.FiniteLaw ℝ α`. -/
def equivFiniteLaw :
    UnifiedFinLaw α ≃ DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw ℝ α where
  toFun := toFiniteLaw
  invFun := ofFiniteLaw
  left_inv _ := rfl
  right_inv _ := rfl

/-- Adapter from `FrechetCouplingAndCommonShock.FiniteLaw α ℝ`. -/
def ofCommonShockLaw (μ : DDF.Foundations.FrechetCouplingAndCommonShock.FiniteLaw α ℝ) :
    UnifiedFinLaw α where
  prob := μ.prob
  nonneg := μ.prob_nonneg
  sum_one := μ.prob_sum

/-- Adapter to `FrechetCouplingAndCommonShock.FiniteLaw α ℝ`. -/
def toCommonShockLaw (μ : UnifiedFinLaw α) :
    DDF.Foundations.FrechetCouplingAndCommonShock.FiniteLaw α ℝ where
  prob := μ.prob
  prob_nonneg := μ.nonneg
  prob_sum := μ.sum_one

/-- Exact equivalence between `UnifiedFinLaw α` and
`FrechetCouplingAndCommonShock.FiniteLaw α ℝ`. -/
def equivCommonShockLaw :
    UnifiedFinLaw α ≃ DDF.Foundations.FrechetCouplingAndCommonShock.FiniteLaw α ℝ where
  toFun := toCommonShockLaw
  invFun := ofCommonShockLaw
  left_inv _ := rfl
  right_inv _ := rfl

/-- Adapter from `InformationAndCoding.IsProbabilityOn Finset.univ`. -/
def ofIsProbabilityOn {p : α → ℝ}
    (hp : DDF.Foundations.InformationAndCoding.IsProbabilityOn Finset.univ p) :
    UnifiedFinLaw α where
  prob := p
  nonneg a := hp.1 a (Finset.mem_univ a)
  sum_one := hp.2

/-- Witness that every `UnifiedFinLaw α` satisfies `InformationAndCoding.IsProbabilityOn`. -/
theorem toIsProbabilityOn (μ : UnifiedFinLaw α) :
    DDF.Foundations.InformationAndCoding.IsProbabilityOn Finset.univ μ.prob :=
  ⟨fun a _ => μ.nonneg a, μ.sum_one⟩

/-- Exact equivalence between `UnifiedFinLaw α` and the subtype of functions satisfying
`InformationAndCoding.IsProbabilityOn Finset.univ`. -/
def equivIsProbabilityOn :
    UnifiedFinLaw α ≃ {p : α → ℝ // DDF.Foundations.InformationAndCoding.IsProbabilityOn Finset.univ p} where
  toFun μ := ⟨μ.prob, μ.toIsProbabilityOn⟩
  invFun p := ofIsProbabilityOn p.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Adapter from `InformationAndCoding.Source α` (`StdSimplex ℝ α`). -/
noncomputable def ofSource (s : DDF.Foundations.InformationAndCoding.Source α) : UnifiedFinLaw α :=
  ofIsProbabilityOn s.isProbabilityOn

/-- Adapter to `InformationAndCoding.Source α` (`StdSimplex ℝ α`). -/
noncomputable def toSource (μ : UnifiedFinLaw α) : DDF.Foundations.InformationAndCoding.Source α :=
  DDF.Foundations.InformationAndCoding.Source.ofMass μ.prob μ.toIsProbabilityOn

@[simp]
theorem ofSource_prob (s : DDF.Foundations.InformationAndCoding.Source α) (a : α) :
    (ofSource s).prob a = s.mass a := rfl

@[simp]
theorem toSource_mass (μ : UnifiedFinLaw α) : μ.toSource.mass = μ.prob :=
  DDF.Foundations.InformationAndCoding.Source.mass_ofMass μ.prob μ.toIsProbabilityOn

/-- Exact equivalence between `UnifiedFinLaw α` and `InformationAndCoding.Source α`. -/
noncomputable def equivSource :
    UnifiedFinLaw α ≃ DDF.Foundations.InformationAndCoding.Source α where
  toFun := toSource
  invFun := ofSource
  left_inv μ := by
    ext a
    simp [ofSource, toSource, ofIsProbabilityOn]
  right_inv s := by
    apply Convexity.StdSimplex.ext
    ext a
    change (toSource (ofSource s)).mass a = s.mass a
    simp [toSource_mass, ofSource_prob]

/-- All three real-valued repo carriers are pairwise equivalent to Mathlib `PMF α`. -/
noncomputable def finiteLawEquivPMF :
    DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw ℝ α ≃ PMF α :=
  equivFiniteLaw.symm.trans equivPMF

noncomputable def commonShockLawEquivPMF :
    DDF.Foundations.FrechetCouplingAndCommonShock.FiniteLaw α ℝ ≃ PMF α :=
  equivCommonShockLaw.symm.trans equivPMF

noncomputable def isProbabilityOnEquivPMF :
    {p : α → ℝ // DDF.Foundations.InformationAndCoding.IsProbabilityOn Finset.univ p} ≃ PMF α :=
  equivIsProbabilityOn.symm.trans equivPMF

/-! ### Exact Rational Sub-Carrier Bridge for `CanonicalPurposeTower.FinDist` -/

/-- Embed an exact rational distribution `CanonicalPurposeTower.FinDist α` into
`UnifiedFinLaw α`. -/
def ofFinDist {β : Type} [Fintype β] [DecidableEq β]
    (μ : DDF.Reality.CanonicalPurposeTower.FinDist β) : UnifiedFinLaw β where
  prob a := (μ.prob a : ℝ)
  nonneg a := Rat.cast_nonneg.mpr (μ.nonneg a)
  sum_one := by
    rw [← Rat.cast_sum, μ.sum_one, Rat.cast_one]

@[simp]
theorem ofFinDist_prob {β : Type} [Fintype β] [DecidableEq β]
    (μ : DDF.Reality.CanonicalPurposeTower.FinDist β) (a : β) :
    (ofFinDist μ).prob a = (μ.prob a : ℝ) := rfl

theorem ofFinDist_injective {β : Type} [Fintype β] [DecidableEq β] :
    Function.Injective (ofFinDist (β := β)) := by
  intro μ ν h
  cases μ with
  | mk pm hmn hms =>
    cases ν with
    | mk pn hnn hns =>
      have hp : pm = pn := by
        funext a
        have ha : (pm a : ℝ) = (pn a : ℝ) := congrArg (fun f : UnifiedFinLaw β => f.prob a) h
        exact Rat.cast_injective ha
      subst hp
      rfl

theorem toPMF_ofFinDist_injective {β : Type} [Fintype β] [DecidableEq β] :
    Function.Injective (fun μ : DDF.Reality.CanonicalPurposeTower.FinDist β => (ofFinDist μ).toPMF) :=
  equivPMF.injective.comp ofFinDist_injective

/-- Exact equivalence between `CanonicalPurposeTower.FinDist β` and rational-valued
`UnifiedFinLaw β` laws. -/
noncomputable def finDistEquivRational {β : Type} [Fintype β] [DecidableEq β] :
    DDF.Reality.CanonicalPurposeTower.FinDist β ≃
      {μ : UnifiedFinLaw β // ∀ a, ∃ q : ℚ, (q : ℝ) = μ.prob a} where
  toFun μ := ⟨ofFinDist μ, fun a => ⟨μ.prob a, rfl⟩⟩
  invFun u :=
    { prob := fun a => Classical.choose (u.2 a)
      nonneg := fun a => by
        have hq : ((Classical.choose (u.2 a) : ℚ) : ℝ) = u.1.prob a := Classical.choose_spec (u.2 a)
        exact Rat.cast_nonneg.mp (hq.symm ▸ u.1.nonneg a)
      sum_one := by
        apply Rat.cast_injective (α := ℝ)
        rw [Rat.cast_sum, Rat.cast_one]
        have hcongr : ∑ a : β, ((Classical.choose (u.2 a) : ℚ) : ℝ) = ∑ a : β, u.1.prob a :=
          Finset.sum_congr rfl fun a _ => Classical.choose_spec (u.2 a)
        rw [hcongr, u.1.sum_one] }
  left_inv μ := by
    dsimp only
    cases μ with
    | mk p hn hs =>
      simp only [DDF.Reality.CanonicalPurposeTower.FinDist.mk.injEq]
      funext a
      exact Rat.cast_injective (α := ℝ)
        (Classical.choose_spec (⟨p a, rfl⟩ : ∃ q : ℚ, (q : ℝ) = p a))
  right_inv u := by
    apply Subtype.ext
    ext a
    exact Classical.choose_spec (u.2 a)

/-! ### Direct Mathlib `MeasureTheory.Measure` Bridge -/

/-- Canonical Mathlib probability measure induced by a `UnifiedFinLaw α`. -/
noncomputable def toMeasure [MeasurableSpace α] (μ : UnifiedFinLaw α) : Measure α :=
  μ.toPMF.toMeasure

instance toMeasure_isProbabilityMeasure [MeasurableSpace α] (μ : UnifiedFinLaw α) :
    IsProbabilityMeasure μ.toMeasure :=
  PMF.toMeasure.isProbabilityMeasure μ.toPMF

@[simp]
theorem toMeasure_apply_singleton [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : UnifiedFinLaw α) (a : α) :
    μ.toMeasure {a} = ENNReal.ofReal (μ.prob a) := by
  rw [toMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), toPMF_apply]

@[simp]
theorem toMeasure_real_apply_singleton [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : UnifiedFinLaw α) (a : α) :
    μ.toMeasure.real {a} = μ.prob a := by
  rw [Measure.real, toMeasure_apply_singleton, ENNReal.toReal_ofReal (μ.nonneg a)]

theorem toMeasure_real_apply_set [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : UnifiedFinLaw α) (A : Set α) [DecidablePred (· ∈ A)] :
    μ.toMeasure.real A = μ.eventProb (· ∈ A) := by
  rw [Measure.real, toMeasure, PMF.toMeasure_apply_fintype]
  have hfin : ∀ a ∈ (Finset.univ : Finset α), A.indicator (⇑μ.toPMF) a ≠ ⊤ := fun a _ => by
    by_cases ha : a ∈ A
    · simp [Set.indicator_of_mem ha]
    · simp [Set.indicator_of_notMem ha]
  rw [ENNReal.toReal_sum hfin]
  unfold eventProb
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ A
  · simp [ha, ENNReal.toReal_ofReal (μ.nonneg a)]
  · simp [ha]

/-- Extract a `UnifiedFinLaw α` from any Mathlib probability measure on a finite
`MeasurableSingletonClass` space. -/
noncomputable def ofMeasure [MeasurableSpace α] [MeasurableSingletonClass α]
    (m : Measure α) [IsProbabilityMeasure m] : UnifiedFinLaw α where
  prob a := m.real {a}
  nonneg _ := ENNReal.toReal_nonneg
  sum_one := by
    rw [sum_measureReal_singleton]
    simp [Measure.real]

@[simp]
theorem ofMeasure_toMeasure [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : UnifiedFinLaw α) : ofMeasure μ.toMeasure = μ := by
  ext a
  exact toMeasure_real_apply_singleton μ a

@[simp]
theorem toMeasure_ofMeasure [MeasurableSpace α] [MeasurableSingletonClass α]
    (m : Measure α) [IsProbabilityMeasure m] : (ofMeasure m).toMeasure = m := by
  apply Measure.ext_of_singleton
  intro a
  rw [toMeasure_apply_singleton]
  change ENNReal.ofReal (m.real {a}) = m {a}
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top m {a})]

/-- Bochner integral against `μ.toMeasure` equals finite expectation `μ.expectation`. -/
theorem integral_toMeasure_eq_expectation [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : UnifiedFinLaw α) (f : α → ℝ) :
    ∫ a, f a ∂μ.toMeasure = μ.expectation f := by
  rw [integral_fintype Integrable.of_finite]
  unfold expectation
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_eq_mul, toMeasure_real_apply_singleton]

/-! ### Measure-Theoretic Lift of `no_free_gain` and Frechet-Hoeffding Bounds -/

/-- Conservation of evidential risk (`no_free_gain`) on `UnifiedFinLaw α`. -/
theorem no_free_gain_unifiedFinLaw (P Q : UnifiedFinLaw α) (hQ : ∀ a, 0 < Q.prob a) :
    (∑ a : α, Q.prob a * (P.prob a / Q.prob a)) = 1 ∧
    ((∃ a : α, 1 < P.prob a / Q.prob a) → ∃ b : α, P.prob b / Q.prob b < 1) := by
  have hAvg : (∑ a : α, Q.prob a * (P.prob a / Q.prob a)) = 1 := by
    calc
      ∑ a : α, Q.prob a * (P.prob a / Q.prob a)
          = ∑ a : α, P.prob a :=
            Finset.sum_congr rfl fun a _ => mul_div_cancel₀ (P.prob a) (hQ a).ne'
      _ = 1 := P.sum_one
  refine ⟨hAvg, ?_⟩
  rintro ⟨a₀, hGain⟩
  by_contra hNoLoss
  push Not at hNoLoss
  have hTermGe : ∀ a : α, Q.prob a ≤ Q.prob a * (P.prob a / Q.prob a) := fun a => by
    calc
      Q.prob a = Q.prob a * 1 := (mul_one _).symm
      _ ≤ Q.prob a * (P.prob a / Q.prob a) := mul_le_mul_of_nonneg_left (hNoLoss a) (hQ a).le
  have hTermGt : Q.prob a₀ < Q.prob a₀ * (P.prob a₀ / Q.prob a₀) := by
    calc
      Q.prob a₀ = Q.prob a₀ * 1 := (mul_one _).symm
      _ < Q.prob a₀ * (P.prob a₀ / Q.prob a₀) := mul_lt_mul_of_pos_left hGain (hQ a₀)
  have hSumGt : (∑ a : α, Q.prob a) < ∑ a : α, Q.prob a * (P.prob a / Q.prob a) :=
    Finset.sum_lt_sum (fun a _ => hTermGe a) ⟨a₀, Finset.mem_univ a₀, hTermGt⟩
  rw [Q.sum_one, hAvg] at hSumGt
  exact lt_irrefl 1 hSumGt

/-- Measure-theoretic lift of `no_free_gain`: for any `UnifiedFinLaw` probability measures
`P.toMeasure` and `Q.toMeasure` with positive reference atoms, the `Q.toMeasure`-integral of
the likelihood ratio equals `1`, so any evidential gain `> 1` forces an adverse outcome `< 1`. -/
theorem no_free_gain_measure [MeasurableSpace α] [MeasurableSingletonClass α]
    (P Q : UnifiedFinLaw α) (hQ : ∀ a, 0 < Q.toMeasure.real {a}) :
    (∫ a, P.toMeasure.real {a} / Q.toMeasure.real {a} ∂Q.toMeasure) = 1 ∧
    ((∃ a : α, 1 < P.toMeasure.real {a} / Q.toMeasure.real {a}) →
      ∃ b : α, P.toMeasure.real {b} / Q.toMeasure.real {b} < 1) := by
  have hQ' : ∀ a, 0 < Q.prob a := fun a => by
    simpa only [toMeasure_real_apply_singleton] using hQ a
  obtain ⟨hAvg, hLoss⟩ := no_free_gain_unifiedFinLaw P Q hQ'
  refine ⟨?_, ?_⟩
  · rw [integral_toMeasure_eq_expectation]
    unfold expectation
    simpa only [toMeasure_real_apply_singleton] using hAvg
  · simpa only [toMeasure_real_apply_singleton] using hLoss

/-- Direct measure-theoretic specialization of `no_free_gain` for rational
`CanonicalPurposeTower.FinDist` models (bridging `SilhouetteIdentifiability.no_free_gain` into
Mathlib measure theory). -/
theorem no_free_gain_finDist_measure {β : Type} [Fintype β] [DecidableEq β]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (P Q : DDF.Reality.CanonicalPurposeTower.FinDist β) (hQ : ∀ a, 0 < Q.prob a) :
    (∫ a, (ofFinDist P).toMeasure.real {a} / (ofFinDist Q).toMeasure.real {a}
      ∂(ofFinDist Q).toMeasure) = 1 ∧
    ((∃ a : β, 1 < (ofFinDist P).toMeasure.real {a} / (ofFinDist Q).toMeasure.real {a}) →
      ∃ b : β, (ofFinDist P).toMeasure.real {b} / (ofFinDist Q).toMeasure.real {b} < 1) := by
  refine no_free_gain_measure (ofFinDist P) (ofFinDist Q) fun a => ?_
  rw [toMeasure_real_apply_singleton, ofFinDist_prob]
  exact Rat.cast_pos.mpr (hQ a)

/-! ### Unified Extremal Frechet-Hoeffding Coupling Spine -/

/-- Exact 2-event Frechet-Hoeffding bounds on any `UnifiedFinLaw α`. -/
theorem frechet_hoeffding_bounds (μ : UnifiedFinLaw α) (A B : α → Prop)
    [DecidablePred A] [DecidablePred B] :
    max 0 (μ.eventProb A + μ.eventProb B - 1) ≤ μ.eventProb (fun a => A a ∧ B a) ∧
    μ.eventProb (fun a => A a ∧ B a) ≤ min (μ.eventProb A) (μ.eventProb B) := by
  simpa only [eventProb_eq_sum_filter,
    DDF.Foundations.FrechetCouplingAndCommonShock.frechetLower,
    DDF.Foundations.FrechetCouplingAndCommonShock.frechetUpper,
    DDF.Foundations.FrechetCouplingAndCommonShock.eventProb, toCommonShockLaw] using
    DDF.Foundations.FrechetCouplingAndCommonShock.frechet_bounds_of_finite_events
      μ.toCommonShockLaw A B

/-- Measure-theoretic Frechet-Hoeffding bounds for `μ.toMeasure` on any finite
`MeasurableSingletonClass` space. -/
theorem frechet_bounds_toMeasure [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : UnifiedFinLaw α) (A B : Set α) :
    max 0 (μ.toMeasure.real A + μ.toMeasure.real B - 1) ≤ μ.toMeasure.real (A ∩ B) ∧
    μ.toMeasure.real (A ∩ B) ≤ min (μ.toMeasure.real A) (μ.toMeasure.real B) := by
  classical
  rw [toMeasure_real_apply_set μ A, toMeasure_real_apply_set μ B,
    toMeasure_real_apply_set μ (A ∩ B)]
  exact frechet_hoeffding_bounds μ (· ∈ A) (· ∈ B)

end Core

/-- Constructive 2x2 coupling in `UnifiedFinLaw (Bool × Bool)` realizing marginals `(p, q)` and
any target joint probability `t ∈ [max 0 (p + q - 1), min p q]`. -/
noncomputable def couplingOfJoint (p q t : ℝ) (hlo : max 0 (p + q - 1) ≤ t) (hhi : t ≤ min p q) :
    UnifiedFinLaw (Bool × Bool) :=
  ofCommonShockLaw
    (DDF.Foundations.FrechetCouplingAndCommonShock.JointTable2x2.ofJoint p q t hlo hhi).toFiniteLaw

theorem couplingOfJoint_spec (p q t : ℝ) (hlo : max 0 (p + q - 1) ≤ t) (hhi : t ≤ min p q) :
    (couplingOfJoint p q t hlo hhi).eventProb (fun x => x.1 = true) = p ∧
    (couplingOfJoint p q t hlo hhi).eventProb (fun x => x.2 = true) = q ∧
    (couplingOfJoint p q t hlo hhi).eventProb (fun x => x.1 = true ∧ x.2 = true) = t := by
  let hlo' : DDF.Foundations.FrechetCouplingAndCommonShock.frechetLower p q ≤ t := hlo
  let hhi' : t ≤ DDF.Foundations.FrechetCouplingAndCommonShock.frechetUpper p q := hhi
  rcases
    (DDF.Foundations.FrechetCouplingAndCommonShock.JointTable2x2.ofJoint p q t hlo' hhi').toFiniteLaw_events
    with ⟨h1, h2, h11⟩
  rw [DDF.Foundations.FrechetCouplingAndCommonShock.JointTable2x2.ofJoint_marg1] at h1
  rw [DDF.Foundations.FrechetCouplingAndCommonShock.JointTable2x2.ofJoint_marg2] at h2
  rw [DDF.Foundations.FrechetCouplingAndCommonShock.JointTable2x2.ofJoint_p11] at h11
  refine ⟨?_, ?_, ?_⟩
  · simpa only [couplingOfJoint, eventProb_eq_sum_filter,
      DDF.Foundations.FrechetCouplingAndCommonShock.eventProb, ofCommonShockLaw] using h1
  · simpa only [couplingOfJoint, eventProb_eq_sum_filter,
      DDF.Foundations.FrechetCouplingAndCommonShock.eventProb, ofCommonShockLaw] using h2
  · simpa only [couplingOfJoint, eventProb_eq_sum_filter,
      DDF.Foundations.FrechetCouplingAndCommonShock.eventProb, ofCommonShockLaw] using h11

/-- Constructive comonotone (upper extremal) coupling in `UnifiedFinLaw (Bool × Bool)` attaining
`P(A ∩ B) = min p q`. -/
noncomputable def comonotoneCoupling {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    UnifiedFinLaw (Bool × Bool) :=
  couplingOfJoint p q (min p q)
    (DDF.Foundations.FrechetCouplingAndCommonShock.frechetLower_le_frechetUpper hp0 hp1 hq0 hq1)
    le_rfl

/-- Constructive countermonotone (lower extremal) coupling in `UnifiedFinLaw (Bool × Bool)`
attaining `P(A ∩ B) = max 0 (p + q - 1)`. -/
noncomputable def countermonotoneCoupling {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    UnifiedFinLaw (Bool × Bool) :=
  couplingOfJoint p q (max 0 (p + q - 1))
    le_rfl
    (DDF.Foundations.FrechetCouplingAndCommonShock.frechetLower_le_frechetUpper hp0 hp1 hq0 hq1)

theorem comonotoneCoupling_spec {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (comonotoneCoupling hp0 hp1 hq0 hq1).eventProb (fun x => x.1 = true) = p ∧
    (comonotoneCoupling hp0 hp1 hq0 hq1).eventProb (fun x => x.2 = true) = q ∧
    (comonotoneCoupling hp0 hp1 hq0 hq1).eventProb (fun x => x.1 = true ∧ x.2 = true) = min p q :=
  couplingOfJoint_spec p q (min p q)
    (DDF.Foundations.FrechetCouplingAndCommonShock.frechetLower_le_frechetUpper hp0 hp1 hq0 hq1)
    le_rfl

theorem countermonotoneCoupling_spec {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (countermonotoneCoupling hp0 hp1 hq0 hq1).eventProb (fun x => x.1 = true) = p ∧
    (countermonotoneCoupling hp0 hp1 hq0 hq1).eventProb (fun x => x.2 = true) = q ∧
    (countermonotoneCoupling hp0 hp1 hq0 hq1).eventProb (fun x => x.1 = true ∧ x.2 = true) =
      max 0 (p + q - 1) :=
  couplingOfJoint_spec p q (max 0 (p + q - 1))
    le_rfl
    (DDF.Foundations.FrechetCouplingAndCommonShock.frechetLower_le_frechetUpper hp0 hp1 hq0 hq1)

/-- Exact 2-event Frechet-Hoeffding attainability characterization over `UnifiedFinLaw`. -/
theorem frechet_coupling_exact_range (p q t : ℝ) :
    (∃ μ : UnifiedFinLaw (Bool × Bool),
      μ.eventProb (fun x => x.1 = true) = p ∧
      μ.eventProb (fun x => x.2 = true) = q ∧
      μ.eventProb (fun x => x.1 = true ∧ x.2 = true) = t) ↔
      max 0 (p + q - 1) ≤ t ∧ t ≤ min p q := by
  constructor
  · rintro ⟨μ, hp, hq, ht⟩
    have hb := frechet_hoeffding_bounds μ (fun x => x.1 = true) (fun x => x.2 = true)
    rwa [hp, hq, ht] at hb
  · rintro ⟨hlo, hhi⟩
    exact ⟨couplingOfJoint p q t hlo hhi, couplingOfJoint_spec p q t hlo hhi⟩

/-- Exact bridge between `UnifiedFinLaw (Bool × Bool)` and
`LatentCopyNonMonotoneUnanimityTestimony.JointTable`. -/
def ofLatentCopyJointTable {t v : unitInterval}
    (T : DDF.FrontierDiscovery.LatentCopyNonMonotoneUnanimityTestimony.JointTable t v) :
    UnifiedFinLaw (Bool × Bool) where
  prob
    | (true, true) => T.both
    | (true, false) => T.firstOnly
    | (false, true) => T.secondOnly
    | (false, false) => T.neither
  nonneg := by
    rintro ⟨a, b⟩
    cases a <;> cases b
    · exact T.neither_nonneg
    · exact T.secondOnly_nonneg
    · exact T.firstOnly_nonneg
    · exact T.both_nonneg
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    linarith [T.total]

theorem ofLatentCopyJointTable_events {t v : unitInterval}
    (T : DDF.FrontierDiscovery.LatentCopyNonMonotoneUnanimityTestimony.JointTable t v) :
    (ofLatentCopyJointTable T).eventProb (fun x => x.1 = true) = t.val ∧
    (ofLatentCopyJointTable T).eventProb (fun x => x.2 = true) = v.val ∧
    (ofLatentCopyJointTable T).eventProb (fun x => x.1 = true ∧ x.2 = true) = T.both := by
  refine ⟨?_, ?_, ?_⟩
  · unfold eventProb ofLatentCopyJointTable
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false, add_zero]
    exact T.first_marginal
  · unfold eventProb ofLatentCopyJointTable
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false, add_zero]
    exact T.second_marginal
  · unfold eventProb ofLatentCopyJointTable
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.false_eq_true, true_and, false_and, ite_true, ite_false,
      add_zero]

/-! ### Unified `L`-Event Union and All-Avoidance Survival Spine -/

/-- `L`-event all-avoidance (survival) bounds on any `UnifiedFinLaw α`, matching
`FrechetCouplingAndCommonShock.boole_frechet_survival_bounds` and
`AdversarialErrorCouplingEigenThreshold.frechet_boole_bounds`. -/
theorem k_event_survival_bounds {α : Type*} [Fintype α] {L : ℕ} [NeZero L]
    (μ : UnifiedFinLaw α) (E : Fin L → α → Prop) [∀ i, DecidablePred (E i)] :
    μ.eventProb (fun a => ∀ i : Fin L, ¬ E i a) ∈
      Set.Icc
        (max 0 (1 - ∑ i : Fin L, μ.eventProb (E i)))
        (1 - Finset.univ.sup' Finset.univ_nonempty (fun i : Fin L => μ.eventProb (E i))) := by
  have hlo :=
    DDF.Foundations.FrechetCouplingAndCommonShock.boole_frechet_survival_lower
      μ.toCommonShockLaw E
  have hhi :=
    DDF.Foundations.FrechetCouplingAndCommonShock.boole_frechet_survival_le_one_sub_sup'
      μ.toCommonShockLaw E
  refine ⟨?_, ?_⟩
  · simpa only [eventProb_eq_sum_filter,
      DDF.Foundations.FrechetCouplingAndCommonShock.eventProb, toCommonShockLaw] using hlo
  · simpa only [eventProb_eq_sum_filter,
      DDF.Foundations.FrechetCouplingAndCommonShock.eventProb, toCommonShockLaw] using hhi

/-- Dual `L`-event union bounds on any `UnifiedFinLaw α`:
`P(∃ i, E i) ∈ [max_i P(E i), min 1 (∑_i P(E i))]`. -/
theorem k_event_union_bounds {α : Type*} [Fintype α] {L : ℕ} [NeZero L]
    (μ : UnifiedFinLaw α) (E : Fin L → α → Prop) [∀ i, DecidablePred (E i)] :
    μ.eventProb (fun a => ∃ i : Fin L, E i a) ∈
      Set.Icc
        (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin L => μ.eventProb (E i)))
        (min 1 (∑ i : Fin L, μ.eventProb (E i))) := by
  have hs := k_event_survival_bounds μ E
  have hsurv :
      μ.eventProb (fun a => ∀ i : Fin L, ¬ E i a) =
        1 - μ.eventProb (fun a => ∃ i : Fin L, E i a) := by
    have hiff : ∀ a, (∀ i : Fin L, ¬ E i a) ↔ ¬ (∃ i : Fin L, E i a) := by
      intro a
      simp
    have hcongr :
        μ.eventProb (fun a => ∀ i : Fin L, ¬ E i a) =
          μ.eventProb (fun a => ¬ ∃ i : Fin L, E i a) := by
      unfold eventProb
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : ∃ i : Fin L, E i a
      · simp [h]
      · simp [h]
    rw [hcongr, eventProb_compl]
  rw [hsurv] at hs
  refine ⟨by linarith [hs.2], le_min ?_ ?_⟩
  · linarith [hs.1, le_max_left (0 : ℝ) (1 - ∑ i : Fin L, μ.eventProb (E i))]
  · linarith [hs.1, le_max_right (0 : ℝ) (1 - ∑ i : Fin L, μ.eventProb (E i))]

private theorem siteError_toSource_eq {L : ℕ} (μ : UnifiedFinLaw (Fin L → Bool)) (i : Fin L) :
    DDF.FrontierDiscovery.AdversarialErrorCouplingEigenThreshold.siteError μ.toSource i =
      μ.eventProb (fun w => w i = true) := by
  unfold DDF.FrontierDiscovery.AdversarialErrorCouplingEigenThreshold.siteError
  rw [toSource_mass, eventProb_eq_sum_filter]

private theorem exactCopy_toSource_eq {L : ℕ} (μ : UnifiedFinLaw (Fin L → Bool)) :
    DDF.FrontierDiscovery.AdversarialErrorCouplingEigenThreshold.exactCopy μ.toSource =
      μ.eventProb (fun w => ∀ i : Fin L, ¬ (w i = true)) := by
  unfold DDF.FrontierDiscovery.AdversarialErrorCouplingEigenThreshold.exactCopy eventProb
  rw [toSource_mass]
  have hiff : ∀ w : Fin L → Bool, (∀ i : Fin L, ¬ (w i = true)) ↔ w = fun _ => false := by
    intro w
    constructor
    · intro h
      funext i
      cases hwi : w i
      · rfl
      · exact False.elim (h i hwi)
    · intro h i
      rw [h]
      simp
  calc
    μ.prob (fun _ => false)
        = ∑ w : Fin L → Bool, if w = fun _ => false then μ.prob w else 0 := by
          simp
    _ = ∑ w : Fin L → Bool, if ∀ i : Fin L, ¬ (w i = true) then μ.prob w else 0 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases hw : w = fun _ => false
          · rw [ite_eq_left hw, ite_eq_left ((hiff w).mpr hw)]
          · have hnot : ¬ (∀ i : Fin L, ¬ (w i = true)) := fun h => hw ((hiff w).mp h)
            rw [ite_eq_right hw, ite_eq_right hnot]

/-- **Sharp `L`-Event All-Avoidance Range over `UnifiedFinLaw`**:
unifying `AdversarialErrorCouplingEigenThreshold`, `FrechetCouplingAndCommonShock`, and
`LatentCopyNonMonotoneUnanimityTestimony`, the exact set of attainable all-avoidance
probabilities with marginal error rates `e : Fin L → [0, 1]` is precisely
`[max 0 (1 - ∑ i, e i), 1 - max_i e i]`. -/
theorem k_event_survival_exact_range {L : ℕ} [NeZero L] {e : Fin L → ℝ}
    (he : ∀ i, e i ∈ Set.Icc (0 : ℝ) 1) :
    {s : ℝ | ∃ μ : UnifiedFinLaw (Fin L → Bool),
        (∀ i : Fin L, μ.eventProb (fun w => w i = true) = e i) ∧
        μ.eventProb (fun w => ∀ i : Fin L, ¬ (w i = true)) = s} =
      Set.Icc
        (max 0 (1 - ∑ i : Fin L, e i))
        (1 - Finset.univ.sup' Finset.univ_nonempty e) := by
  have hret :=
    DDF.FrontierDiscovery.AdversarialErrorCouplingEigenThreshold.retention_range_over_copy_couplings
      he
  ext s
  constructor
  · rintro ⟨μ, hm, rfl⟩
    have hb := k_event_survival_bounds μ (fun i w => w i = true)
    have hfun : (fun i : Fin L => μ.eventProb (fun w => w i = true)) = e := funext hm
    simpa only [hfun] using hb
  · intro hs
    have hs' : s ∈
        DDF.FrontierDiscovery.AdversarialErrorCouplingEigenThreshold.exactCopy ''
          {p : DDF.FrontierDiscovery.AdversarialErrorCouplingEigenThreshold.CopyLaw L |
            DDF.FrontierDiscovery.AdversarialErrorCouplingEigenThreshold.siteError p = e} := by
      rwa [hret]
    rcases hs' with ⟨p, hp, rfl⟩
    have hrt : (ofSource p).toSource = p := equivSource.right_inv p
    refine ⟨ofSource p, ?_, ?_⟩
    · intro i
      have hi := congrFun hp i
      rw [← hi, ← siteError_toSource_eq (ofSource p) i, hrt]
    · rw [← exactCopy_toSource_eq (ofSource p), hrt]

/-- **Sharp `L`-Event Union Range over `UnifiedFinLaw`**:
for any marginal probabilities `e : Fin L → [0, 1]`, the exact set of attainable union
probabilities `P(∃ i, E i)` is `[max_i e i, min 1 (∑ i, e i)]`. -/
theorem k_event_union_exact_range {L : ℕ} [NeZero L] {e : Fin L → ℝ}
    (he : ∀ i, e i ∈ Set.Icc (0 : ℝ) 1) :
    {u : ℝ | ∃ μ : UnifiedFinLaw (Fin L → Bool),
        (∀ i : Fin L, μ.eventProb (fun w => w i = true) = e i) ∧
        μ.eventProb (fun w => ∃ i : Fin L, w i = true) = u} =
      Set.Icc
        (Finset.univ.sup' Finset.univ_nonempty e)
        (min 1 (∑ i : Fin L, e i)) := by
  have hsurv := k_event_survival_exact_range he
  ext u
  constructor
  · rintro ⟨μ, hm, rfl⟩
    have hb := k_event_union_bounds μ (fun i w => w i = true)
    have hfun : (fun i : Fin L => μ.eventProb (fun w => w i = true)) = e := funext hm
    simpa only [hfun] using hb
  · intro hu
    have h1u : 1 - u ∈ Set.Icc (max 0 (1 - ∑ i : Fin L, e i))
        (1 - Finset.univ.sup' Finset.univ_nonempty e) := by
      refine ⟨max_le ?_ ?_, by linarith [hu.1]⟩
      · linarith [hu.2, min_le_left (1 : ℝ) (∑ i : Fin L, e i)]
      · linarith [hu.2, min_le_right (1 : ℝ) (∑ i : Fin L, e i)]
    rw [← hsurv] at h1u
    rcases h1u with ⟨μ, hm, hmu⟩
    refine ⟨μ, hm, ?_⟩
    have hcomp :
        μ.eventProb (fun w => ∀ i : Fin L, ¬ (w i = true)) =
          1 - μ.eventProb (fun w => ∃ i : Fin L, w i = true) := by
      have hcongr :
          μ.eventProb (fun w => ∀ i : Fin L, ¬ (w i = true)) =
            μ.eventProb (fun w => ¬ ∃ i : Fin L, w i = true) := by
        unfold eventProb
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h : ∃ i : Fin L, w i = true
        · simp [h]
        · simp [h]
      rw [hcongr, eventProb_compl]
    linarith

end UnifiedFinLaw

end UnifiedFiniteProbability

/-! ## Part 3: Sharpness of `AumannWassersteinDisagreementBound` on Informative Partitions -/

section InformativeAumannWassersteinSharpness

open Finset
open DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement
open DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality
open DDF.FrontierDiscovery.AumannWassersteinDisagreementBound

noncomputable section

attribute [local instance] lineMetric

/-- Agent 1's partition classifier on `Fin 6`: cells `{0, 2}`, `{1, 3}`, and `{4, 5}`. -/
def infoClassP : Fin 6 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2

/-- Agent 2's partition classifier on `Fin 6`: cells `{0, 3}`, `{1, 2}`, `{4}`, and `{5}`. -/
def infoClassQ : Fin 6 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 3

/-- Non-trivial informative knowledge partition `P` for Agent 1 on `Fin 6`. -/
def infoPartitionP : Setoid (Fin 6) := Setoid.ker infoClassP

/-- Non-trivial informative knowledge partition `Q` for Agent 2 on `Fin 6`. -/
def infoPartitionQ : Setoid (Fin 6) := Setoid.ker infoClassQ

/-- Strictly positive prior `μ` for Agent 1 on `Fin 6`:
weights `(2, 10, 14, 6, 4, 4) / 40`. On `C₀ = {0, 1, 2, 3}`, both `P`-cells `{0, 2}` and
`{1, 3}` have exact conditional expectation `7 / 4`, while `{4, 5}` has expectation `9 / 2`. -/
def infoPriorMu : Prior (Fin 6) where
  weight
    | ⟨0, _⟩ => 2 / 40
    | ⟨1, _⟩ => 10 / 40
    | ⟨2, _⟩ => 14 / 40
    | ⟨3, _⟩ => 6 / 40
    | ⟨4, _⟩ => 4 / 40
    | ⟨5, _⟩ => 4 / 40
  positive := by
    intro x
    fin_cases x <;> norm_num
  normalized := by
    rw [Fin.sum_univ_six]
    norm_num

/-- Strictly positive prior `ν` for Agent 2 on `Fin 6`:
weights `(7, 15, 5, 5, 4, 4) / 40`. On `C₀ = {0, 1, 2, 3}`, both `Q`-cells `{0, 3}` and
`{1, 2}` have exact conditional expectation `5 / 4`, while `{4}` gives `4` and `{5}` gives `5`. -/
def infoPriorNu : Prior (Fin 6) where
  weight
    | ⟨0, _⟩ => 7 / 40
    | ⟨1, _⟩ => 15 / 40
    | ⟨2, _⟩ => 5 / 40
    | ⟨3, _⟩ => 5 / 40
    | ⟨4, _⟩ => 4 / 40
    | ⟨5, _⟩ => 4 / 40
  positive := by
    intro x
    fin_cases x <;> norm_num
  normalized := by
    rw [Fin.sum_univ_six]
    norm_num

/-- Coordinate score `h(i) = i` on `Fin 6`, isometric and hence 1-Lipschitz for `lineMetric 6`. -/
def infoScore (i : Fin 6) : ℝ := (i.val : ℝ)

theorem infoScore_isOneLipschitz : IsOneLipschitz infoScore := by
  intro x y
  exact le_rfl

private theorem infoStep_preserves_lt4 {a b : Fin 6}
    (e : infoPartitionP.r a b ∨ infoPartitionQ.r a b) : a.val < 4 ↔ b.val < 4 := by
  rcases e with hp | hq
  · change infoClassP a = infoClassP b at hp
    fin_cases a <;> fin_cases b <;> simp [infoClassP] at hp ⊢
  · change infoClassQ a = infoClassQ b at hq
    fin_cases a <;> fin_cases b <;> simp [infoClassQ] at hq ⊢

/-- Exact characterization of the common-knowledge meet partition:
the two components are `{0, 1, 2, 3}` and `{4, 5}`. -/
theorem infoMeet_iff (x y : Fin 6) :
    (meet infoPartitionP infoPartitionQ).r x y ↔ (x.val < 4 ↔ y.val < 4) := by
  constructor
  · intro h
    induction h with
    | single e => exact infoStep_preserves_lt4 e
    | tail _ e ih => exact ih.trans (infoStep_preserves_lt4 e)
  · intro h
    have h02 : (meet infoPartitionP infoPartitionQ).r 0 2 :=
      Relation.TransGen.single (Or.inl rfl)
    have h21 : (meet infoPartitionP infoPartitionQ).r 2 1 :=
      Relation.TransGen.single (Or.inr rfl)
    have h13 : (meet infoPartitionP infoPartitionQ).r 1 3 :=
      Relation.TransGen.single (Or.inl rfl)
    have h01 : (meet infoPartitionP infoPartitionQ).r 0 1 := h02.trans h21
    have h03 : (meet infoPartitionP infoPartitionQ).r 0 3 := h01.trans h13
    have h45 : (meet infoPartitionP infoPartitionQ).r 4 5 :=
      Relation.TransGen.single (Or.inl rfl)
    have hto0 : ∀ z : Fin 6, z.val < 4 → (meet infoPartitionP infoPartitionQ).r 0 z := by
      intro z hz
      fin_cases z
      · exact (meet infoPartitionP infoPartitionQ).refl 0
      · exact h01
      · exact h02
      · exact h03
      · simp at hz
      · simp at hz
    have hto4 : ∀ z : Fin 6, ¬ z.val < 4 → (meet infoPartitionP infoPartitionQ).r 4 z := by
      intro z hz
      fin_cases z
      · simp at hz
      · simp at hz
      · simp at hz
      · simp at hz
      · exact (meet infoPartitionP infoPartitionQ).refl 4
      · exact h45
    by_cases hx : x.val < 4
    · have hy : y.val < 4 := h.mp hx
      exact (meet infoPartitionP infoPartitionQ).trans
        ((meet infoPartitionP infoPartitionQ).symm (hto0 x hx)) (hto0 y hy)
    · have hy : ¬ y.val < 4 := fun hlt => hx (h.mpr hlt)
      exact (meet infoPartitionP infoPartitionQ).trans
        ((meet infoPartitionP infoPartitionQ).symm (hto4 x hx)) (hto4 y hy)

private theorem infoCellP_0 : cell infoPartitionP 0 = {0, 2} := by
  ext x
  rw [mem_cell]
  change infoClassP 0 = infoClassP x ↔ x ∈ ({0, 2} : Finset (Fin 6))
  fin_cases x <;> simp [infoClassP]

private theorem infoCellP_1 : cell infoPartitionP 1 = {1, 3} := by
  ext x
  rw [mem_cell]
  change infoClassP 1 = infoClassP x ↔ x ∈ ({1, 3} : Finset (Fin 6))
  fin_cases x <;> simp [infoClassP]

private theorem infoCellP_2 : cell infoPartitionP 2 = {0, 2} := by
  ext x
  rw [mem_cell]
  change infoClassP 2 = infoClassP x ↔ x ∈ ({0, 2} : Finset (Fin 6))
  fin_cases x <;> simp [infoClassP]

private theorem infoCellP_3 : cell infoPartitionP 3 = {1, 3} := by
  ext x
  rw [mem_cell]
  change infoClassP 3 = infoClassP x ↔ x ∈ ({1, 3} : Finset (Fin 6))
  fin_cases x <;> simp [infoClassP]

private theorem infoCellP_4 : cell infoPartitionP 4 = {4, 5} := by
  ext x
  rw [mem_cell]
  change infoClassP 4 = infoClassP x ↔ x ∈ ({4, 5} : Finset (Fin 6))
  fin_cases x <;> simp [infoClassP]

private theorem infoCellQ_0 : cell infoPartitionQ 0 = {0, 3} := by
  ext x
  rw [mem_cell]
  change infoClassQ 0 = infoClassQ x ↔ x ∈ ({0, 3} : Finset (Fin 6))
  fin_cases x <;> simp [infoClassQ]

private theorem infoCellQ_1 : cell infoPartitionQ 1 = {1, 2} := by
  ext x
  rw [mem_cell]
  change infoClassQ 1 = infoClassQ x ↔ x ∈ ({1, 2} : Finset (Fin 6))
  fin_cases x <;> simp [infoClassQ]

private theorem infoCellQ_2 : cell infoPartitionQ 2 = {1, 2} := by
  ext x
  rw [mem_cell]
  change infoClassQ 2 = infoClassQ x ↔ x ∈ ({1, 2} : Finset (Fin 6))
  fin_cases x <;> simp [infoClassQ]

private theorem infoCellQ_3 : cell infoPartitionQ 3 = {0, 3} := by
  ext x
  rw [mem_cell]
  change infoClassQ 3 = infoClassQ x ↔ x ∈ ({0, 3} : Finset (Fin 6))
  fin_cases x <;> simp [infoClassQ]

private theorem infoCellQ_4 : cell infoPartitionQ 4 = {4} := by
  ext x
  rw [mem_cell]
  change infoClassQ 4 = infoClassQ x ↔ x ∈ ({4} : Finset (Fin 6))
  fin_cases x <;> simp [infoClassQ]

private theorem infoCellQ_5 : cell infoPartitionQ 5 = {5} := by
  ext x
  rw [mem_cell]
  change infoClassQ 5 = infoClassQ x ↔ x ∈ ({5} : Finset (Fin 6))
  fin_cases x <;> simp [infoClassQ]

private theorem infoCellMeet_0 :
    cell (meet infoPartitionP infoPartitionQ) 0 = {0, 1, 2, 3} := by
  ext x
  rw [mem_cell, infoMeet_iff]
  fin_cases x <;> simp

theorem infoCellMean_mu_on_C0 (x : Fin 6) (hx : x.val < 4) :
    cellMean infoPriorMu infoPartitionP infoScore x = 7 / 4 := by
  fin_cases x
  · simp [cellMean, mass, infoCellP_0, infoPriorMu, infoScore]; norm_num
  · simp [cellMean, mass, infoCellP_1, infoPriorMu, infoScore]; norm_num
  · simp [cellMean, mass, infoCellP_2, infoPriorMu, infoScore]; norm_num
  · simp [cellMean, mass, infoCellP_3, infoPriorMu, infoScore]; norm_num
  · simp at hx
  · simp at hx

theorem infoCellMean_mu_4 :
    cellMean infoPriorMu infoPartitionP infoScore 4 = 9 / 2 := by
  simp [cellMean, mass, infoCellP_4, infoPriorMu, infoScore]
  norm_num

theorem infoCellMean_nu_on_C0 (x : Fin 6) (hx : x.val < 4) :
    cellMean infoPriorNu infoPartitionQ infoScore x = 5 / 4 := by
  fin_cases x
  · simp [cellMean, mass, infoCellQ_0, infoPriorNu, infoScore]; norm_num
  · simp [cellMean, mass, infoCellQ_1, infoPriorNu, infoScore]; norm_num
  · simp [cellMean, mass, infoCellQ_2, infoPriorNu, infoScore]; norm_num
  · simp [cellMean, mass, infoCellQ_3, infoPriorNu, infoScore]; norm_num
  · simp at hx
  · simp at hx

theorem infoCellMean_nu_4 :
    cellMean infoPriorNu infoPartitionQ infoScore 4 = 4 := by
  simp [cellMean, mass, infoCellQ_4, infoPriorNu, infoScore]

theorem infoCellMean_nu_5 :
    cellMean infoPriorNu infoPartitionQ infoScore 5 = 5 := by
  simp [cellMean, mass, infoCellQ_5, infoPriorNu, infoScore]

theorem info_commonKnowledge_reports :
    CommonKnowledge infoPartitionP infoPartitionQ
      (ReportsWithin infoPriorMu infoPriorNu infoPartitionP infoPartitionQ
        infoScore (7 / 4) (5 / 4) 0 0) 0 := by
  intro x hx
  have hx4 : x.val < 4 := (infoMeet_iff 0 x).mp hx |>.mp (by decide)
  simp [ReportsWithin, infoCellMean_mu_on_C0 x hx4, infoCellMean_nu_on_C0 x hx4]

private theorem infoMassMu_C0 :
    mass infoPriorMu (cell (meet infoPartitionP infoPartitionQ) 0) = 32 / 40 := by
  simp [mass, infoCellMeet_0, infoPriorMu]
  norm_num

private theorem infoMassNu_C0 :
    mass infoPriorNu (cell (meet infoPartitionP infoPartitionQ) 0) = 32 / 40 := by
  simp [mass, infoCellMeet_0, infoPriorNu]
  norm_num

/-- Exact Wasserstein-1 distance `1 / 2` between the two conditional laws on the non-trivial
common-knowledge component `{0, 1, 2, 3}`. -/
theorem info_wasserstein_eq_half :
    wasserstein1
      (conditionalLaw infoPriorMu (meet infoPartitionP infoPartitionQ) 0)
      (conditionalLaw infoPriorNu (meet infoPartitionP infoPartitionQ) 0) = 1 / 2 := by
  rw [wasserstein1_1d_cdf_exact]
  simp only [show 6 - 1 = 5 by decide, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [cdf, prefixMass, Fin.sum_univ_six, conditionalLaw]
  rw [infoMassMu_C0, infoMassNu_C0, infoCellMeet_0]
  simp only [infoPriorMu, infoPriorNu]
  norm_num

/-- Both knowledge partitions are strictly non-trivial, mutually distinct, strictly refine their
common-knowledge meet, and their meet strictly refines the trivial partition `⊤`. -/
theorem infoPartitions_nontrivial :
    infoPartitionP ≠ ⊥ ∧ infoPartitionP ≠ ⊤ ∧
    infoPartitionQ ≠ ⊥ ∧ infoPartitionQ ≠ ⊤ ∧
    infoPartitionP ≠ infoPartitionQ ∧
    infoPartitionP ≠ meet infoPartitionP infoPartitionQ ∧
    infoPartitionQ ≠ meet infoPartitionP infoPartitionQ ∧
    meet infoPartitionP infoPartitionQ ≠ ⊤ ∧
    cell infoPartitionP 0 ≠ cell infoPartitionP 1 ∧
    cell infoPartitionQ 0 ≠ cell infoPartitionQ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h02 : (⊥ : Setoid (Fin 6)).r 0 2 := by
      rw [← h]
      rfl
    change (0 : Fin 6) = 2 at h02
    exact absurd h02 (by decide)
  · intro h
    have h01 : infoPartitionP.r 0 1 := by
      rw [h]
      trivial
    change infoClassP 0 = infoClassP 1 at h01
    exact absurd h01 (by decide)
  · intro h
    have h03 : (⊥ : Setoid (Fin 6)).r 0 3 := by
      rw [← h]
      rfl
    change (0 : Fin 6) = 3 at h03
    exact absurd h03 (by decide)
  · intro h
    have h01 : infoPartitionQ.r 0 1 := by
      rw [h]
      trivial
    change infoClassQ 0 = infoClassQ 1 at h01
    exact absurd h01 (by decide)
  · intro h
    have h02 : infoPartitionQ.r 0 2 := by
      rw [← h]
      rfl
    change infoClassQ 0 = infoClassQ 2 at h02
    exact absurd h02 (by decide)
  · intro h
    have h01 : infoPartitionP.r 0 1 := by
      rw [h, infoMeet_iff]
      decide
    change infoClassP 0 = infoClassP 1 at h01
    exact absurd h01 (by decide)
  · intro h
    have h02 : infoPartitionQ.r 0 2 := by
      rw [h, infoMeet_iff]
      decide
    change infoClassQ 0 = infoClassQ 2 at h02
    exact absurd h02 (by decide)
  · intro h
    have h04 : (meet infoPartitionP infoPartitionQ).r 0 4 := by
      rw [h]
      trivial
    exact absurd ((infoMeet_iff 0 4).mp h04) (by decide)
  · rw [infoCellP_0, infoCellP_1]
    decide
  · rw [infoCellQ_0, infoCellQ_1]
    decide

/-- **Sharpness on Non-Trivial Informative Partitions (`informative_partition_attains_wasserstein`)**:
there exists an explicit finite metric world space (`Fin 6` with `lineMetric 6`) equipped with
genuinely informative, strictly refining knowledge partitions `P` and `Q` (multiple distinct
cells per agent inside the active component, genuine common-knowledge component refinement
`P < meet P Q < ⊤` and `Q < meet P Q < ⊤`, and non-constant private beliefs for both agents)
where exact commonly-known reports attain `|p - q| = W₁(μ|comp, ν|comp)` with strictly positive
`W₁ > 0`. -/
theorem informative_partition_attains_wasserstein :
    ∃ (μ ν : Prior (Fin 6)) (P Q : Setoid (Fin 6)) (w : Fin 6) (h : Fin 6 → ℝ) (p q : ℝ),
      P ≠ ⊥ ∧ P ≠ ⊤ ∧ Q ≠ ⊥ ∧ Q ≠ ⊤ ∧ P ≠ Q ∧
      P ≠ meet P Q ∧ Q ≠ meet P Q ∧ meet P Q ≠ ⊤ ∧
      (cell P 0 ≠ cell P 1 ∧ cell Q 0 ≠ cell Q 1) ∧
      (∃ x y, cellMean μ P h x ≠ cellMean μ P h y) ∧
      (∃ x y, cellMean ν Q h x ≠ cellMean ν Q h y) ∧
      IsOneLipschitz h ∧
      CommonKnowledge P Q (ReportsWithin μ ν P Q h p q 0 0) w ∧
      0 < wasserstein1 (conditionalLaw μ (meet P Q) w) (conditionalLaw ν (meet P Q) w) ∧
      |p - q| = wasserstein1 (conditionalLaw μ (meet P Q) w) (conditionalLaw ν (meet P Q) w) := by
  obtain ⟨hPbot, hPtop, hQbot, hQtop, hPQ, hPmeet, hQmeet, hmeetTop, hcellP, hcellQ⟩ :=
    infoPartitions_nontrivial
  refine ⟨infoPriorMu, infoPriorNu, infoPartitionP, infoPartitionQ, 0, infoScore, 7 / 4, 5 / 4,
    hPbot, hPtop, hQbot, hQtop, hPQ, hPmeet, hQmeet, hmeetTop, ⟨hcellP, hcellQ⟩,
    ⟨0, 4, ?_⟩, ⟨0, 4, ?_⟩, infoScore_isOneLipschitz, info_commonKnowledge_reports, ?_, ?_⟩
  · rw [infoCellMean_mu_on_C0 0 (by decide), infoCellMean_mu_4]
    norm_num
  · rw [infoCellMean_nu_on_C0 0 (by decide), infoCellMean_nu_4]
    norm_num
  · rw [info_wasserstein_eq_half]
    norm_num
  · rw [info_wasserstein_eq_half]
    norm_num

/-- Even when restricted strictly to non-trivial informative partitions with genuine component
refinement and non-constant beliefs, any uniform multiplier `k` in the Aumann-Wasserstein
disagreement bound must satisfy `1 ≤ k`. -/
theorem one_le_uniform_coefficient_informative (k : ℝ)
    (hbound : ∀ (μ ν : Prior (Fin 6)) (P Q : Setoid (Fin 6)) (w : Fin 6)
      (h : Fin 6 → ℝ) (p q : ℝ),
      P ≠ ⊥ → P ≠ ⊤ → Q ≠ ⊥ → Q ≠ ⊤ → P ≠ meet P Q → Q ≠ meet P Q → meet P Q ≠ ⊤ →
      (∃ x y, cellMean μ P h x ≠ cellMean μ P h y) →
      (∃ x y, cellMean ν Q h x ≠ cellMean ν Q h y) →
      IsOneLipschitz h →
      CommonKnowledge P Q (ReportsWithin μ ν P Q h p q 0 0) w →
      |p - q| ≤ k * wasserstein1 (conditionalLaw μ (meet P Q) w)
        (conditionalLaw ν (meet P Q) w)) :
    1 ≤ k := by
  obtain ⟨μ, ν, P, Q, w, h, p, q, hPbot, hPtop, hQbot, hQtop, _, hPmeet, hQmeet, hmeetTop,
    _, hncP, hncQ, hLip, hCK, hWpos, hatt⟩ := informative_partition_attains_wasserstein
  have hk := hbound μ ν P Q w h p q hPbot hPtop hQbot hQtop hPmeet hQmeet hmeetTop
    hncP hncQ hLip hCK
  rw [hatt] at hk
  exact (mul_le_mul_iff_left₀ hWpos).mp (by simpa only [one_mul] using hk)

end

end InformativeAumannWassersteinSharpness

/-! ## Part 4: Master Theorem -/

/-- **Master Theorem (`unified_probability_and_cslib_phase_soundness_master`)**:
unifies all three foundational upgrades in one theorem:
1. General soundness for Cslib's `PhaseSpace`, exact-zero charge-balance corollary, and strict
   insufficiency of charge balance via explicit countermodel phase spaces;
2. Unified finite probability carrier equivalence to Mathlib `PMF`, measure-theoretic
   `no_free_gain` and Frechet-Hoeffding lifts, constructive 2-event comonotone/countermonotone
   attainment, and sharp `L`-event union and survival ranges;
3. Sharp attainment of the Aumann-Wasserstein disagreement bound with unit coefficient `1` on
   genuinely informative, strictly refining knowledge partitions. -/
theorem unified_probability_and_cslib_phase_soundness_master :
    (∀ {P Atom : Type} [Cslib.Logic.CLL.PhaseSpace P]
      (v : Atom → Cslib.Logic.CLL.PhaseSpace.Fact P) {Γ : Cslib.Logic.CLL.Sequent Atom},
      Cslib.Logic.CLL.Proof Γ → (interpSequent v Γ).IsValid) ∧
    (∃ Γ : Cslib.Logic.CLL.Sequent Bool,
      (∀ v : Bool → ℤ,
        DDF.Foundations.NonFungibleMatchingAndPhase.IntPhase.context .exactZero v Γ = .elem 0) ∧
      IsEmpty (Cslib.Logic.CLL.Proof Γ)) ∧
    (∀ {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
      (P Q : UnifiedFinLaw α), (∀ a, 0 < Q.toMeasure.real {a}) →
      (∫ a, P.toMeasure.real {a} / Q.toMeasure.real {a} ∂Q.toMeasure) = 1 ∧
      ((∃ a, 1 < P.toMeasure.real {a} / Q.toMeasure.real {a}) →
        ∃ b, P.toMeasure.real {b} / Q.toMeasure.real {b} < 1)) ∧
    (∀ (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1),
      (UnifiedFinLaw.comonotoneCoupling hp0 hp1 hq0 hq1).eventProb
        (fun x => x.1 = true ∧ x.2 = true) = min p q ∧
      (UnifiedFinLaw.countermonotoneCoupling hp0 hp1 hq0 hq1).eventProb
        (fun x => x.1 = true ∧ x.2 = true) = max 0 (p + q - 1)) ∧
    (∀ {L : ℕ} [NeZero L] {e : Fin L → ℝ}, (∀ i, e i ∈ Set.Icc (0 : ℝ) 1) →
      {s : ℝ | ∃ μ : UnifiedFinLaw (Fin L → Bool),
          (∀ i : Fin L, μ.eventProb (fun w => w i = true) = e i) ∧
          μ.eventProb (fun w => ∀ i : Fin L, ¬ (w i = true)) = s} =
        Set.Icc
          (max 0 (1 - ∑ i : Fin L, e i))
          (1 - Finset.univ.sup' Finset.univ_nonempty e)) ∧
    (letI := DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.lineMetric 6
     ∃ (μ ν : DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement.Prior (Fin 6))
       (P Q : Setoid (Fin 6)) (w : Fin 6) (h : Fin 6 → ℝ) (p q : ℝ),
       P ≠ ⊥ ∧ P ≠ ⊤ ∧ Q ≠ ⊥ ∧ Q ≠ ⊤ ∧ P ≠ Q ∧
       P ≠ DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement.meet P Q ∧
       Q ≠ DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement.meet P Q ∧
       DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement.meet P Q ≠ ⊤ ∧
       DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.IsOneLipschitz h ∧
       DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement.CommonKnowledge P Q
         (DDF.FrontierDiscovery.AumannWassersteinDisagreementBound.ReportsWithin μ ν P Q h p q 0 0) w ∧
       0 < DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.wasserstein1
         (DDF.FrontierDiscovery.AumannWassersteinDisagreementBound.conditionalLaw μ
           (DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement.meet P Q) w)
         (DDF.FrontierDiscovery.AumannWassersteinDisagreementBound.conditionalLaw ν
           (DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement.meet P Q) w) ∧
       |p - q| = DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.wasserstein1
         (DDF.FrontierDiscovery.AumannWassersteinDisagreementBound.conditionalLaw μ
           (DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement.meet P Q) w)
         (DDF.FrontierDiscovery.AumannWassersteinDisagreementBound.conditionalLaw ν
           (DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement.meet P Q) w)) := by
  refine ⟨fun v _ p => phaseSpace_sound v p, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨balancedUnprovableSequent true,
      fun v => balancedUnprovableSequent_charge_zero .exactZero v true,
      balancedUnprovableSequent_not_provable true⟩
  · intro _ _ _ _ P Q hQ
    exact UnifiedFinLaw.no_free_gain_measure P Q hQ
  · intro p q hp0 hp1 hq0 hq1
    exact ⟨(UnifiedFinLaw.comonotoneCoupling_spec hp0 hp1 hq0 hq1).2.2,
      (UnifiedFinLaw.countermonotoneCoupling_spec hp0 hp1 hq0 hq1).2.2⟩
  · intro _ _ _ he
    exact UnifiedFinLaw.k_event_survival_exact_range he
  · let _ := DDF.FrontierDiscovery.OptimalTransportKantorovichWassersteinDuality.lineMetric 6
    obtain ⟨μ, ν, P, Q, w, h, p, q, hPbot, hPtop, hQbot, hQtop, hPQ, hPmeet, hQmeet, hmeetTop,
      _, _, _, hLip, hCK, hWpos, hatt⟩ := informative_partition_attains_wasserstein
    exact ⟨μ, ν, P, Q, w, h, p, q, hPbot, hPtop, hQbot, hQtop, hPQ, hPmeet, hQmeet, hmeetTop,
      hLip, hCK, hWpos, hatt⟩

end DDF.Foundations.UnifiedProbabilityAndCslibPhaseSoundness

/- Compile-time axiom firewall: verify every theorem in this module depends only on
`propext`, `Classical.choice`, and `Quot.sound`. -/
open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in (← getEnv).constants.map₂ do
    if info.isTheorem then
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on disallowed axiom {dep}"
