/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.History.CanonFormationAndTextualTransmission
import DDF.FrontierDiscovery.StemmaObstructionHittingSetAndModalDepthLimit
import DDF.FrontierDiscovery.InteriorBosonicEPNIAndDirichletToNeumannInversion
import DDF.Biology.NeuralCodingAndPlasticity
import DDF.FrontierDiscovery.GridPhaseSynchronizationAndFaultCurrent
import DDF.Extensions.AlgorithmicRecourseAndDueProcess
import DDF.FrontierDiscovery.GraphColoringChromaticPolynomialAndLovaszBounds
import DDF.FrontierDiscovery.ObservedCurrentTURAndRedundantResetHeat
import DDF.FrontierDiscovery.TypedMoralRepairHallBoundary
import DDF.Reality.TypedBridgeConstitution
import DDF.Meta.KernelHygieneAndVacuityAudit

/-!
# Electrical stemmatics, appeals silos and collective pinning

Four finite experiments distinguish what an observation preserves from what its
underlying mechanism permits. A four-terminal conductivity experiment uses the
same three variable markers as the contaminated collation. A docket encoder
must resolve the bearer inside an adjacent file. A binary memory samples only
sixteen points of a continuous phase potential. A log reversal and a program
pass each require an explicit rule for interpreting the observed outcome.

This module belongs to systems theology.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.ElectricalStemmaticsAppealsSiloAndPinning

open Finset
open scoped BigOperators
open DDF.History.CanonFormationAndTextualTransmission
open DDF.FrontierDiscovery.StemmaObstructionHittingSetAndModalDepthLimit
open DDF.Foundations.CausalGraphsAndProvenance (RankedDAG)
open DDF.FrontierDiscovery.InteriorBosonicEPNIAndDirichletToNeumannInversion
  (ConductivityNetwork dtnMap laplacian laplacianBB laplacianBI laplacianIB laplacianII)

noncomputable section

/-! ## Four manuscript collations and boundary measurements -/

abbrev Tip := Fin 4

def cleanReading (m i : Tip) : Bool := decide (m = i)

def mixedReading (m i : Tip) : Bool := decide (m = 3 ∨ i = 0 ∨ i.val = m.val + 1)

def disagreement (read : Tip → Tip → Bool) (i j : Tip) : ℕ :=
  (univ.filter fun m => read m i ≠ read m j).card

theorem clean_catalogue_is_four_leaf_star :
    catalogue cleanReading = insert univ (univ.image fun i : Tip => {i}) := by decide

theorem clean_star_realized : HasResolvedMarkedStemma cleanReading := by
  have lam : Laminar (catalogue cleanReading) := by unfold Laminar; decide
  obtain ⟨T, tip, E, h⟩ := realize_laminar cleanReading (fun m => ⟨m, by simp [cleanReading]⟩) lam
  exact ⟨_, _, T, tip, E, h⟩

private theorem mixed_catalogue_not_laminar : ¬ Laminar (catalogue mixedReading) := by
  unfold Laminar
  decide

theorem contaminated_excludes_every_stemma {W : Type*} {G : RankedDAG W}
    (T : Stemma G) (tip : Tip → W) (E : Tip → ConjunctiveError G) :
    collation tip E ≠ mixedReading := by
  intro h
  have lam := laminar_of_stemma T tip E
  rw [h] at lam
  exact mixed_catalogue_not_laminar lam

def mixedRow (m : Tip) : Finset Tip := univ.filter fun i => mixedReading m i = true

theorem exact_collation_rows :
    (∀ m : Tip, (univ.filter fun i => cleanReading m i = true) = {m}) ∧
    mixedRow 0 = {0, 1} ∧ mixedRow 1 = {0, 2} ∧ mixedRow 2 = {0, 3} ∧ mixedRow 3 = univ := by
  decide

/-- Tip zero hits every crossing. Any repair must meet the crossing on 0, 1, 2. -/
theorem one_tip_is_exact_repair_cost :
    IsLeast {k : ℕ | ∃ D : Finset Tip, D.card = k ∧ (∃ i, i ∉ D) ∧
      HasResolvedMarkedStemma (restrictedTable mixedRow D)} 1 := by
  have alive : ∃ i : Tip, i ∉ ({0} : Finset Tip) := ⟨1, by decide⟩
  have cuts : HitsCrossingTriples mixedRow {0} := by
    rintro a b ⟨i,j,k⟩
    exact (by
      unfold TipTriple.Crosses TipTriple.tips
      decide : ∀ (a b i j k : Tip), (TipTriple.mk i j k).Crosses (mixedRow a) (mixedRow b) →
        (({0} : Finset Tip) ∩ (TipTriple.mk i j k).tips).Nonempty) a b i j k
  refine ⟨⟨{0}, by decide, alive, (tip_deletion_repairs_stemma_iff_hits_crossing_triples
    mixedRow {0} alive).2 cuts⟩, ?_⟩
  rintro k ⟨D, rfl, surviving, tree⟩
  have hits := (tip_deletion_repairs_stemma_iff_hits_crossing_triples mixedRow D surviving).1 tree
  have met := hits 0 1 ⟨0,1,2⟩ (by unfold TipTriple.Crosses; decide)
  exact card_pos.mpr (met.mono inter_subset_left)

theorem pairwise_disagreement_tie : ∀ i j : Tip, i ≠ j →
    disagreement cleanReading i j = 2 ∧ disagreement mixedReading i j = 2 := by decide

/-- The odd vertices are 111, 100, 010 and 001 in manuscript order.
Interior vertex j has the three complementary readings of terminal j. -/
def oddVertex (i : Tip) (k : Fin 3) : Bool := mixedReading k.castSucc i

def cubeDistance (i j : Tip) : ℕ :=
  (univ.filter fun k : Fin 3 => oddVertex i k ≠ !(oddVertex j k)).card

private theorem cube_edge : ∀ i j, cubeDistance i j = 1 ↔ i ≠ j := by decide

/-- Each nonzero entry joins the two sides of the bipartition. -/
def bipartiteNetwork {n : ℕ} (g : Tip → Fin n → ℝ) (hg : ∀ i j, 0 ≤ g i j) :
    ConductivityNetwork Tip (Fin n) where
  cond
    | .inl i, .inr j | .inr j, .inl i => g i j
    | _, _ => 0
  symm u v := by cases u <;> cases v <;> rfl
  nonneg u v := by cases u <;> cases v <;> first | exact hg _ _ | exact le_rfl

def starNetwork4 := bipartiteNetwork (n := 1) (fun _ _ => 1) (by intros; norm_num)

def starCluster : Tip ⊕ Fin 1 → {A : Finset Tip // A ∈ catalogue cleanReading}
  | .inl i => ⟨{i}, mem_catalogue.mpr (Or.inr (Or.inl ⟨i, rfl⟩))⟩
  | .inr _ => ⟨univ, mem_catalogue.mpr (Or.inl rfl)⟩

private def starArc : Tip ⊕ Fin 1 → Tip ⊕ Fin 1 → Bool
  | .inr _, .inl _ => true
  | _, _ => false

open scoped Classical in
/-- The hub is the full sampled clade and leaf i is the singleton clade {i}.
Forgetting the direction of a copying edge gives exactly a unit resistor. -/
theorem clean_tree_edges_are_star_resistors :
    Function.Bijective starCluster ∧ ∀ u v, starNetwork4.cond u v =
      if (clusterDAG (catalogue cleanReading)).edges (starCluster u) (starCluster v) ∨
         (clusterDAG (catalogue cleanReading)).edges (starCluster v) (starCluster u)
      then 1 else 0 := by
  have arc : ∀ u v, (clusterDAG (catalogue cleanReading)).edges (starCluster u) (starCluster v) ↔
      starArc u v = true := by
    change ∀ u v, starCluster v ⋖ starCluster u ↔ _
    unfold CovBy
    decide
  refine ⟨⟨by decide, by decide⟩, fun u v => ?_⟩
  simp only [arc]
  cases u <;> cases v <;> norm_num [starNetwork4, bipartiteNetwork, starArc]

def cubeNetwork := bipartiteNetwork (n := 4)
  (fun i j => if cubeDistance i j = 1 then 3 / 8 else 0) (by intros; split <;> norm_num)

def cubeBits : Tip ⊕ Tip → Fin 3 → Bool
  | .inl i => oddVertex i
  | .inr i => fun k => !(oddVertex i k)

private def cubeEdge : Tip ⊕ Tip → Tip ⊕ Tip → Bool
  | .inl i, .inr j | .inr j, .inl i => decide (cubeDistance i j = 1)
  | _, _ => false

theorem cube_is_three_bit_graph :
    Function.Bijective cubeBits ∧ ∀ u v, cubeNetwork.cond u v =
      if (univ.filter fun k => cubeBits u k ≠ cubeBits v k).card = 1 then 3/8 else 0 := by
  have edges : ∀ u v, cubeEdge u v = true ↔
      (univ.filter fun k => cubeBits u k ≠ cubeBits v k).card = 1 := by decide
  refine ⟨⟨by decide, by decide⟩, fun u v => ?_⟩
  simp only [← edges]
  cases u <;> cases v <;> simp [cubeEdge, cubeNetwork, bipartiteNetwork]

/-- Subtract the mean of the four prescribed boundary potentials. -/
def boundaryProjection : Matrix Tip Tip ℝ :=
  1 - Matrix.of (fun _ _ => (1 : ℝ) / 4)

private theorem star_inverse :
    (laplacianII starNetwork4)⁻¹ = Matrix.of (fun _ _ => (1 : ℝ) / 4) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i; fin_cases j
  norm_num [Matrix.mul_apply, laplacianII, laplacian, Matrix.toBlocks₂₂, starNetwork4,
    bipartiteNetwork, Fintype.sum_sum_type]

private theorem cube_inverse :
    (laplacianII cubeNetwork)⁻¹ = Matrix.diagonal (fun _ => (8 : ℝ) / 9) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_diagonal, laplacianII, laplacian, Matrix.toBlocks₂₂, cubeNetwork,
      bipartiteNetwork, Fintype.sum_sum_type, Fin.sum_univ_four, cube_edge, Matrix.one_apply]

theorem star_dtn_eq_projection : dtnMap starNetwork4 = boundaryProjection := by
  unfold dtnMap
  rw [star_inverse]
  ext i j
  simp [boundaryProjection, Matrix.mul_apply, laplacianBB, laplacianBI, laplacianIB,
    laplacian, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, starNetwork4,
    bipartiteNetwork, Fintype.sum_sum_type, Matrix.one_apply]

theorem cube_dtn_eq_projection : dtnMap cubeNetwork = boundaryProjection := by
  unfold dtnMap
  rw [cube_inverse]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [boundaryProjection, Matrix.mul_apply, laplacianBB, laplacianBI, laplacianIB,
      laplacian, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, cubeNetwork,
      bipartiteNetwork, Fintype.sum_sum_type, Fin.sum_univ_four, cube_edge, Matrix.diagonal_apply,
      Matrix.one_apply]

theorem electrical_and_pairwise_observations_tie :
    dtnMap cubeNetwork = dtnMap starNetwork4 ∧
    ∀ i j : Tip, i ≠ j → disagreement cleanReading i j = disagreement mixedReading i j := by
  refine ⟨cube_dtn_eq_projection.trans star_dtn_eq_projection.symm, fun i j h => ?_⟩
  exact (pairwise_disagreement_tie i j h).1.trans (pairwise_disagreement_tie i j h).2.symm

def ReadsStemma (judge : Matrix Tip Tip ℝ → (Tip → Tip → ℕ) → Prop) : Prop :=
  (judge (dtnMap starNetwork4) (disagreement cleanReading) ↔ HasResolvedMarkedStemma cleanReading) ∧
  (judge (dtnMap cubeNetwork) (disagreement mixedReading) ↔ HasResolvedMarkedStemma mixedReading)

theorem no_stemma_readout_from_dtn_and_distances : ¬ ∃ judge, ReadsStemma judge := by
  rintro ⟨judge, yes, no⟩
  obtain ⟨electric, off⟩ := electrical_and_pairwise_observations_tie
  have same : disagreement cleanReading = disagreement mixedReading := by
    funext i j
    by_cases h : i = j
    · subst j; simp [disagreement]
    · exact off i j h
  obtain ⟨W,G,T,tip,E,_,_,eq⟩ := no.mp (by rw [electric, ← same]; exact yes.mpr clean_star_realized)
  exact mixed_catalogue_not_laminar (eq ▸ laminar_of_stemma T tip E)

/-- A reading and its complement define the same unrooted split. -/
def parityPatterns (r : ℕ) : Finset (Finset Tip) := univ.filter fun A => A.card % 2 = r

def marginalCount (r : ℕ) (S B : Finset Tip) : ℕ :=
  ((parityPatterns r).filter fun A => A ∩ S = B).card

def incompatible (A B : Finset Tip) : Prop :=
  (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty ∧ ((A ∪ B)ᶜ).Nonempty

def twoSplit (k : Fin 3) : Finset Tip := {0, k.succ}

/-- Allowing both polarities gives all eight patterns of the corresponding parity. -/
theorem collation_rows_generate_parity_patterns :
    let cleanRow := fun m : Tip => univ.filter fun i => cleanReading m i = true
    parityPatterns 1 = univ.image cleanRow ∪ univ.image (fun m => (cleanRow m)ᶜ) ∧
    parityPatterns 0 = univ.image mixedRow ∪ univ.image (fun m => (mixedRow m)ᶜ) ∧
    ∀ k : Fin 3, twoSplit k = mixedRow k.castSucc := by decide

def ThreeTipMarginals : Prop :=
    (parityPatterns 1).card = 8 ∧ (parityPatterns 0).card = 8 ∧
    (∀ S : Finset Tip, S.card = 3 → ∀ B ∈ S.powerset,
      marginalCount 1 S B = 1 ∧ marginalCount 0 S B = 1) ∧
    (∀ A ∈ parityPatterns 1, A.card = 1 ∨ Aᶜ.card = 1) ∧
    (∀ k, twoSplit k ∈ parityPatterns 0 ∧ twoSplit k ∉ parityPatterns 1) ∧
    (∀ k l, k ≠ l → incompatible (twoSplit k) (twoSplit l))

theorem three_tip_marginals_hide_incompatible_splits : ThreeTipMarginals := by
  unfold ThreeTipMarginals incompatible
  decide

/-- A full bit assignment A names its restriction to the three retained tips.
Every assignment on those tips is represented, with the two root polarities allowed. -/
def threeTipPanel (r : ℕ) (omitted : Tip) (A : Finset Tip) : ℚ :=
  let S : Finset Tip := univ.erase omitted
  (marginalCount r S (A ∩ S) : ℚ) / (parityPatterns r).card

def ReadsSplitConflict (judge : (Tip → Finset Tip → ℚ) → Prop) : Prop :=
  ∀ r ∈ ({0, 1} : Finset ℕ), judge (threeTipPanel r) ↔
    ∃ A ∈ parityPatterns r, ∃ B ∈ parityPatterns r, incompatible A B

theorem no_split_conflict_readout_from_three_tip_frequencies : ¬ ∃ judge, ReadsSplitConflict judge := by
  rintro ⟨judge, correct⟩
  obtain ⟨oddSize, evenSize, counts, _, splits, crosses⟩ := three_tip_marginals_hide_incompatible_splits
  have panels : threeTipPanel 1 = threeTipPanel 0 := by
    funext i A
    let S : Finset Tip := univ.erase i
    have size : S.card = 3 := by simp [S]
    obtain ⟨oddCount, evenCount⟩ := counts S size (A ∩ S) (mem_powerset.mpr inter_subset_right)
    change (marginalCount 1 S (A ∩ S) : ℚ) / _ = (marginalCount 0 S (A ∩ S) : ℚ) / _
    rw [oddCount, evenCount, oddSize, evenSize]
  have conflict := (correct 0 (by decide)).2
    ⟨twoSplit 0, (splits 0).1, twoSplit 1, (splits 1).1, crosses 0 1 (by decide)⟩
  rw [← panels] at conflict
  have clear : ¬ ∃ A ∈ parityPatterns 1, ∃ B ∈ parityPatterns 1, incompatible A B := by
    unfold incompatible
    decide
  exact clear ((correct 1 (by decide)).1 conflict)

/-! ## Zero-error review on two pentagonal dockets -/

open DDF.Extensions.AlgorithmicRecourseAndDueProcess.Audit (errors Compatible equal_totals_hide_identity)
open DDF.FrontierDiscovery.GraphColoringChromaticPolynomialAndLovaszBounds
  (C5 Confusable strongProduct alpha_C5_square_eq_five alpha_C5_eq_two)

abbrev Docket := Fin 5
abbrev DocketPair := Docket × Docket

def inFile (a i : Docket) : Prop := i = a ∨ i = a + 1

private theorem common_file : ∀ i j : Docket,
    (∃ a, inFile a i ∧ inFile a j) ↔ Confusable C5 i j := by
  unfold inFile Confusable
  decide

/-- Place the two indistinguishable audit completions at the endpoints of
any docket edge. The audited third case is mapped to a different bearer. -/
def fileLabel (a : Docket) (i : Fin 3) : Docket :=
  if i = 1 then a else if i = 2 then a + 1 else a + 2

def EqualTotalFile (a : Docket) : Prop :=
  ∃ u v : Fin 3 → Bool, Compatible {0} u v ∧
      (univ.filter fun i => u i = true).card = (univ.filter fun i => v i = true).card ∧
      (errors univ (fun _ => false) u).image (fileLabel a) = {a} ∧
      (errors univ (fun _ => false) v).image (fileLabel a) = {a + 1}

theorem adjacent_file_hides_denied_bearer (a : Docket) : EqualTotalFile a := by
  obtain ⟨u, v, huv, counts, left, right⟩ := equal_totals_hide_identity
  exact ⟨u, v, huv, counts, by simp [left, fileLabel], by simp [right, fileLabel]⟩

/-- Two identities remain possible in the same file with equal audit totals. -/
def fileConfusion (i j : Docket) : Prop :=
  ∃ (a : Docket) (u v : Fin 3 → Bool), Compatible {0} (fun _ => false) u ∧ Compatible {0} u v ∧
    (univ.filter fun k => u k = true).card = (univ.filter fun k => v k = true).card ∧
    i ∈ (errors univ (fun _ => false) u ∪ errors univ (fun _ => false) v).image (fileLabel a) ∧
    j ∈ (errors univ (fun _ => false) u ∪ errors univ (fun _ => false) v).image (fileLabel a)

private theorem file_confusion_eq_cycle_of_completions (hidden : type_of% equal_totals_hide_identity) :
    fileConfusion = Confusable C5 := by
  funext i j
  apply propext
  rw [← common_file i j]
  constructor
  · rintro ⟨a, u, v, checked, agree, _, hi, hj⟩
    have hu : u 0 = false := checked 0 (mem_singleton_self _)
    have hv := (agree 0 (mem_singleton_self _)).trans hu
    have endpoint {x} (hx : x ∈ (errors univ (fun _ => false) u ∪
        errors univ (fun _ => false) v).image (fileLabel a)) : inFile a x := by
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp [errors, hu, hv] at hk
      fin_cases k <;> simp_all [fileLabel, inFile]
    exact ⟨a, endpoint hi, endpoint hj⟩
  · rintro ⟨a, hi, hj⟩
    obtain ⟨u, v, agree, counts, left, right⟩ := hidden
    have checked : Compatible {0} (fun _ => false) u := by
      intro k hk
      obtain rfl := mem_singleton.mp hk
      by_contra bad
      have denied : (0 : Fin 3) ∈ errors univ (fun _ => false) u :=
        mem_filter.mpr ⟨mem_univ _, Ne.symm bad⟩
      rw [left] at denied
      exact (by decide : (0 : Fin 3) ∉ ({1} : Finset _)) denied
    refine ⟨a, u, v, checked, agree, counts, ?_⟩
    simpa [left, right, image_union, fileLabel, inFile] using And.intro hi hj

theorem equal_total_file_confusion_eq_cycle : fileConfusion = Confusable C5 :=
  file_confusion_eq_cycle_of_completions equal_totals_hide_identity

def PooledWith (near : Docket → Docket → Prop) {n : ℕ} (f : DocketPair → Fin n) : Prop :=
  ∀ p q, f p = f q → near p.1 q.1 → near p.2 q.2 → p = q

def SiloWith (near : Docket → Docket → Prop) {n : ℕ} (f : DocketPair → Fin n) : Prop :=
  ∀ p q, f p = f q → (near p.1 q.1 → p.1 = q.1) ∧ (near p.2 q.2 → p.2 = q.2)

def DeskWith (near : Docket → Docket → Prop) {n : ℕ} (f : Docket → Fin n) : Prop :=
  ∀ i j, f i = f j → near i j → i = j

abbrev PooledCode {n : ℕ} (f : DocketPair → Fin n) := PooledWith (Confusable C5) f
abbrev SiloCode {n : ℕ} (f : DocketPair → Fin n) := SiloWith (Confusable C5) f
abbrev DeskCode {n : ℕ} (f : Docket → Fin n) := DeskWith (Confusable C5) f

def pooledEncoder (p : DocketPair) : Fin 5 := p.2 - 2 * p.1

theorem pooled_encoder_recovers : PooledCode pooledEncoder := by
  unfold PooledCode PooledWith Confusable
  decide

theorem pooled_file_decoder {n : ℕ} {f : DocketPair → Fin n} (valid : PooledCode f)
    (a b : Docket) (p : DocketPair) (ha : inFile a p.1) (hb : inFile b p.2) :
    ∃! q : DocketPair, inFile a q.1 ∧ inFile b q.2 ∧ f q = f p := by
  exact ⟨p, ⟨ha, hb, rfl⟩, fun q h => valid q p h.2.2
    ((common_file _ _).mp ⟨a, h.1, ha⟩) ((common_file _ _).mp ⟨b, h.2.1, hb⟩)⟩

private theorem count_messages {α : Type} [Fintype α] [DecidableEq α] {n k : ℕ}
    (f : α → Fin n) (bound : ∀ m, (univ.filter fun a => f a = m).card ≤ k) :
    Fintype.card α ≤ (univ.image f).card * k := by
  calc
    _ = ∑ m ∈ univ.image f, (univ.filter fun a => f a = m).card :=
      card_eq_sum_card_image f univ
    _ ≤ ∑ _m ∈ univ.image f, k := sum_le_sum fun m _ => bound m
    _ = _ := by simp

theorem pooled_five_necessary {n : ℕ} {f : DocketPair → Fin n} (valid : PooledCode f) : 5 ≤ n := by
  have bound (m : Fin n) : (univ.filter fun p => f p = m).card ≤ 5 := by
    refine le_trans ?_ alpha_C5_square_eq_five.le
    apply SimpleGraph.IsIndepSet.card_le_indepNum
    intro p hp q hq hpq adj
    exact hpq (valid p q ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) adj.2.1 adj.2.2)
  have h := count_messages f bound
  have hcard := (univ.image f).card_le_univ
  simp only [Fintype.card_prod, Fintype.card_fin] at h hcard
  omega

/-- A row gives the printed symbol at each column, numbered from zero. -/
def siloEncoder (p : DocketPair) : Fin 8 :=
  match p.1, p.2 with
  | 0, 0 | 0, 2 | 2, 0 | 2, 2 => 0
  | 0, 1 | 0, 3 | 2, 1 | 2, 3 => 1
  | 0, 4 | 3, 2 | 3, 4 => 2
  | 1, 0 | 1, 3 | 3, 0 | 3, 3 => 3
  | 1, 1 | 1, 4 | 3, 1 => 4
  | 1, 2 | 4, 0 | 4, 2 => 5
  | 2, 4 | 4, 1 | 4, 4 => 6
  | _, _ => 7

theorem eight_symbol_silo_encoder_recovers : SiloCode siloEncoder := by
  unfold SiloCode SiloWith Confusable
  decide

theorem silo_file_decoders {n : ℕ} {f : DocketPair → Fin n} (valid : SiloCode f)
    (a b : Docket) (p : DocketPair) (ha : inFile a p.1) (hb : inFile b p.2) :
    (∃! i, inFile a i ∧ ∃ j, f (i, j) = f p) ∧
    (∃! j, inFile b j ∧ ∃ i, f (i, j) = f p) := by
  constructor
  · refine ⟨p.1, ⟨ha, p.2, rfl⟩, ?_⟩
    rintro i ⟨hi, j, hm⟩
    exact (valid (i, j) p hm).1 ((common_file _ _).mp ⟨a, hi, ha⟩)
  · refine ⟨p.2, ⟨hb, p.1, rfl⟩, ?_⟩
    rintro j ⟨hj, i, hm⟩
    exact (valid (i, j) p hm).2 ((common_file _ _).mp ⟨b, hj, hb⟩)

/-- Read the four cells in a pooled file. On a reachable message one of them
must match, and the last cell is determined after the first three tests. -/
def pooledDecoder (a b : Docket) (message : Fin 5) : DocketPair :=
  if pooledEncoder (a,b) = message then (a,b)
  else if pooledEncoder (a,b+1) = message then (a,b+1)
  else if pooledEncoder (a+1,b) = message then (a+1,b) else (a+1,b+1)

/-- Each desk sees its own file and the shared message. It tests whether the
first endpoint can account for that message at any position of the other desk. -/
def rowDecoder (a : Docket) (message : Fin 8) : Docket :=
  if ∃ j : Docket, siloEncoder (a,j) = message then a else a+1

def columnDecoder (b : Docket) (message : Fin 8) : Docket :=
  if ∃ i : Docket, siloEncoder (i,b) = message then b else b+1

private theorem desk_palette_lower {n : ℕ} {f : Docket → Fin n} (valid : DeskCode f) :
    3 ≤ (univ.image f).card := by
  have bound (m : Fin n) : (univ.filter fun i => f i = m).card ≤ 2 := by
    rw [← alpha_C5_eq_two]
    apply SimpleGraph.IsIndepSet.card_le_indepNum
    intro i hi j hj ne adj
    exact ne (valid i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) (Or.inr adj))
  have h := count_messages f bound
  simp only [Fintype.card_fin] at h
  omega

/-- Double count the incidence of rows and printed symbols. Within a row all
five columns need three colors. The rows carrying one color are independent.
There are at least fifteen incidences, while seven symbols cover at most fourteen. -/
theorem silo_eight_necessary {n : ℕ} {f : DocketPair → Fin n} (valid : SiloCode f) : 8 ≤ n := by
  let palette (i : Docket) := univ.image fun j => f (i, j)
  have rows (i : Docket) : 3 ≤ (palette i).card :=
    desk_palette_lower (fun j k eq h => (valid (i, j) (i, k) eq).2 h)
  have cols (m : Fin n) : (univ.filter fun i => m ∈ palette i).card ≤ 2 := by
    rw [← alpha_C5_eq_two]
    apply SimpleGraph.IsIndepSet.card_le_indepNum
    intro i hi k hk ne adj
    obtain ⟨j, _, hj⟩ := mem_image.mp (mem_filter.mp hi).2
    obtain ⟨l, _, hl⟩ := mem_image.mp (mem_filter.mp hk).2
    exact ne ((valid (i, j) (k, l) (hj.trans hl.symm)).1 (Or.inr adj))
  have count : (∑ i, (palette i).card) = ∑ m : Fin n, (univ.filter fun i => m ∈ palette i).card := by
    calc
      _ = ∑ i, ∑ m : Fin n, if m ∈ palette i then 1 else 0 :=
        sum_congr rfl fun i _ => card_eq_sum_ite (subset_univ _)
      _ = _ := by rw [sum_comm]; simp
  have lower := sum_le_sum (s := univ) (fun i _ => rows i)
  have upper := sum_le_sum (s := univ) (fun m _ => cols m)
  rw [count] at lower
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at lower upper
  omega

def deskEncoder (i : Docket) : Fin 3 := if i = 4 then 2 else if i.val % 2 = 0 then 0 else 1

theorem three_symbol_desk_encoder_recovers : DeskCode deskEncoder := by
  unfold DeskCode DeskWith Confusable
  decide

def separateEncoder (p : DocketPair) : Fin 9 := finProdFinEquiv (deskEncoder p.1, deskEncoder p.2)

def deskDecoder (a : Docket) (c : Fin 3) : Docket := if deskEncoder a = c then a else a + 1

def separateDecoder (a b : Docket) (m : Fin 9) : DocketPair :=
  let codes : Fin 3 × Fin 3 := finProdFinEquiv.symm m
  (deskDecoder a codes.1, deskDecoder b codes.2)

theorem explicit_appeals_decoders :
    (∀ a b (p : DocketPair), inFile a p.1 → inFile b p.2 → pooledDecoder a b (pooledEncoder p) = p) ∧
    (∀ a (p : DocketPair), inFile a p.1 → rowDecoder a (siloEncoder p) = p.1) ∧
    (∀ b (p : DocketPair), inFile b p.2 → columnDecoder b (siloEncoder p) = p.2) ∧
    (∀ a i, inFile a i → deskDecoder a (deskEncoder i) = i) ∧
    (∀ a b (p : DocketPair), inFile a p.1 → inFile b p.2 → separateDecoder a b (separateEncoder p) = p) := by
  have desk : ∀ a i, inFile a i → deskDecoder a (deskEncoder i) = i := by unfold inFile; decide
  refine ⟨by unfold inFile; decide, by unfold inFile; decide, by unfold inFile; decide, desk, ?_⟩
  intro a b p ha hb
  simp [separateDecoder, separateEncoder, desk a p.1 ha, desk b p.2 hb]

theorem separate_nine_recovers : SiloCode separateEncoder := by
  intro p q eq
  have pair := finProdFinEquiv.injective eq
  exact ⟨three_symbol_desk_encoder_recovers _ _ (congrArg Prod.fst pair),
    three_symbol_desk_encoder_recovers _ _ (congrArg Prod.snd pair)⟩

theorem independent_desks_need_nine {n m : ℕ} {f : Docket → Fin n} {g : Docket → Fin m}
    (hf : DeskCode f) (hg : DeskCode g) : 9 ≤ n * m := by
  have hn := (desk_palette_lower hf).trans (univ.image f).card_le_univ
  have hm := (desk_palette_lower hg).trans (univ.image g).card_le_univ
  exact Nat.mul_le_mul (by simpa using hn : 3 ≤ n) (by simpa using hm : 3 ≤ m)

def PooledAt (n : ℕ) : Prop := ∃ f : DocketPair → Fin n, PooledCode f
def SiloAt (n : ℕ) : Prop := ∃ f : DocketPair → Fin n, SiloCode f
def SeparateAt (k : ℕ) : Prop :=
  ∃ n m, n * m = k ∧ (∃ f : Docket → Fin n, DeskCode f) ∧ ∃ g : Docket → Fin m, DeskCode g

theorem appeals_silo_exact_hierarchy :
    IsLeast {n | PooledAt n} 5 ∧ IsLeast {n | SiloAt n} 8 ∧ IsLeast {n | SeparateAt n} 9 ∧
    5 < (8 : ℕ) ∧ 8 < (9 : ℕ) := by
  refine ⟨⟨⟨pooledEncoder, pooled_encoder_recovers⟩, fun n ⟨_, hf⟩ => pooled_five_necessary hf⟩,
    ⟨⟨siloEncoder, eight_symbol_silo_encoder_recovers⟩, fun n ⟨_, hf⟩ => silo_eight_necessary hf⟩,
    ⟨⟨3, 3, rfl, ⟨deskEncoder, three_symbol_desk_encoder_recovers⟩,
      deskEncoder, three_symbol_desk_encoder_recovers⟩, ?_⟩, by decide, by decide⟩
  rintro k ⟨n, m, rfl, ⟨f, hf⟩, g, hg⟩
  exact independent_desks_need_nine hf hg

def ReviewPrices (near : Docket → Docket → Prop) : Prop :=
  IsLeast {n | ∃ f : DocketPair → Fin n, PooledWith near f} 5 ∧
  IsLeast {n | ∃ f : DocketPair → Fin n, SiloWith near f} 8 ∧
  IsLeast {k | ∃ n m, n*m = k ∧ (∃ f : Docket → Fin n, DeskWith near f) ∧
    ∃ g : Docket → Fin m, DeskWith near g} 9 ∧ 5 < (8 : ℕ) ∧ 8 < (9 : ℕ)

theorem equal_total_appeals_have_exact_silo_prices : ReviewPrices fileConfusion := by
  rw [file_confusion_eq_cycle_of_completions equal_totals_hide_identity]
  exact appeals_silo_exact_hierarchy

/-! ## A pinned continuous phase model of a discrete memory -/

open DDF.Biology.NeuralCodingAndPlasticity (Network State flip energy_flip stable_iff_local_minimum)
open DDF.FrontierDiscovery.GridPhaseSynchronizationAndFaultCurrent
  (networkPotential syncPotential totalNetworkPowerInjection
   networkPotential_eq_half_totalInjection_of_uniform_voltage)

def spin {n : ℕ} (b : Fin n → Bool) (i : Fin n) : ℝ := if b i then 1 else -1
def phase {n : ℕ} (b : Fin n → Bool) (i : Fin n) : ℝ := if b i then 0 else Real.pi

def gridEnergy {n : ℕ} (N : Network n) (θ : State n) : ℝ :=
  networkPotential (fun _ => 0) N.W (fun _ => 1) θ 1 0

def edgeTotal {n : ℕ} (N : Network n) : ℝ :=
  ∑ i, ∑ j, if i < j then N.W i j else 0

private theorem grid_sum {n : ℕ} (N : Network n) (θ : State n) :
    gridEnergy N θ = (1 / 2) * ∑ i, ∑ j, N.W i j * (1 - Real.cos (θ i - θ j)) := by
  simp [gridEnergy, networkPotential, syncPotential]

private theorem half_symmetrize {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (1 / 2 : ℝ) * (∑ i, ∑ j, (A i j + A j i)) = ∑ i, ∑ j, A i j := by
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => A j i)]
  ring

private theorem half_weights {n : ℕ} (N : Network n) :
    (1 / 2 : ℝ) * (∑ i, ∑ j, N.W i j) = edgeTotal N := by
  let A (i j : Fin n) := if i < j then N.W i j else 0
  have splitWeight (i j : Fin n) : N.W i j = A i j + A j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [A, h, not_lt_of_gt h]
    · simp [A, N.diagonal]
    · simp [A, h, not_lt_of_gt h, N.symm i j]
  calc
    _ = (1 / 2 : ℝ) * (∑ i, ∑ j, (A i j + A j i)) := by
      congr 1; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => splitWeight i j
    _ = _ := half_symmetrize A

private theorem cos_binary {n : ℕ} (b : Fin n → Bool) (i j : Fin n) :
    Real.cos (phase b i - phase b j) = spin b i * spin b j := by
  cases hi : b i <;> cases hj : b j <;> simp [phase, spin, hi, hj]

theorem binary_grid_eq_hopfield_plus_edge_total {n : ℕ} (N : Network n) (b : Fin n → Bool) :
    gridEnergy N (phase b) = N.energy (spin b) + edgeTotal N := by
  rw [grid_sum, ← half_weights]
  simp only [cos_binary, mul_sub, mul_one, ← mul_assoc, sum_sub_distrib, Network.energy]
  ring

theorem binary_injection_reads_hopfield_energy {n : ℕ} (N : Network n) (b : Fin n → Bool) :
    totalNetworkPowerInjection (fun _ => 0) N.W (fun _ => 1) (phase b) 1 0 =
      2 * (N.energy (spin b) + edgeTotal N) := by
  rw [← binary_grid_eq_hopfield_plus_edge_total]
  exact networkPotential_eq_half_totalInjection_of_uniform_voltage N.symm (phase b) 1 0

def rotated {n : ℕ} (b : Fin n → Bool) (t : ℝ) (i : Fin n) : ℝ :=
  if b i then 0 else Real.pi + t

def crossWeight {n : ℕ} (N : Network n) (b : Fin n → Bool) (i j : Fin n) : ℝ :=
  if b i = true ∧ b j = false then N.W i j else 0

theorem collective_rotation_law {n : ℕ} (N : Network n) (b : Fin n → Bool) (t : ℝ) :
    gridEnergy N (rotated b t) - gridEnergy N (phase b) =
      (∑ i, ∑ j, crossWeight N b i j) * (Real.cos t - 1) := by
  have pair (i j : Fin n) :
      N.W i j * (1 - Real.cos (rotated b t i - rotated b t j)) -
        N.W i j * (1 - Real.cos (phase b i - phase b j)) =
      (crossWeight N b i j + crossWeight N b j i) * (Real.cos t - 1) := by
    cases hi : b i <;> cases hj : b j <;>
      simp [rotated, phase, crossWeight, hi, hj, Real.cos_add, ← N.symm i j] <;> ring
  rw [grid_sum, grid_sum, ← mul_sub, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, pair]
  simp only [← sum_mul]
  rw [← mul_assoc, half_symmetrize]

def pathWeight (i j : Tip) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 2
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

def memoryPath : Network 4 where
  W := pathWeight
  symm i j := by fin_cases i <;> fin_cases j <;> norm_num [pathWeight]
  diagonal i := by fin_cases i <;> norm_num [pathWeight]

def memory (i : Tip) : Bool := decide (i < 2)

private theorem path_grid (θ : State 4) :
    gridEnergy memoryPath θ = 2 * (1 - Real.cos (θ 0 - θ 1)) +
      (1 - Real.cos (θ 1 - θ 2)) + 2 * (1 - Real.cos (θ 2 - θ 3)) := by
  rw [grid_sum]
  norm_num [memoryPath, pathWeight, Fin.sum_univ_four]
  have swap (a b : ℝ) : Real.cos (a - b) = Real.cos (b - a) := by rw [← Real.cos_neg, neg_sub]
  rw [swap (θ 1) (θ 0), swap (θ 2) (θ 1), swap (θ 3) (θ 2)]
  ring

def stiffness (i : Tip) : ℝ := if i = 0 ∨ i = 3 then 2 else 1

theorem discrete_flip_costs (i : Tip) :
    memoryPath.energy (flip (spin memory) i) - memoryPath.energy (spin memory) =
      2 * stiffness i := by
  rw [energy_flip]
  fin_cases i <;> norm_num [memoryPath, pathWeight, Network.field, Fin.sum_univ_four,
    spin, memory, stiffness]

theorem discrete_memory_stable : memoryPath.Stable (spin memory) := by
  apply (stable_iff_local_minimum _ _).2
  intro i
  have h := discrete_flip_costs i
  have hs : 0 ≤ stiffness i := by unfold stiffness; split <;> norm_num
  linarith

def moveOne (i : Tip) (t : ℝ) (j : Tip) := phase memory j + if j = i then t else 0

theorem single_node_phase_cost (i : Tip) (t : ℝ) :
    gridEnergy memoryPath (moveOne i t) - gridEnergy memoryPath (phase memory) =
      stiffness i * (1 - Real.cos t) := by
  rw [path_grid, path_grid]
  fin_cases i <;> norm_num [moveOne, phase, memory, stiffness, Real.cos_add, Real.cos_sub] <;> ring

theorem path_collective_phase_cost (t : ℝ) :
    gridEnergy memoryPath (rotated memory t) - gridEnergy memoryPath (phase memory) =
      Real.cos t - 1 := by
  rw [collective_rotation_law]
  norm_num [Fin.sum_univ_four, crossWeight, memory, memoryPath, pathWeight]

theorem strict_coordinate_minima_and_collective_descent (t : ℝ) (hc : Real.cos t < 1) :
    (∀ i, gridEnergy memoryPath (phase memory) < gridEnergy memoryPath (moveOne i t)) ∧
      gridEnergy memoryPath (rotated memory t) < gridEnergy memoryPath (phase memory) := by
  refine ⟨fun i => ?_, by linarith [path_collective_phase_cost t]⟩
  have hs : 0 < stiffness i := by unfold stiffness; split <;> norm_num
  linarith [single_node_phase_cost i t, mul_pos hs (sub_pos.mpr hc)]

theorem arbitrarily_small_collective_escape (ε : ℝ) (hε : 0 < ε) :
    ∃ t, 0 < t ∧ t < ε ∧
      (∀ i, gridEnergy memoryPath (phase memory) < gridEnergy memoryPath (moveOne i t)) ∧
      gridEnergy memoryPath (rotated memory t) < gridEnergy memoryPath (phase memory) := by
  let t := min (ε / 2) (Real.pi / 2)
  have ht : 0 < t := lt_min (by linarith) (by positivity)
  have htε : t < ε := lt_of_le_of_lt (min_le_left ..) (by linarith)
  have htπ : t ≤ Real.pi := (min_le_right ..).trans (by linarith [Real.pi_pos])
  have hc : Real.cos t < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 0) htπ ht
  exact ⟨t, ht, htε, strict_coordinate_minima_and_collective_descent t hc⟩

def pinEnergy {n : ℕ} (h : ℝ) (θ : State n) : ℝ :=
  h * ∑ i, (1 - Real.cos (2 * θ i))

theorem pin_vanishes_on_every_binary_state {n : ℕ} (h : ℝ) (b : Fin n → Bool) :
    pinEnergy h (phase b) = 0 := by
  have term (i : Fin n) : 1 - Real.cos (2 * phase b i) = 0 := by
    cases e : b i <;> simp [phase, e, Real.cos_two_pi]
  simp [pinEnergy, term]

def pinnedPath (h : ℝ) (θ : State 4) : ℝ := gridEnergy memoryPath θ + pinEnergy h θ

def normSq4 (v : State 4) := ∑ i, v i ^ 2

def pathQuadratic (h : ℝ) (v : State 4) : ℝ :=
  2 * (v 0 - v 1)^2 - (v 1 - v 2)^2 + 2 * (v 2 - v 3)^2 + 4 * h * normSq4 v

private def lineWeight (h : ℝ) : Fin 3 ⊕ Tip → ℝ
  | .inl e => if e = 1 then -1 else 2
  | .inr _ => h

private def lineFrequency (v : State 4) : Fin 3 ⊕ Tip → ℝ
  | .inl e => v e.castSucc - v e.succ
  | .inr i => 2 * v i

private theorem physical_line_profile (h : ℝ) (v : State 4) (t : ℝ) :
    pinnedPath h (fun i => phase memory i + t * v i) =
      2 + ∑ k, lineWeight h k * (1 - Real.cos (t * lineFrequency v k)) := by
  have parallel (x y : ℝ) : Real.cos ((Real.pi + t*x) - (Real.pi + t*y)) =
      Real.cos (t*(x-y)) := by congr 1; ring
  have opposite (x y : ℝ) : Real.cos (t*x - (Real.pi + t*y)) = -Real.cos (t*(x-y)) := by
    rw [show t*x - (Real.pi + t*y) = t*(x-y) - Real.pi by ring, Real.cos_sub_pi]
  have doubled (x : ℝ) : Real.cos (2*(Real.pi + t*x)) = Real.cos (t*(2*x)) := by
    rw [show 2*(Real.pi + t*x) = t*(2*x) + 2*Real.pi by ring, Real.cos_add_two_pi]
  unfold pinnedPath pinEnergy
  rw [path_grid]
  norm_num [Fin.sum_univ_four, Fintype.sum_sum_type, Fin.sum_univ_three, lineWeight,
    lineFrequency, phase, memory, parallel, opposite, doubled, mul_sub, mul_left_comm]
  ring

private theorem cosine_sum_derivative {ι : Type} [Fintype ι] (w d : ι → ℝ) (c : ℝ) :
    deriv (fun t : ℝ => c + ∑ i, w i * (1 - Real.cos (t * d i))) =
      fun t => ∑ i, w i * (Real.sin (t * d i) * d i) := by
  funext t
  apply HasDerivAt.deriv
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro i _
  have angle : HasDerivAt (fun x => x * d i) (d i) t := by
    simpa using (hasDerivAt_id t).mul_const (d i)
  simpa using ((angle.cos.const_sub 1).const_mul (w i))

theorem physical_pinned_first_variation_zero (h : ℝ) (v : State 4) :
    deriv (fun t => pinnedPath h (fun i => phase memory i + t * v i)) 0 = 0 := by
  simp_rw [physical_line_profile]
  rw [cosine_sum_derivative]
  simp

private theorem cosine_sum_curvature {ι : Type} [Fintype ι] (w d : ι → ℝ) (c : ℝ) :
    deriv (deriv fun t : ℝ => c + ∑ i, w i * (1 - Real.cos (t * d i))) 0 =
      ∑ i, w i * d i ^ 2 := by
  rw [cosine_sum_derivative]
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro i _
  have angle : HasDerivAt (fun x => x * d i) (d i) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (d i)
  simpa [sq] using ((angle.sin.mul_const (d i)).const_mul (w i))

theorem physical_pinned_second_variation (h : ℝ) (v : State 4) :
    deriv (deriv fun t : ℝ => pinnedPath h (fun i => phase memory i + t * v i)) 0 =
      pathQuadratic h v := by
  simp_rw [physical_line_profile]
  rw [cosine_sum_curvature]
  norm_num [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_four, lineWeight,
    lineFrequency, pathQuadratic, normSq4]
  ring

open Matrix

def bareHessian : Matrix Tip Tip ℝ := Matrix.of fun i j =>
  if i = j then stiffness i else -pathWeight i j * spin memory i * spin memory j

def pathHessian (h : ℝ) : Matrix Tip Tip ℝ := bareHessian + (4*h) • (1 : Matrix Tip Tip ℝ)

private theorem hessian_form (h : ℝ) (v : State 4) :
    v ⬝ᵥ (pathHessian h *ᵥ v) = pathQuadratic h v := by
  norm_num [dotProduct, mulVec, Fin.sum_univ_four, pathHessian, bareHessian, stiffness,
    pathWeight, spin, memory, Matrix.one_apply, pathQuadratic, normSq4]
  ring

theorem pinned_hessian_is_physical (h : ℝ) (v : State 4) :
    v ⬝ᵥ ((bareHessian + (4*h) • (1 : Matrix Tip Tip ℝ)) *ᵥ v) =
      deriv (deriv fun t : ℝ => pinnedPath h (fun i => phase memory i + t * v i)) 0 :=
  (hessian_form h v).trans (physical_pinned_second_variation h v).symm

def lowestCurvature (h : ℝ) : ℝ := 1 - Real.sqrt 5 + 4*h
def goldenPin : ℝ := (Real.sqrt 5 - 1) / 4

/-- On reflection-odd directions the critical block is [[2,-2],[-2,0]].
The endpoint and middle amplitudes are 2 and 1 + sqrt 5. -/
def criticalMode (i : Tip) : ℝ :=
  if i = 0 then 2 else if i = 1 then 1 + Real.sqrt 5
  else if i = 2 then -(1 + Real.sqrt 5) else -2

private theorem critical_nonzero : criticalMode ≠ 0 := by
  intro e
  have := congrFun e (0 : Tip)
  norm_num [criticalMode] at this

theorem critical_mode_eigenpair (h : ℝ) :
    pathHessian h *ᵥ criticalMode = lowestCurvature h • criticalMode := by
  funext i
  fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_four, pathHessian,
    bareHessian, stiffness, pathWeight, spin, memory, Matrix.one_apply, criticalMode,
    lowestCurvature] <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private theorem normSq4_positive {v : State 4} (hv : v ≠ 0) : 0 < normSq4 v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hz
    exact hv (funext hz)
  exact sum_pos' (fun j _ => sq_nonneg (v j)) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩

/-- Reflection-even and reflection-odd coordinates give a sum of squares after
subtracting the proposed Rayleigh floor. The last square vanishes on the mode. -/
private theorem rayleigh_floor (h : ℝ) (v : State 4) :
    lowestCurvature h * normSq4 v ≤ pathQuadratic h v := by
  let r := (Real.sqrt 5 - 1) / 2
  have hr : 0 ≤ r := by
    dsimp [r]
    have : (1 : ℝ) ≤ Real.sqrt 5 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith
  have root : r^2 + r = 1 := by
    dsimp [r]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have factor (a b : ℝ) :
      r * (b - (1+r)*a)^2 = (1+r)*a^2 - 2*a*b + r*b^2 := by
    linear_combination ((1+r)*a^2 - 2*a*b) * root
  have identity : pathQuadratic h v - lowestCurvature h * normSq4 v =
      ((v 0 + v 3) - (v 1 + v 2))^2 + r*((v 0 + v 3)^2 + (v 1 + v 2)^2) +
        r*((v 1 - v 2) - (1+r)*(v 0 - v 3))^2 := by
    rw [factor]
    simp only [pathQuadratic, lowestCurvature, normSq4, Fin.sum_univ_four, r]
    ring
  apply sub_nonneg.mp
  rw [identity]
  positivity

private theorem dot_self4 (v : State 4) : v ⬝ᵥ v = normSq4 v := by simp [dotProduct, normSq4, sq]

theorem minimum_pinned_hessian_eigenvalue (h : ℝ) :
    IsLeast {e : ℝ | ∃ v : State 4, v ≠ 0 ∧ pathHessian h *ᵥ v = e • v}
      (lowestCurvature h) := by
  refine ⟨⟨criticalMode, critical_nonzero, critical_mode_eigenpair h⟩, ?_⟩
  rintro e ⟨v, hv, he⟩
  have floor := rayleigh_floor h v
  rw [← hessian_form, he, dotProduct_smul, dot_self4, smul_eq_mul] at floor
  exact le_of_mul_le_mul_right floor (normSq4_positive hv)

theorem pinning_positive_definite_iff_gt_golden_threshold (h : ℝ) :
    (pathHessian h).PosDef ↔ (Real.sqrt 5 - 1) / 4 < h := by
  constructor
  · intro hp
    have pos := hp.dotProduct_mulVec_pos critical_nonzero
    simp only [star_trivial, critical_mode_eigenpair, dotProduct_smul, dot_self4, smul_eq_mul] at pos
    have eig := pos_of_mul_pos_left pos (normSq4_positive critical_nonzero).le
    unfold lowestCurvature at eig
    linarith
  · intro hh
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply, pathHessian,
        bareHessian, stiffness, pathWeight, spin, memory, Matrix.one_apply]
    · intro v hv
      simp only [star_trivial, hessian_form]
      exact lt_of_lt_of_le (mul_pos (by unfold lowestCurvature; linarith) (normSq4_positive hv))
        (rayleigh_floor h v)

theorem threshold_has_explicit_zero_mode :
    criticalMode ≠ 0 ∧ pathHessian goldenPin *ᵥ criticalMode = 0 := by
  refine ⟨critical_nonzero, ?_⟩
  rw [critical_mode_eigenpair, show lowestCurvature goldenPin = 0 by unfold lowestCurvature goldenPin; ring,
    zero_smul]

private theorem spin_flip_bit (i : Tip) :
    spin (Function.update memory i (!memory i)) = flip (spin memory) i := by
  unfold DDF.Biology.NeuralCodingAndPlasticity.flip
  funext j
  by_cases e : j = i
  · subst j
    cases h : memory i <;> simp [spin, h]
  · simp [spin, Function.update_of_ne e]

/-- All three pins give the same binary measurements. At the interior pin a
uniform quarter turn raises energy by two, while the Hessian still has a negative mode. -/
theorem binary_energy_measurements_leave_stability_open :
    (∀ b : Tip → Bool, pinnedPath 0 (phase b) = pinnedPath 1 (phase b) ∧
      pinnedPath (1 / 4) (phase b) = pinnedPath 1 (phase b)) ∧
    (∀ (h : ℝ) (i : Tip), pinnedPath h (phase memory) ≤
      pinnedPath h (phase (Function.update memory i (!memory i)))) ∧
    0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < goldenPin ∧
    pinnedPath (1 / 4) (fun i => phase memory i + Real.pi / 2) =
      pinnedPath (1 / 4) (phase memory) + 2 ∧
    ¬ (pathHessian 0).PosDef ∧ ¬ (pathHessian (1 / 4)).PosDef ∧ (pathHessian 1).PosDef := by
  have subcrit : (1 / 4 : ℝ) < goldenPin := by
    have : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    unfold goldenPin
    linarith
  have supercrit : goldenPin < 1 := by
    have : Real.sqrt 5 < 5 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    unfold goldenPin
    linarith
  refine ⟨fun b => by simp [pinnedPath, pin_vanishes_on_every_binary_state], ?_, by norm_num,
    subcrit, ?_, ?_, ?_, (pinning_positive_definite_iff_gt_golden_threshold 1).2 supercrit⟩
  · intro h i
    simp only [pinnedPath, pin_vanishes_on_every_binary_state, add_zero,
      binary_grid_eq_hopfield_plus_edge_total, add_le_add_iff_right, spin_flip_bit]
    exact (stable_iff_local_minimum _ _).1 discrete_memory_stable i
  · have shifted := physical_line_profile (1 / 4) (fun _ => 1) (Real.pi / 2)
    have base := physical_line_profile (1 / 4) (fun _ => 1) 0
    norm_num [lineWeight, lineFrequency, Fintype.sum_sum_type, Fin.sum_univ_three,
      Fin.sum_univ_four] at shifted base
    linarith
  · exact fun hp => (not_lt_of_ge (by linarith : 0 ≤ goldenPin))
      ((pinning_positive_definite_iff_gt_golden_threshold 0).1 hp)
  · exact fun hp => subcrit.asymm ((pinning_positive_definite_iff_gt_golden_threshold _).1 hp)

/-! ## Overlapping equilibrium records and quantum bearer-specific repair -/

open MeasureTheory InformationTheory
open scoped ENNReal
open DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation (PathLaw)
open DDF.FrontierDiscovery.ObservedCurrentTURAndRedundantResetHeat
  (observed_current_optimum observedPrecision observedBias fiberSum)

abbrev Coins := Bool × Bool × Bool
abbrev LogEntry := Bool × Bool
abbrev Report := LogEntry × LogEntry

def overlapLog (x : Coins) : Report := ((x.1, x.2.1), (x.2.1, x.2.2))

def reverseCoins : Coins ≃ Coins where
  toFun x := (x.2.2, x.2.1, x.1)
  invFun x := (x.2.2, x.2.1, x.1)
  left_inv _ := rfl
  right_inv _ := rfl

def correctReverse : Report ≃ Report where
  toFun y := (y.2.swap, y.1.swap)
  invFun y := (y.2.swap, y.1.swap)
  left_inv _ := rfl
  right_inv _ := rfl

def coinPath : PathLaw Coins where
  reverse := reverseCoins
  involutive _ := rfl
  mass _ := 1/8
  positive _ := by norm_num
  normalized := by norm_num [Fintype.card_prod]

def fairCoins : PMF Coins := PMF.ofFintype (fun _ => 1/8) (by
  norm_num [Fintype.card_prod]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

def logLaw (r : Coins → Report) := fairCoins.map r

private theorem log_singleton (r : Coins → Report) (y : Report) :
    (logLaw r).toMeasure {y} = ((univ.filter fun x => r x = y).card : ℝ≥0∞) / 8 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [logLaw, fairCoins, PMF.map_ofFintype, div_eq_mul_inv]
  congr 2
  apply congrArg Finset.card
  ext x
  simp

private theorem correct_reverse_law : logLaw (correctReverse ∘ overlapLog) = logLaw overlapLog := by
  ext y
  simp only [logLaw, PMF.map_apply, tsum_fintype, fairCoins, PMF.ofFintype_apply]
  classical
  convert! reverseCoins.sum_comp (fun x => if y = overlapLog x then (1/8 : ℝ≥0∞) else 0) using 1
  · apply sum_congr rfl
    intro x _
    have commutes : correctReverse (overlapLog x) = overlapLog (reverseCoins x) := rfl
    by_cases e : y = overlapLog (reverseCoins x) <;> simp [commutes, e]
  · apply sum_congr rfl
    intro x _
    by_cases e : y = overlapLog x <;> simp [e]

def arrowReport : Report := ((false, false), (false, true))

/-- Signed excess of the witnessed record over the record with its two entries exchanged. -/
def J_naive (y : Report) : ℝ :=
  (if y = arrowReport then 1 else 0) - (if y.swap = arrowReport then 1 else 0)

theorem naive_swap_odd_current :
    (∀ y, J_naive y.swap = -J_naive y) ∧
    coinPath.mean (J_naive ∘ overlapLog) = 1 / 8 ∧ (1 / 8 : ℝ) ≠ 0 := by
  refine ⟨fun y => by simp [J_naive], ?_, by norm_num⟩
  norm_num [PathLaw.mean, coinPath, J_naive, overlapLog, arrowReport, Function.comp_def,
    Fintype.sum_prod_type, Fintype.sum_bool]

theorem correct_reversal_forces_zero_observed_current (J : Report → ℝ)
    (odd : ∀ y, J (correctReverse y) = -J y) : coinPath.mean (J ∘ overlapLog) = 0 := by
  have optimum := observed_current_optimum coinPath overlapLog correctReverse (fun _ => rfl)
  have bound := optimum.1.2 J odd
  have unbiased (y : Report) : observedBias coinPath overlapLog y = 0 := by
    simp [observedBias, fiberSum, PathLaw.bias, PathLaw.reversedMass, coinPath]
  simp only [observedPrecision, unbiased, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sum_const_zero, zero_mul] at bound
  nlinarith [sq_nonneg (coinPath.mean (J ∘ overlapLog))]

def OverlapReversalExperiment : Prop :=
    (logLaw overlapLog).toMeasure {arrowReport} = 1/8 ∧
    (logLaw overlapLog).toMeasure {arrowReport.swap} = 0 ∧
    (¬ ∀ x, overlapLog (reverseCoins x) = (overlapLog x).swap) ∧
    (∀ x, overlapLog (reverseCoins x) = correctReverse (overlapLog x)) ∧
    klDiv (logLaw overlapLog).toMeasure (logLaw (Prod.swap ∘ overlapLog)).toMeasure = ⊤ ∧
    klDiv (logLaw overlapLog).toMeasure (logLaw (correctReverse ∘ overlapLog)).toMeasure = 0 ∧
    (type_of% correct_reversal_forces_zero_observed_current) ∧ (type_of% naive_swap_odd_current)

theorem overlapping_log_naive_reversal_infinite_kl_vs_correct_zero : OverlapReversalExperiment := by
  have count : (univ.filter fun x => overlapLog x = arrowReport).card = 1 := by decide
  have swapCount : (univ.filter fun x => overlapLog x = arrowReport.swap).card = 0 := by decide
  have naiveCount : (univ.filter fun x : Coins => (overlapLog x).swap = arrowReport).card = 0 := by decide
  have mass : (logLaw overlapLog).toMeasure {arrowReport} = 1/8 := by rw [log_singleton, count]; norm_num
  refine ⟨mass, by rw [log_singleton, swapCount]; norm_num, ?_, fun _ => rfl, ?_, ?_,
    correct_reversal_forces_zero_observed_current, naive_swap_odd_current⟩
  · intro commutes
    exact (by decide : overlapLog (reverseCoins (false, false, true)) ≠
      (overlapLog (false, false, true)).swap) (commutes _)
  · apply klDiv_of_not_ac
    intro ac
    have hz : (logLaw (Prod.swap ∘ overlapLog)).toMeasure {arrowReport} = 0 := by
      rw [log_singleton]; simp [naiveCount]
    have impossible := ac hz
    rw [mass] at impossible
    norm_num at impossible
  · rw [correct_reverse_law, klDiv_self]

/-! The two-copy experiment uses the phase convention in section 4 of
Molina and Watrous, "Hedging bets with correlated quantum strategies",
arXiv 1104.1140v2. -/

/-- The verifier projects onto c|00> + s|11>. -/
def testCos := Real.cos (Real.pi / 8)
def testSin := Real.sin (Real.pi / 8)

private theorem test_trig :
    0 ≤ testCos ∧ 0 ≤ testSin ∧ testCos^2 + testSin^2 = 1 ∧
      testCos^2 - testSin^2 = 2*testCos*testSin ∧
      2*testCos*testSin = Real.sqrt 2 / 2 := by
  have angle : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  have hs := Real.sin_two_mul (Real.pi / 8)
  have hc := Real.cos_two_mul (Real.pi / 8)
  rw [angle, Real.sin_pi_div_four] at hs
  rw [angle, Real.cos_pi_div_four] at hc
  unfold testCos testSin
  have unit := Real.sin_sq_add_cos_sq (Real.pi / 8)
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]),
    by linarith, by nlinarith, by nlinarith⟩

private theorem honest_pass : (testCos + testSin)^2 / 2 = testCos^2 := by
  nlinarith [test_trig.2.2.2.1]

/-- A qubit channel in finite Kraus form. Completeness is the full matrix
identity, including the off-diagonal equations. -/
def KrausChannel {n : ℕ} (K : Fin n → Matrix Bool Bool ℂ) : Prop :=
  ∑ k, (K k)ᴴ * K k = 1

/-- Born probability after applying the channel to one half of a Bell pair. -/
def singlePass {n : ℕ} (K : Fin n → Matrix Bool Bool ℂ) : ℝ :=
  (∑ k, ‖(testCos : ℂ)*K k false false + (testSin : ℂ)*K k true true‖^2) / 2

private theorem kraus_diagonal_bound {n : ℕ} {K : Fin n → Matrix Bool Bool ℂ}
    (hk : KrausChannel K) (i : Bool) : (∑ k, ‖K k i i‖^2) ≤ 1 := by
  have h := congrArg (fun M : Matrix Bool Bool ℂ => (M i i).re) hk
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, sum_add_distrib] at h
  have total : (∑ k, ‖K k true i‖^2) + (∑ k, ‖K k false i‖^2) = 1 := by
    simpa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sum_add_distrib] using h
  cases i
  · linarith [sum_nonneg (s := univ) (fun k _ => sq_nonneg ‖K k true false‖)]
  · linarith [sum_nonneg (s := univ) (fun k _ => sq_nonneg ‖K k false true‖)]

private theorem single_channel_bound {n : ℕ} {K : Fin n → Matrix Bool Bool ℂ}
    (hk : KrausChannel K) : singlePass K ≤ testCos^2 := by
  obtain ⟨hc, hs, _⟩ := test_trig
  have term (a b : ℂ) : ‖(testCos : ℂ)*a + (testSin : ℂ)*b‖^2 ≤
      (testCos + testSin) * (testCos*‖a‖^2 + testSin*‖b‖^2) := by
    have tri := norm_add_le ((testCos : ℂ)*a) ((testSin : ℂ)*b)
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, Real.norm_of_nonneg hs] at tri
    calc
      _ ≤ (testCos*‖a‖ + testSin*‖b‖)^2 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hc hs) (sq_nonneg (‖a‖-‖b‖))]
  have upper := sum_le_sum (s := univ) fun k _ => term (K k false false) (K k true true)
  simp only [← mul_sum, sum_add_distrib] at upper
  have diag : testCos * (∑ k, ‖K k false false‖^2) + testSin * (∑ k, ‖K k true true‖^2)
      ≤ testCos + testSin := by
    simpa using add_le_add (mul_le_mul_of_nonneg_left (kraus_diagonal_bound hk false) hc)
      (mul_le_mul_of_nonneg_left (kraus_diagonal_bound hk true) hs)
  have total := upper.trans (mul_le_mul_of_nonneg_left diag (add_nonneg hc hs))
  rw [← honest_pass]
  unfold singlePass
  linarith [show (testCos + testSin)^2 = (testCos + testSin)*(testCos + testSin) by ring]

theorem strict_hedging_separation :
    1 / 2 < Real.cos (Real.pi / 8)^2 ∧ Real.cos (Real.pi / 8)^2 < 1 ∧
      1 - (1 - Real.cos (Real.pi / 8)^2)^2 < 1 := by
  change 1 / 2 < testCos^2 ∧ testCos^2 < 1 ∧ 1 - (1 - testCos^2)^2 < 1
  obtain ⟨_, _, unit, gap, cross⟩ := test_trig
  have lower : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have upper : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have single : testCos^2 < 1 := by linarith
  exact ⟨by linarith, single, sub_lt_self _ (sq_pos_of_pos (sub_pos.mpr single))⟩

def SingleTestOptimum : Prop :=
    IsGreatest {p : ℝ | ∃ (n : ℕ) (K : Fin n → Matrix Bool Bool ℂ), KrausChannel K ∧ singlePass K = p}
      (Real.cos (Real.pi / 8)^2) ∧ (type_of% strict_hedging_separation)

theorem single_run_optimal_pass : SingleTestOptimum := by
  refine ⟨⟨⟨1, fun _ => 1, by simp [KrausChannel], ?_⟩, ?_⟩, strict_hedging_separation⟩
  · change singlePass (fun _ : Fin 1 => (1 : Matrix Bool Bool ℂ)) = testCos^2
    simpa [singlePass, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (add_nonneg test_trig.1 test_trig.2.1)] using honest_pass
  · rintro p ⟨_, K, hk, rfl⟩
    exact single_channel_bound hk

/-- On the two correlated computational bits Bob negates only |00>. -/
def hedgeSign (x : LogEntry) : ℝ := if x = (false, false) then -1 else 1
def hedgeGate : Matrix LogEntry LogEntry ℂ := Matrix.diagonal fun x => (hedgeSign x : ℂ)

theorem hedge_gate_unitary : hedgeGateᴴ * hedgeGate = 1 := by
  unfold hedgeGate
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one, diagonal_eq_diagonal_iff]
  intro i
  by_cases e : i = (false, false) <;> simp [hedgeSign, e]

/-- In the span of |00> and |11>, the pass vector is (c,s) and the
orthogonal fail vector is (-s,c). The phase gate keeps both tests in this span. -/
def testAxis : Bool → Bool → ℝ
  | true, false => testCos
  | true, true => testSin
  | false, false => -testSin
  | false, true => testCos

theorem hedge_measurement_orthonormal (a b : Bool) :
    (∑ x, testAxis a x * testAxis b x) = if a = b then 1 else 0 := by
  cases a <;> cases b <;> simp [testAxis] <;> nlinarith [test_trig.2.2.1]

/-- The two Bell pairs supply a coefficient of one half at each input.
The computational amplitude is real because the gate is a diagonal sign. -/
def returnedBellAmplitude (output referee : LogEntry) : ℝ := (hedgeGate output referee).re / 2

theorem returned_bell_amplitudes (output referee : LogEntry) :
    returnedBellAmplitude output referee = if output = referee then hedgeSign output / 2 else 0 := by
  by_cases e : output = referee <;> simp [returnedBellAmplitude, hedgeGate, e]

def hedgeAmplitude (a b : Bool) : ℝ :=
  ∑ x, ∑ y, returnedBellAmplitude (x,y) (x,y) * testAxis a x * testAxis b y

def hedgeProbability (p : LogEntry) : ℝ := (hedgeAmplitude p.1 p.2)^2

/-- Each pair indexes a referee bit followed by its returned bit. The two Bell
pairs give the input coefficient one half before the gate on the returned bits. -/
def hedgeState (z : Report) : ℂ := hedgeGate (z.1.2, z.2.2) (z.1.1, z.2.1) / 2

private theorem hedge_state_at (i j k l : Bool) :
    hedgeState ((i,j),(k,l)) =
      if i = j ∧ k = l then (returnedBellAmplitude (i,k) (i,k) : ℂ) else 0 := by
  cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [hedgeState, hedgeGate, Matrix.diagonal_apply, returned_bell_amplitudes, hedgeSign]

theorem hedge_state_support (i j k l : Bool) :
    (hedgeState ((i,j),(k,l))).im = 0 ∧
    (i ≠ j ∨ k ≠ l → hedgeState ((i,j),(k,l)) = 0 ∧ ‖hedgeState ((i,j),(k,l))‖^2 = 0) := by
  rw [hedge_state_at]
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    simp
  · simp

theorem hedge_state_normalized : (∑ z, ‖hedgeState z‖^2) = 1 := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, hedge_state_at, returned_bell_amplitudes,
    hedgeSign, Complex.norm_real, Real.norm_eq_abs]

/-- Extend the two real axes by zero on the unequal-bit basis vectors. -/
def testKet (a : Bool) (x : LogEntry) : ℝ := if x.1 = x.2 then testAxis a x.1 else 0

def testPassProjector : Matrix LogEntry LogEntry ℂ :=
  fun x y => (testKet true x : ℂ) * star (testKet true y : ℂ)

/-- The fail outcome is the full rank-three complement on the qubit pair. -/
def testProjector (a : Bool) : Matrix LogEntry LogEntry ℂ :=
  if a then testPassProjector else 1 - testPassProjector

private theorem test_projector_diagonal_column (a : Bool) (x : LogEntry) (i : Bool) :
    testProjector a x (i,i) = ((testKet a x * testAxis a i : ℝ) : ℂ) := by
  obtain ⟨j,k⟩ := x
  cases a <;> cases j <;> cases k <;> cases i <;> apply Complex.ext <;>
    simp [testProjector, testPassProjector, testKet, testAxis,
      Complex.mul_re, Complex.mul_im] <;> nlinarith [test_trig.2.2.1]

private theorem hedge_state_sum (f : Report → ℂ) :
    (∑ z, f z * hedgeState z) =
      ∑ i, ∑ k, f ((i,i),(k,k)) * (returnedBellAmplitude (i,k) (i,k) : ℂ) := by
  simp [Fintype.sum_prod_type, hedge_state_at]

open scoped Kronecker

private theorem hedge_projected_amplitude (a b : Bool) (z : Report) :
    ((testProjector a ⊗ₖ testProjector b) *ᵥ hedgeState) z =
      ((testKet a z.1 * testKet b z.2 * hedgeAmplitude a b : ℝ) : ℂ) := by
  change (∑ w : Report, (testProjector a z.1 w.1 * testProjector b z.2 w.2) * hedgeState w) = _
  rw [hedge_state_sum]
  simp only [test_projector_diagonal_column, hedgeAmplitude, Complex.ofReal_sum,
    Complex.ofReal_mul, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

/-- The squared complex norm of the full projected state gives the reduced
probability for each of the four joint outcomes. -/
theorem hedge_full_born_probability (a b : Bool) :
    (∑ z, ‖((testProjector a ⊗ₖ testProjector b) *ᵥ hedgeState) z‖^2) =
      hedgeProbability (a,b) := by
  have unit (p : Bool) : (∑ x, testKet p x ^ 2) = 1 := by
    simpa [Fintype.sum_prod_type, Fintype.sum_bool, testKet, sq] using hedge_measurement_orthonormal p p
  simp only [hedge_projected_amplitude, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    Fintype.sum_prod_type, ← sum_mul, ← mul_sum, unit, mul_one, one_mul, hedgeProbability]

theorem hedge_born_table (a b : Bool) :
    hedgeProbability (a,b) = if a = b then 0 else 1/2 := by
  have amplitude : hedgeAmplitude a b = if a = b then 0 else Real.sqrt 2 / 2 := by
    cases a <;> cases b <;> norm_num [hedgeAmplitude, returned_bell_amplitudes, Fintype.sum_bool, testAxis, hedgeSign] <;>
      nlinarith [test_trig.2.2.2.1, test_trig.2.2.2.2]
  change (hedgeAmplitude a b)^2 = _
  rw [amplitude]
  split <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

open DDF.FrontierDiscovery.TypedMoralRepairHallBoundary
  (combinedElig combined_repair_feasible_iff_hall_sum hallDeficiency)
open DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary (Feasible)

def passes (p : LogEntry) : ℕ := p.1.toNat + p.2.toNat

/-- A pass issues one unit usable only by the corresponding bearer. -/
def bearerRelief (p : LogEntry) (i : Bool) : Finset Bool :=
  if (if i then p.2 else p.1) then {i} else ∅

def noOutside (_ : Bool) : Finset (Fin 0) := ∅

def HedgedRepairOutcomes : Prop :=
    (∑ p ∈ univ.filter (fun p => passes p = 1), hedgeProbability p) = 1 ∧
    (∑ b, hedgeProbability (true,b)) = 1/2 ∧ (∑ a, hedgeProbability (a,true)) = 1/2 ∧
    (∀ p, 0 < hedgeProbability p → passes p = 1 ∧
      hallDeficiency (combinedElig (bearerRelief p) noOutside) univ = 1 ∧
      ¬ Feasible (combinedElig (bearerRelief p) noOutside)) ∧
    (type_of% hedge_gate_unitary) ∧ (type_of% hedge_measurement_orthonormal) ∧
    (type_of% hedge_state_support) ∧ (type_of% hedge_state_normalized) ∧
    (type_of% hedge_full_born_probability) ∧ (type_of% hedge_born_table) ∧
    1 - (1 - Real.cos (Real.pi / 8)^2)^2 <
      ∑ p ∈ univ.filter (fun p => passes p = 1), hedgeProbability p

theorem quantum_hedging_guarantees_program_pass_and_bearer_shortfall : HedgedRepairOutcomes := by
  have onePass : (∑ p ∈ univ.filter (fun p => passes p = 1), hedgeProbability p) = 1 := by
    rw [sum_filter, Fintype.sum_prod_type]
    norm_num [Fintype.sum_bool, hedge_born_table, passes]
  refine ⟨onePass, ?_, ?_, ?_, hedge_gate_unitary, hedge_measurement_orthonormal,
    hedge_state_support, hedge_state_normalized, hedge_full_born_probability, hedge_born_table,
    strict_hedging_separation.2.2.trans_eq onePass.symm⟩
  · norm_num [Fintype.sum_bool, hedge_born_table]
  · norm_num [Fintype.sum_bool, hedge_born_table]
  · rintro ⟨a,b⟩ hp
    have different : a ≠ b := by rintro rfl; simp [hedge_born_table] at hp
    have counts : passes (a,b) = 1 ∧
        hallDeficiency (combinedElig (bearerRelief (a,b)) noOutside) univ = 1 ∧
        (univ.biUnion (bearerRelief (a,b))).card + (univ.biUnion noOutside).card = 1 := by
      revert different
      cases a <;> cases b <;> decide
    refine ⟨counts.1, counts.2.1, ?_⟩
    intro feasible
    have hall := (combined_repair_feasible_iff_hall_sum _ _).1 feasible (univ : Finset Bool)
    rw [counts.2.2] at hall
    norm_num at hall

/-! ## Coupled conclusions and transfer registry -/

def ElectricalStemmaExperiment : Prop :=
  HasResolvedMarkedStemma cleanReading ∧ ¬ HasResolvedMarkedStemma mixedReading ∧
  dtnMap starNetwork4 = boundaryProjection ∧ dtnMap cubeNetwork = boundaryProjection ∧
  (∀ i j : Tip, i ≠ j → disagreement cleanReading i j = 2 ∧ disagreement mixedReading i j = 2) ∧
  (¬ ∃ judge, ReadsStemma judge) ∧ ThreeTipMarginals ∧ (¬ ∃ judge, ReadsSplitConflict judge) ∧
  (type_of% clean_tree_edges_are_star_resistors) ∧ (type_of% cube_is_three_bit_graph) ∧
  (type_of% one_tip_is_exact_repair_cost) ∧ (type_of% collation_rows_generate_parity_patterns)

def PinnedMemoryExperiment : Prop :=
  (∀ (n : ℕ) (N : Network n) (b : Fin n → Bool),
    gridEnergy N (phase b) = N.energy (spin b) + edgeTotal N) ∧
  (∀ (n : ℕ) (N : Network n) (b : Fin n → Bool) (t : ℝ),
    gridEnergy N (rotated b t) - gridEnergy N (phase b) =
      (∑ i, ∑ j, crossWeight N b i j) * (Real.cos t - 1)) ∧
  memoryPath.Stable (spin memory) ∧
  (∀ i : Tip, memoryPath.energy (flip (spin memory) i) - memoryPath.energy (spin memory) =
    2 * stiffness i) ∧
  (∀ ε > (0 : ℝ), ∃ t, 0 < t ∧ t < ε ∧
    (∀ i, gridEnergy memoryPath (phase memory) < gridEnergy memoryPath (moveOne i t)) ∧
    gridEnergy memoryPath (rotated memory t) < gridEnergy memoryPath (phase memory)) ∧
  (∀ (n : ℕ) (h : ℝ) (b : Fin n → Bool), pinEnergy h (phase b) = 0) ∧
  (∀ h v, v ⬝ᵥ ((bareHessian + (4*h) • (1 : Matrix Tip Tip ℝ)) *ᵥ v) =
    deriv (deriv fun t : ℝ => pinnedPath h (fun i => phase memory i + t * v i)) 0) ∧
  (∀ h, IsLeast {e : ℝ | ∃ v : State 4, v ≠ 0 ∧ pathHessian h *ᵥ v = e • v} (lowestCurvature h)) ∧
  (∀ h, (pathHessian h).PosDef ↔ goldenPin < h) ∧
  (criticalMode ≠ 0 ∧ pathHessian goldenPin *ᵥ criticalMode = 0) ∧
  (type_of% @binary_injection_reads_hopfield_energy) ∧
  (type_of% physical_pinned_first_variation_zero) ∧ (type_of% binary_energy_measurements_leave_stability_open)

theorem wave10_electrical_stemmatics_appeals_silo_and_pinning_master :
    ElectricalStemmaExperiment ∧ (ReviewPrices fileConfusion ∧ (type_of% explicit_appeals_decoders)) ∧
    PinnedMemoryExperiment ∧
    OverlapReversalExperiment ∧ SingleTestOptimum ∧ HedgedRepairOutcomes := by
  refine ⟨⟨clean_star_realized, ?_, star_dtn_eq_projection, cube_dtn_eq_projection,
    pairwise_disagreement_tie, no_stemma_readout_from_dtn_and_distances,
    three_tip_marginals_hide_incompatible_splits, no_split_conflict_readout_from_three_tip_frequencies,
    clean_tree_edges_are_star_resistors, cube_is_three_bit_graph, one_tip_is_exact_repair_cost,
    collation_rows_generate_parity_patterns⟩,
    ⟨equal_total_appeals_have_exact_silo_prices, explicit_appeals_decoders⟩,
    ⟨fun _ => binary_grid_eq_hopfield_plus_edge_total, fun _ => collective_rotation_law,
     discrete_memory_stable, discrete_flip_costs, arbitrarily_small_collective_escape,
     fun _ => pin_vanishes_on_every_binary_state, pinned_hessian_is_physical,
     minimum_pinned_hessian_eigenvalue, pinning_positive_definite_iff_gt_golden_threshold,
     threshold_has_explicit_zero_mode, @binary_injection_reads_hopfield_energy,
     physical_pinned_first_variation_zero, binary_energy_measurements_leave_stability_open⟩,
    overlapping_log_naive_reversal_infinite_kl_vs_correct_zero,
    single_run_optimal_pass, quantum_hedging_guarantees_program_pass_and_bearer_shortfall⟩
  rintro ⟨W,G,T,tip,E,_,_,eq⟩
  exact contaminated_excludes_every_stemma T tip E eq

#ddf_witness wave10_electrical_stemmatics_appeals_silo_and_pinning_master :
    disagreement cleanReading 0 3 = 2 ∧ disagreement mixedReading 0 3 = 2 ∧
    SiloWith fileConfusion siloEncoder ∧ (¬ ∃ f : DocketPair → Fin 7, SiloWith fileConfusion f) ∧
    separateDecoder 4 4 (separateEncoder (0,4)) = (0,4) ∧
    criticalMode ≠ 0 ∧ pathHessian goldenPin *ᵥ criticalMode = 0 ∧
    (logLaw overlapLog).toMeasure {arrowReport} = 1/8 ∧
    (∃ (n : ℕ) (K : Fin n → Matrix Bool Bool ℂ), KrausChannel K ∧
      singlePass K = Real.cos (Real.pi / 8)^2) ∧
    1 - (1 - Real.cos (Real.pi / 8)^2)^2 < 1 ∧
    ¬ Feasible (combinedElig (bearerRelief (true,false)) noOutside) := by
  obtain ⟨electrical, ⟨prices, decoders⟩, neural, coins, singleOpt, repair⟩ :=
    wave10_electrical_stemmatics_appeals_silo_and_pinning_master
  obtain ⟨_, _, _, _, distances, _, _⟩ := electrical
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨mode, zeroMode⟩, _⟩ := neural
  have d := distances 0 3 (by decide)
  have relief := repair.2.2.2.1 (true,false) (by norm_num [hedge_born_table])
  have decoded := decoders.2.2.2.2 4 4 (0,4) (Or.inr (by decide)) (Or.inl rfl)
  refine ⟨d.1, d.2, ?_, ?_, decoded,
    mode, zeroMode, coins.1, singleOpt.1.1, singleOpt.2.2.2, relief.2.2⟩
  · rw [equal_total_file_confusion_eq_cycle]
    exact eight_symbol_silo_encoder_recovers
  · intro seven
    exact (by decide : ¬ (8 : ℕ) ≤ 7) (prices.2.1.2 seven)

open DDF.Reality.TypedBridgeConstitution

def wave10ElectricalStemmaticsSiloPinningTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.W10ESP.StemmaReadout"
      sourceNode := .r1_disposition
      targetNode := .r3_selectedEffect
      sourceLawName := (``laminar_of_stemma).toString
      targetConsequenceName := (``no_stemma_readout_from_dtn_and_distances).toString
      kind := .forbids
      eliminates := ["A correct tree classifier from terminal currents and pairwise disagreements"]
      pricesOrShapes := "Both collations supply precisely the same input to the classifier."
      leavesOpen := "A joint reading can identify incompatible splits."
      regime := "Four labelled terminals, positive edge conductances and noiseless boundary data." },
    { bridgeId := "XFER.W10ESP.AppealsAlphabet"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r8_moralObligation
      sourceLawName := (``equal_totals_hide_identity).toString
      targetConsequenceName := (``equal_total_appeals_have_exact_silo_prices).toString
      kind := .prices
      eliminates := ["A seven-symbol shared broadcast for these siloed desks"]
      pricesOrShapes := "Pooled files cost five symbols, siloed files eight and separate codes nine."
      leavesOpen := "A different file graph can have different alphabet sizes."
      regime := "Two equal-total pentagonal dockets with zero-error bearer identification." },
    { bridgeId := "XFER.W10ESP.BinaryInjection"
      sourceNode := .r1_disposition
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``networkPotential_eq_half_totalInjection_of_uniform_voltage).toString
      targetConsequenceName := (``binary_injection_reads_hopfield_energy).toString
      kind := .shapes
      eliminates := ["An independent choice of grid injection at a specified binary memory"]
      pricesOrShapes := "Half of the injection reads the discrete energy plus the sum of edge weights."
      leavesOpen := "The phase landscape between binary samples depends on the pinning."
      regime := "Unit voltage, zero bus coupling and symmetric zero-diagonal neural weights." },
    { bridgeId := "XFER.W10ESP.Pinning"
      sourceNode := .r4_regulatoryTarget
      targetNode := .r1_disposition
      sourceLawName := (``stable_iff_local_minimum).toString
      targetConsequenceName := (``binary_energy_measurements_leave_stability_open).toString
      kind := .leavesOpen
      eliminates := ["Inferring positive definiteness from the entire binary energy table"]
      pricesOrShapes := "The curvature changes by four times the pinning strength in every direction."
      leavesOpen := "Identical binary measurements allow both signs of the least curvature."
      regime := "The four-node path with weights two, one, two and sitewise double-angle pinning." },
    { bridgeId := "XFER.W10ESP.Reversal"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r2_causalRole
      sourceLawName := (``observed_current_optimum).toString
      targetConsequenceName := (``correct_reversal_forces_zero_observed_current).toString
      kind := .shapes
      eliminates := ["A nonzero mean for a current odd under the induced record reversal"]
      pricesOrShapes := "Reversing both the entry order and each entry preserves the observed law."
      leavesOpen := "Swapping the entries alone loses absolute continuity."
      regime := "Three independent fair bits recorded in overlapping two-bit windows." },
    { bridgeId := "XFER.W10ESP.HedgedRepair"
      sourceNode := .r8_moralObligation
      targetNode := .informationalQuantumSubstrate
      sourceLawName := (``combined_repair_feasible_iff_hall_sum).toString
      targetConsequenceName := (``quantum_hedging_guarantees_program_pass_and_bearer_shortfall).toString
      kind := .forbids
      eliminates := ["Full two-bearer repair on any supported outcome of the hedged test"]
      pricesOrShapes := "Each program pass issues exactly one bearer-specific unit for two bearers."
      leavesOpen := "An additional eligible unit can cover the other bearer."
      regime := "The two-copy phase-flip strategy with no external repair stock." } ]

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Electrical Stemmatics, Appeals Silo, and Pinning"
  master := some ``wave10_electrical_stemmatics_appeals_silo_and_pinning_master
  requireMasterWitness := true
  auditNonVacuous := true
  checkAllLocalStructures := true
  transfers := AuditTransfer.ofList wave10ElectricalStemmaticsSiloPinningTransfers
  extraCouplings := [
    (``realize_laminar, ``clean_star_realized),
    (``laminar_of_stemma, ``contaminated_excludes_every_stemma),
    (``tip_deletion_repairs_stemma_iff_hits_crossing_triples, ``one_tip_is_exact_repair_cost),
    (``DDF.Extensions.AlgorithmicRecourseAndDueProcess.Audit.equal_totals_hide_identity,
      ``adjacent_file_hides_denied_bearer),
    (``alpha_C5_square_eq_five, ``pooled_five_necessary),
    (``energy_flip, ``discrete_flip_costs),
    (``stable_iff_local_minimum, ``discrete_memory_stable)
  ]
  reachabilityMode := .directPruned
  bridgeIdPrefix := "XFER.W10ESP."
  requireImportedSources := true
  requireLocalTargets := true
  requireAllFourKinds := true
  expectedTransferCount := some 6
}

open Lean DDF.Meta.KernelHygieneAndVacuityAudit in
run_cmd do
  let env := (← getEnv).setExporting false
  for tr in wave10ElectricalStemmaticsSiloPinningTransfers do
    unless tr.sourceNode != tr.targetNode do
      throwError "Transfer {tr.bridgeId} starts and ends on one node"
  for (source, target) in [
      (``silo_eight_necessary, ``appeals_silo_exact_hierarchy),
      (``physical_pinned_second_variation, ``pinned_hessian_is_physical),
      (``hedge_born_table, ``quantum_hedging_guarantees_program_pass_and_bearer_shortfall)] do
    let some (.thmInfo _) := env.find? source | throwError "Missing source theorem {source}"
    let some (.thmInfo thm) := env.find? target | throwError "Missing target theorem {target}"
    unless (pruneDeadLetsAndElims env thm.value).getUsedConstants.contains source do
      throwError "Pruned proof of {target} does not invoke {source}"

end

end DDF.UnifiedReality.CombinatoricsAndGraphs.ElectricalStemmaticsAppealsSiloAndPinning
