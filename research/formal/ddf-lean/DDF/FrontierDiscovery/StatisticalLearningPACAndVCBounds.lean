import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real

/-!
# Binary classification on finite traces and random samples

The VC dimension takes values in the extended naturals, so unbounded shattering
has dimension infinity. Sample sizes and counts of traces are natural numbers.
-/

namespace DDF.FrontierDiscovery.StatisticalLearningPACAndVCBounds

open Finset MeasureTheory
open scoped BigOperators

noncomputable section

variable {X : Type*}

/-- A class of binary classifiers on an instance space. -/
abbrev HypothesisClass (X : Type*) := Set (X → Bool)

/-- Every assignment of bits on the designated points is realized by a class member.
Any assignment on a subset extends to the ambient space by filling in false. -/
def Shatters (H : HypothesisClass X) (s : Finset X) : Prop :=
  ∀ a : X → Bool, ∃ h ∈ H, ∀ x ∈ s, h x = a x

/-- Supremum of the cardinalities of shattered finite sets. -/
def vcDim (H : HypothesisClass X) : ℕ∞ :=
  ⨆ s : Finset X, ⨆ _ : Shatters H s, (s.card : ℕ∞)

theorem vcDim_le_iff (H : HypothesisClass X) (d : ℕ) :
    vcDim H ≤ d ↔ ∀ s, Shatters H s → s.card ≤ d := by
  simp [vcDim, iSup_le_iff]

/-- Distinct label vectors obtained by restricting the class to a tuple. -/
def traceFamily {I : Type*} [Fintype I] (H : HypothesisClass X) (x : I → X) :
    Finset (I → Bool) := by
  classical exact univ.filter (fun a ↦ ∃ h ∈ H, h ∘ x = a)

private theorem mem_traceFamily {I : Type*} [Fintype I] (H : HypothesisClass X)
    (x : I → X) (a : I → Bool) : a ∈ traceFamily H x ↔ ∃ h ∈ H, h ∘ x = a := by
  classical simp [traceFamily]

/-- Relabeling the index set preserves the number of distinct traces. -/
theorem traceFamily_card_reindex {I J : Type*} [Fintype I] [Fintype J]
    (H : HypothesisClass X) (e : I ≃ J) (x : J → X) :
    (traceFamily H (x ∘ e)).card = (traceFamily H x).card := by
  classical
  symm
  apply Finset.card_bij (fun (a : J → Bool) _ ↦ a ∘ e)
  · intro a ha
    obtain ⟨h, hh, rfl⟩ := (mem_traceFamily ..).mp ha
    exact (mem_traceFamily ..).mpr ⟨h, hh, rfl⟩
  · intro a _ b _ hab
    funext j
    simpa using congrFun hab (e.symm j)
  · intro a ha
    obtain ⟨h, hh, rfl⟩ := (mem_traceFamily ..).mp ha
    exact ⟨h ∘ x, (mem_traceFamily ..).mpr ⟨h, hh, rfl⟩, rfl⟩

/-- Maximum trace count over all embeddings of `n` distinct points (`Fin n ↪ X`).
When `X` has fewer than `n` elements, the embedding type `Fin n ↪ X` is empty and this
`ℕ`-valued supremum collapses to `0`. Use `sampleGrowthFunction` to maximize over arbitrary
(possibly repeated) `n`-point samples `Fin n → X`. -/
def growthFunction (H : HypothesisClass X) (n : ℕ) : ℕ :=
  ⨆ x : Fin n ↪ X, (traceFamily H x).card

theorem traceFamily_card_le_growthFunction {n : ℕ} (H : HypothesisClass X) (x : Fin n ↪ X) :
    (traceFamily H x).card ≤ growthFunction H n := by
  apply le_ciSup (f := fun y : Fin n ↪ X ↦ (traceFamily H y).card) _ x
  refine ⟨Fintype.card (Fin n → Bool), ?_⟩
  rintro _ ⟨y, rfl⟩
  exact (traceFamily H y).card_le_univ

/-- Maximum trace count over all (possibly repeated) `n`-point samples `Fin n → X`.
Unlike `growthFunction`, this does not collapse to `0` when `X` is nonempty with fewer than `n`
elements. -/
def sampleGrowthFunction (H : HypothesisClass X) (n : ℕ) : ℕ :=
  ⨆ x : Fin n → X, (traceFamily H x).card

theorem traceFamily_card_le_sampleGrowthFunction {n : ℕ} (H : HypothesisClass X)
    (x : Fin n → X) :
    (traceFamily H x).card ≤ sampleGrowthFunction H n := by
  apply le_ciSup (f := fun y : Fin n → X ↦ (traceFamily H y).card) _ x
  refine ⟨Fintype.card (Fin n → Bool), ?_⟩
  rintro _ ⟨y, rfl⟩
  exact (traceFamily H y).card_le_univ

/-- Every embedding of `n` distinct points is an `n`-point sample, so `growthFunction` never
exceeds `sampleGrowthFunction`. -/
theorem growthFunction_le_sampleGrowthFunction (H : HypothesisClass X) (n : ℕ) :
    growthFunction H n ≤ sampleGrowthFunction H n :=
  ciSup_le' fun x ↦ traceFamily_card_le_sampleGrowthFunction H x

/-- Project the classifiers with a specified first bit onto the remaining coordinates. -/
private def slice {n : ℕ} (F : Finset (Fin (n + 1) → Bool)) (b : Bool) :
    Finset (Fin n → Bool) := by
  classical exact univ.filter (fun a ↦ Fin.cons b a ∈ F)

private theorem mem_slice {n : ℕ} (F : Finset (Fin (n + 1) → Bool)) (b : Bool)
    (a : Fin n → Bool) : a ∈ slice F b ↔ Fin.cons b a ∈ F := by
  classical simp [slice]

private theorem card_slice {n : ℕ} (F : Finset (Fin (n + 1) → Bool)) (b : Bool) :
    (slice F b).card = (F.filter (fun f ↦ f 0 = b)).card := by
  classical
  apply Finset.card_bij (fun a _ ↦ Fin.cons (α := fun _ : Fin (n + 1) ↦ Bool) b a)
  · intro a ha
    simp [((mem_slice F b a).mp ha)]
  · intro a ha c hc he
    exact (Fin.cons_inj.mp he).2
  · intro f hf
    obtain ⟨hf, hb⟩ := mem_filter.mp hf
    subst b
    exact ⟨Fin.tail f, (mem_slice ..).mpr (by simpa using hf), Fin.cons_self_tail f⟩

/-- A tail with two possible first bits contributes one extra classifier. -/
private theorem card_split {n : ℕ} (F : Finset (Fin (n + 1) → Bool)) :
    F.card = (slice F false ∪ slice F true).card + (slice F false ∩ slice F true).card := by
  classical
  rw [card_union_add_card_inter, card_slice, card_slice]
  simpa using (F.card_filter_add_card_filter_not (fun f ↦ f 0 = false)).symm

private theorem shatters_lift_union {n : ℕ} {F : Finset (Fin (n + 1) → Bool)}
    {s : Finset (Fin n)} (hs : Shatters (↑(slice F false ∪ slice F true)) s) :
    Shatters (↑F) (s.map (Fin.succEmb n)) := by
  intro a
  obtain ⟨u, hu, matchTail⟩ := hs (Fin.tail a)
  have witness : ∃ b, Fin.cons b u ∈ F := by
    rcases mem_union.mp hu with h | h
    · exact ⟨false, (mem_slice ..).mp h⟩
    · exact ⟨true, (mem_slice ..).mp h⟩
  obtain ⟨b, hb⟩ := witness
  refine ⟨Fin.cons b u, hb, ?_⟩
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
  exact (Fin.cons_succ ..).trans (matchTail i hi)

private theorem shatters_lift_inter {n : ℕ} {F : Finset (Fin (n + 1) → Bool)}
    {s : Finset (Fin n)} (hs : Shatters (↑(slice F false ∩ slice F true)) s) :
    Shatters (↑F) (insert 0 (s.map (Fin.succEmb n))) := by
  intro a
  obtain ⟨u, hu, matchTail⟩ := hs (Fin.tail a)
  obtain ⟨hf, ht⟩ := mem_inter.mp hu
  refine ⟨Fin.cons (a 0) u, ?_, ?_⟩
  · cases a 0
    · exact (mem_slice ..).mp hf
    · exact (mem_slice ..).mp ht
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact Fin.cons_zero ..
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
      exact (Fin.cons_succ ..).trans (matchTail i hi)

private theorem pascal_sum (n d : ℕ) :
    (∑ i ∈ range (d + 2), n.choose i) + (∑ i ∈ range (d + 1), n.choose i) =
      ∑ i ∈ range (d + 2), (n + 1).choose i := by
  rw [sum_range_succ' (fun i ↦ (n + 1).choose i), sum_range_succ' (fun i ↦ n.choose i)]
  simp only [Nat.choose_succ_succ, sum_add_distrib, Nat.choose_zero_right, Nat.succ_eq_add_one]
  omega

/-- Exact Sauer-Shelah-Perles bound for a family of bit vectors on `n` coordinates. -/
theorem sauer_shelah_lemma {n d : ℕ} (F : Finset (Fin n → Bool))
    (hd : ∀ s : Finset (Fin n), Shatters (↑F) s → s.card ≤ d) :
    F.card ≤ ∑ i ∈ range (d + 1), n.choose i := by
  classical
  induction n generalizing d with
  | zero =>
    have h : F.card ≤ 1 := by simpa using F.card_le_univ
    rw [sum_range_succ']
    simp only [Nat.choose_zero_right]
    omega
  | succ n ih =>
    have hu := ih (slice F false ∪ slice F true) (d := d) (fun s hs ↦ by
      simpa using hd _ (shatters_lift_union hs))
    have hi (s : Finset (Fin n)) (hs : Shatters (↑(slice F false ∩ slice F true)) s) :
        s.card + 1 ≤ d := by
      have hzero : 0 ∉ s.map (Fin.succEmb n) := by simp [Finset.mem_map]
      simpa [Finset.card_insert_of_notMem hzero] using hd _ (shatters_lift_inter hs)
    rw [card_split]
    cases d with
    | zero =>
      have he : slice F false ∩ slice F true = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu'
        have h := hi ∅ (fun _ ↦ ⟨u, hu', by simp⟩)
        simp at h
      simpa [he] using hu
    | succ d =>
      have hinter := ih (slice F false ∩ slice F true) (d := d) (fun s hs ↦ by
        have := hi s hs
        omega)
      exact (Nat.add_le_add hu hinter).trans_eq (pascal_sum n d)

/-- A finite set can be enumerated in any order to apply the coordinate bound. -/
theorem traceFamily_card_le {n d : ℕ} (H : HypothesisClass X) (hd : vcDim H ≤ d)
    (x : Fin n ↪ X) :
    (traceFamily H x).card ≤ ∑ i ∈ range (d + 1), n.choose i := by
  classical
  apply sauer_shelah_lemma
  intro s hs
  suffices Shatters H (s.map x) by simpa using (vcDim_le_iff H d).mp hd _ this
  intro a
  obtain ⟨u, hu, hm⟩ := hs (a ∘ x)
  obtain ⟨h, hh, rfl⟩ := (mem_traceFamily ..).mp hu
  refine ⟨h, hh, ?_⟩
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
  exact hm i hi

/-- For any concrete finite set, count the realized functions on its subtype. -/
theorem sauer_shelah_on_finset {n d : ℕ} (H : HypothesisClass X) (hd : vcDim H ≤ d)
    (s : Finset X) (hs : s.card = n) :
    (traceFamily H (Subtype.val : s → X)).card ≤ ∑ i ∈ range (d + 1), n.choose i := by
  subst n
  let e := s.equivFin.symm
  let x := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
  exact (traceFamily_card_reindex H e Subtype.val).symm.le.trans (traceFamily_card_le H hd x)

theorem growthFunction_le {d : ℕ} (H : HypothesisClass X) (hd : vcDim H ≤ d) (n : ℕ) :
    growthFunction H n ≤ ∑ i ∈ range (d + 1), n.choose i :=
  ciSup_le' (traceFamily_card_le H hd)

/-- Sauer-Shelah bound for `sampleGrowthFunction`: for arbitrary (possibly repeated) `n`-point
samples, every trace on `x : Fin n → X` is determined by its restriction to `univ.image x`,
whose cardinality `m ≤ n` gives `(traceFamily H x).card ≤ ∑ i ≤ d, m.choose i ≤ ∑ i ≤ d, n.choose i`
without requiring `n ≤ |X|`. -/
theorem sampleGrowthFunction_le_sauer_shelah {d : ℕ} (H : HypothesisClass X)
    (hd : vcDim H ≤ d) (n : ℕ) :
    sampleGrowthFunction H n ≤ ∑ i ∈ range (d + 1), n.choose i := by
  classical
  apply ciSup_le'
  intro x
  let s : Finset X := univ.image x
  have hbij : (traceFamily H x).card = (traceFamily H (Subtype.val : s → X)).card := by
    symm
    apply Finset.card_bij
      (fun (g : s → Bool) _ (i : Fin n) ↦ g ⟨x i, mem_image_of_mem x (mem_univ i)⟩)
    · intro g hg
      obtain ⟨h, hh, rfl⟩ := (mem_traceFamily ..).mp hg
      exact (mem_traceFamily ..).mpr ⟨h, hh, rfl⟩
    · intro g₁ _ g₂ _ heq
      funext y
      obtain ⟨i, _, hi⟩ := mem_image.mp y.property
      have hy : (⟨x i, mem_image_of_mem x (mem_univ i)⟩ : s) = y := Subtype.ext hi
      simpa only [hy] using congrFun heq i
    · intro a ha
      obtain ⟨h, hh, rfl⟩ := (mem_traceFamily ..).mp ha
      exact ⟨h ∘ (Subtype.val : s → X), (mem_traceFamily ..).mpr ⟨h, hh, rfl⟩, rfl⟩
  have hcard : s.card ≤ n := by
    simpa using (card_image_le (s := (univ : Finset (Fin n))) (f := x))
  calc
    (traceFamily H x).card = (traceFamily H (Subtype.val : s → X)).card := hbij
    _ ≤ ∑ i ∈ range (d + 1), s.card.choose i := sauer_shelah_on_finset H hd s rfl
    _ ≤ ∑ i ∈ range (d + 1), n.choose i :=
      Finset.sum_le_sum fun i _ ↦ Nat.choose_le_choose i hcard

/-- Explicit empty-embedding collapse witness: on `X = Unit` with `H = Set.univ` and `n = 2`,
`Fin 2 ↪ Unit` is empty so `growthFunction H 2 = 0`, whereas `sampleGrowthFunction H 2 = 2`. -/
theorem growthFunction_unit_two_collapse_vs_sampleGrowthFunction :
    growthFunction (Set.univ : HypothesisClass Unit) 2 = 0 ∧
    sampleGrowthFunction (Set.univ : HypothesisClass Unit) 2 = 2 := by
  constructor
  · apply Nat.eq_zero_of_le_zero
    apply ciSup_le'
    intro e
    have h01 : (0 : Fin 2) = 1 := e.injective (Subsingleton.elim (e 0) (e 1))
    exact absurd h01 (by decide)
  · have htrace : ∀ x : Fin 2 → Unit,
        (traceFamily (Set.univ : HypothesisClass Unit) x).card = 2 := by
      intro x
      have hset : traceFamily (Set.univ : HypothesisClass Unit) x =
          {fun _ : Fin 2 ↦ false, fun _ : Fin 2 ↦ true} := by
        ext a
        simp only [mem_traceFamily, Set.mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h, rfl⟩
          cases hb : h () with
          | false =>
            left
            funext i
            simp [Function.comp_apply, hb]
          | true =>
            right
            funext i
            simp [Function.comp_apply, hb]
        · rintro (rfl | rfl)
          · exact ⟨fun _ ↦ false, rfl⟩
          · exact ⟨fun _ ↦ true, rfl⟩
      rw [hset, card_pair]
      intro hEq
      have := congrFun hEq 0
      exact Bool.false_ne_true this
    apply le_antisymm
    · exact ciSup_le' fun x ↦ (htrace x).le
    · exact (htrace (fun _ ↦ ())).symm.le.trans
        (traceFamily_card_le_sampleGrowthFunction (Set.univ : HypothesisClass Unit) (fun _ ↦ ()))

/-- Elementary polynomial bound on the `(d + 1)`-term Sauer-Shelah binomial sum:
`∑ i ∈ range (d + 1), N.choose i ≤ (N + 1) ^ d` for all `N, d : ℕ`. -/
theorem sauer_shelah_sum_le_pow (N d : ℕ) :
    (∑ i ∈ range (d + 1), N.choose i) ≤ (N + 1) ^ d := by
  induction N generalizing d with
  | zero =>
    rw [sum_range_succ']
    simp
  | succ N ih =>
    cases d with
    | zero => simp
    | succ d =>
      rw [← pascal_sum N d]
      have hstep : ∀ a k : ℕ, a ^ (k + 1) + a ^ k ≤ (a + 1) ^ (k + 1) := by
        intro a k
        induction k with
        | zero => simp
        | succ k ihk =>
          calc
            a ^ (k + 2) + a ^ (k + 1)
                ≤ (a ^ (k + 1) + a ^ k) * (a + 1) := by
                  rw [show (a ^ (k + 1) + a ^ k) * (a + 1) =
                    (a ^ (k + 2) + a ^ (k + 1)) + (a ^ (k + 1) + a ^ k) by ring]
                  exact Nat.le_add_right _ _
            _ ≤ (a + 1) ^ (k + 1) * (a + 1) := Nat.mul_le_mul_right (a + 1) ihk
            _ = (a + 1) ^ (k + 2) := (pow_succ (a + 1) (k + 1)).symm
      exact (Nat.add_le_add (ih (d + 1)) (ih d)).trans (hstep (N + 1) d)

/-- On any finite domain `X`, `sauer_shelah_lemma` bounds the number of distinct hypotheses in
any class `H : HypothesisClass X` with `vcDim H ≤ d` by
`∑ i ∈ range (d + 1), (Fintype.card X).choose i`. -/
theorem hypothesisClass_card_le_sauer_shelah [Fintype X] {d : ℕ}
    (H : HypothesisClass X) (hd : vcDim H ≤ d) :
    (traceFamily H (id : X → X)).card ≤ ∑ i ∈ range (d + 1), (Fintype.card X).choose i := by
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  have hreindex : (traceFamily H (id ∘ e)).card = (traceFamily H (id : X → X)).card :=
    traceFamily_card_reindex H e id
  rw [← hreindex]
  exact traceFamily_card_le H hd e.toEmbedding

private theorem mem_traceFamily_id [Fintype X] (H : HypothesisClass X) (h : X → Bool) :
    h ∈ traceFamily H (id : X → X) ↔ h ∈ H := by
  rw [mem_traceFamily]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact hg
  · intro hh
    exact ⟨h, hh, rfl⟩

section PAC

/-- Population misclassification probability under the instance distribution. -/
def trueError [MeasurableSpace X] (μ : Measure X) (target h : X → Bool) : ℝ :=
  μ.real {x | h x ≠ target x}

/-- Empirical mistakes, counted with multiplicity in the ordered sample. -/
def mistakes {m : ℕ} (target h : X → Bool) (x : Fin m → X) : ℕ :=
  (univ.filter fun i ↦ h (x i) ≠ target (x i)).card

/-- Minimizing the mistake count also minimizes its normalization by sample size. -/
def IsERM {m : ℕ} (H : Finset (X → Bool)) (target h : X → Bool) (x : Fin m → X) : Prop :=
  h ∈ H ∧ ∀ g ∈ H, mistakes target h x ≤ mistakes target g x

theorem erm_iff_consistent {m : ℕ} {H : Finset (X → Bool)} {target h : X → Bool}
    (ht : target ∈ H) (x : Fin m → X) :
    IsERM H target h x ↔ h ∈ H ∧ ∀ i, h (x i) = target (x i) := by
  have hz : mistakes target h x = 0 ↔ ∀ i, h (x i) = target (x i) := by
    simp [mistakes]
  constructor
  · rintro ⟨hh, hmin⟩
    exact ⟨hh, hz.mp (by simpa [mistakes] using hmin target ht)⟩
  · rintro ⟨hh, hagree⟩
    exact ⟨hh, fun g _ ↦ (hz.mpr hagree).trans_le (Nat.zero_le _)⟩

/-- Empirical risk minimization over an arbitrary hypothesis class `H : HypothesisClass X`. -/
def IsERMClass {m : ℕ} (H : HypothesisClass X) (target h : X → Bool) (x : Fin m → X) : Prop :=
  h ∈ H ∧ ∀ g ∈ H, mistakes target h x ≤ mistakes target g x

theorem ermClass_iff_consistent {m : ℕ} {H : HypothesisClass X} {target h : X → Bool}
    (ht : target ∈ H) (x : Fin m → X) :
    IsERMClass H target h x ↔ h ∈ H ∧ ∀ i, h (x i) = target (x i) := by
  have hz : mistakes target h x = 0 ↔ ∀ i, h (x i) = target (x i) := by
    simp [mistakes]
  constructor
  · rintro ⟨hh, hmin⟩
    exact ⟨hh, hz.mp (by simpa [mistakes] using hmin target ht)⟩
  · rintro ⟨hh, hagree⟩
    exact ⟨hh, fun g _ ↦ (hz.mpr hagree).trans_le (Nat.zero_le _)⟩

private def consistentEvent (m : ℕ) (target h : X → Bool) : Set (Fin m → X) :=
  Set.univ.pi (fun _ ↦ {x | h x = target x})

variable [MeasurableSpace X]

/-- The exact survival probability of one classifier under independent sampling. -/
theorem consistent_probability (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ)
    (target h : X → Bool) (hm : MeasurableSet {x | h x = target x}) :
    (Measure.pi fun _ : Fin m ↦ μ).real {x | ∀ i, h (x i) = target (x i)} =
      (1 - trueError μ target h) ^ m := by
  have herr : trueError μ target h = 1 - μ.real {x | h x = target x} :=
    probReal_compl_eq_one_sub hm
  have he : {x : Fin m → X | ∀ i, h (x i) = target (x i)} = consistentEvent m target h := by
    ext x
    simp [consistentEvent, Set.mem_pi]
  rw [he, herr, sub_sub_cancel]
  simp [consistentEvent, Measure.real, Measure.pi_pi]

/-- For a realizable finite class, the sample threshold controls all empirical
minimizers simultaneously. The product law permits repeated sample points. -/
theorem finite_pac_bound (μ : Measure X) [IsProbabilityMeasure μ] (H : Finset (X → Bool))
    (target : X → Bool) (ht : target ∈ H)
    (hm : ∀ h ∈ H, MeasurableSet {x | h x = target x})
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (m : ℕ)
    (hsamples : (1 / ε) * (Real.log H.card + Real.log (1 / δ)) ≤ m) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ μ).real
      {x | ∀ h, IsERM H target h x → trueError μ target h < ε} := by
  classical
  let B := H.filter (fun h ↦ ε ≤ trueError μ target h)
  let ν := Measure.pi (fun _ : Fin m ↦ μ)
  let E := consistentEvent m target
  have hprob (h) (hh : h ∈ B) : ν.real (E h) ≤ Real.exp (m * -ε) := by
    obtain ⟨hH, he⟩ := mem_filter.mp hh
    have hE : E h = {x | ∀ i, h (x i) = target (x i)} := by
      ext x
      simp [E, consistentEvent, Set.mem_pi]
    rw [hE, show ν = Measure.pi (fun _ : Fin m ↦ μ) from rfl,
      consistent_probability μ m target h (hm h hH), Real.exp_nat_mul]
    have hnonneg : 0 ≤ 1 - trueError μ target h := by
      have : trueError μ target h = 1 - μ.real {x | h x = target x} :=
        probReal_compl_eq_one_sub (hm h hH)
      rw [this, sub_sub_cancel]
      exact measureReal_nonneg
    exact pow_le_pow_left₀ hnonneg ((sub_le_sub_left he 1).trans (Real.one_sub_le_exp_neg ε)) _
  have hcard : (0 : ℝ) < H.card := by exact_mod_cast (Finset.card_pos.mpr ⟨target, ht⟩)
  have hbudget : Real.log H.card - Real.log δ ≤ m * ε := by
    apply (div_le_iff₀ hε).mp
    simpa [Real.log_div, ne_of_gt hδ, div_eq_inv_mul, sub_eq_add_neg] using hsamples
  have htail : H.card * Real.exp (m * -ε) ≤ δ := by
    calc
      _ = Real.exp (Real.log H.card + m * -ε) := by rw [Real.exp_add, Real.exp_log hcard]
      _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by linarith)
      _ = δ := Real.exp_log hδ
  have hfail : ν.real (⋃ h ∈ B, E h) ≤ δ := calc
    _ ≤ ∑ h ∈ B, ν.real (E h) := measureReal_biUnion_finset_le B E
    _ ≤ ∑ _h ∈ B, Real.exp (m * -ε) := sum_le_sum hprob
    _ = B.card * Real.exp (m * -ε) := by simp
    _ ≤ H.card * Real.exp (m * -ε) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact_mod_cast (card_filter_le H _)
    _ ≤ δ := htail
  have hmeas : MeasurableSet (⋃ h ∈ B, E h) :=
    B.measurableSet_biUnion (fun h hh ↦ MeasurableSet.univ_pi (fun _ ↦ hm h (mem_filter.mp hh).1))
  have hgood : {x | ∀ h, IsERM H target h x → trueError μ target h < ε} =
      (⋃ h ∈ B, E h)ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    simp [erm_iff_consistent ht, B, E, consistentEvent, Set.mem_pi]
    grind
  rw [hgood, probReal_compl_eq_one_sub hmeas]
  exact sub_le_sub_left hfail 1

/-- Explicit Sauer-Shelah PAC failure bound on any finite domain `X`: for ANY realizable
hypothesis class `H : HypothesisClass X` with `vcDim H ≤ d` (no `Finset H` size assumption),
`sauer_shelah_lemma` bounds the distinct behaviors of `H` on `X` by
`∑ i ∈ range (d + 1), (Fintype.card X).choose i`, giving failure probability at most
`(∑ i ∈ range (d + 1), (Fintype.card X).choose i) * (1 - ε) ^ m`. -/
theorem vc_dim_pac_failure_bound [Fintype X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {d : ℕ} (H : HypothesisClass X) (hd : vcDim H ≤ d)
    (target : X → Bool) (ht : target ∈ H)
    (hm : ∀ h ∈ H, MeasurableSet {x | h x = target x})
    {ε : ℝ} (hε1 : ε ≤ 1) (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ μ).real
      {x | ∃ h, IsERMClass H target h x ∧ ε ≤ trueError μ target h} ≤
      ((∑ i ∈ range (d + 1), (Fintype.card X).choose i : ℕ) : ℝ) * (1 - ε) ^ m := by
  classical
  let Hfin : Finset (X → Bool) := traceFamily H (id : X → X)
  let B : Finset (X → Bool) := Hfin.filter (fun h ↦ ε ≤ trueError μ target h)
  let ν := Measure.pi (fun _ : Fin m ↦ μ)
  let E := consistentEvent m target
  have hbad :
      {x : Fin m → X | ∃ h, IsERMClass H target h x ∧ ε ≤ trueError μ target h} =
        ⋃ h ∈ B, E h := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ermClass_iff_consistent ht, B, Hfin,
      mem_filter, mem_traceFamily_id, E, consistentEvent, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    tauto
  have hprob (h : X → Bool) (hh : h ∈ B) : ν.real (E h) ≤ (1 - ε) ^ m := by
    obtain ⟨hHfin, he⟩ := mem_filter.mp hh
    have hH : h ∈ H := (mem_traceFamily_id H h).mp hHfin
    have hE : E h = {x | ∀ i, h (x i) = target (x i)} := by
      ext x
      simp [E, consistentEvent, Set.mem_pi]
    rw [hE, show ν = Measure.pi (fun _ : Fin m ↦ μ) from rfl,
      consistent_probability μ m target h (hm h hH)]
    have hnonneg : 0 ≤ 1 - trueError μ target h := by
      have : trueError μ target h = 1 - μ.real {x | h x = target x} :=
        probReal_compl_eq_one_sub (hm h hH)
      rw [this, sub_sub_cancel]
      exact measureReal_nonneg
    exact pow_le_pow_left₀ hnonneg (sub_le_sub_left he 1) m
  have hpow_nonneg : 0 ≤ (1 - ε) ^ m := pow_nonneg (sub_nonneg.mpr hε1) m
  have hcard_le : Hfin.card ≤ ∑ i ∈ range (d + 1), (Fintype.card X).choose i :=
    hypothesisClass_card_le_sauer_shelah H hd
  rw [show Measure.pi (fun _ : Fin m ↦ μ) = ν from rfl, hbad]
  calc
    ν.real (⋃ h ∈ B, E h)
        ≤ ∑ h ∈ B, ν.real (E h) := measureReal_biUnion_finset_le B E
    _ ≤ ∑ _h ∈ B, (1 - ε) ^ m := sum_le_sum hprob
    _ = (B.card : ℝ) * (1 - ε) ^ m := by simp
    _ ≤ (Hfin.card : ℝ) * (1 - ε) ^ m := by
      apply mul_le_mul_of_nonneg_right _ hpow_nonneg
      exact_mod_cast (card_filter_le Hfin _)
    _ ≤ ((∑ i ∈ range (d + 1), (Fintype.card X).choose i : ℕ) : ℝ) * (1 - ε) ^ m := by
      apply mul_le_mul_of_nonneg_right _ hpow_nonneg
      exact_mod_cast hcard_le

/-- VC-dimension PAC generalization theorem on any finite domain `X`: for ANY realizable
hypothesis class `H : HypothesisClass X` with `vcDim H ≤ d` (no `Finset H` size assumption),
`sauer_shelah_lemma` bounds the distinct behaviors of `H` on `X` by
`∑ i ∈ range (d + 1), (Fintype.card X).choose i`, deriving both:
1. the explicit failure probability bound
   `≤ (∑ i ∈ range (d + 1), (Fintype.card X).choose i) * (1 - ε) ^ m`, and
2. generalization confidence at least `1 - δ` for every empirical risk minimizer once `m`
   meets the Sauer-Shelah sample complexity threshold. -/
theorem vc_dim_pac_bound [Fintype X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {d : ℕ} (H : HypothesisClass X) (hd : vcDim H ≤ d)
    (target : X → Bool) (ht : target ∈ H)
    (hm : ∀ h ∈ H, MeasurableSet {x | h x = target x})
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (m : ℕ)
    (hsamples :
      (1 / ε) * (Real.log ((∑ i ∈ range (d + 1), (Fintype.card X).choose i : ℕ) : ℝ) +
        Real.log (1 / δ)) ≤ m) :
    (Measure.pi fun _ : Fin m ↦ μ).real
      {x | ∃ h, IsERMClass H target h x ∧ ε ≤ trueError μ target h} ≤
      ((∑ i ∈ range (d + 1), (Fintype.card X).choose i : ℕ) : ℝ) * (1 - ε) ^ m ∧
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ μ).real
      {x | ∀ h, IsERMClass H target h x → trueError μ target h < ε} := by
  constructor
  · exact vc_dim_pac_failure_bound μ H hd target ht hm hε1 m
  · let Hfin : Finset (X → Bool) := traceFamily H (id : X → X)
    have htFin : target ∈ Hfin := (mem_traceFamily_id H target).mpr ht
    have hmFin : ∀ h ∈ Hfin, MeasurableSet {x | h x = target x} :=
      fun h hh ↦ hm h ((mem_traceFamily_id H h).mp hh)
    have hcardPos : (0 : ℝ) < Hfin.card := by
      exact_mod_cast (Finset.card_pos.mpr ⟨target, htFin⟩)
    have hcardLe : (Hfin.card : ℝ) ≤
        ((∑ i ∈ range (d + 1), (Fintype.card X).choose i : ℕ) : ℝ) := by
      exact_mod_cast hypothesisClass_card_le_sauer_shelah H hd
    have hlogLe : Real.log Hfin.card ≤
        Real.log ((∑ i ∈ range (d + 1), (Fintype.card X).choose i : ℕ) : ℝ) :=
      Real.log_le_log hcardPos hcardLe
    have hsamplesFin : (1 / ε) * (Real.log Hfin.card + Real.log (1 / δ)) ≤ m := by
      have h1ε : 0 ≤ 1 / ε := div_nonneg zero_le_one hε.le
      exact (mul_le_mul_of_nonneg_left (add_le_add hlogLe le_rfl) h1ε).trans hsamples
    have hpac := finite_pac_bound μ Hfin target htFin hmFin hε hδ m hsamplesFin
    have hsetEq :
        {x : Fin m → X | ∀ h, IsERM Hfin target h x → trueError μ target h < ε} =
        {x : Fin m → X | ∀ h, IsERMClass H target h x → trueError μ target h < ε} := by
      ext x
      simp only [Set.mem_ofPred_eq, erm_iff_consistent htFin, ermClass_iff_consistent ht, Hfin,
        mem_traceFamily_id]
    rwa [hsetEq] at hpac

/-- Polynomial-growth VC sample complexity theorem: combining `sauer_shelah_lemma` with
`sauer_shelah_sum_le_pow` (`∑ i ∈ range (d + 1), N.choose i ≤ (N + 1) ^ d`), a sample size
of at least `(1 / ε) * (d * Real.log (Fintype.card X + 1) + Real.log (1 / δ))` guarantees
generalization confidence at least `1 - δ` for every ERM classifier in `H` without depending
on `|H|`. -/
theorem vc_dim_pac_bound_poly [Fintype X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {d : ℕ} (H : HypothesisClass X) (hd : vcDim H ≤ d)
    (target : X → Bool) (ht : target ∈ H)
    (hm : ∀ h ∈ H, MeasurableSet {x | h x = target x})
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (m : ℕ)
    (hsamples :
      (1 / ε) * ((d : ℝ) * Real.log ((Fintype.card X : ℝ) + 1) + Real.log (1 / δ)) ≤ m) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ μ).real
      {x | ∀ h, IsERMClass H target h x → trueError μ target h < ε} := by
  let Hfin : Finset (X → Bool) := traceFamily H (id : X → X)
  have htFin : target ∈ Hfin := (mem_traceFamily_id H target).mpr ht
  have hmFin : ∀ h ∈ Hfin, MeasurableSet {x | h x = target x} :=
    fun h hh ↦ hm h ((mem_traceFamily_id H h).mp hh)
  have hcardPos : (0 : ℝ) < Hfin.card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨target, htFin⟩)
  have hcardLeNat : Hfin.card ≤ (Fintype.card X + 1) ^ d :=
    (hypothesisClass_card_le_sauer_shelah H hd).trans
      (sauer_shelah_sum_le_pow (Fintype.card X) d)
  have hcardLe : (Hfin.card : ℝ) ≤ ((Fintype.card X : ℝ) + 1) ^ d := by
    exact_mod_cast hcardLeNat
  have hlogLe : Real.log Hfin.card ≤ (d : ℝ) * Real.log ((Fintype.card X : ℝ) + 1) := by
    calc
      Real.log Hfin.card ≤ Real.log (((Fintype.card X : ℝ) + 1) ^ d) :=
        Real.log_le_log hcardPos hcardLe
      _ = (d : ℝ) * Real.log ((Fintype.card X : ℝ) + 1) := Real.log_pow _ d
  have hsamplesFin : (1 / ε) * (Real.log Hfin.card + Real.log (1 / δ)) ≤ m := by
    have h1ε : 0 ≤ 1 / ε := div_nonneg zero_le_one hε.le
    exact (mul_le_mul_of_nonneg_left (add_le_add hlogLe le_rfl) h1ε).trans hsamples
  have hpac := finite_pac_bound μ Hfin target htFin hmFin hε hδ m hsamplesFin
  have hsetEq :
      {x : Fin m → X | ∀ h, IsERM Hfin target h x → trueError μ target h < ε} =
      {x : Fin m → X | ∀ h, IsERMClass H target h x → trueError μ target h < ε} := by
    ext x
    simp only [Set.mem_ofPred_eq, erm_iff_consistent htFin, ermClass_iff_consistent ht, Hfin,
      mem_traceFamily_id]
  rwa [hsetEq] at hpac

end PAC

section NoFreeLunch

/-- The learner sees the ordered locations and their observed bits. -/
abbrev Learner (X : Type*) (m : ℕ) := (Fin m → X) → (Fin m → Bool) → X → Bool

/-- Uniform testing on the complement of the distinct training locations. -/
def unseenPoints [Fintype X] {m : ℕ} (x : Fin m → X) : Finset X := by
  classical exact (univ.image x)ᶜ

private theorem mem_unseenPoints [Fintype X] {m : ℕ} (x : Fin m → X) (z : X) :
    z ∈ unseenPoints x ↔ ∀ i, x i ≠ z := by
  classical simp [unseenPoints]

private theorem unseen_nonempty [Fintype X] {m : ℕ} (x : Fin m → X)
    (hm : m < Fintype.card X) : (unseenPoints x).Nonempty := by
  classical
  have hseen : (univ.image x).card ≤ m := by simpa using (card_image_le (s := univ) (f := x))
  apply card_pos.mp
  rw [unseenPoints, card_compl]
  omega

/-- Pointwise zero-one loss of the prediction made from the labeled sample. -/
def pointLoss {m : ℕ} (L : Learner X m) (t : X → Bool) (x : Fin m → X) (z : X) : ℝ :=
  if L x (t ∘ x) z = t z then 0 else 1

/-- Conditional test error given the sample and a uniformly drawn unseen point. -/
def unseenError [Fintype X] {m : ℕ} (L : Learner X m) (t : X → Bool) (x : Fin m → X) : ℝ :=
  𝔼 z ∈ unseenPoints x, pointLoss L t x z

/-- Expected conditional test error for independent uniform training draws. -/
def expectedUnseenError [Fintype X] {m : ℕ} (L : Learner X m) (t : X → Bool) : ℝ :=
  𝔼 x, unseenError L t x

private def flipAt [DecidableEq X] (z : X) (t : X → Bool) (y : X) : Bool :=
  if y = z then !(t y) else t y

/-- Flipping the target at a single unobserved point pairs a hit with a miss. -/
theorem average_pointLoss_eq_half [Fintype X] [DecidableEq X] {m : ℕ} (L : Learner X m)
    (x : Fin m → X) (z : X) (hz : z ∈ unseenPoints x) :
    (𝔼 t : X → Bool, pointLoss L t x z) = 1 / 2 := by
  have haway := (mem_unseenPoints x z).mp hz
  have hinv : Function.Involutive (flipAt z) := by
    intro t
    funext y
    by_cases hy : y = z <;> simp [flipAt, hy]
  let loss := fun t ↦ pointLoss L t x z
  have pair (t : X → Bool) : loss t + loss (flipAt z t) = 1 := by
    have same : flipAt z t ∘ x = t ∘ x := by
      funext i
      simp [Function.comp_apply, flipAt, haway i]
    simp only [loss, pointLoss, same, flipAt]
    cases L x (t ∘ x) z <;> cases t z <;> norm_num
  have perm : (𝔼 t, loss (flipAt z t)) = 𝔼 t, loss t :=
    Fintype.expect_bijective _ hinv.bijective _ _ (fun _ ↦ rfl)
  have total : (𝔼 t, loss t) + (𝔼 t, loss (flipAt z t)) = 1 := by
    rw [← Finset.expect_add_distrib]
    simpa only [pair] using (Fintype.expect_const (ι := X → Bool) (1 : ℝ))
  rw [perm] at total
  change (𝔼 t, loss t) = 1 / 2
  linarith

/-- Averaging over every Boolean target gives exactly one half for each sample. -/
theorem average_unseenError_eq_half [Fintype X] [DecidableEq X] {m : ℕ} (hm : m < Fintype.card X)
    (L : Learner X m) (x : Fin m → X) : (𝔼 t, unseenError L t x) = 1 / 2 := by
  unfold unseenError
  rw [expect_comm]
  calc
    _ = 𝔼 _z ∈ unseenPoints x, (1 / 2 : ℝ) :=
      expect_congr rfl (fun z hz ↦ average_pointLoss_eq_half L x z hz)
    _ = _ := expect_const (unseen_nonempty x hm) _

/-- The target average stays exactly one half after averaging over training tuples. -/
theorem average_expectedUnseenError_eq_half [Fintype X] [DecidableEq X] {m : ℕ}
    (hm : m < Fintype.card X)
    (L : Learner X m) : (𝔼 t, expectedUnseenError L t) = 1 / 2 := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  unfold expectedUnseenError
  rw [expect_comm]
  simp_rw [average_unseenError_eq_half hm L]
  exact Fintype.expect_const _

/-- The normalized exhaustive sum has one term for each of the binary labelings. -/
theorem uniform_target_average {m : ℕ} (hm : 0 < m) (L : Learner (Fin (2 * m)) m) :
    (∑ t, expectedUnseenError L t) / (2 : ℝ) ^ (2 * m) = 1 / 2 := by
  have hsize : m < Fintype.card (Fin (2 * m)) := by simp; omega
  have h := average_expectedUnseenError_eq_half hsize L
  rw [Fintype.expect_eq_sum_div_card] at h
  simpa [Fintype.card_fun] using h

/-- On a domain of size twice the positive sample size, some fixed target has
expected error at least one half on unseen points, for every deterministic learner. -/
theorem no_free_lunch_finite {m : ℕ} (hm : 0 < m) (L : Learner (Fin (2 * m)) m) :
    ∃ t, 1 / 2 ≤ expectedUnseenError L t := by
  have hsize : m < Fintype.card (Fin (2 * m)) := by simp; omega
  obtain ⟨t, _, ht⟩ := Finset.exists_le_of_le_expect univ_nonempty
    (average_expectedUnseenError_eq_half hsize L).ge
  exact ⟨t, ht⟩

end NoFreeLunch

end

end DDF.FrontierDiscovery.StatisticalLearningPACAndVCBounds
