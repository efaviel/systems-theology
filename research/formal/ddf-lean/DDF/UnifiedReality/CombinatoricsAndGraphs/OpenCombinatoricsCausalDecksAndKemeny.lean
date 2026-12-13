/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.Foundations.FiniteIncidenceComplex
import DDF.Foundations.BudgetedExclusionAndProtection
import DDF.Foundations.WeightedSpectralAndBlockRayleigh
import DDF.Foundations.ModalAndOntology
import DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
import DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
import DDF.Meta.KernelHygieneAndVacuityAudit
import DDF.Reality.TypedBridgeConstitution
import DDF.UnifiedReality.MetaphysicsAndTheology.FarkasSilhouetteEngineConleyAndPeierls

/-!
# Four-set obstructions, causal decks and threshold graph random walks

Part of the Divine Design Framework in systems theology.
The incidence, causal and spectral results concern specified finite mathematical models.

The four-set criterion uses the stable test families of Poonen's theorem as stated in
Pulaj and Wood, *Local Configurations in Union-Closed Families*, Theorem 1.1.
The spectral observable is the creation-code formula in Theorem 3.8 of Breen, Kim,
Low Fung, Mann, Parfeni and Tedesco, *Threshold graphs, Kemeny's constant, and
related random walk parameters*. Lean derives the graph-family formulas from
that sum. Its identification with the hitting-time definition is Theorem 3.8.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

open scoped BigOperators
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.Reality.TypedBridgeConstitution (ConstraintTransfer)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-! ## Part I. Poonen's stable-family criterion and the four-point attachment -/

abbrev Family (α : Type) := Finset (Finset α)

def FourUniform {α : Type} (G : Family α) : Prop := ∀ g ∈ G, g.card = 4

/-- Closure within the test family and stability under each proposed generator.
Stability under their whole union closure follows by iteration. -/
def StableTest {α : Type} [DecidableEq α] (G B : Family α) : Prop :=
  (∀ u ∈ B, ∀ v ∈ B, u ∪ v ∈ B) ∧ (∀ u ∈ B, ∀ g ∈ G, u ∪ g ∈ B)

private def signAt {α : Type} [DecidableEq α] (u : Finset α) (x : α) : ℤ :=
  if x ∈ u then 1 else -1

/-- Each entry is twice the occurrence count minus the size of the family. -/
def frequencyRow {α : Type} [DecidableEq α] (B : Family α) (x : α) : ℤ :=
  ∑ u ∈ B, signAt u x


def TestsNonnegative {α : Type} [Fintype α] [DecidableEq α] (G : Family α) (w : α → ℝ) : Prop :=
  ∀ B, StableTest G B → 0 ≤ ∑ x, w x * (frequencyRow B x : ℝ)

/-- The obstruction side of Poonen's characterization. Positive total weight
may equivalently be normalized to one. The literature identifies feasibility
with the FC property for extensions that may use additional points. -/
def PoonenNonFC {α : Type} [Fintype α] [DecidableEq α] (G : Family α) : Prop :=
  ¬ ∃ w : α → ℝ, (∀ x, 0 ≤ w x) ∧ (∃ x, 0 < w x) ∧ TestsNonnegative G w

private theorem dot_negative {α : Type} [Fintype α] (w : α → ℝ) (d : α → ℤ)
    (hw : ∀ x, 0 ≤ w x) (hp : ∃ x, 0 < w x) (hd : ∀ x, d x < 0) :
    ∑ x, w x * (d x : ℝ) < 0 := by
  obtain ⟨j,hj⟩ := hp
  apply Finset.sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) (by exact_mod_cast (hd i).le))
  exact ⟨j, Finset.mem_univ _, mul_neg_of_pos_of_neg hj (by exact_mod_cast hd j)⟩

private theorem weighted_rows {α I : Type} [Fintype α] [DecidableEq α] [Fintype I]
    {G : Family α} {w : α → ℝ} (ok : TestsNonnegative G w) (B : I → Family α)
    (stable : ∀ i, StableTest G (B i)) (m : I → ℕ) :
    0 ≤ ∑ x, w x * ((∑ i, (m i : ℤ) * frequencyRow (B i) x : ℤ) : ℝ) := by
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro i _
  have h := mul_nonneg (Nat.cast_nonneg (m i) : 0 ≤ (m i : ℝ)) (ok (B i) (stable i))
  rw [Finset.mul_sum] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem strict_multiplier_excludes_poonen_weight {n t : ℕ} (G : Family (Fin n))
    (B : Fin t → Family (Fin n)) (m : Fin t → ℕ) (stable : ∀ i, StableTest G (B i))
    (negative : ∀ x, ∑ i, (m i : ℤ)*frequencyRow (B i) x < 0) : PoonenNonFC G := by
  rintro ⟨w,hw,hp,ok⟩
  exact (dot_negative w _ hw hp negative).not_ge (weighted_rows ok B stable m)

private theorem full_row {α : Type} [Fintype α] [DecidableEq α] (x : α) :
    frequencyRow (Finset.univ : Family α) x = 0 := by
  open scoped symmDiff in
  let flip : Finset α ≃ Finset α := (show Function.Involutive (fun s : Finset α => s ∆ {x}) from
    fun _ => symmDiff_symmDiff_cancel_right ..).toPerm
  have h (s : Finset α) : signAt (flip s) x = -signAt s x := by

    simp only [signAt, flip, Function.Involutive.toPerm, Equiv.coe_fn_mk, Finset.mem_symmDiff,
      Finset.mem_singleton, and_false, true_and, not_true_eq_false, false_or]
    split_ifs <;> simp_all
  have eq := flip.sum_comp (fun s => signAt s x)
  simp only [h, Finset.sum_neg_distrib] at eq
  unfold frequencyRow
  omega

abbrev Prefix := Finset (Fin 4)
private def abc : Prefix := {0,1,2}
private def abd : Prefix := {0,1,3}
private def hasCore (p : Prefix) : Bool := decide (abc ⊆ p ∨ abd ⊆ p)

def prefixTest (i : Fin 4) : Family (Fin 4) := Finset.univ.filter fun p =>
  i ∉ p ∨ (i ∈ abc ∧ abc ⊆ p) ∨ (i ∈ abd ∧ abd ⊆ p)

def prefixWeight (i : Fin 4) : ℕ := if i.val < 2 then 5 else 2

private theorem prefix_arithmetic : ∀ j : Fin 4,
    ∑ i, (prefixWeight i : ℤ) * frequencyRow (prefixTest i) j = -2 := by decide +kernel

private def flattenPair {P α : Type} : (Σ _ : Finset P, Finset α) ↪ Finset (P ⊕ α) where
  toFun u := u.1.disjSum u.2
  inj' := by
    rintro ⟨p,u⟩ ⟨q,v⟩ h
    obtain ⟨rfl,rfl⟩ := Finset.disjSum_inj.mp h
    rfl

private def fibers {P α : Type} [Fintype P] [DecidableEq P] (F : Finset P → Family α) : Family (P ⊕ α) :=
  (Finset.univ.sigma F).map flattenPair

private theorem mem_fibers {P α : Type} [Fintype P] [DecidableEq P] (F : Finset P → Family α)
    (s : Finset (P ⊕ α)) :
    s ∈ fibers F ↔ s.toRight ∈ F s.toLeft := by
  constructor
  · rintro h
    obtain ⟨⟨p,t⟩,ht,rfl⟩ := Finset.mem_map.mp h
    change (p.disjSum t).toRight ∈ F (p.disjSum t).toLeft
    simpa using (Finset.mem_sigma.mp ht).2
  · intro h
    exact Finset.mem_map.mpr ⟨⟨s.toLeft,s.toRight⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,h⟩,
      Finset.toLeft_disjSum_toRight⟩

private theorem fibers_left {α : Type} [DecidableEq α] (F : Prefix → Family α) (i : Fin 4) :
    frequencyRow (fibers F) (.inl i) = ∑ p, ((F p).card : ℤ) * signAt p i := by
  simp only [frequencyRow,fibers,Finset.sum_map,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  change (∑ t ∈ F p, if Sum.inl i ∈ p.disjSum t then (1:ℤ) else -1) = _
  simp [signAt]

private theorem fibers_right {P α : Type} [Fintype P] [DecidableEq P] [DecidableEq α]
    (F : Finset P → Family α) (x : α) :
    frequencyRow (fibers F) (.inr x) = ∑ p, frequencyRow (F p) x := by
  simp only [frequencyRow,fibers,Finset.sum_map,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro t _
  change (if Sum.inr x ∈ p.disjSum t then (1:ℤ) else -1) = _
  simp [signAt]

private def singletons {α : Type} [Fintype α] := (Finset.univ : Finset α).map
  (⟨fun x => ({x} : Finset α), Finset.singleton_injective⟩ : α ↪ Finset α)

private def blockFiber {α : Type} [Fintype α] [DecidableEq α] (G : Family α) (p : Prefix) : Family α :=
  if p = ∅ then G else if p = abc ∨ p = abd then singletons
  else if p = Finset.univ then {∅} else ∅

def attached {α : Type} [Fintype α] [DecidableEq α] (G : Family α) := fibers (blockFiber G)

def prefixLift (α : Type) [Fintype α] [DecidableEq α] (i : Fin 4) : Family (Fin 4 ⊕ α) :=
  fibers fun p => if p ∈ prefixTest i then Finset.univ else ∅

def tailLift {α : Type} [Fintype α] [DecidableEq α] (B : Family α) : Family (Fin 4 ⊕ α) :=
  fibers fun p => if hasCore p then Finset.univ else B

private theorem attached_cases {α : Type} [Fintype α] [DecidableEq α] {G : Family α}
    {g : Finset (Fin 4 ⊕ α)} (h : g ∈ attached G) :
    (g.toLeft = ∅ ∧ g.toRight ∈ G) ∨
    ((g.toLeft = abc ∨ g.toLeft = abd) ∧ ∃ x, g.toRight = {x}) ∨
    (g.toLeft = Finset.univ ∧ g.toRight = ∅) := by
  have hg := (mem_fibers _ _).mp h
  unfold blockFiber at hg
  split_ifs at hg with e c top
  · exact Or.inl ⟨e,hg⟩
  · obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hg
    exact Or.inr (Or.inl ⟨c,x,hx.symm⟩)
  · exact Or.inr (Or.inr ⟨top, Finset.mem_singleton.mp hg⟩)
  · exact (Finset.notMem_empty _ hg).elim

private theorem attached_uniform {α : Type} [Fintype α] [DecidableEq α] {G : Family α}
    (hu : FourUniform G) : FourUniform (attached G) := by
  intro g hg
  rw [← Finset.card_toLeft_add_card_toRight]
  rcases attached_cases hg with ⟨e,h⟩ | ⟨(e|e),x,h⟩ | ⟨e,h⟩
  · simp [e,hu _ h]
  · rw [e,h]; simp [abc]
  · rw [e,h]; simp [abd]
  · simp [e,h]

private theorem sum_block_sizes (m n : ℕ) :
    (∑ p : Prefix, if p = ∅ then m else if p = abc ∨ p = abd then n
      else if p = Finset.univ then 1 else 0) = m+2*n+1 := by
  have calcSum (a b c : ℕ) :
      (∑ p : Prefix, ((if p = ∅ then a else 0) +
        (if p=abc ∨ p=abd then b else 0) + (if p=Finset.univ then c else 0))) =
        a+2*b+c := by
    simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    have sizes : (Finset.univ.filter (fun p : Prefix => p = ∅)).card = 1 ∧
        (Finset.univ.filter (fun p : Prefix => p=abc ∨ p=abd)).card = 2 ∧
        (Finset.univ.filter (fun p : Prefix => p=Finset.univ)).card = 1 := by decide +kernel
    rw [sizes.1,sizes.2.1,sizes.2.2]; ring
  rw [← calcSum m n 1]
  apply Finset.sum_congr rfl
  intro p _
  have distinct : abc ≠ ∅ ∧ abd ≠ ∅ ∧ abc ≠ Finset.univ ∧ abd ≠ Finset.univ ∧
      (∅ : Prefix) ≠ Finset.univ := by decide +kernel
  split_ifs <;> simp_all <;> grind

private theorem attached_card {α : Type} [Fintype α] [DecidableEq α] (G : Family α) :
    (attached G).card = G.card + 2*Fintype.card α+1 := by
  rw [attached, fibers, Finset.card_map, Finset.card_sigma, ← sum_block_sizes]
  apply Finset.sum_congr rfl
  intro p _
  simp only [blockFiber]
  split_ifs <;> simp [singletons]

private theorem prefix_mem {α : Type} [Fintype α] [DecidableEq α] (i : Fin 4)
    (s : Finset (Fin 4 ⊕ α)) : s ∈ prefixLift α i ↔ s.toLeft ∈ prefixTest i := by
  rw [prefixLift, mem_fibers]
  split_ifs <;> simp_all

private theorem tail_mem {α : Type} [Fintype α] [DecidableEq α] (B : Family α)
    (s : Finset (Fin 4 ⊕ α)) : s ∈ tailLift B ↔ hasCore s.toLeft = true ∨ s.toRight ∈ B := by
  rw [tailLift, mem_fibers]
  split_ifs <;> simp_all

private theorem prefix_stable {α : Type} [Fintype α] [DecidableEq α] (G : Family α) (i : Fin 4) :
    StableTest (attached G) (prefixLift α i) := by
  have closed : ∀ (j : Fin 4) p q, p ∈ prefixTest j → q ∈ prefixTest j → p ∪ q ∈ prefixTest j := by
    decide +kernel
  have gens : ∀ (j : Fin 4) (p : Prefix), p=∅ ∨ p=abc ∨ p=abd ∨ p=Finset.univ →
      p ∈ prefixTest j := by decide +kernel
  constructor
  · intro u hu v hv
    rw [prefix_mem, Finset.toLeft_union]
    exact closed _ _ _ ((prefix_mem _ _).mp hu) ((prefix_mem _ _).mp hv)
  · intro u hu g hg
    rw [prefix_mem, Finset.toLeft_union]
    apply closed _ _ _ ((prefix_mem _ _).mp hu) (gens _ _ ?_)
    rcases attached_cases hg with h | h | h
    · exact Or.inl h.1
    · rcases h.1 with eq | eq
      · exact Or.inr (Or.inl eq)
      · exact Or.inr (Or.inr (Or.inl eq))
    · exact Or.inr (Or.inr (Or.inr h.1))

private theorem tail_stable {α : Type} [Fintype α] [DecidableEq α] {G B : Family α}
    (h : StableTest G B) : StableTest (attached G) (tailLift B) := by
  have up : ∀ p q, hasCore p = true ∨ hasCore q = true → hasCore (p∪q) = true := by decide +kernel
  have rich : ∀ p, p=abc ∨ p=abd ∨ p=Finset.univ → hasCore p = true := by decide +kernel
  constructor
  · intro u hu v hv
    rw [tail_mem, Finset.toLeft_union, Finset.toRight_union]
    rcases (tail_mem _ _).mp hu with a|a
    · exact Or.inl (up _ _ (Or.inl a))
    rcases (tail_mem _ _).mp hv with b|b
    · exact Or.inl (up _ _ (Or.inr b))
    · exact Or.inr (h.1 _ a _ b)
  · intro u hu g hg
    rw [tail_mem, Finset.toLeft_union, Finset.toRight_union]
    rcases (tail_mem _ _).mp hu with a|a
    · exact Or.inl (up _ _ (Or.inl a))
    rcases attached_cases hg with old | mixed | top
    · exact Or.inr (h.2 _ a _ old.2)
    · exact Or.inl (up _ _ (Or.inr (rich _ (mixed.1.imp_right Or.inl))))
    · exact Or.inl (up _ _ (Or.inr (rich _ (Or.inr (Or.inr top.1)))))

private def cubeSize (α : Type) [Fintype α] [DecidableEq α] : ℤ :=
  ((Finset.univ : Family α).card : ℤ)

private theorem cube_pos (α : Type) [Fintype α] [DecidableEq α] : 0 < cubeSize α := by
  unfold cubeSize
  exact_mod_cast Finset.card_pos.mpr (Finset.univ_nonempty : (Finset.univ : Family α).Nonempty)

private theorem prefix_left {α : Type} [Fintype α] [DecidableEq α] (i j : Fin 4) :
    frequencyRow (prefixLift α i) (.inl j) = cubeSize α * frequencyRow (prefixTest i) j := by
  rw [prefixLift, fibers_left, frequencyRow, Finset.mul_sum,
    ← Finset.sum_ite_mem_eq (prefixTest i)]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp [cubeSize]

private theorem prefix_right {α : Type} [Fintype α] [DecidableEq α] (i : Fin 4) (x : α) :
    frequencyRow (prefixLift α i) (.inr x) = 0 := by
  rw [prefixLift, fibers_right]
  apply Finset.sum_eq_zero
  intro p _
  split_ifs
  · exact full_row _
  · simp [frequencyRow]

def richPrefixes : Family (Fin 4) := Finset.univ.filter fun p => hasCore p
def poorPrefixes : Family (Fin 4) := Finset.univ.filter fun p => !hasCore p

private theorem tail_left {α : Type} [Fintype α] [DecidableEq α] (B : Family α) (j : Fin 4) :
    frequencyRow (tailLift B) (.inl j) =
      (cubeSize α - B.card) * frequencyRow richPrefixes j := by
  rw [tailLift, fibers_left]
  calc
    _ = ∑ p : Prefix, ((B.card : ℤ) * signAt p j +
          (cubeSize α - B.card) * (if p ∈ richPrefixes then signAt p j else 0)) := by
      apply Finset.sum_congr rfl
      intro p _
      cases h : hasCore p <;> simp [richPrefixes,h,cubeSize]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem_eq]
      change _ * frequencyRow Finset.univ j + _ = _
      rw [full_row,mul_zero,zero_add]
      rfl

private theorem tail_right {α : Type} [Fintype α] [DecidableEq α] (B : Family α) (x : α) :
    frequencyRow (tailLift B) (.inr x) = 13 * frequencyRow B x := by
  rw [tailLift, fibers_right]
  calc
    _ = ∑ p : Prefix, if p ∈ poorPrefixes then frequencyRow B x else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      cases h : hasCore p <;> simp [poorPrefixes,h,full_row]
    _ = _ := by
      rw [Finset.sum_ite_mem_eq, Finset.sum_const, nsmul_eq_mul]
      rw [show poorPrefixes.card = 13 by decide +kernel]
      rfl

private theorem attached_obstruction {α : Type} [Fintype α] [DecidableEq α] {G : Family α}
    (old : PoonenNonFC G) : PoonenNonFC (attached G) := by
  rintro ⟨w, hw, positive, ok⟩
  have combined (j : Fin 4) : (∑ i, (prefixWeight i : ℤ) * frequencyRow (prefixLift α i) (.inl j)) =
      cubeSize α * (-2) := by
    simp_rw [prefix_left, mul_left_comm (prefixWeight _ : ℤ) (cubeSize α)]
    rw [← Finset.mul_sum, prefix_arithmetic]
  have prefixBound := weighted_rows ok (prefixLift α) (prefix_stable G) prefixWeight
  rw [Fintype.sum_sum_type] at prefixBound
  simp only [combined, prefix_right, mul_zero, Finset.sum_const_zero, Int.cast_zero, add_zero] at prefixBound
  have vanish (j : Fin 4) : w (.inl j) = 0 := by
    by_contra h
    have neg := dot_negative (fun i => w (.inl i)) (fun _ => cubeSize α * (-2))
      (fun i => hw _) ⟨j, lt_of_le_of_ne (hw _) (Ne.symm h)⟩ (fun _ => by
        exact mul_neg_of_pos_of_neg (cube_pos α) (by decide))
    exact neg.not_ge prefixBound
  apply old
  refine ⟨fun x => w (.inr x), fun _ => hw _, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := positive
    cases i with
    | inl j => simp [vanish] at hi
    | inr x => exact ⟨x,hi⟩
  · intro B hB
    have lift := ok (tailLift B) (tail_stable hB)
    rw [Fintype.sum_sum_type] at lift
    simp only [vanish, zero_mul, Finset.sum_const_zero, zero_add, tail_right, Int.cast_mul,
      Int.cast_ofNat] at lift
    simp_rw [mul_left_comm (w _) (13 : ℝ)] at lift
    rw [← Finset.mul_sum] at lift
    linarith

private def renameFamily {α β : Type} (e : α ≃ β) (G : Family α) : Family β :=
  G.map e.finsetCongr.toEmbedding

private theorem renamed_test {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    {G B : Family α} (h : StableTest G B) : StableTest (renameFamily e G) (renameFamily e B) := by
  have join {U : Family α} (stable : ∀ u ∈ B, ∀ v ∈ U, u∪v ∈ B)
      (u) (hu : u ∈ renameFamily e B) (v) (hv : v ∈ renameFamily e U) :
      u∪v ∈ renameFamily e B := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_map.mpr ⟨a∪b,stable _ ha _ hb,Finset.map_union ..⟩
  exact ⟨join h.1, join h.2⟩

private theorem renamed_row {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (B : Family α) (x : α) : frequencyRow (renameFamily e B) (e x) = frequencyRow B x := by
  simp [renameFamily, frequencyRow, signAt]

private theorem renamed_nonFC {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {G : Family α} (h : PoonenNonFC G) : PoonenNonFC (renameFamily e G) := by
  rintro ⟨w,hw,⟨j,hj⟩,ok⟩
  apply h
  refine ⟨fun x => w (e x), fun _ => hw _, ⟨e.symm j, by simpa using hj⟩, fun B hB => ?_⟩
  have lift := ok _ (renamed_test e hB)
  rw [← e.sum_comp (fun j => w j * (frequencyRow (renameFamily e B) j : ℝ))] at lift
  simpa only [renamed_row] using lift

private def pointLabels (n : ℕ) : Fin 4 ⊕ Fin n ≃ Fin (n+4) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm ..))

def prependFour {n} (G : Family (Fin n)) : Family (Fin (n+4)) :=
  renameFamily (pointLabels n) (attached G)

/-- The old blocks, the full prefix and both three-point cores extended by each
old point give exactly this many distinct four-sets. Prefix weights 5, 5, 2, 2
give margin -2 in every fresh coordinate. Three prefix masks carry all tail
sets, and the other thirteen carry the original stable test. -/
theorem frankl_nonFC4_prepend_four_recurrence {n m : ℕ} (G : Family (Fin n))
    (uniform : FourUniform G) (size : G.card = m) (obstructed : PoonenNonFC G) :
    FourUniform (prependFour G) ∧ (prependFour G).card = m+2*n+1 ∧ PoonenNonFC (prependFour G) ∧
    (∀ j, ∑ i, (prefixWeight i : ℤ)*frequencyRow (prefixTest i) j = -2) ∧
    (∀ i, StableTest (attached G) (prefixLift (Fin n) i)) ∧
    (∀ B, StableTest G B → StableTest (attached G) (tailLift B) ∧
      ∀ x, frequencyRow (tailLift B) (.inr x) = 13*frequencyRow B x) ∧
    richPrefixes.card = 3 ∧ poorPrefixes.card = 13 := by
  refine ⟨?_, ?_, renamed_nonFC _ (attached_obstruction obstructed), prefix_arithmetic,
    prefix_stable G, fun B hB => ⟨tail_stable hB,tail_right B⟩, by decide +kernel, by decide +kernel⟩
  · intro g hg
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hg
    simpa using attached_uniform uniform s hs
  · simp [prependFour,renameFamily,attached_card,size]

/-- A finite integer alternative to feasible nonnegative weights. -/
def HasStrictSeparator {α : Type} [DecidableEq α] (G : Family α) : Prop :=
  ∃ (t : ℕ) (B : Fin t → Family α) (m : Fin t → ℕ), (∀ i, StableTest G (B i)) ∧
    ∀ x, ∑ i, (m i : ℤ)*frequencyRow (B i) x < 0

open DDF.UnifiedReality.MetaphysicsAndTheology.FarkasSilhouetteEngineConleyAndPeierls.FarkasSilhouetteEngine.Elimination
  (Certificate failOfNoCert lin integral integralEq denominator denominatorPos)

/-- Finite rational separation proves the converse for real Poonen weights.
There is one coordinate per stable family. The extra unit column for that
coordinate enforces positivity of the corresponding dual multiplier. -/
theorem poonen_nonFC_iff_strict_separator {n : ℕ} (G : Family (Fin n)) :
    PoonenNonFC G ↔ HasStrictSeparator G := by
  classical
  constructor
  · intro obstruction
    let I := {B : Family (Fin n) // StableTest G B}
    let e := Fintype.equivFin I
    let B (i : Fin (Fintype.card I)) : Family (Fin n) := (e.symm i).val
    let p (i : Fin (Fintype.card I)) : Fin n ⊕ Fin (Fintype.card I) → ℚ :=
      Sum.elim (fun x => -(frequencyRow (B i) x : ℚ)) (fun j => if i=j then 1 else 0)
    have cert : Certificate p (fun _ => True) := by
      by_contra no
      obtain ⟨y,nonneg,⟨z,_,positive⟩,orth⟩ := failOfNoCert p _ no
      have eqn (i) : ∑ x : Fin n, y (.inl x) * (frequencyRow (B i) x : ℚ) = y (.inr i) := by
        have hh := orth i
        rw [Fintype.sum_sum_type] at hh
        simp [p,mul_ite] at hh
        linarith
      have pos : ∃ x, 0 < y (.inl x) := by
        by_contra! noPoint
        have zero (x) := le_antisymm (noPoint x) (nonneg (.inl x) trivial)
        cases z with
        | inl x => rw [zero] at positive; exact positive.false
        | inr i =>
          have h := eqn i
          simp [zero] at h
          linarith
      apply obstruction
      obtain ⟨x,hx⟩ := pos
      refine ⟨fun j => (y (.inl j) : ℝ), fun j => ?_, ⟨x,Rat.cast_pos.mpr hx⟩, fun S hs => ?_⟩
      · exact Rat.cast_nonneg.mpr (nonneg (.inl j) trivial)
      · let i := e ⟨S,hs⟩
        have same : B i = S := by simp [B,i]
        have good := (eqn i).trans_ge (nonneg (.inr i) trivial)
        rw [same] at good
        have realGood : (0 : ℝ) ≤ ((∑ x : Fin n, y (.inl x) * (frequencyRow S x : ℚ) : ℚ) : ℝ) :=
          Rat.cast_nonneg.mpr good
        push_cast at realGood
        exact realGood
    obtain ⟨c,hc⟩ := cert
    have pos (i) : 0 < c i := by
      have h := (hc (.inr i)).1 trivial
      simpa [lin,p,mul_ite] using h
    have denom : (0:ℚ) < denominator c := by exact_mod_cast denominatorPos c
    have integ (i) : 0 ≤ integral c i := by
      have h : (0:ℚ) ≤ (integral c i : ℚ) := by rw [integralEq]; exact (mul_pos denom (pos i)).le
      exact_mod_cast h
    refine ⟨_,B,fun i => (integral c i).toNat,fun i => (e.symm i).property, fun x => ?_⟩
    have ht := (hc (.inl x)).1 trivial
    have lt : ∑ i, c i * (frequencyRow (B i) x : ℚ) < 0 := by simpa [lin,p] using ht
    have scaled := mul_neg_of_pos_of_neg denom lt
    rw [Finset.mul_sum] at scaled
    have rel (i) : (denominator c : ℚ) * (c i * (frequencyRow (B i) x : ℚ)) =
        ((integral c i).toNat : ℚ) * (frequencyRow (B i) x : ℚ) := by
      rw [← mul_assoc,← integralEq]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg (integ i)).symm
    simp_rw [rel] at scaled
    exact_mod_cast scaled
  · rintro ⟨t,B,m,st,neg⟩
    exact strict_multiplier_excludes_poonen_weight G B m st neg

private theorem label_separator {α I : Type} [DecidableEq α] [Fintype I] {n : ℕ} (e : α ≃ Fin n)
    {G : Family α} (B : I → Family α) (m : I → ℕ) (st : ∀ i, StableTest G (B i))
    (neg : ∀ x, ∑ i, (m i : ℤ)*frequencyRow (B i) x < 0) : HasStrictSeparator (renameFamily e G) := by
  let q := (Fintype.equivFin I).symm
  refine ⟨_,fun i => renameFamily e (B (q i)),fun i => m (q i),fun i => renamed_test e (st (q i)),?_⟩
  intro x
  obtain ⟨v,rfl⟩ := e.surjective x
  simp only [renamed_row]
  rw [q.sum_comp (fun j => (m j : ℤ)*frequencyRow (B j) v)]
  exact neg v

/-- A single strict multiplier system for the attachment. A common multiple of
the four prefix weights absorbs every positive contribution on a prefix point.
On each old point the complete certificate has exactly thirteen times the old margin. -/
theorem prepend_four_lifts_strict_separator {n : ℕ} {G : Family (Fin n)}
    (h : HasStrictSeparator G) : HasStrictSeparator (prependFour G) := by
  obtain ⟨t,B,m,st,neg⟩ := h
  let d (j : Fin 4) := ∑ i, (m i : ℤ)*frequencyRow (tailLift (B i)) (.inl j)
  let k := (∑ j, (d j).natAbs)+1
  let tests : Fin 4 ⊕ Fin t → Family (Fin 4 ⊕ Fin n) :=
    Sum.elim (prefixLift _) (fun i => tailLift (B i))
  let weight : Fin 4 ⊕ Fin t → ℕ := Sum.elim (fun i => k*prefixWeight i) m
  apply label_separator (pointLabels n) tests weight
  · rintro (i|i)
    · exact prefix_stable _ i
    · exact tail_stable (st i)
  · rintro (j|x)
    · rw [Fintype.sum_sum_type]
      change (∑ i, ((k*prefixWeight i : ℕ) : ℤ)*frequencyRow (prefixLift (Fin n) i) (.inl j)) + d j < 0
      have pref : (∑ i, ((k*prefixWeight i : ℕ) : ℤ)*frequencyRow (prefixLift (Fin n) i) (.inl j)) =
          (k:ℤ)*cubeSize (Fin n)*(-2) := by
        rw [← prefix_arithmetic j, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [prefix_left,Nat.cast_mul]
        ring
      have le := Finset.single_le_sum (f := fun j => (d j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
      have hj : d j < (k : ℤ) := by dsimp [k]; have := @Int.le_natAbs (d j); omega
      have room := mul_le_mul_of_nonneg_left (show 1 ≤ cubeSize (Fin n) from cube_pos _) (Int.natCast_nonneg k)
      rw [pref]
      nlinarith
    · rw [Fintype.sum_sum_type]
      change (∑ i, ((k*prefixWeight i : ℕ) : ℤ)*frequencyRow (prefixLift (Fin n) i) (.inr x)) +
        (∑ i, (m i : ℤ)*frequencyRow (tailLift (B i)) (.inr x)) < 0
      simp only [prefix_right,mul_zero,Finset.sum_const_zero,zero_add,tail_right]
      simp_rw [mul_left_comm (m _ : ℤ) 13]
      rw [← Finset.mul_sum]
      exact mul_neg_of_pos_of_neg (by decide) (neg x)

def NonFCSize (n m : ℕ) := ∃ G : Family (Fin n), FourUniform G ∧ G.card = m ∧ HasStrictSeparator G

/-- One beyond the maximum number of four-blocks in a Poonen obstruction.
Matches the published `FC(4, n)` threshold on its classical domain `n > 4`;
below `4` it equals `1` (no 4-blocks exist) and at `4` it equals `2`
(the single full 4-block `{Finset.univ}` admits a strict separator). -/
noncomputable def fcFour (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (NonFCSize n) (2^n) + 1

private theorem size_bound {n m : ℕ} (h : NonFCSize n m) : m+1 ≤ fcFour n := by
  classical
  obtain ⟨G,hu,hm,hG⟩ := h
  apply Nat.add_le_add_right (Nat.le_findGreatest ?_ ⟨G,hu,hm,hG⟩) 1
  rw [← hm]
  simpa using Finset.card_le_univ G

private theorem empty_obstruction (n : ℕ) : NonFCSize n 0 := by
  refine ⟨∅, by simp [FourUniform], rfl, ?_⟩
  refine ⟨1,fun _ => {∅},fun _ => 1,fun _ => ?_,fun x => ?_⟩
  · simp [StableTest]
  · simp [frequencyRow,signAt]

/-- Small-order boundary below the classical `n > 4` domain: no 4-block exists
on fewer than `4` points, so `fcFour n = 1`. -/
theorem fcFour_of_lt_four {n : ℕ} (hn : n < 4) : fcFour n = 1 := by
  classical
  have hspec : NonFCSize n (Nat.findGreatest (NonFCSize n) (2^n)) :=
    Nat.findGreatest_spec (Nat.zero_le (2^n)) (empty_obstruction n)
  obtain ⟨G, hu, hm, _⟩ := hspec
  have hG : G = ∅ := by
    ext g
    simp only [Finset.notMem_empty, iff_false]
    intro hg
    have hcard := hu g hg
    have hle : g.card ≤ n := by simpa using g.card_le_univ
    omega
  have hzero : Nat.findGreatest (NonFCSize n) (2^n) = 0 := by
    rw [hG, Finset.card_empty] at hm
    exact hm.symm
  rw [fcFour, hzero]

/-- Small-order boundary at `n = 4` (below the classical `n > 4` domain): the
unique 4-block `{Finset.univ}` has a strict separator, so `fcFour 4 = 2`. -/
theorem fcFour_four : fcFour 4 = 2 := by
  classical
  have h1 : NonFCSize 4 1 := by
    refine ⟨{Finset.univ}, ?_, by simp, ?_⟩
    · intro g hg
      simp only [Finset.mem_singleton] at hg
      subst hg
      decide
    · let B : Fin 4 → Family (Fin 4) := fun i => {∅, {i}, Finset.univ}
      refine ⟨4, B, fun _ => 1, ?_, ?_⟩
      · intro i
        refine ⟨?_, ?_⟩
        · intro u hu v hv
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp
        · intro u _ g hg
          simp only [Finset.mem_singleton] at hg
          subst hg
          simp [B]
      · intro x
        fin_cases x <;> decide
  have hspec : NonFCSize 4 (Nat.findGreatest (NonFCSize 4) (2^4)) :=
    Nat.findGreatest_spec (Nat.zero_le (2^4)) (empty_obstruction 4)
  obtain ⟨G, hu, hm, _⟩ := hspec
  have hsub : G ⊆ {Finset.univ} := by
    intro g hg
    simp only [Finset.mem_singleton]
    exact Finset.eq_univ_of_card g (by simpa using hu g hg)
  have hle : Nat.findGreatest (NonFCSize 4) (2^4) ≤ 1 := by
    have hcard : G.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  have hge : 1 ≤ Nat.findGreatest (NonFCSize 4) (2^4) := Nat.le_findGreatest (by decide) h1
  have heq : Nat.findGreatest (NonFCSize 4) (2^4) = 1 := le_antisymm hle hge
  rw [fcFour, heq]

theorem frankl_fc_four_threshold_recurrence (n : ℕ) :
    fcFour n + 2*n+1 ≤ fcFour (n+4) := by
  classical
  let m := Nat.findGreatest (NonFCSize n) (2^n)
  obtain ⟨G,hu,hm,hG⟩ := Nat.findGreatest_spec (Nat.zero_le (2^n)) (empty_obstruction n)
  have nonfc : PoonenNonFC G := by
    obtain ⟨t,B,w,st,neg⟩ := hG
    exact strict_multiplier_excludes_poonen_weight _ _ _ st neg
  obtain ⟨uniform,size,_⟩ := frankl_nonFC4_prepend_four_recurrence G hu hm nonfc
  have bound := size_bound (show NonFCSize (n+4) (m+2*n+1) from
    ⟨_,uniform,size,prepend_four_lifts_strict_separator hG⟩)
  change m+1+2*n+1 ≤ _
  omega

/-! ### The 34-block certificate -/

private def fromMask (n mask : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => mask.testBit i.val

private def seedNine : Family (Fin 9) :=
  ([71,75,77,78,401,402,404,408,417,418,420,424,432,464,480].map (fromMask 9)).toFinset

private def seedBasis (i : Fin 9) : Family (Fin 9) :=
  if i.val < 7 then seedNine.filter (i ∈ ·) else {fromMask 9 400, fromMask 9 416}

private def basisTest {α : Type} [Fintype α] [DecidableEq α] (i : α) (C : Family α) : Family α :=
  Finset.univ.filter fun s => i ∉ s ∨ ∃ c ∈ C, c ⊆ s

private theorem basis_stable {α : Type} [Fintype α] [DecidableEq α] (G : Family α)
    (i : α) (C : Family α) (coverage : ∀ g ∈ G, i ∈ g → ∃ c ∈ C, c ⊆ g) :
    StableTest G (basisTest i C) := by
  have join (a b : Finset α) (ha : i ∉ a ∨ ∃ c ∈ C, c ⊆ a)
      (hb : i ∉ b ∨ ∃ c ∈ C, c ⊆ b) : a ∪ b ∈ basisTest i C := by
    simp only [basisTest, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, not_or]
    rcases ha with ha | ⟨c,hc,hle⟩
    · rcases hb with hb | ⟨c,hc,hle⟩
      · exact Or.inl ⟨ha,hb⟩
      · exact Or.inr ⟨c,hc,hle.trans Finset.subset_union_right⟩
    · exact Or.inr ⟨c,hc,hle.trans Finset.subset_union_left⟩
  constructor
  · intro a ha b hb
    exact join _ _ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  · intro a ha g hg
    exact join _ _ (Finset.mem_filter.mp ha).2 (or_iff_not_imp_left.mpr (by
      intro hi; exact coverage _ hg (not_not.mp hi)))

private def seedTest (i : Fin 9) := basisTest i (seedBasis i)

private theorem seed_stable : ∀ i, StableTest seedNine (seedTest i) := by
  have coverage : ∀ i : Fin 9, ∀ g ∈ seedNine, i ∈ g → ∃ c ∈ seedBasis i, c ⊆ g := by decide +kernel
  exact fun i => basis_stable _ _ _ (coverage i)

def blocks13 := prependFour seedNine

private def split13 (i : Fin 4 ⊕ Fin 9) : Family (Fin 4 ⊕ Fin 9) :=
  i.elim (prefixLift (Fin 9)) (fun j => tailLift (seedTest j))

def test13 (i : Fin 13) : Family (Fin 13) :=
  renameFamily (pointLabels 9) (split13 ((pointLabels 9).symm i))

def multiplier13 (i : Fin 13) : ℕ :=
  ([280,280,112,112,3,3,3,3,13,13,5,35,35] : List ℕ)[i.val]?.getD 0

def margin13 (x : Fin 13) : ℤ := ∑ i, (multiplier13 i : ℤ) * frequencyRow (test13 i) x

def marginValues (i : Fin 13) : ℤ :=
  ([-929,-929,-38539,-38539,-169,-169,-169,-169,-741,-741,-845,-65,-65] : List ℤ)[i.val]?.getD 0

private theorem tests13_stable (i : Fin 13) : StableTest blocks13 (test13 i) := by
  apply renamed_test
  cases (pointLabels 9).symm i with
  | inl j => exact prefix_stable _ _
  | inr j => exact tail_stable (seed_stable j)

private theorem tests13_cover (i : Fin 13) : ∅ ∈ test13 i ∧ blocks13 ⊆ test13 i := by
  have member : (∅ : Finset (Fin 4 ⊕ Fin 9)) ∈ split13 ((pointLabels 9).symm i) := by
    cases (pointLabels 9).symm i with
    | inl k =>
      change ∅ ∈ prefixLift (Fin 9) k
      apply (prefix_mem k _).2
      change ∅ ∈ prefixTest k
      simp [prefixTest]
    | inr k =>
      change ∅ ∈ tailLift (seedTest k)
      apply (tail_mem _ _).2
      apply Or.inr
      change ∅ ∈ seedTest k
      simp [seedTest,basisTest]
  have emptyMem : ∅ ∈ test13 i := Finset.mem_map.mpr ⟨∅,member,Finset.map_empty _⟩
  refine ⟨emptyMem, fun g hg => ?_⟩
  simpa only [Finset.empty_union] using (tests13_stable i).2 ∅ emptyMem g hg

private def tailWeight (j : Fin 9) : ℕ := multiplier13 ((pointLabels 9) (.inr j))

private theorem margin_split (x : Fin 4 ⊕ Fin 9) :
    margin13 ((pointLabels 9) x) =
      (∑ i : Fin 4, (multiplier13 ((pointLabels 9) (.inl i)) : ℤ)*frequencyRow (prefixLift (Fin 9) i) x) +
      ∑ j : Fin 9, (tailWeight j : ℤ)*frequencyRow (tailLift (seedTest j)) x := by
  unfold margin13
  rw [← (pointLabels 9).sum_comp, Fintype.sum_sum_type]
  simp [test13, renamed_row, split13, tailWeight]

private theorem margins_exact (x : Fin 13) : margin13 x = marginValues x := by
  obtain ⟨y,rfl⟩ := (pointLabels 9).surjective x
  rw [margin_split]
  cases y with
  | inl j =>
    simp_rw [prefix_left,tail_left]
    revert j
    decide +kernel
  | inr j =>
    simp_rw [prefix_right,tail_right]
    revert j
    decide +kernel

/-- Exact margins for all thirteen original points. Coordinates 11 and 12
attain the maximum. The coverage and stability proofs use the nine-point
generators of Liu V1 and the two new three-point cores. -/
theorem frankl_n13_34blocks_nonFC_certified :
    blocks13.card = 34 ∧ FourUniform blocks13 ∧ (∀ i, StableTest blocks13 (test13 i)) ∧
    (∀ i, ∅ ∈ test13 i ∧ blocks13 ⊆ test13 i) ∧
    (∀ i, margin13 i = marginValues i) ∧ (∀ i, margin13 i ≤ -65) ∧
    (margin13 11 = -65 ∧ margin13 12 = -65) ∧
    PoonenNonFC blocks13 := by
  have size : seedNine.card = 15 := by decide +kernel
  have uniform : FourUniform seedNine := by unfold FourUniform; decide +kernel
  have hu : FourUniform blocks13 := by
    intro g hg
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hg
    simpa using attached_uniform uniform s hs
  have bounds : ∀ i, marginValues i ≤ -65 := by decide +kernel
  have limit (i) := (margins_exact i).le.trans (bounds i)
  exact ⟨by simp [blocks13,prependFour,renameFamily,attached_card,size], hu, tests13_stable,
    tests13_cover, margins_exact, limit,
    ⟨(margins_exact 11).trans (by decide +kernel), (margins_exact 12).trans (by decide +kernel)⟩,
    strict_multiplier_excludes_poonen_weight _ test13 multiplier13 tests13_stable
      (fun i => (limit i).trans_lt (by decide))⟩

/-- The 8-, 10- and 11-point seed bounds are external premises from the V1
tables (12, 20 and 25). The 13-point entry uses this module's 34-block
certificate. The 16-point entry uses two applications starting at 8. -/
theorem frankl_table_implications (eight : 12 ≤ fcFour 8) (ten : 20 ≤ fcFour 10)
    (eleven : 25 ≤ fcFour 11) : 29 ≤ fcFour 12 ∧ 35 ≤ fcFour 13 ∧ 41 ≤ fcFour 14 ∧
      48 ≤ fcFour 15 ∧ 54 ≤ fcFour 16 := by
  obtain ⟨size,uniform,stable,_,_,bound,_,_⟩ := frankl_n13_34blocks_nonFC_certified
  have h13 := size_bound (show NonFCSize 13 34 from
    ⟨blocks13,uniform,size,13,test13,multiplier13,stable,fun i => (bound i).trans_lt (by decide)⟩)
  have h12 := frankl_fc_four_threshold_recurrence 8
  have h14 := frankl_fc_four_threshold_recurrence 10
  have h15 := frankl_fc_four_threshold_recurrence 11
  have h16 := frankl_fc_four_threshold_recurrence 12
  norm_num at h12 h14 h15 h16
  exact ⟨by omega,h13,by omega,by omega,by omega⟩

/-- Source data for the small seeds. The six- and seven-point block lists and
multipliers are the tail slices of Liu V1's 19- and 24-block certificates.
The eight-point record is foundation case 11_18158513697557839872_62. -/
private def maskFamily (n : ℕ) (masks : List ℕ) : Family (Fin n) :=
  (masks.map (fromMask n)).toFinset

private theorem small_certificate {n m : ℕ} (G : Family (Fin n))
    (basis : Fin n → Family (Fin n)) (weight : Fin n → ℕ)
    (size : G.card = m) (uniform : FourUniform G)
    (covering : ∀ i, ∀ g ∈ G, i ∈ g → ∃ c ∈ basis i, c ⊆ g)
    (negative : ∀ x, ∑ i, (weight i : ℤ) * frequencyRow (basisTest i (basis i)) x < 0) :
    NonFCSize n m :=
  ⟨G,uniform,size,n,_,weight,fun i => basis_stable _ _ _ (covering i),negative⟩

private theorem small6 : NonFCSize 6 6 := by
  let G := maskFamily 6 [15,23,27,39,43,53]
  apply small_certificate G (fun i => G.filter (i ∈ ·))
    (fun i => ([752,545,395,267,256,256] : List ℕ)[i.val]?.getD 0)
  · decide +kernel
  · unfold FourUniform; decide +kernel
  · decide +kernel
  · decide +kernel

private theorem small7 : NonFCSize 7 9 := by
  let G := maskFamily 7 [15,23,27,39,43,71,75,51,83]
  apply small_certificate G (fun i => G.filter (i ∈ ·))
    (fun i => ([1141,1141,257,257,257,154,154] : List ℕ)[i.val]?.getD 0)
  · decide +kernel
  · unfold FourUniform; decide +kernel
  · decide +kernel
  · decide +kernel

private def eightBasis (i : Fin 8) := maskFamily 8 <| match i.val with
  | 0 => [201,209,225]
  | 1 => [202,210,226]
  | 2 => [204,212,228]
  | 3 => [201,202,204,232]
  | 4 => [209,210,212,240]
  | 5 => [224]
  | 6 => [192]
  | _ => [200,208,224]

private theorem small8 : NonFCSize 8 11 := by
  let G := maskFamily 8 [201,202,204,209,210,212,225,226,228,232,240]
  apply small_certificate G eightBasis
    (fun i => ([24,24,24,592,592,629,7212,7212] : List ℕ)[i.val]?.getD 0)
  · decide +kernel
  · unfold FourUniform; decide +kernel
  · decide +kernel
  · decide +kernel

/-- All five inequalities without external premises. The V1 seed data for 8,
10 and 11 are replayed here, using the shorter tail certificates at 6 and 7.
The entry at 13 uses the explicit 34-block separator in this module. -/
theorem frankl_five_certified_lower_bounds : 29 ≤ fcFour 12 ∧ 35 ≤ fcFour 13 ∧
    41 ≤ fcFour 14 ∧ 48 ≤ fcFour 15 ∧ 54 ≤ fcFour 16 := by
  have six := size_bound small6
  have seven := size_bound small7
  have ten := frankl_fc_four_threshold_recurrence 6
  have eleven := frankl_fc_four_threshold_recurrence 7
  norm_num at ten eleven
  apply frankl_table_implications (size_bound small8) <;> omega

/-! ### Realizing strict multipliers by an actual union-closed extension -/

/-- The signed-row definition agrees with the usual occurrence counts. -/
private theorem row_as_count {α : Type} [DecidableEq α] (A : Family α) (x : α) :
    frequencyRow A x = 2*((A.filter (x ∈ ·)).card : ℤ) - A.card := by
  have h := A.card_filter_add_card_filter_not (fun s => x ∈ s)
  simp [frequencyRow,signAt,Finset.sum_ite]
  omega

/-- Counterexample to the FC property for the original generators `Fin n`: every
original block is included without auxiliary points in a union-closed extension
`A` on `T ⊕ Fin n`, and every original point `x : Fin n` has strictly less than
half frequency in `A` (an auxiliary element in `T` may still occur in at least
half of `A`). -/
def HasDeficientExtension {n : ℕ} (G : Family (Fin n)) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (A : Family (T ⊕ Fin n)),
    (∀ g ∈ G, (∅ : Finset T).disjSum g ∈ A) ∧
    (∀ u ∈ A, ∀ v ∈ A, u ∪ v ∈ A) ∧
    ∀ x : Fin n, 2*(A.filter fun s => Sum.inr x ∈ s).card < A.card

/-- The bottom slice consists of the old-point sets under whose addition every
selected test family is stable. This includes all the generators. -/
private def stabilizer {α J : Type} [Fintype α] [DecidableEq α] [Fintype J] (B : J → Family α) :
    Family α := Finset.univ.filter fun s => ∀ j, ∀ u ∈ B j, u ∪ s ∈ B j

private def layer {α J : Type} [Fintype α] [DecidableEq α] [Fintype J] (B : J → Family α) :
    Option (Option J) → Family α
  | none => stabilizer B
  | some none => Finset.univ
  | some (some j) => B j

private def tag {J : Type} [Fintype J] [DecidableEq J] : Option (Option J) → Finset (Option J)
  | none => ∅
  | some none => Finset.univ
  | some (some j) => Finset.univ.erase (some j)

private theorem tag_injective {J : Type} [Fintype J] [DecidableEq J] :
    Function.Injective (@tag J _ _) := by
  intro a b eqv
  have mem (x : Option J) := Finset.ext_iff.mp eqv x
  rcases a with _ | (_|i) <;> rcases b with _ | (_|j)
    <;> first | rfl | (exfalso; simpa [tag] using mem none)
                | (exfalso; simpa [tag] using mem (some i))
                | (exfalso; simpa [tag] using mem (some j))
                | (have h := mem (some i); simp [tag] at h; simp [h])

private def tagPair {α J : Type} [Fintype J] [DecidableEq J] :
    (Σ _ : Option (Option J), Finset α) ↪ Finset (Option J ⊕ α) where
  toFun a := (tag a.1).disjSum a.2
  inj' := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    obtain ⟨h₁,h₂⟩ := Finset.disjSum_inj.mp h
    obtain rfl := tag_injective h₁
    cases h₂
    rfl

private def glue {α J : Type} [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
    (B : J → Family α) : Family (Option J ⊕ α) := (Finset.univ.sigma (layer B)).map tagPair

private theorem glue_contains {α J : Type} [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
    (B : J → Family α) (i : Option (Option J)) {u : Finset α} (hu : u ∈ layer B i) :
    (tag i).disjSum u ∈ glue B :=
  Finset.mem_map.mpr ⟨⟨i,u⟩,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hu⟩,rfl⟩

private theorem glue_closed {α J : Type} [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
    {G : Family α} (B : J → Family α) (st : ∀ j, StableTest G (B j)) :
    ∀ u ∈ glue B, ∀ v ∈ glue B, u∪v ∈ glue B := by
  intro U hU V hV
  obtain ⟨⟨i,u⟩,hu,rfl⟩ := Finset.mem_map.mp hU
  obtain ⟨⟨j,v⟩,hv,rfl⟩ := Finset.mem_map.mp hV
  replace hu := (Finset.mem_sigma.mp hu).2
  replace hv := (Finset.mem_sigma.mp hv).2
  change (tag i).disjSum u ∪ (tag j).disjSum v ∈ glue B
  have join : (tag i).disjSum u ∪ (tag j).disjSum v = (tag i ∪ tag j).disjSum (u∪v) := by
    ext x; cases x <;> simp
  rw [join]
  have base {x : Finset α} (h : x ∈ stabilizer B) := (Finset.mem_filter.mp h).2
  rcases i with _ | (_|i) <;> rcases j with _ | (_|j)
  · apply glue_contains B none
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,fun k s hs => by
      rw [← Finset.union_assoc]; exact base hv k _ (base hu k s hs)⟩
  · simpa [tag] using glue_contains B (some none) (u := u∪v) (Finset.mem_univ _)
  · simpa [tag] using glue_contains B (some (some j)) (u := u∪v) (Finset.union_comm v u ▸ base hu j v hv)
  · simpa [tag] using glue_contains B (some none) (u := u∪v) (Finset.mem_univ _)
  · simpa [tag] using glue_contains B (some none) (u := u∪v) (Finset.mem_univ _)
  · simpa [tag] using glue_contains B (some none) (u := u∪v) (Finset.mem_univ _)
  · simpa [tag] using glue_contains B (some (some i)) (u := u∪v) (base hv i u hu)
  · simpa [tag] using glue_contains B (some none) (u := u∪v) (Finset.mem_univ _)
  · by_cases eqv : i=j
    · subst j
      simpa [tag] using glue_contains B (some (some i)) ((st i).1 u hu v hv)
    · have allTags : tag (some (some i)) ∪ tag (some (some j)) = Finset.univ := by
        ext x
        simp [tag]
        grind
      rw [allTags]
      exact glue_contains B (some none) (Finset.mem_univ _)

private theorem glue_row {α J : Type} [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
    (B : J → Family α) (x : α) :
    frequencyRow (glue B) (.inr x) = frequencyRow (stabilizer B) x + ∑ j, frequencyRow (B j) x := by
  unfold glue frequencyRow
  rw [Finset.sum_map, Finset.sum_sigma]
  have term (i : Option (Option J)) :
      (∑ t ∈ layer B i, signAt (tagPair ⟨i,t⟩) (Sum.inr x)) = frequencyRow (layer B i) x := by
    apply Finset.sum_congr rfl
    intro u _
    change (if Sum.inr x ∈ (tag i).disjSum u then (1:ℤ) else -1) = _
    simp [signAt]
  simp_rw [term]
  rw [Fintype.sum_option,Fintype.sum_option]
  change frequencyRow (stabilizer B) x + (frequencyRow Finset.univ x + _) = _
  rw [full_row,zero_add]
  rfl

/-- Strict integral dual rows can be realized on one finite ambient ground set.
Different coatom labels join at the full cube, whose signed contribution is
zero. Replication absorbs the possibly positive bottom-slice contribution. -/
theorem strict_multiplier_gives_deficient_extension {n t : ℕ} (G : Family (Fin n))
    (B : Fin t → Family (Fin n)) (weight : Fin t → ℕ) (st : ∀ i, StableTest G (B i))
    (neg : ∀ x, ∑ i, (weight i : ℤ)*frequencyRow (B i) x < 0) : HasDeficientExtension G := by
  let L := 2^n+1
  let J := Σ i : Fin t, Fin (L*weight i)
  let copies : J → Family (Fin n) := fun j => B j.1
  refine ⟨Option J,inferInstance,inferInstance,glue copies,?_,glue_closed copies (fun j => st j.1),?_⟩
  · intro g hg
    apply glue_contains copies none
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j u hu => (st j.1).2 u hu g hg⟩
  · intro x
    have total : (∑ j, frequencyRow (copies j) x) = (L : ℤ)*∑ i, (weight i : ℤ)*frequencyRow (B i) x := by
      change (∑ j : Σ i : Fin t, Fin (L*weight i), frequencyRow (B j.1) x) = _
      rw [Fintype.sum_sigma, Finset.mul_sum]
      simp [mul_assoc]
    let S := stabilizer copies
    have cap : (S.card : ℤ) ≤ (2:ℤ)^n := by exact_mod_cast (by simpa using Finset.card_le_univ S : S.card ≤ 2^n)
    have rowCap : frequencyRow S x ≤ (S.card : ℤ) := by
      rw [row_as_count]
      have h := Finset.card_filter_le S (fun u => x ∈ u)
      omega
    have hL : (L : ℤ) = (2:ℤ)^n+1 := by simp [L]
    have hn : (∑ i, (weight i : ℤ)*frequencyRow (B i) x) ≤ -1 := by have := neg x; omega
    have hmul := mul_le_mul_of_nonneg_left hn (Int.natCast_nonneg L)
    have h : frequencyRow (glue copies) (.inr x) < 0 := by
      rw [glue_row,total]
      change frequencyRow S x + _ < 0
      rw [mul_neg_one] at hmul
      omega
    rw [row_as_count] at h
    omega

/-- Exact obstruction criterion in terms of finite extensions. Slicing a
counterextension by its auxiliary support recovers a strict separator with
unit multipliers, including empty fibers. -/
theorem deficient_extension_iff_strict_separator {n : ℕ} (G : Family (Fin n)) :
    HasDeficientExtension G ↔ HasStrictSeparator G := by
  constructor
  · rintro ⟨T,ft,dt,A,gens,closed,deficit⟩
    let B (p : Finset T) : Family (Fin n) := Finset.univ.filter fun s => p.disjSum s ∈ A
    have slice (p : Finset T) (s : Finset (Fin n)) : s ∈ B p ↔ p.disjSum s ∈ A := by simp [B]
    have join (p q : Finset T) (u v : Finset (Fin n)) :
        p.disjSum u ∪ q.disjSum v = (p∪q).disjSum (u∪v) := by ext a; cases a <;> simp
    have stable (p : Finset T) : StableTest G (B p) := by
      constructor
      · intro u hu v hv
        apply (slice _ _).2
        have h := closed _ ((slice _ _).1 hu) _ ((slice _ _).1 hv)
        simpa only [join,Finset.union_idempotent] using h
      · intro u hu g hg
        apply (slice _ _).2
        have h := closed _ ((slice _ _).1 hu) _ (gens g hg)
        simpa only [join,Finset.union_empty] using h
    have same : fibers B = A := by
      ext s
      rw [mem_fibers,slice,Finset.toLeft_disjSum_toRight]
    let e := (Fintype.equivFin (Finset T)).symm
    refine ⟨_,fun i => B (e i),fun _ => 1,fun i => stable (e i),fun x => ?_⟩
    simp only [Nat.cast_one,one_mul]
    rw [e.sum_comp (fun p => frequencyRow (B p) x),← fibers_right,same,row_as_count]
    have h := deficit x
    omega
  · rintro ⟨t,B,m,st,neg⟩
    exact strict_multiplier_gives_deficient_extension G B m st neg

/-- In particular the arbitrary-witness attachment preserves non-FC in its
original sense of an actual union-closed extension on a larger ground set. -/
theorem prepend_four_preserves_deficient_extension {n : ℕ} {G : Family (Fin n)}
    (h : HasDeficientExtension G) : HasDeficientExtension (prependFour G) :=
  (deficient_extension_iff_strict_separator _).2
    (prepend_four_lifts_strict_separator ((deficient_extension_iff_strict_separator _).1 h))

/-- The extremal definition is the least forcing threshold. At or above it every
four-uniform family excludes a deficient extension. Below it the maximizing
family supplies an actual counterextension on the larger ground set. -/
theorem fc_four_forcing_threshold (n m : ℕ) : fcFour n ≤ m ↔
    ∀ G : Family (Fin n), FourUniform G → m ≤ G.card → ¬ HasDeficientExtension G := by
  constructor
  · intro hm G hu hc extn
    have bound := size_bound (show NonFCSize n G.card from
      ⟨G,hu,rfl,(deficient_extension_iff_strict_separator G).1 extn⟩)
    omega
  · intro forces
    classical
    let top := Nat.findGreatest (NonFCSize n) (2^n)
    have maxSize : NonFCSize n top := Nat.findGreatest_spec (Nat.zero_le (2^n)) (empty_obstruction n)
    obtain ⟨G,hu,hs,hg⟩ := maxSize
    change top+1 ≤ m
    by_contra failed
    exact forces G hu (by omega) ((deficient_extension_iff_strict_separator G).2 hg)

private theorem normalized_score {n : ℕ} (w : Fin n → ℝ) (mass : ∑ i, w i = 1)
    (B : Family (Fin n)) : (∑ i, w i*(frequencyRow B i : ℝ)) =
      2*(∑ i, w i*((B.filter (i ∈ ·)).card : ℝ)) - B.card := by
  calc
    _ = ∑ i, (2*(w i*((B.filter (i ∈ ·)).card : ℝ)) - w i*B.card) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [row_as_count]
      push_cast
      ring
    _ = _ := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,mass,one_mul]

/-- Poonen's normalized criterion in occurrence-count form, with both directions
proved for the original semantic notion of a deficient union-closed extension. -/
theorem frankl_poonen_obstruction_criterion {n : ℕ} (G : Family (Fin n)) :
    HasDeficientExtension G ↔ ¬ ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∀ B, StableTest G B → (B.card : ℝ)/2 ≤ ∑ i, w i*((B.filter (i ∈ ·)).card : ℝ) := by
  rw [deficient_extension_iff_strict_separator,← poonen_nonFC_iff_strict_separator]
  unfold PoonenNonFC
  apply not_congr
  constructor
  · rintro ⟨w,nn,⟨j,hj⟩,ok⟩
    let total := ∑ i, w i
    have pos : 0 < total := Finset.sum_pos' (fun i _ => nn i) ⟨j,Finset.mem_univ _,hj⟩
    let v (i) := w i / total
    have mass : ∑ i, v i = 1 := by
      change (∑ i, w i/total) = 1
      rw [← Finset.sum_div]
      exact div_self pos.ne'
    refine ⟨v,fun i => div_nonneg (nn i) pos.le,mass,fun B stable => ?_⟩
    have scale : (∑ i, v i*(frequencyRow B i : ℝ)) = (∑ i, w i*(frequencyRow B i : ℝ))/total := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [v]
      ring
    have good := div_nonneg (ok B stable) pos.le
    rw [← scale,normalized_score v mass] at good
    linarith
  · rintro ⟨w,nn,mass,ok⟩
    refine ⟨w,nn,?_,fun B stable => ?_⟩
    · by_contra! no
      have h := Finset.sum_nonpos (s := Finset.univ) (fun i _ => no i)
      linarith
    · rw [normalized_score w mass]
      linarith [ok B stable]

theorem frankl_34blocks_has_deficient_extension : HasDeficientExtension blocks13 := by
  obtain ⟨_,_,stable,_,_,bound,_,_⟩ := frankl_n13_34blocks_nonFC_certified
  exact strict_multiplier_gives_deficient_extension _ test13 multiplier13 stable
    (fun i => (bound i).trans_lt (by decide))

/-! ## Part II. Finite bounded orders and complete induced decks -/

private def maskEdge {n : ℕ} (rows : List ℕ) (i j : Fin n) : Bool :=
  (rows[i.val]?.getD 0).testBit j.val

private def boundMasks (interior : List ℕ) : List ℕ :=
  (2^(interior.length+2)-2) ::
    (interior.map (fun r => 2*r + 2^(interior.length+1))) ++ [0]

private def tenLeftRows := boundMasks [208,96,64,128,128,0,0,0]
private def tenRightRows := boundMasks [208,160,64,64,128,0,0,0]

private def gradedRows (lower : List ℕ) := boundMasks (lower.map (32 * ·) ++ List.replicate 5 0)

private def twelveLeftRows := gradedRows [7,29,6,28,24]
private def twelveRightRows := gradedRows [19,3,30,28,24]

def tenLeft : BoundedCausalSet (Fin 10) where
  before i j := maskEdge tenLeftRows i j = true
  irrefl := by decide +kernel
  trans := by decide +kernel
  finiteDiamond _ _ := Set.toFinite _
  bot := 0
  top := 9
  bot_before := by decide +kernel
  before_top := by decide +kernel

instance : DecidableRel tenLeft.before := fun i j =>
  inferInstanceAs (Decidable (maskEdge tenLeftRows i j = true))

def tenRight : BoundedCausalSet (Fin 10) where
  before i j := maskEdge tenRightRows i j = true
  irrefl := by decide +kernel
  trans := by decide +kernel
  finiteDiamond _ _ := Set.toFinite _
  bot := 0
  top := 9
  bot_before := by decide +kernel
  before_top := by decide +kernel

instance : DecidableRel tenRight.before := fun i j =>
  inferInstanceAs (Decidable (maskEdge tenRightRows i j = true))

def twelveLeft : BoundedCausalSet (Fin 12) where
  before i j := maskEdge twelveLeftRows i j = true
  irrefl := by decide +kernel
  trans := by decide +kernel
  finiteDiamond _ _ := Set.toFinite _
  bot := 0
  top := 11
  bot_before := by decide +kernel
  before_top := by decide +kernel

instance : DecidableRel twelveLeft.before := fun i j =>
  inferInstanceAs (Decidable (maskEdge twelveLeftRows i j = true))

def twelveRight : BoundedCausalSet (Fin 12) where
  before i j := maskEdge twelveRightRows i j = true
  irrefl := by decide +kernel
  trans := by decide +kernel
  finiteDiamond _ _ := Set.toFinite _
  bot := 0
  top := 11
  bot_before := by decide +kernel
  before_top := by decide +kernel

instance : DecidableRel twelveRight.before := fun i j =>
  inferInstanceAs (Decidable (maskEdge twelveRightRows i j = true))

/-- The increasing sublists enumerate every event subset exactly once. -/
def eventCards (n k : ℕ) := (List.finRange n).sublistsLen k

/-- Full directed adjacency matrix of an induced card in the supplied vertex order. -/
def cardMatrix {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (l : List (Fin n)) := l.map fun i => l.map fun j => decide (r i j)

/-- Complete deck agreement witnessed by permutations within cards and a
permutation of the resulting full directed adjacency matrices. -/
def SameDeck {n : ℕ} (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (k : ℕ) : Prop :=
  ∃ f g : List (Fin n) → List (Fin n),
    (∀ l, (f l).Perm l) ∧ (∀ l, (g l).Perm l) ∧
    ((eventCards n k).map (fun l => cardMatrix r (f l))).Perm
      ((eventCards n k).map (fun l => cardMatrix s (g l)))

/-- Counting any relabeling-invariant predicate on the full matrix gives equal
multiplicities. In particular this applies to membership in any prescribed
directed isomorphism class. -/
theorem same_deck_preserves_induced_counts {n k : ℕ} (r s : Fin n → Fin n → Prop)
    [DecidableRel r] [DecidableRel s] (h : SameDeck r s k) (P : List (List Bool) → Bool)
    (invariant : ∀ (q : Fin n → Fin n → Prop) [DecidableRel q] (l l' : List (Fin n)),
      l.Perm l' → P (cardMatrix q l) = P (cardMatrix q l')) :
    (eventCards n k).countP (fun l => P (cardMatrix r l)) =
      (eventCards n k).countP (fun l => P (cardMatrix s l)) := by
  obtain ⟨f,g,hf,hg,pairs⟩ := h
  have count := pairs.countP_eq P
  simp only [List.countP_map,Function.comp_def] at count
  calc
    _ = (eventCards n k).countP (fun l => P (cardMatrix r (f l))) :=
      congrArg (fun pred : List (Fin n) → Bool => (eventCards n k).countP pred)
        (funext fun l => invariant r l (f l) (hf l).symm)
    _ = (eventCards n k).countP (fun l => P (cardMatrix s (g l))) := count
    _ = _ := congrArg (fun pred : List (Fin n) → Bool => (eventCards n k).countP pred)
      (funext fun l => invariant s (g l) l (hg l))

/-- Degree and neighbor-degree sums propose labels. The actual comparison uses
every matrix entry, so a tie in a proposed label cannot certify a false match. -/
private def labelCard {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (l : List (Fin n)) : List (Fin n) :=
  let degree := fun i => 8 * l.countP (fun j => decide (r j i)) + l.countP (fun j => decide (r i j))
  let base := l.insertionSort fun i j => degree i ≤ degree j
  let key := fun i =>
    let neighbors := l.foldl (fun a j => if r i j then a + degree j else a) 0
    let predecessors := base.foldl (fun a j => 2*a + (decide (r j i)).toNat) 0
    (500*degree i + neighbors) * 2^l.length + predecessors
  l.insertionSort fun i j => key i ≤ key j

private theorem label_perm {n} (r : Fin n → Fin n → Prop) [DecidableRel r] (l) :
    (labelCard r l).Perm l := List.perm_insertionSort _ _

private def radix {α : Type} (key : α → ℕ) : ℕ → List α → List α
  | 0, xs => xs
  | _+1, [] => []
  | k+1, a :: xs =>
    let p := fun x => (key x).testBit k
    radix key k ((a::xs).filter p) ++ radix key k ((a::xs).filter fun x => !p x)

private theorem radix_perm {α : Type} (key : α → ℕ) (k : ℕ) (xs : List α) :
    (radix key k xs).Perm xs := by
  induction k generalizing xs with
  | zero => exact .refl _
  | succ k ih =>
    cases xs with
    | nil => exact .refl _
    | cons a l => exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

private def matrixKey (m : List (List Bool)) := m.foldl
  (fun v row => row.foldl (fun a b => 2*a + b.toNat) v) 0

private def labeledDeck {n} (r : Fin n → Fin n → Prop) [DecidableRel r] (k : ℕ) :=
  radix matrixKey (k*k) ((eventCards n k).map fun l => cardMatrix r (labelCard r l))

private theorem deck_of_labels {n} (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (k : ℕ) (h : labeledDeck r k = labeledDeck s k) : SameDeck r s k := by
  refine ⟨labelCard r, labelCard s, label_perm r, label_perm s, ?_⟩
  apply (radix_perm matrixKey (k*k) _).symm.trans
  change (labeledDeck r k).Perm _
  rw [h]
  exact radix_perm _ _ _

/-- Finite chain, interval and antichain tables suffice once the chain cutoff
and ground-set size are known. Degree and three-event data complete the signature. -/
theorem five_invariants_of_finite_tables {n : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (height : ℕ)
    (ca : chainWords A.before height = ∅) (cb : chainWords B.before height = ∅)
    (ch : ∀ i : Fin height, chainHistogram A.before i = chainHistogram B.before i)
    (iv : ∀ i : Fin (n+1), intervalAbundance A.before i = intervalAbundance B.before i)
    (an : ∀ i : Fin (n+1), antichainHistogram A.before i = antichainHistogram B.before i)
    (dg : degreeProfile A.before = degreeProfile B.before)
    (tr : ∀ t, subposet3Count A.before t = subposet3Count B.before t) :
    SameFiveInvariants A B := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, dg, tr⟩
  · by_cases h : k < height
    · exact ch ⟨k,h⟩
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
      simp only [chainHistogram, chainWords_empty_above _ ca, chainWords_empty_above _ cb]
  · by_cases h : k < n+1
    · exact iv ⟨k,h⟩
    · have hk : Fintype.card (Fin n) < k := by simpa using (show n < k by omega)
      rw [intervalAbundance_above _ hk, intervalAbundance_above _ hk]
  · by_cases h : k < n+1
    · exact an ⟨k,h⟩
    · have hk : (Finset.univ : Finset (Fin n)).card < k := by simpa using (show n < k by omega)
      simp [antichainHistogram, Finset.powersetCard_eq_empty.mpr hk]

private theorem ten_five : SameFiveInvariants tenLeft tenRight := by
  apply five_invariants_of_finite_tables _ _ 6 <;> first | decide +kernel | (intro t; cases t <;> decide +kernel)

private theorem twelve_five : SameFiveInvariants twelveLeft twelveRight := by
  apply five_invariants_of_finite_tables _ _ 5 <;> first | decide +kernel | (intro t; cases t <;> decide +kernel)

private def twelveRank (i : Fin 12) := if i = 0 then 0 else if i.val ≤ 5 then 1
  else if i.val ≤ 10 then 2 else 3

private theorem rank_of_covers (A : BoundedCausalSet (Fin 12)) [DecidableRel A.before]
    (hb : twelveRank A.bot = 0) (ht : twelveRank A.top = 3)
    (links : ∀ i j, A.before i j → (∀ k, ¬ (A.before i k ∧ A.before k j)) →
      twelveRank j = twelveRank i + 1) : IsGraded A 3 := by
  refine ⟨twelveRank, hb, ht, fun i j h => links i j h.1 (fun k hk => ?_)⟩
  have member : k ∈ openDiamond A.before i j := hk
  rw [h.2] at member
  exact member

private theorem twelve_graded : IsGraded twelveLeft 3 ∧ IsGraded twelveRight 3 := by
  constructor <;> apply rank_of_covers <;> decide +kernel

private def undirectedDegrees {n} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (u : Finset (Fin n)) : Multiset ℕ :=
  u.val.map fun i => (u.filter (fun j => r i j ∨ r j i)).card

/-- Count cards with a prescribed multiset of undirected comparability degrees. -/
def degreeCardCount {n} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (k : ℕ) (shape : Multiset ℕ) :=
  (((Finset.univ : Finset (Fin n)).powersetCard k).filter fun u =>
    undirectedDegrees r u = shape).card

private theorem degreeCard_equiv {n} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (e : Fin n ≃ Fin n) (rel : ∀ i j, (s (e i) (e j) ∨ s (e j) (e i)) ↔ (r i j ∨ r j i))
    (k : ℕ) (v : Multiset ℕ) : degreeCardCount r k v = degreeCardCount s k v := by
  have profile (u : Finset (Fin n)) : undirectedDegrees s (e.finsetCongr u) = undirectedDegrees r u := by
    unfold undirectedDegrees
    rw [Equiv.finsetCongr_apply, Finset.map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    change ((u.map e.toEmbedding).filter _).card = _
    rw [Finset.filter_map, Finset.card_map]
    simp [rel]
  unfold degreeCardCount
  apply Finset.card_equiv e.finsetCongr
  intro u
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    Equiv.finsetCongr_apply, Finset.card_map]
  rw [show undirectedDegrees s (u.map e.toEmbedding) = undirectedDegrees r u from profile u]

private theorem separated_degrees {n} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (k : ℕ) (v : Multiset ℕ) (h : degreeCardCount r k v ≠ degreeCardCount s k v) :
    ¬ IsoOrDual r s := by
  intro eqv
  rcases eqv with direct | dual
  · obtain ⟨e⟩ := direct
    exact h (degreeCard_equiv e.toEquiv (fun _ _ => or_congr e.map_rel_iff e.map_rel_iff) k v)
  · obtain ⟨e⟩ := dual
    apply h (degreeCard_equiv e.toEquiv (fun i j => ?_) k v)
    exact or_comm.trans (or_congr (show flipRel s (e i) (e j) ↔ r i j from e.map_rel_iff)
      (show flipRel s (e j) (e i) ↔ r j i from e.map_rel_iff))

/-- Size and interval counts determine each finite linear Benincasa-Dowker action
for every choice of coefficients, including dimension-dependent coefficients. -/
def intervalAction {n} (A : BoundedCausalSet (Fin n)) [DecidableRel A.before]
    (volume : ℝ) (coeff : ℕ → ℝ) : ℝ :=
  volume*n + ∑ k ∈ Finset.range (n+1), coeff k * intervalAbundance A.before k

private theorem action_of_five {n} (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before]
    [DecidableRel B.before] (h : SameFiveInvariants A B) (v : ℝ) (c : ℕ → ℝ) :
    intervalAction A v c = intervalAction B v c := by
  unfold intervalAction
  apply congrArg (v*n + ·)
  exact Finset.sum_congr rfl fun k _ => congrArg (fun m : ℕ => c k * (m : ℝ)) (h.2.1 k)

private theorem ten_decks (i : Fin 5) : SameDeck tenLeft.before tenRight.before i := by
  apply deck_of_labels
  fin_cases i <;> decide +kernel

private theorem twelve_decks (i : Fin 6) : SameDeck twelveLeft.before twelveRight.before i := by
  apply deck_of_labels
  fin_cases i <;> decide +kernel

/-- The five-card count certifies the upper bound N₄ ≤ 10, with 210 four-event
vertex subsets counted with multiplicity on each side. The external Python
census supplies the exclusion through nine events. -/
theorem causal_n10_deck4_collision :
    SameFiveInvariants tenLeft tenRight ∧
    (∀ i : Fin 5, SameDeck tenLeft.before tenRight.before i) ∧
    (eventCards 10 4).length = 210 ∧
    (∀ v c, intervalAction tenLeft v c = intervalAction tenRight v c) ∧
    degreeCardCount tenLeft.before 5 [0,0,0,1,1] = 5 ∧
    degreeCardCount tenRight.before 5 [0,0,0,1,1] = 6 ∧
    ¬ IsoOrDual tenLeft.before tenRight.before := by
  have l : degreeCardCount tenLeft.before 5 [0,0,0,1,1] = 5 := by decide +kernel
  have r : degreeCardCount tenRight.before 5 [0,0,0,1,1] = 6 := by decide +kernel
  exact ⟨ten_five, ten_decks,
    by rw [eventCards,List.length_sublistsLen,List.length_finRange]; decide,
    action_of_five _ _ ten_five, l, r,
    separated_degrees 5 _ (by rw [l,r]; decide)⟩

/-- N₅ ≤ 12, with 792 five-event vertex subsets counted with multiplicity on each
side. The separating six-card consists of two disjoint relations and two
isolates. The external Python exclusion through eleven events used the censuses
of 16,999 eight-event and 183,231 nine-event interiors. These exhaustive lower
bounds are external. -/
theorem causal_n12_deck5_collision :
    IsGraded twelveLeft 3 ∧ IsGraded twelveRight 3 ∧ SameFiveInvariants twelveLeft twelveRight ∧
    (∀ i : Fin 6, SameDeck twelveLeft.before twelveRight.before i) ∧
    (eventCards 12 5).length = 792 ∧
    (∀ v c, intervalAction twelveLeft v c = intervalAction twelveRight v c) ∧
    degreeCardCount twelveLeft.before 6 [0,0,1,1,1,1] = 1 ∧
    degreeCardCount twelveRight.before 6 [0,0,1,1,1,1] = 0 ∧
    ¬ IsoOrDual twelveLeft.before twelveRight.before := by
  have l : degreeCardCount twelveLeft.before 6 [0,0,1,1,1,1] = 1 := by decide +kernel
  have r : degreeCardCount twelveRight.before 6 [0,0,1,1,1,1] = 0 := by decide +kernel
  exact ⟨twelve_graded.1, twelve_graded.2, twelve_five, twelve_decks,
    by rw [eventCards,List.length_sublistsLen,List.length_finRange]; decide,
    action_of_five _ _ twelve_five, l, r, separated_degrees 6 _ (by rw [l,r]; decide)⟩

/-! ### Alternating path components -/

/-- In an alternating path, adjacent vertices are comparable and sources
occupy one parity class. -/
def alternatingBefore {k : ℕ} (startsUp : Bool) (i j : Fin k) : Prop :=
  (i.val+1 = j.val ∨ j.val+1 = i.val) ∧ i.val%2 = (if startsUp then 0 else 1)

private def parityStarts (m : ℕ) (evenStart : Bool) :=
  ((List.range m).countP fun i => decide (i%2 = 0) == evenStart)

private theorem two_more_starts (m : ℕ) (s : Bool) :
    parityStarts (m+2) s = parityStarts m s + 1 := by
  unfold parityStarts
  simp only [List.range_succ,List.countP_append,List.countP_singleton]
  have h : (m+1)%2 = 0 ↔ m%2 ≠ 0 := by omega
  by_cases even : m%2 = 0 <;> cases s <;> simp [h,even]

/-- Connected odd cards with both endpoints sources. An induced connected
subgraph of a path occupies a consecutive interval. Its start parity decides
the two endpoint directions. -/
def oddSourceSegments (length k : ℕ) (startsUp : Bool) : ℕ :=
  if 3 ≤ k ∧ k%2 = 1 ∧ k ≤ length then parityStarts (length+1-k) startsUp else 0

def pathComponents (a : ℕ) (flipLong : Bool) : Multiset (ℕ × Bool) :=
  [(a,flipLong),(a+2,!flipLong),(3,true)]

/-- The orientation-cancellation and reversal-exclusion core. The count is
equal through a+1 and differs at a+2. The fixed three-vertex component
distinguishes the global reversal. On each even segment, index reflection
reverses every comparison. The formal result concerns connected segments
and component orientations. The disconnected-deck induction remains external. -/
theorem alternating_path_cancellation_core (a : ℕ) (ha : 5 ≤ a) (odd : a%2 = 1) :
    (∀ k ≤ a+1, oddSourceSegments a k true + oddSourceSegments (a+2) k false =
      oddSourceSegments a k false + oddSourceSegments (a+2) k true) ∧
    oddSourceSegments (a+2) (a+2) true = 1 ∧ oddSourceSegments (a+2) (a+2) false = 0 ∧
    pathComponents a true ≠ (pathComponents a false).map (fun p => (p.1,!p.2)) ∧
    (∀ k, k%2 = 0 → ∀ (up : Bool) (i j : Fin k),
      alternatingBefore up i j ↔ alternatingBefore up j.rev i.rev) ∧
    a+(a+2)+3+2 = 2*a+7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by omega⟩
  · intro k hk
    by_cases small : k ≤ a
    · have h : a+2+1-k = (a+1-k)+2 := by omega
      unfold oddSourceSegments
      by_cases use : 3 ≤ k ∧ k%2 = 1
      · simp [use.1,use.2,small,show k ≤ a+2 by omega,h,two_more_starts,Nat.add_comm,
          Nat.add_left_comm,Nat.add_assoc]
      · by_cases lo : 3 ≤ k
        · have no : k%2 ≠ 1 := fun hk' => use ⟨lo,hk'⟩
          simp [no]
        · simp [lo]
    · have even : k%2 ≠ 1 := by omega
      simp [oddSourceSegments,even]
  · simp [oddSourceSegments,show 3 ≤ a+2 by omega,show (a+2)%2=1 by omega,
      show a+2+1-(a+2)=1 by omega,parityStarts]
  · simp [oddSourceSegments,show 3 ≤ a+2 by omega,show (a+2)%2=1 by omega,
      show a+2+1-(a+2)=1 by omega,parityStarts]
  · intro eqv
    have member : (3,true) ∈ pathComponents a true := by simp [pathComponents]
    rw [eqv] at member
    simp [pathComponents,show 3 ≠ a by omega,show 3 ≠ a+2 by omega] at member
  · intro k hk up i j
    have hi := i.isLt
    have hj := j.isLt
    simp only [alternatingBefore,Fin.val_rev]
    omega

/-! ## Part III. Creation codes and exact summation along a constant run -/

private def bitQ (c : Bool) : ℚ := if c then 1 else 0

private def volumeFrom (i : ℚ) : List Bool → ℚ
  | [] => 0
  | c :: cs => 2 * i * bitQ c + volumeFrom (i + 1) cs

/-- At index `i`, `p` is twice the number of earlier edges and `l` is the
remaining number of dominating vertices including the current vertex. The
factor `1/i - 1/(i+1)` equals `1/(i*(i+1))` at every creation index. -/
private def codeTerms (v i p l : ℚ) : List Bool → ℚ
  | [] => 0
  | c :: cs =>
    let e := bitQ c
    let w := p - i * (i - 1) * e
    let z := i * e + l
    w * (v - w) / (v * z) * (1 / i - 1 / (i + 1)) - e / z +
      codeTerms v (i + 1) (p + 2 * i * e) (l - e) cs

/-- The first vertex is the initial isolated vertex. On connected creation
codes the following rational sum is the Breen et al. Kemeny constant. -/
def kemenyCode (code : List Bool) : ℚ :=
  let cs := code.tail
  (cs.length : ℚ) + codeTerms (volumeFrom 1 cs) 1 0 (cs.count true) cs

private theorem volume_run (i : ℚ) (k : ℕ) (c : Bool) (cs : List Bool) :
    volumeFrom i (List.replicate k c ++ cs) =
      bitQ c * k * (2 * i + k - 1) + volumeFrom (i + k) cs := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, volumeFrom, ih]
    push_cast
    rw [show i + 1 + k = i + (k + 1) by ring]
    ring

private theorem terms_run (v i p l : ℚ) (k : ℕ) (c : Bool) (cs : List Bool) :
    let e := bitQ c
    let w := p - i * (i - 1) * e
    let z := i * e + l
    codeTerms v i p l (List.replicate k c ++ cs) =
      w * (v - w) / (v * z) * (1 / i - 1 / (i + k)) - k * e / z +
      codeTerms v (i + k) (p + e * k * (2 * i + k - 1)) (l - k * e) cs := by
  dsimp only
  induction k generalizing i p l with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, codeTerms, ih]
    push_cast
    generalize bitQ c = e
    rw [show p + 2*i*e - (i+1)*(i+1-1)*e = p-i*(i-1)*e by ring,
      show (i+1)*e+(l-e) = i*e+l by ring,
      show i+1+k = i+(k+1) by ring,
      show p+2*i*e+e*k*(2*(i+1)+k-1) = p+e*(k+1)*(2*i+(k+1)-1) by ring,
      show l-e-k*e = l-(k+1)*e by ring]
    ring

/-- The last vertex is the hub. The first `r` vertices form the rest of the clique. -/
def pineappleCode (r b : ℕ) : List Bool :=
  false :: (List.replicate (r-1) true ++ (List.replicate b false ++ [true]))

/-- The second zero deletes precisely the edge between the first two vertices. -/
def missingEdgeCode (r b : ℕ) : List Bool :=
  false :: false :: (List.replicate (r-2) true ++ (List.replicate b false ++ [true]))

def kemenyP (r b : ℕ) : ℚ := kemenyCode (pineappleCode r b)
def kemenyG (r b : ℕ) : ℚ := kemenyCode (missingEdgeCode r b)

def pineappleValue (r b : ℚ) : ℚ :=
  r + b - (r-1)/(r+1) + (2*b*(r-1)-r-b)/(r*(r+1)+2*b)

def missingEdgeValue (r b : ℚ) : ℚ :=
  r + b - (r-2)/r +
    (2*b*(r*(r-1)-2)/r-r-b-2*(r-2)/(r*(r+1)))/(r*(r+1)+2*b-2)

private theorem hub_term (v q p : ℚ) (hq : 0 < q) (hv : 0 < v) (edges : v = p + 2*q) :
    codeTerms v q p 1 [true] = -q/v := by
  simp [codeTerms, bitQ]
  have hq' : q+1 ≠ 0 := by linarith
  field_simp [ne_of_gt hq, ne_of_gt hv, hq']
  rw [edges]
  ring

private theorem leaf_run (v r p : ℚ) (b : ℕ) (hr : 0 < r)
    (hv : 0 < v) (edges : v = p + 2*(r+b)) :
    codeTerms v r p 1 (List.replicate b false ++ [true]) =
      (2*b*p/r-(r+b))/v := by
  rw [terms_run]
  simp only [bitQ, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
    sub_zero, zero_div, mul_one]
  have hq : 0 < r + b := by positivity
  rw [hub_term _ _ _ hq hv edges]
  field_simp [ne_of_gt hr, ne_of_gt hq, ne_of_gt hv]
  rw [edges]
  ring

/-- Both formulas are evaluated from the creation code. The leaf run telescopes
and the final hub contributes exactly minus its index divided by the volume. -/
theorem kemeny_pineapple_closed_form (r b : ℕ) (hr : 1 ≤ r) :
    kemenyP r b = pineappleValue r b := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  simp only [kemenyP, pineappleCode, Nat.add_sub_cancel_left, kemenyCode, List.tail_cons,
    List.length_append, List.length_replicate, List.length_cons, List.length_nil,
List.count_append, List.count_replicate, beq_self_eq_true, show (false == true) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, List.count_cons_self, List.count_nil, volume_run,
    volumeFrom, bitQ, mul_one, zero_mul, add_zero, zero_add]
  push_cast
  rw [terms_run]
  simp only [bitQ, ↓reduceIte, one_mul, sub_self, mul_zero, zero_mul, sub_zero, zero_div,
    zero_sub, zero_add, mul_one]
  ring_nf
  rw [leaf_run _ _ _ _ (by positivity) (by positivity) (by ring)]
  unfold pineappleValue
  field_simp
  ring

def pineapple42 := pineappleCode 8 33
def competitor42 := missingEdgeCode 9 32

theorem kemeny_order_42_gap :
    kemenyCode pineapple42 = 17915/414 ∧ kemenyCode competitor42 = 8213/190 ∧
    kemenyCode pineapple42 - kemenyCode competitor42 = 917/19665 := by decide +kernel

/-- The two initial independent vertices each meet every subsequent clique
vertex. Their missing edge changes the volume by two. -/
theorem kemeny_missing_edge_closed_form (r b : ℕ) (hr : 2 ≤ r) :
    kemenyG r b = missingEdgeValue r b := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  simp [kemenyG, missingEdgeCode, kemenyCode, volume_run, volumeFrom, bitQ,
    List.count_replicate, codeTerms]
  rw [terms_run]
  simp [bitQ]
  ring_nf
  rw [leaf_run _ _ _ _ (by positivity) (by positivity) (by ring)]
  unfold missingEdgeValue
  ring_nf
  field_simp (disch := positivity)
  ring

private theorem rational_dominance (r b : ℚ) (hr : 3 ≤ r) (hb : 0 ≤ b) :
    (r*(r-1)/2 ≤ b → missingEdgeValue r b < pineappleValue r b) ∧
    (b ≤ r*(r-1)/2 → missingEdgeValue r b < pineappleValue (r-1) (b+1)) := by
  let t := r*(r-1)/2
  let v := r*(r+1)+2*b
  let u := v-2
  let z := (r-1)*r+2*(b+1)
  have h₁ : 0 < r-1 := by linarith
  have h₂ : 0 < r-2 := by linarith
  have h₃ : 0 < r := by linarith
  have hv : 0 < v := by dsimp [v]; positivity
  have hu : 0 < u := by dsimp [u,v]; nlinarith
  have hz : 0 < z := by dsimp [z]; positivity
  have denom₁ : 0 < r*(r+1)*v*u := by positivity
  have denom₂ : 0 < r*(r+1)*z*u := by positivity
  constructor
  · intro cut
    have hd : 0 ≤ b-t := sub_nonneg.mpr cut
    have id : (pineappleValue r b - missingEdgeValue r b) * (r*(r+1)*v*u) =
        r^2*(r-1)^2*(2*r-1) +
        2*r*(r*(4*r-3)+3)*(b-t) + 8*r*(b-t)^2 := by
      unfold pineappleValue missingEdgeValue
      change (_ - (_ + _/u)) * _ = _
      dsimp [u,v,t] at *
      field_simp (disch := first | positivity | nlinarith)
      ring
    have pos : 0 < r^2*(r-1)^2*(2*r-1) +
        2*r*(r*(4*r-3)+3)*(b-t) + 8*r*(b-t)^2 := by
      have : 0 < 4*r-3 := by linarith
      have : 0 < 2*r-1 := by linarith
      positivity
    exact sub_pos.mp ((mul_pos_iff_of_pos_right denom₁).mp (id ▸ pos))
  · intro cut
    have hd : 0 ≤ t-b := sub_nonneg.mpr cut
    have id : (pineappleValue (r-1) (b+1) - missingEdgeValue r b) * (r*(r+1)*z*u) =
        (r-1)^2*(r^3-8) +
        (2*r*(r-2)*(r+3) + 4*(r-2)*(r+1)*b)*(t-b) := by
      unfold pineappleValue missingEdgeValue
      rw [show r-1+1 = r by ring]
      dsimp [u,v,z,t] at *
      field_simp (disch := first | positivity | nlinarith)
      ring
    have cube : 0 < r^3-8 := by nlinarith [mul_self_nonneg r, mul_nonneg (sq_nonneg r) (le_of_lt h₂)]
    have pos : 0 < (r-1)^2*(r^3-8) +
        (2*r*(r-2)*(r+3)+4*(r-2)*(r+1)*b)*(t-b) := by positivity
    exact sub_pos.mp ((mul_pos_iff_of_pos_right denom₂).mp (id ▸ pos))

/-- Each competitor loses to a pineapple on the same number of vertices,
including at the common endpoint of the two ranges. -/
theorem kemeny_one_missing_edge_strictly_dominated_by_pineapple (r b : ℕ) (hr : 3 ≤ r) :
    (r*(r-1)/2 ≤ b → kemenyG r b < kemenyP r b) ∧
    (b ≤ r*(r-1)/2 → kemenyG r b < kemenyP (r-1) (b+1)) := by
  rw [kemeny_missing_edge_closed_form _ _ (by omega), kemeny_pineapple_closed_form _ _ (by omega),
    kemeny_pineapple_closed_form _ _ (by omega), Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_add]
  have cut : ((r*(r-1)/2 : ℕ) : ℚ) = (r:ℚ)*(r-1)/2 := by
    rw [Nat.cast_div (Nat.two_dvd_mul_sub_one r) (by norm_num : (2:ℚ) ≠ 0)]
    push_cast [Nat.cast_sub (by omega : 1 ≤ r)]
    rfl
  have both := rational_dominance (r:ℚ) b (by exact_mod_cast hr) (by positivity)
  constructor
  · intro h
    apply both.1
    rw [← cut]
    exact_mod_cast h

  · intro h
    apply both.2
    rw [← cut]
    exact_mod_cast h

/-- In a threshold creation sequence the later endpoint decides each distinct
vertex pair's unit conductance. -/
def codeConductance {n : ℕ} (bits : List Bool) (i j : Fin n) : ℝ :=
  if i ≠ j ∧ bits[max i.val j.val]? = some true then 1 else 0

private theorem deleted_code {r b : ℕ} (hr : 2 ≤ r) :
    ∀ k, (missingEdgeCode r b)[k]? = some true ↔
      (pineappleCode r b)[k]? = some true ∧ k ≠ 1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hr
  have e : 2+t-1 = t+1 := by omega
  intro k
  simp only [missingEdgeCode,pineappleCode,Nat.add_sub_cancel_left,e,List.replicate_succ,
    List.cons_append]
  cases k with
  | zero => simp
  | succ k => cases k <;> simp

private theorem pineapple_bits (r b k : ℕ) (hr : 1 ≤ r) :
    (pineappleCode r b)[k]? = some true ↔ (0 < k ∧ k < r) ∨ k = r+b := by
  cases k with
  | zero => simp [pineappleCode]; omega
  | succ k =>
    simp only [pineappleCode,List.getElem?_cons_succ,List.getElem?_append,List.length_replicate,
      List.getElem?_replicate]
    split_ifs <;> simp_all [List.getElem?_singleton] <;> omega

/-- The final vertex meets every other vertex. The first r vertices form a clique,
and the remaining b meet only the hub. The competitor omits exactly the edge
between vertices zero and one, expressed by the larger distinct endpoint being one. -/
theorem creation_codes_realize_pineapple_and_deleted_edge (r b : ℕ) (hr : 3 ≤ r)
    (i j : Fin (r+b+1)) :
    (codeConductance (pineappleCode r b) i j = 1 ↔
      i ≠ j ∧ ((i.val < r ∧ j.val < r) ∨ i.val = r+b ∨ j.val = r+b)) ∧
    (codeConductance (missingEdgeCode r b) i j = 1 ↔
      codeConductance (pineappleCode r b) i j = 1 ∧ max i.val j.val ≠ 1) := by
  have unit (c : List Bool) : codeConductance c i j = 1 ↔
      i ≠ j ∧ (c)[max i.val j.val]? = some true := by
    unfold codeConductance
    split <;> simp_all
  constructor
  · rw [unit,pineapple_bits _ _ _ (by omega)]
    have hi := i.isLt
    have hj := j.isLt
    by_cases same : i=j
    · simp [same]
    · have ne : i.val ≠ j.val := fun h => same (Fin.ext h)
      omega
  · rw [unit,unit,deleted_code (b := b) (by omega : 2 ≤ r)]
    tauto

/-! ## Part IV. Incidence energy, exclusion, and information retained by finite observables -/

open DDF.Foundations.FiniteIncidenceComplex (CellularSheaf)
open DDF.Foundations.BudgetedExclusionAndProtection (BudgetedEnvelope no_universal_escape)
open DDF.Foundations.WeightedSpectralAndBlockRayleigh (weightedSpectralGapN weightedSpectralGapN_mono)
open DDF.Foundations.ModalAndOntology (no_readout_of_fiber_split)

def certificateStar : CellularSheaf (Option (Fin 13)) (Fin 13) where
  src _ := none
  dst := some
  wSrc _ := 1
  wDst _ := 1

def certificatePotential : Option (Fin 13) → ℚ
  | none => 0
  | some i => margin13 i

/-- With the center grounded, each incidence difference reads the corresponding
separating margin. The squared norm is the certificate's Dirichlet energy and is
strictly positive because the certified margins are strictly negative. -/
theorem certificate_incidence_energy :
    (∑ v, certificatePotential v * certificateStar.laplacian certificatePotential v) =
      ∑ i : Fin 13, (margin13 i : ℚ)^2 ∧
    0 < ∑ v, certificatePotential v * certificateStar.laplacian certificatePotential v := by
  have hEq :
      (∑ v, certificatePotential v * certificateStar.laplacian certificatePotential v) =
        ∑ i : Fin 13, (margin13 i : ℚ)^2 := by
    rw [CellularSheaf.laplacian_quadratic_form]
    apply Finset.sum_congr rfl
    intro i _
    change (1 * (margin13 i : ℚ) - 1 * 0)^2 = _
    ring
  have h12z : margin13 12 = -65 := (margins_exact 12).trans (by decide +kernel)
  have h12 : (margin13 12 : ℚ) = -65 := by rw [h12z]; norm_num
  have hTerm : (0 : ℚ) < (margin13 12 : ℚ)^2 := by
    rw [h12]
    norm_num
  have hPos : (0 : ℚ) < ∑ i : Fin 13, (margin13 i : ℚ)^2 :=
    lt_of_lt_of_le hTerm
      (Finset.single_le_sum (f := fun i : Fin 13 => (margin13 i : ℚ)^2)
        (fun i _ => sq_nonneg (margin13 i : ℚ)) (Finset.mem_univ (12 : Fin 13)))
  exact ⟨hEq, hEq.symm ▸ hPos⟩

/-- The 13 coordinate deficits require 82,069 units in total. -/
theorem certificate_budget_exclusion (E : BudgetedEnvelope (Fin 13)) (shortfall : E.budget < 82069) :
    ∃ i, E.allocation i < -(margin13 i : ℝ) := by
  apply no_universal_escape E (fun i => -(margin13 i : ℝ))
  have exactSum : (∑ i, -marginValues i) = (82069 : ℤ) := by decide +kernel
  have castSum : (∑ i, -(marginValues i : ℝ)) = 82069 := by exact_mod_cast exactSum
  simpa only [margins_exact,castSum] using shortfall

def observedActions : Bool → ℝ → (ℕ → ℝ) → ℝ
  | true => intervalAction tenLeft
  | false => intervalAction tenRight

def oneRelationCards : Bool → ℕ
  | true => degreeCardCount tenLeft.before 5 [0,0,0,1,1]
  | false => degreeCardCount tenRight.before 5 [0,0,0,1,1]

/-- Even access to every coefficient vector leaves the next card statistic undetermined. -/
theorem no_action_readout_of_five_card_count :
    ¬ ∃ f : (ℝ → (ℕ → ℝ) → ℝ) → Prop, ∀ b, f (observedActions b) ↔ oneRelationCards b = 5 := by
  obtain ⟨_,_,_,actions,left,right,_⟩ := causal_n10_deck4_collision
  exact no_readout_of_fiber_split (x := true) (y := false) (funext fun v => funext (actions v))
    left (fun h => (by decide : (6:ℕ) ≠ 5) (right.symm.trans h))

def CollisionSizes (k : ℕ) : Set ℕ :=
  {n | ∃ (A B : BoundedCausalSet (Fin n)) (_ : DecidableRel A.before) (_ : DecidableRel B.before),
    SameFiveInvariants A B ∧ (∀ i : Fin (k+1), SameDeck A.before B.before i) ∧ ¬ IsoOrDual A.before B.before}

private theorem sublistsLen_self_eq {α : Type*} (l : List α) :
    l.sublistsLen l.length = [l] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp [List.sublistsLen_succ_cons, ih, List.sublistsLen_of_length_lt]

/-- Any combined-signature `<= k`-deck collision strictly exceeds the deck size
`k`: if `n <= k`, the full `n`-deck consists of the single `n`-vertex card and
determines order isomorphism directly. -/
theorem collisionSizes_lt_size {k n : ℕ} (h : n ∈ CollisionSizes k) : k < n := by
  obtain ⟨A, B, da, db, _, hdeck, hne⟩ := h
  by_contra hle
  push Not at hle
  obtain ⟨f, g, hf, hg, hperm⟩ := hdeck ⟨n, Nat.lt_succ_of_le hle⟩
  have hev : eventCards n n = [List.finRange n] := by
    unfold eventCards
    simpa only [List.length_finRange] using sublistsLen_self_eq (List.finRange n)
  rw [hev] at hperm
  simp only [List.map_cons, List.map_nil] at hperm
  have hmat : cardMatrix A.before (f (List.finRange n)) =
      cardMatrix B.before (g (List.finRange n)) :=
    List.singleton_inj.mp (List.Perm.singleton_eq hperm)
  have hfl : (f (List.finRange n)).length = n :=
    (hf (List.finRange n)).length_eq.trans List.length_finRange
  have hgl : (g (List.finRange n)).length = n :=
    (hg (List.finRange n)).length_eq.trans List.length_finRange
  have hfnodup : (f (List.finRange n)).Nodup :=
    (hf (List.finRange n)).nodup_iff.mpr (List.nodup_finRange n)
  have hgnodup : (g (List.finRange n)).Nodup :=
    (hg (List.finRange n)).nodup_iff.mpr (List.nodup_finRange n)
  let fnF : Fin n → Fin n := fun i => (f (List.finRange n))[i.val]'(by omega)
  let fnG : Fin n → Fin n := fun i => (g (List.finRange n))[i.val]'(by omega)
  have hinjF : Function.Injective fnF := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hfnodup).mp hij)
  have hinjG : Function.Injective fnG := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hgnodup).mp hij)
  let eF : Fin n ≃ Fin n := Equiv.ofBijective fnF (Finite.injective_iff_bijective.mp hinjF)
  let eG : Fin n ≃ Fin n := Equiv.ofBijective fnG (Finite.injective_iff_bijective.mp hinjG)
  have hrel : ∀ i j : Fin n, A.before (eF i) (eF j) ↔ B.before (eG i) (eG j) := by
    intro i j
    have hiF : i.val < (f (List.finRange n)).length := by omega
    have hiG : i.val < (g (List.finRange n)).length := by omega
    have hjF : j.val < (f (List.finRange n)).length := by omega
    have hjG : j.val < (g (List.finRange n)).length := by omega
    have hrow : (cardMatrix A.before (f (List.finRange n)))[i.val]'(by
        simp [cardMatrix, hiF]) =
        (cardMatrix B.before (g (List.finRange n)))[i.val]'(by
        simp [cardMatrix, hiG]) := by
      simp [hmat]
    have hcell := congrArg (fun row : List Bool => row[j.val]?) hrow
    simp only [cardMatrix, List.getElem_map, List.getElem?_map,
      List.getElem?_eq_getElem hjF, List.getElem?_eq_getElem hjG,
      Option.map_some, Option.some.injEq] at hcell
    simpa [eF, eG, fnF, fnG] using (decide_eq_decide.mp hcell)
  let e : Fin n ≃ Fin n := eF.symm.trans eG
  refine hne (Or.inl ⟨⟨e, ?_⟩⟩)
  intro x y
  have hxy := hrel (eF.symm x) (eF.symm y)
  simpa [e] using hxy.symm

/-- Formal upper bounds and the common inherited lower bound 8. The gaps here
are precisely where a formal exhaustive lower-bound argument would be needed. -/
theorem causal_deck_threshold_bounds :
    10 ∈ CollisionSizes 4 ∧ 12 ∈ CollisionSizes 5 ∧ ∀ k n, n ∈ CollisionSizes k → 8 ≤ n := by
  obtain ⟨a,d,_,_,_,_,ne⟩ := causal_n10_deck4_collision
  obtain ⟨_,_,a',d',_,_,_,_,ne'⟩ := causal_n12_deck5_collision
  refine ⟨⟨tenLeft,tenRight,_,_,a,d,ne⟩, ⟨twelveLeft,twelveRight,_,_,a',d',ne'⟩, ?_⟩
  rintro k n ⟨A,B,da,db,h,_,neq⟩
  exact exact_global_minimum_five_invariants_is_eight.1.2 ⟨A,B,da,db,h,neq⟩

/-- Bounds for the least sizes of combined-signature collisions (bounded causal
sets matching both the five global invariants and all induced `≤ k`-decks),
expressed as natural infima of the two nonempty sets. -/
theorem causal_minimum_deck_sizes :
    8 ≤ sInf (CollisionSizes 4) ∧ sInf (CollisionSizes 4) ≤ 10 ∧
    8 ≤ sInf (CollisionSizes 5) ∧ sInf (CollisionSizes 5) ≤ 12 := by
  obtain ⟨ten,twelve,floor⟩ := causal_deck_threshold_bounds
  exact ⟨floor 4 _ (Nat.sInf_mem ⟨10,ten⟩),Nat.sInf_le ten,
    floor 5 _ (Nat.sInf_mem ⟨12,twelve⟩),Nat.sInf_le twelve⟩

/-- Deleting the internal edge lowers conductances pointwise. Filling the edge
therefore weakly increases the combinatorial Rayleigh gap at the same order. -/
theorem missing_edge_spectral_comparison (r b : ℕ) (hr : 3 ≤ r) :
    weightedSpectralGapN (I := Fin (r+b+1)) (codeConductance (missingEdgeCode r b)) ≤
      weightedSpectralGapN (I := Fin (r+b+1)) (codeConductance (pineappleCode r b)) := by
  apply weightedSpectralGapN_mono
  · intro i j; unfold codeConductance; split <;> norm_num
  · intro i j
    by_cases h : i ≠ j ∧ (missingEdgeCode r b)[max i.val j.val]? = some true
    · have same : i ≠ j ∧ (pineappleCode r b)[max i.val j.val]? = some true :=
        ⟨h.1, ((deleted_code (b := b) (by omega : 2 ≤ r) _).mp h.2).1⟩
      simp [codeConductance,h,same]
    · unfold codeConductance
      split_ifs <;> simp_all

private def walk42 : Bool → List Bool
  | true => pineapple42
  | false => competitor42

/-- The finite gap is a price for treating the vertex count as a sufficient
statistic for this walk observable. The full all-orders maximizing conjecture is resolved in
DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof. -/
theorem order_alone_leaves_kemeny_value_open :
    ¬ ∃ readout : ℕ → Prop, ∀ c : List Bool, readout c.length ↔ 8213/190 < kemenyCode c := by
  obtain ⟨_,right,gap⟩ := kemeny_order_42_gap
  apply no_readout_of_fiber_split (x := walk42 true) (y := walk42 false)
  · decide +kernel
  · change 8213/190 < kemenyCode pineapple42
    linarith
  · change ¬ 8213/190 < kemenyCode competitor42
    rw [right]
    exact lt_irrefl _

def frontierTransfers : List ConstraintTransfer :=
  [ ConstraintTransfer.ofNames "XFER.W14OCP.INCIDENCE"
      .informationalQuantumSubstrate .r1_disposition
      ``CellularSheaf.laplacian_quadratic_form ``certificate_incidence_energy .shapes
      ["a zero incidence cost for these separating margins"]
      "Each signed coordinate is a grounded edge difference."
      "Other certificates and choices of incidence diagram." "Rational unit restrictions on the certificate star."
  , ConstraintTransfer.ofNames "XFER.W14OCP.BUDGET"
      .r4_regulatoryTarget .informationalQuantumSubstrate
      ``no_universal_escape ``certificate_budget_exclusion .prices
      ["covering every certified deficit below total demand"]
      "The integer certificate prices the thirteen coordinates separately."
      "Which coordinate bears the shortfall." "Nonnegative allocations from one finite budget."
  , ConstraintTransfer.ofNames "XFER.W14OCP.ACTION"
      .r2_causalRole .informationalQuantumSubstrate
      ``no_readout_of_fiber_split ``no_action_readout_of_five_card_count .forbids
      ["reading the five-card separator from all interval actions"]
      "Both bounded orders have the same action for every coefficient vector."
      "Additional order observables." "The two explicit ten-event orders."
  , ConstraintTransfer.ofNames "XFER.W14OCP.THRESHOLDS"
      .informationalQuantumSubstrate .r2_causalRole
      ``exact_global_minimum_five_invariants_is_eight ``causal_deck_threshold_bounds .leavesOpen
      ["a combined-signature collision below the inherited eight-event floor"]
      "The old minimum bounds both new combined-signature collision sets from below."
      "Formal certification of the sharper census exclusions." "Bounded finite strict orders matching both the five global invariants and all <= k-decks, up to time duality."
  , ConstraintTransfer.ofNames "XFER.W14OCP.CONDUCTANCE"
      .r1_disposition .r2_causalRole
      ``weightedSpectralGapN_mono ``missing_edge_spectral_comparison .shapes
      ["a smaller variational gap after filling the deleted edge"]
      "The common creation order identifies all unchanged conductances."
      "The optimum among all connected threshold codes." "Unit weights and the unnormalized combinatorial gap."
  , ConstraintTransfer.ofNames "XFER.W14OCP.WALK"
      .r2_causalRole .r1_disposition
      ``no_readout_of_fiber_split ``order_alone_leaves_kemeny_value_open .forbids
      ["a vertex-count readout of the strict walk-value threshold"]
      "Two connected 42-vertex codes straddle the same strict threshold."
      "Global optimality of the displayed pineapple." "Exact creation-code values for the two specified graphs."
  ]

/-- The four-set results include invariance of the signed frequencies and test
conditions under equality of their presentations. -/
def FourSetFrontier : Prop :=
  (type_of% @strict_multiplier_excludes_poonen_weight) ∧
  (type_of% @frankl_nonFC4_prepend_four_recurrence) ∧
  (type_of% frankl_fc_four_threshold_recurrence) ∧
  (type_of% frankl_n13_34blocks_nonFC_certified) ∧ (type_of% frankl_table_implications) ∧
  (type_of% frankl_five_certified_lower_bounds) ∧ (type_of% @strict_multiplier_gives_deficient_extension) ∧
  (type_of% frankl_34blocks_has_deficient_extension) ∧ (type_of% @prepend_four_lifts_strict_separator) ∧
  (type_of% @deficient_extension_iff_strict_separator) ∧ (type_of% @prepend_four_preserves_deficient_extension) ∧
  (type_of% fc_four_forcing_threshold) ∧ (type_of% @poonen_nonFC_iff_strict_separator) ∧
  (type_of% @frankl_poonen_obstruction_criterion) ∧
  (type_of% @frequencyRow.congr_simp) ∧ (type_of% @StableTest.congr_simp) ∧
  (type_of% @fcFour_of_lt_four) ∧ (type_of% fcFour_four)

def CausalDeckFrontier : Prop :=
  (type_of% causal_n10_deck4_collision) ∧ (type_of% causal_n12_deck5_collision) ∧
  (type_of% alternating_path_cancellation_core) ∧ (type_of% @same_deck_preserves_induced_counts) ∧
  (type_of% causal_minimum_deck_sizes) ∧ (type_of% @cardMatrix.congr_simp) ∧
  (type_of% @five_invariants_of_finite_tables) ∧ (type_of% @collisionSizes_lt_size)

def WalkFrontier : Prop :=
  (type_of% kemeny_pineapple_closed_form) ∧ (type_of% kemeny_missing_edge_closed_form) ∧
  (type_of% kemeny_one_missing_edge_strictly_dominated_by_pineapple) ∧
  (type_of% kemeny_order_42_gap) ∧ (type_of% creation_codes_realize_pineapple_and_deleted_edge)

def TransferConsequences : Prop :=
  (type_of% certificate_incidence_energy) ∧ (type_of% certificate_budget_exclusion) ∧
  (type_of% no_action_readout_of_five_card_count) ∧ (type_of% causal_deck_threshold_bounds) ∧
  (type_of% missing_edge_spectral_comparison) ∧ (type_of% order_alone_leaves_kemeny_value_open)

theorem wave14_open_combinatorics_causal_decks_and_kemeny_master :
    FourSetFrontier ∧ CausalDeckFrontier ∧ WalkFrontier ∧ TransferConsequences ∧
    ConstraintTransfer.CatalogOk "XFER.W14OCP." 6 frontierTransfers :=
  ⟨⟨@strict_multiplier_excludes_poonen_weight, @frankl_nonFC4_prepend_four_recurrence,
    frankl_fc_four_threshold_recurrence, frankl_n13_34blocks_nonFC_certified, frankl_table_implications,
    frankl_five_certified_lower_bounds,@strict_multiplier_gives_deficient_extension,
    frankl_34blocks_has_deficient_extension,@prepend_four_lifts_strict_separator,
    @deficient_extension_iff_strict_separator,@prepend_four_preserves_deficient_extension,
    fc_four_forcing_threshold, @poonen_nonFC_iff_strict_separator, @frankl_poonen_obstruction_criterion,
    @frequencyRow.congr_simp, @StableTest.congr_simp, @fcFour_of_lt_four, fcFour_four⟩,
   ⟨causal_n10_deck4_collision, causal_n12_deck5_collision, alternating_path_cancellation_core,
    @same_deck_preserves_induced_counts, causal_minimum_deck_sizes, @cardMatrix.congr_simp,
    @five_invariants_of_finite_tables, @collisionSizes_lt_size⟩,
   ⟨kemeny_pineapple_closed_form, kemeny_missing_edge_closed_form,
    kemeny_one_missing_edge_strictly_dominated_by_pineapple, kemeny_order_42_gap,
    creation_codes_realize_pineapple_and_deleted_edge⟩,
   ⟨certificate_incidence_energy, certificate_budget_exclusion, no_action_readout_of_five_card_count,
    causal_deck_threshold_bounds, missing_edge_spectral_comparison, order_alone_leaves_kemeny_value_open⟩,
   ConstraintTransfer.catalogOk_of_bool (by decide +kernel)⟩

#ddf_witness wave14_open_combinatorics_causal_decks_and_kemeny_master :
    (∃ G : Family (Fin 13), G.card = 34 ∧ FourUniform G ∧ PoonenNonFC G) ∧
    10 ∈ CollisionSizes 4 ∧ 12 ∈ CollisionSizes 5 ∧
    kemenyCode pineapple42 - kemenyCode competitor42 = 917/19665 := by
  obtain ⟨frankl,_,walk,transfers,_⟩ := wave14_open_combinatorics_causal_decks_and_kemeny_master
  obtain ⟨hc,hu,_,_,_,_,_,hn⟩ := frankl.2.2.2.1
  exact ⟨⟨blocks13,hc,hu,hn⟩,transfers.2.2.2.1.1,transfers.2.2.2.1.2.1,walk.2.2.2.1.2.2⟩


end DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.MetaphysicsAndTheology.FarkasSilhouetteEngineConleyAndPeierls.FarkasSilhouetteEngine.Elimination
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
  (chainWords_empty_above intervalAbundance_above)
open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Open Combinatorics: Causal Decks and Kemeny Constant"
  master := some ``wave14_open_combinatorics_causal_decks_and_kemeny_master
  requireMasterWitness := true
  requireMasterCoversPublic := true
  masterCoverExempt := []
  nonVacuousExempt := []
  bridgeIdPrefix := "XFER.W14OCP."
  transfers := AuditTransfer.ofList frontierTransfers
  expectedTransferCount := some 6
  requireAllFourKinds := true
  requireImportedSources := true
  requireLocalTargets := true
  requireUniqueTargets := true
  reachabilityMode := .directPruned
  auditNonVacuous := true
  auditPrivateTheorems := true
  checkAllLocalStructures := true
  extraCouplings := [
    (``failOfNoCert, ``poonen_nonFC_iff_strict_separator),
    (``denominatorPos, ``poonen_nonFC_iff_strict_separator),
    (``integralEq, ``poonen_nonFC_iff_strict_separator),
    (``chainWords_empty_above, ``five_invariants_of_finite_tables),
    (``intervalAbundance_above, ``five_invariants_of_finite_tables)]
}
