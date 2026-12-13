import FourSets.Separation

namespace FourSets.Generators
open scoped BigOperators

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

open FourSets.Separation.FarkasSilhouetteEngine.Elimination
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

end FourSets.Generators
