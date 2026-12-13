import DeckLocal.Transfer
import DeckLocal.HeightProfiles

/-! Detecting the entire middle fork in a bounded causal set. -/

namespace DeckFork
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

section Finite
variable {α β : Type*} [Fintype α] [Fintype β]
variable (r : α → α → Prop) [DecidableRel r]

def signature (x : α) : ℕ × ℕ := (outDeg r x, inDeg r x)

def IsMiddle (x : α) : Prop := 2 ≤ outDeg r x ∧ 2 ≤ inDeg r x

instance (x : α) : Decidable (IsMiddle r x) := by unfold IsMiddle; infer_instance

theorem middle_iff_of_signature {r : α → α → Prop} {s : β → β → Prop}
    [DecidableRel r] [DecidableRel s] {x : α} {y : β}
    (h : signature s y = signature r x) : IsMiddle s y ↔ IsMiddle r x := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [IsMiddle, signature] at h₁ h₂ ⊢
  rw [h₁, h₂]

theorem two_into {P : CausalSet α} [DecidableRel P.before] {a b x : α}
    (hab : P.before a b) (hbx : P.before b x) : 2 ≤ inDeg P.before x := by
  classical
  have ne : a ≠ b := fun e => P.irrefl b (e ▸ hab)
  have sub : {a,b} ⊆ (univ.filter fun y => P.before y x) := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, P.trans hab hbx⟩
    · exact mem_filter.mpr ⟨mem_univ _, hbx⟩
  simpa [ne, inDeg] using Finset.card_le_card sub

theorem two_out {P : CausalSet α} [DecidableRel P.before] {x a b : α}
    (hxa : P.before x a) (hab : P.before a b) : 2 ≤ outDeg P.before x := by
  classical
  have ne : a ≠ b := fun e => P.irrefl b (e ▸ hab)
  have sub : {a,b} ⊆ (univ.filter fun y => P.before x y) := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, hxa⟩
    · exact mem_filter.mpr ⟨mem_univ _, P.trans hxa hab⟩
  simpa [ne, outDeg] using Finset.card_le_card sub

theorem below_chain {P : BoundedCausalSet α} [DecidableRel P.before] {x : α}
    (h : 2 ≤ inDeg P.before x) : ∃ a, P.before P.bot a ∧ P.before a x := by
  classical
  by_contra! bad
  have sub : (univ.filter fun y => P.before y x) ⊆ {P.bot} := by
    intro y hy
    by_contra nh
    have hb : y ≠ P.bot := by simpa using nh
    exact bad y (P.bot_before y hb) (mem_filter.mp hy).2
  have hc := Finset.card_le_card sub
  simp only [card_singleton] at hc
  exact (by omega : ¬ (2 ≤ (univ.filter fun y => P.before y x).card)) h

theorem above_chain {P : BoundedCausalSet α} [DecidableRel P.before] {x : α}
    (h : 2 ≤ outDeg P.before x) : ∃ a, P.before x a ∧ P.before a P.top := by
  classical
  by_contra! bad
  have sub : (univ.filter fun y => P.before x y) ⊆ {P.top} := by
    intro y hy
    by_contra nh
    have ht : y ≠ P.top := by simpa using nh
    exact bad y (mem_filter.mp hy).2 (P.before_top y ht)
  have hc := Finset.card_le_card sub
  simp only [card_singleton] at hc
  exact (by omega : ¬ (2 ≤ (univ.filter fun y => P.before x y).card)) h

/-- The bottom and top are excluded from the extremal layers before middle
points are counted. The middle set is exactly the displayed three events. -/
structure MiddleFork (P : BoundedCausalSet α) [DecidableRel P.before] where
  stem : α
  left : α
  right : α
  leftBranch : P.before stem left
  rightBranch : P.before stem right
  apart : left ≠ right
  noLeft : ¬ P.before left right
  noRight : ¬ P.before right left
  exhaustive : ∀ x, IsMiddle P.before x ↔ x = stem ∨ x = left ∨ x = right

end Finite

/-- An indexed list may reuse witnesses. Its induced image in a mate preserves
both equality and the full directed relation. -/
theorem transferTuple {n k t : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (deck : SameDeck r s k) (hkn : k ≤ n)
    (hsize : t ≤ k) (f : Fin t → Fin n) :
    ∃ g : Fin t → Fin n, (∀ i j, s (g i) (g j) ↔ r (f i) (f j)) ∧
      (∀ i j, g i = g j ↔ f i = f j) := by
  classical
  let S := univ.image f
  have small : S.card ≤ k := (Finset.card_image_le.trans (by simpa using hsize))
  obtain ⟨e, he⟩ := DeckLocal.local_transfer deck hkn S small
  let v (i : Fin t) : S := ⟨f i, Finset.mem_image_of_mem _ (mem_univ _)⟩
  refine ⟨fun i => e (v i), fun i j => he _ _, fun i j => ?_⟩
  exact e.injective.eq_iff.trans Subtype.ext_iff

theorem middle_count {n : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before]
    (five : SameFiveInvariants P Q) (F : MiddleFork P) :
    (Finset.univ.filter fun x => IsMiddle Q.before x).card ≤ 3 := by
  classical
  obtain ⟨e, he⟩ := DeckLocal.Height.match_labels five.2.2.2.1
  have image : (univ.filter fun x => IsMiddle P.before x).map e.toEmbedding =
      univ.filter fun x => IsMiddle Q.before x := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp [middle_iff_of_signature (he x)]
  rw [← image, Finset.card_map]
  have seteq : (univ.filter fun x => IsMiddle P.before x) = {F.stem,F.left,F.right} := by
    ext x
    simp [F.exhaustive]
  rw [seteq]
  exact (Finset.card_insert_le _ _).trans (by
    have h := Finset.card_insert_le F.left {F.right}
    simp only [card_singleton] at h
    omega)

/-- Eight observed vertices suffice to recognize an entire middle fork in
an arbitrary mate, including when the two branches have equal degrees. -/
theorem recognizeMiddleFork {n k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before]
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ n) (hk : 8 ≤ k)
    (five : SameFiveInvariants P Q) (F : MiddleFork P) : Nonempty (MiddleFork Q) := by
  classical
  have ms := (F.exhaustive F.stem).2 (Or.inl rfl)
  have ml := (F.exhaustive F.left).2 (Or.inr (Or.inl rfl))
  have mr := (F.exhaustive F.right).2 (Or.inr (Or.inr rfl))
  obtain ⟨a, hba, has⟩ := below_chain ms.2
  obtain ⟨b, hlb, hbt⟩ := above_chain ml.1
  obtain ⟨c, hrc, hct⟩ := above_chain mr.1
  let f : Fin 8 → Fin n := ![P.bot,a,F.stem,F.left,F.right,b,c,P.top]
  obtain ⟨g, adj, eq⟩ := transferTuple deck hkn hk f
  have q01 := (adj 0 1).2 hba
  have q12 := (adj 1 2).2 has
  have q23 := (adj 2 3).2 F.leftBranch
  have q24 := (adj 2 4).2 F.rightBranch
  have q35 := (adj 3 5).2 hlb
  have q46 := (adj 4 6).2 hrc
  have q57 := (adj 5 7).2 hbt
  have q67 := (adj 6 7).2 hct
  have qs : IsMiddle Q.before (g 2) :=
    ⟨two_out (P := Q.toCausalSet) q23 q35, two_into (P := Q.toCausalSet) q01 q12⟩
  have ql : IsMiddle Q.before (g 3) :=
    ⟨two_out (P := Q.toCausalSet) q35 q57, two_into (P := Q.toCausalSet) q12 q23⟩
  have qr : IsMiddle Q.before (g 4) :=
    ⟨two_out (P := Q.toCausalSet) q46 q67, two_into (P := Q.toCausalSet) q12 q24⟩
  have nsl : g 2 ≠ g 3 := fun h => Q.irrefl _ (h ▸ q23)
  have nsr : g 2 ≠ g 4 := fun h => Q.irrefl _ (h ▸ q24)
  have nlr : g 3 ≠ g 4 := fun h => F.apart ((eq 3 4).1 h)
  let T : Finset (Fin n) := {g 2,g 3,g 4}
  have sub : T ⊆ (univ.filter fun x => IsMiddle Q.before x) := by
    intro x hx
    simp only [T, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [qs,ql,qr]
  have ct : T.card = 3 := by simp [T,nsl,nsr,nlr]
  have all := Finset.eq_of_subset_of_card_le sub (ct ▸ middle_count P Q five F)
  refine ⟨⟨g 2,g 3,g 4,q23,q24,nlr,fun h => F.noLeft ((adj 3 4).1 h),
    fun h => F.noRight ((adj 4 3).1 h),fun x => ?_⟩⟩
  have mem := Finset.ext_iff.mp all x
  simpa [T] using mem.symm

#print axioms recognizeMiddleFork

end DeckFork
