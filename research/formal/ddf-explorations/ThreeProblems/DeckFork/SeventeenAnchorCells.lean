import DeckFork.SeventeenAnchorFlags
import DeckLocal.PrimeTags
import DeckLocal.ComponentsCancel

/-! At a pinned anchor one can read the full induced order of every small
signature cell, as well as all cross-cell comparison rules. -/

namespace DeckFork.SeventeenAnchor
open Finset DeckLocal.Overlaps
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

abbrev BoolProbe (I : Type) := (I → I → Bool) → (I → I → Bool) → Bool

def indicator {I : Type} (V : BoolProbe I) : Probe I := fun E A => if V E A then 1 else 0

def observed {I : Type} (r : Fin n → Fin n → Prop) [DecidableRel r] (W : BoolProbe I) (f : I → Fin n) : Bool :=
  W (fun i j => decide (f i=f j)) (fun i j => decide (r (f i) (f j)))

theorem occurs_iff {M X : Type} [Fintype X] (r : Fin n → Fin n → Prop) [DecidableRel r]
    (W : BoolProbe (M ⊕ X)) (a : M → Fin n) :
    0 < rooted r (indicator W) a ↔ ∃ f : X → Fin n, observed r W (Sum.elim a f) = true := by
  unfold rooted
  change 0 < ∑ f : X → Fin n, (if observed r W (Sum.elim a f) then (1:ℤ) else 0) ↔ _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have pos : (0:ℤ) < (univ.filter (fun f : X → Fin n => observed r W (Sum.elim a f) = true)).card ↔
      0 < (univ.filter (fun f : X → Fin n => observed r W (Sum.elim a f) = true)).card := by omega
  rw [pos,card_pos]
  simp only [Finset.Nonempty,mem_filter,mem_univ,true_and]

theorem pinned_occurrence {M V X : Type} [Fintype M] [Fintype V] [Fintype X]
    (deck : SameDeck r s k) (hk : k≤n) {G : Probe (M ⊕ V)} {a b : M → Fin n}
    (ha : Pins r G a) (hb : Pins s G b) (W : BoolProbe (M ⊕ X))
    (budget : Fintype.card M + Fintype.card V + Fintype.card X ≤ k) :
    (∃ f : X → Fin n, observed r W (Sum.elim a f)=true) ↔
      ∃ f : X → Fin n, observed s W (Sum.elim b f)=true := by
  rw [← occurs_iff,← occurs_iff,pinned_test deck hk ha hb (indicator W) budget]

def readTag {M J : Type} (root : M → J) (v : J) (E A : J → J → Bool) : Tag M :=
  fun i => (E (root i) v,A (root i) v,A v (root i))

def populationTest {M : Type} (t : Tag M) : Probe (M ⊕ Fin 1) := fun E A =>
  if readTag Sum.inl (Sum.inr 0) E A = t then 1 else 0

theorem populationTest_value {M : Type} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (a : M → Fin n) (t : Tag M) : rooted r (populationTest t) a = (population r a t : ℤ) := by
  let _ : DecidableEq (Fin 1) := fun x y => Classical.propDecidable (x=y)
  unfold rooted
  calc
    _ = ∑ x : Fin n,if signature r a x=t then (1:ℤ) else 0 := by
      apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _
      intro f
      rfl
    _ = _ := by rw [← sum_filter]; simp [population]

theorem pinned_populations {M V : Type} [Fintype M] [Fintype V] (deck : SameDeck r s k) (hk : k≤n)
    {G : Probe (M ⊕ V)} {a b : M → Fin n} (ha : Pins r G a) (hb : Pins s G b)
    (budget : Fintype.card M + Fintype.card V + 1 ≤ k) (t : Tag M) :
    population r a t=population s b t := by
  have h := pinned_test deck hk ha hb (populationTest t) (by simpa using budget)
  rw [populationTest_value,populationTest_value] at h
  exact_mod_cast h

def crossTest {M : Type} (T : Tag M → Tag M → Bool) : BoolProbe (M ⊕ Fin 2) := fun E A =>
  let p := readTag Sum.inl (Sum.inr 0) E A
  let q := readTag Sum.inl (Sum.inr 1) E A
  decide (p ≠ q ∧ A (Sum.inr 0) (Sum.inr 1) ≠ T p q)

def CrossRule {M : Type} (r : Fin n → Fin n → Prop) [DecidableRel r] (a : M → Fin n)
    (T : Tag M → Tag M → Bool) := ∀ x y,signature r a x ≠ signature r a y →
      decide (r x y) = T (signature r a x) (signature r a y)

theorem crossTest_iff {M : Type} (r : Fin n → Fin n → Prop) [DecidableRel r] (a : M → Fin n)
    (T : Tag M → Tag M → Bool) : (∃ f : Fin 2 → Fin n, observed r (crossTest T) (Sum.elim a f)=true) ↔
      ¬CrossRule r a T := by
  constructor
  · rintro ⟨f,h⟩ rule
    have read : signature r a (f 0) ≠ signature r a (f 1) ∧
        decide (r (f 0) (f 1)) ≠ T (signature r a (f 0)) (signature r a (f 1)) := of_decide_eq_true h
    exact read.2 (rule _ _ read.1)
  · intro missing
    obtain ⟨x,y,neq,bad⟩ : ∃ x y, signature r a x ≠ signature r a y ∧
        decide (r x y) ≠ T (signature r a x) (signature r a y) := by
      by_contra! good
      exact missing fun x y neq => good x y neq
    exact ⟨![x,y],decide_eq_true (show signature r a x ≠ signature r a y ∧
      decide (r x y) ≠ T (signature r a x) (signature r a y) from ⟨neq,bad⟩)⟩

theorem pinned_cross {M V : Type} [Fintype M] [Fintype V] (deck : SameDeck r s k) (hk : k≤n)
    {G : Probe (M ⊕ V)} {a b : M → Fin n} (ha : Pins r G a) (hb : Pins s G b)
    (budget : Fintype.card M + Fintype.card V + 2 ≤ k) {T : Tag M → Tag M → Bool}
    (old : CrossRule r a T) : CrossRule s b T := by
  have eq := pinned_occurrence deck hk ha hb (crossTest T) (by simpa using budget)
  exact not_not.mp fun bad => ((crossTest_iff r a T).1 (eq.mpr ((crossTest_iff s b T).2 bad))) old

abbrev Cell {M : Type} (r : Fin n → Fin n → Prop) [DecidableRel r] (a : M → Fin n) (t : Tag M) :=
  {x : Fin n // signature r a x=t}

abbrev cellRel {M : Type} (r : Fin n → Fin n → Prop) [DecidableRel r] (a : M → Fin n) (t : Tag M)
    (x y : Cell r a t) : Prop := r x.val y.val

def typedTest {M X : Type} (t : Tag M) (p : X → X → Prop) : BoolProbe (M ⊕ X) := fun E A =>
  decide ((∀ i j,E (Sum.inr i) (Sum.inr j)=true ↔ i=j) ∧
    (∀ i j,A (Sum.inr i) (Sum.inr j)=true ↔ p i j) ∧
    ∀ i,readTag Sum.inl (Sum.inr i) E A = t)

theorem typedTest_iff {M X : Type} (r : Fin n → Fin n → Prop) [DecidableRel r] (a : M → Fin n)
    (t : Tag M) (p : X → X → Prop) :
    (∃ f : X → Fin n, observed r (typedTest t p) (Sum.elim a f)=true) ↔ Nonempty (p ↪r cellRel r a t) := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨inj,rel,tag⟩ : (∀ i j,decide (f i=f j)=true ↔ i=j) ∧
      (∀ i j,decide (r (f i) (f j))=true ↔ p i j) ∧ ∀ i,signature r a (f i)=t := of_decide_eq_true h
    exact ⟨{ toFun := fun i => ⟨f i,tag i⟩
             inj' := fun {i j} eq => (inj i j).mp (decide_eq_true (congrArg Subtype.val eq))
             map_rel_iff' := fun {i j} => decide_eq_true_iff.symm.trans (rel i j) }⟩
  · rintro ⟨e⟩
    refine ⟨fun i => (e i).val,decide_eq_true ?_⟩
    exact ⟨fun i j => decide_eq_true_iff.trans (Subtype.val_injective.comp e.injective).eq_iff,
      fun i j => decide_eq_true_iff.trans e.map_rel_iff,fun i => (e i).property⟩

theorem pinned_small_cell {M V : Type} [Fintype M] [Fintype V] (deck : SameDeck r s k) (hk : k≤n)
    {G : Probe (M ⊕ V)} {a b : M → Fin n} (ha : Pins r G a) (hb : Pins s G b) (t : Tag M)
    (hist : population r a t = population s b t)
    (budget : Fintype.card M + Fintype.card V + population r a t ≤ k) :
    Nonempty (cellRel r a t ≃r cellRel s b t) := by
  have size (q : Fin n → Fin n → Prop) [DecidableRel q] (z : M → Fin n) :
      Fintype.card (Cell q z t) = population q z t := by
    rw [Fintype.card_subtype,population]
    congr 1
    ext x
    simp
  have eq := pinned_occurrence deck hk ha hb (typedTest t (cellRel r a t)) (by rw [size]; exact budget)
  rw [typedTest_iff,typedTest_iff] at eq
  obtain ⟨e⟩ := eq.mp ⟨RelEmbedding.refl _⟩
  have count := (size r a).trans (hist.trans (size s b).symm)
  exact ⟨RelIso.ofSurjective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective,count⟩).2⟩

#print axioms pinned_cross
#print axioms pinned_small_cell
end
end DeckFork.SeventeenAnchor
