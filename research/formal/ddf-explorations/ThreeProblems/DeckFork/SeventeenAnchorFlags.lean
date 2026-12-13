import DeckFork.Observations
import DeckLocal.OverlapsDeck

/-! A signed rooted statistic which is the indicator of one ordered anchor in
a source is also such an indicator in every ordinary deck mate. Recognizing
the indicator costs two copies of its auxiliary positions. Reading a test
thereafter costs just one copy. -/

namespace DeckFork.SeventeenAnchor
open Finset DeckLocal.Overlaps
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

local instance (priority := 1100) {I : Type} {p : ℕ} : DecidableEq (I → Fin p) :=
  fun a b => Classical.propDecidable (a=b)

def Pins {M V : Type} [Fintype V] (r : Fin n → Fin n → Prop) [DecidableRel r]
    (G : Probe (M ⊕ V)) (a : M → Fin n) : Prop :=
  ∀ z, rooted r G z = if z=a then 1 else 0

private theorem nonnegative_gap (v : ℤ) : 0 ≤ v * (v-1) := by
  by_cases pos : 1 ≤ v
  · exact mul_nonneg (by omega) (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- A signed integral statistic with mass one and squared mass one is a point
indicator. Both statistics are exact deck observations. -/
theorem pin_of_mass {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℤ)
    (mass : ∑ x,f x = 1) (square : ∑ x,f x * f x = 1) :
    ∃ a, ∀ x,f x = if x=a then 1 else 0 := by
  have gap : ∑ x,f x*(f x-1) = 0 := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,square,mass,sub_self]
  have binary (x : α) : f x = 0 ∨ f x = 1 := by
    have h := (sum_eq_zero_iff_of_nonneg (fun y (_ : y ∈ univ) => nonnegative_gap (f y))).mp gap x (mem_univ _)
    simpa only [mul_eq_zero,sub_eq_zero] using h
  let S := univ.filter (fun x => f x=1)
  have card : S.card = 1 := by
    have total : ∑ x, f x = S.card := by
      calc
        _ = ∑ x, if f x=1 then (1:ℤ) else 0 := Finset.sum_congr rfl fun x _ => by
          rcases binary x with z|o <;> simp [*]
        _ = _ := by simp [S,Finset.sum_boole]
    omega
  obtain ⟨a,eq⟩ := Finset.card_eq_one.mp card
  have iff (x : α) : f x=1 ↔ x=a := by
    simpa only [S,mem_filter,mem_univ,true_and,mem_singleton] using Finset.ext_iff.mp eq x
  exact ⟨a,fun x => by
    by_cases h : x=a
    · rw [ite_eq_left h]; exact (iff x).2 h
    · rw [ite_eq_right h]; exact (binary x).resolve_right ((iff x).not.mpr h)⟩

theorem pin_transfer {M V : Type} [Fintype M] [Fintype V]
    (deck : SameDeck r s k) (hk : k ≤ n) (G : Probe (M ⊕ V)) (a : M → Fin n)
    (pin : Pins r G a) (budget : Fintype.card M + 2*Fintype.card V ≤ k) :
    ∃ b, Pins s G b := by
  unfold Pins at pin ⊢
  have observe := observes_of_sameDeck deck hk
  have one := observe _ G (by simp only [Fintype.card_sum]; omega)
  have two := observe _ (glue G G) (by simp only [Fintype.card_sum]; omega)
  rw [total_rooted,total_rooted] at one two
  simp only [rooted_glue] at two
  have mass : ∑ z,rooted r G z = 1 := by simp [pin]
  have square : ∑ z,rooted r G z * rooted r G z = 1 := by simp [pin]
  exact pin_of_mass (rooted s G) (one.symm.trans mass) (two.symm.trans square)

theorem pinned_test {M V X : Type} [Fintype M] [Fintype V] [Fintype X]
    (deck : SameDeck r s k) (hk : k ≤ n) {G : Probe (M ⊕ V)} {a b : M → Fin n}
    (ha : Pins r G a) (hb : Pins s G b) (W : Probe (M ⊕ X))
    (budget : Fintype.card M + Fintype.card V + Fintype.card X ≤ k) :
    rooted r W a = rooted s W b := by
  unfold Pins at ha hb
  have eq := observes_of_sameDeck deck hk _ (glue G W) (by simp only [Fintype.card_sum]; omega)
  rw [total_rooted,total_rooted] at eq
  simpa only [rooted_glue,ha,hb,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',mem_univ,ite_true] using eq

def copyTest {I : Type} (H : I → I → Bool) : Probe I := fun E A =>
  if (∀ i j,E i j=true ↔ i=j) ∧ A=H then 1 else 0

theorem eval_copyTest {I : Type} (H : I → I → Bool) (r : Fin n → Fin n → Prop) [DecidableRel r]
    (a : I → Fin n) : evalProbe r (copyTest H) a = if IsCopy H r a then 1 else 0 := by
  have condition : ( (∀ i j,decide (a i = a j) = true ↔ i=j) ∧ (fun i j => decide (r (a i) (a j))) = H) ↔ IsCopy H r a := by
    constructor
    · rintro ⟨f,h⟩
      exact ⟨fun {i j} eq => (f i j).1 (decide_eq_true eq),fun i j => congrFun (congrFun h i) j⟩
    · rintro ⟨f,h⟩
      exact ⟨fun i j => decide_eq_true_iff.trans f.eq_iff,funext fun i => funext (h i)⟩
  unfold evalProbe copyTest
  rw [if_congr condition rfl rfl]

def bareCopy {I : Type} (H : I → I → Bool) : Probe (I ⊕ Empty) :=
  restrictProbe Sum.inl (copyTest H)

theorem rooted_bareCopy {I : Type} (H : I → I → Bool) (r : Fin n → Fin n → Prop) [DecidableRel r]
    (a : I → Fin n) : rooted r (bareCopy H) a = if IsCopy H r a then 1 else 0 := by
  unfold rooted bareCopy
  simp only [eval_restrict]
  calc
    _ = ∑ _f : Empty → Fin n, evalProbe r (copyTest H) a :=
      Finset.sum_congr rfl fun _ _ => rfl
    _ = _ := by simp [eval_copyTest]

/-- An ordinarily unique named anchor has zero auxiliary cost. -/
theorem unique_pins {I : Type} (H : I → I → Bool) (a : I → Fin n)
    (unique : ∀ z, IsCopy H r z ↔ z=a) : Pins r (bareCopy H) a := by
  intro z
  rw [rooted_bareCopy,unique]

/-- Source checks on the copies of a template suffice. Outside those copies
the gated statistic vanishes by construction. -/
theorem pins_of_selected_copy {I V : Type} [Fintype V] (H : I → I → Bool) {a : I → Fin n}
    (ha : IsCopy H r a) (W : Probe (I ⊕ V))
    (select : ∀ z, IsCopy H r z → rooted r W z = if z=a then 1 else 0) : Pins r (gate (copyTest H) W) a := by
  intro z
  rw [rooted_gate,eval_copyTest]
  by_cases hit : IsCopy H r z
  · rw [ite_eq_left hit,one_mul,select z hit]
  · have ne : z ≠ a := fun e => hit (e ▸ ha)
    rw [ite_eq_right hit,zero_mul,ite_eq_right ne]

#print axioms pin_transfer
#print axioms pinned_test
#print axioms unique_pins
end
end DeckFork.SeventeenAnchor
