import DeckLocal.IdealTwinData

/-! A marked upper endpoint separates the two ambiguous columns whenever
one of their two degree coordinates differs. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def upperDegree {α : Type*} [Fintype α] (r : α → α → Prop) [DecidableRel r] (b : Bool) (y : α) : ℕ :=
  if b then outDeg r y else inDeg r y

def upperProbe {α : Type*} [Fintype α] (r : α → α → Prop) [DecidableRel r]
    (b : Bool) (i : ℕ) : ℤ := ∑ y, (downPower r i y : ℤ)*upperDegree r b y

private def lowerFactor : CoreBound.Affine := ⟨0,0,1,0,0⟩
private def upperFactor (b : Bool) : CoreBound.Affine := if b then ⟨0,0,0,1,0⟩ else ⟨0,0,0,0,1⟩
private def factors (b : Bool) (i : ℕ) := (List.replicate i lowerFactor)++[upperFactor b]

private theorem probe_as_weight {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (b : Bool) (i : ℕ) :
    upperProbe r b i=CoreBound.pairing r (CoreBound.weight (factors b i)) := by
  unfold upperProbe downPower CoreBound.pairing
  simp only [Nat.cast_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases e : r x y <;> cases b <;>
    simp [e,CoreBound.weight,factors,lowerFactor,upperFactor,CoreBound.Affine.eval,
      CoreBound.color,upperDegree]

theorem upperProbe_deck {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (d : SameDeck r s k) (hkn : k≤n) (hn : 0<n) (b : Bool) (i : ℕ) (budget : i+3≤k) :
    upperProbe r b i = upperProbe s b i := by
  rw [probe_as_weight,probe_as_weight]
  apply CoreBound.pairing_list hn (factors b i) (k:=k)
  · simpa [factors,Nat.add_assoc] using budget
  · exact fun j hj => DeckLocal.sameDeck_down d hkn hj

theorem upperProbe_congr {α β : Type*} [Fintype α] [Fintype β]
    {r : α → α → Prop} {s : β → β → Prop} [DecidableRel r] [DecidableRel s]
    (e : r ≃r s) (b : Bool) (i : ℕ) : upperProbe r b i=upperProbe s b i := by
  apply Fintype.sum_equiv e.toEquiv
  intro x
  change (downPower r i x : ℤ)*upperDegree r b x=(downPower s i (e x):ℤ)*upperDegree s b (e x)
  rw [downPower_congr e]
  cases b <;> simp [upperDegree,← outDeg_congr e x,← inDeg_congr e x]

theorem TwoColumns.matched_power {α : Type} [Fintype α] {r s : α → α → Prop}
    [DecidableRel r] [DecidableRel s] {c d : α} (h : TwoColumns r s c d)
    (b : Bool) (i : ℕ) (ne : upperDegree r b c ≠ upperDegree r b d)
    (same : upperProbe r b i = upperProbe s b i) :
    powers (lost r s c) (inDeg r) i = powers (lost s r c) (inDeg r) i := by
  have matched (z : α) : upperDegree r b z=upperDegree s b z := by
    cases b <;> simp [upperDegree,h.outgoing z,h.incoming z]
  have eqn := two_terms c d h.distinct _ _ same (fun z zc zd => by
    rw [h.down_away i zc zd,matched z])
  change (downPower r i c : ℤ)*upperDegree r b c+(downPower r i d : ℤ)*upperDegree r b d =
    (downPower s i c : ℤ)*upperDegree s b c+(downPower s i d : ℤ)*upperDegree s b d at eqn
  obtain ⟨ri,di,si,ti⟩ := h.down_parts i
  rw [← matched c,← matched d,ri,di,si,ti] at eqn
  have nz : (upperDegree r b c : ℤ) - upperDegree r b d ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast ne)
  have z : (powers (lost r s c) (inDeg r) i - powers (lost s r c) (inDeg r) i) *
      ((upperDegree r b c : ℤ)-upperDegree r b d) = 0 := by linear_combination eqn
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right nz)

#print axioms upperProbe_deck
#print axioms TwoColumns.matched_power

end DeckLocal.Ideal

