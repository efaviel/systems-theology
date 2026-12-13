import DeckLocal.RigidCoreSubanchor

/-! Recovering the full relation when the recognized internal anchor omits
exactly one ambient twin class. -/

namespace DeckLocal.RigidCore

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {I : Type*} [Fintype I]

def oldClass : I ↪ Option I := ⟨some,Option.some_injective I⟩

private theorem total_fibers {A : Type*} [Fintype A] {n : ℕ} (f : Fin n → A) :
    (∑ i, fiberSize f i) = n := by
  simpa only [Nat.card_sigma,Nat.card_fin,fiberSize] using Nat.card_congr (Equiv.sigmaFiberEquiv f)

/-- A single omitted class costs no extra mark. Its multiplicity is fixed
by the total after matching the internal anchor weights. -/
theorem one_outside_reconstruct {n k : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (deck : SameDeck r s k) (hkn : k ≤ n)
    {H : I → I → Prop} {K : Option I → Option I → Prop} (freeH : TwinFree H) (freeK : TwinFree K)
    (anchor : InternalAnchor H K oldClass)
    (extend : ∀ g : H ≃r H, ∃ f : K ≃r K, f none = none ∧ ∀ i, f (some i) = some (g i))
    (cr : Fin n → Option I) (onto : Function.Surjective cr) (pr : ∀ x y, r x y ↔ K (cr x) (cr y))
    {b : ℕ} (small : Fintype.card (Option I) < k) (budget : Fintype.card I+b ≤ k)
    (separates : ∀ w v : I → ℕ, HasMoments (fun (g : H ≃r H) i => g i) w v b →
      ∃ g : H ≃r H, ∀ i, w i = v (g i)) : Nonempty (r ≃r s) := by
  classical
  let e := quotient_model freeK cr onto pr
  obtain ⟨f⟩ := quotient_of_small deck hkn (by rw [Fintype.card_congr e.toEquiv]; exact small)
  let cs := e.toEquiv ∘ f.toEquiv.symm ∘ classOf s
  have ps (x y : Fin n) : s x y ↔ K (cs x) (cs y) :=
    ((quotient_pull s x y).symm.trans f.symm.map_rel_iff.symm).trans e.map_rel_iff.symm
  have moments := internal_anchor_moments deck hkn anchor freeH cr cs onto pr ps budget
  obtain ⟨g,same⟩ := separates _ _ moments
  obtain ⟨a,newpt,old⟩ := extend g
  have sums : (∑ i : I, fiberSize cr (some i)) = ∑ i : I, fiberSize cs (some i) := by
    calc
      _ = ∑ i : I, fiberSize cs (some (g i)) := sum_congr rfl (fun i _ => same i)
      _ = _ := Equiv.sum_comp g.toEquiv (fun i => fiberSize cs (some i))
  have total := (total_fibers cr).trans (total_fibers cs).symm
  rw [Fintype.sum_option,Fintype.sum_option,sums] at total
  have align (j : Option I) : fiberSize cr j = fiberSize cs (a j) := by
    cases j with
    | none => rw [newpt]; omega
    | some i => rw [old]; exact same i
  let adjust := a.toEquiv.symm ∘ cs
  have ps' (x y : Fin n) : s x y ↔ K (adjust x) (adjust y) := (ps x y).trans a.symm.map_rel_iff.symm
  apply isomorphic_of_fibers cr adjust pr ps'
  intro i
  have eq : Nat.card {x // adjust x = i} = fiberSize cs (a i) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => a.toEquiv.symm_apply_eq)
  exact (align i).trans eq.symm

#print axioms one_outside_reconstruct

end DeckLocal.RigidCore

