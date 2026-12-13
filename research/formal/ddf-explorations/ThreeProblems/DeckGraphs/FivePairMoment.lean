import DeckGraphs.EdgeMoments

/-!
# Cubic counts on ordered pairs

For fixed endpoints the local weight on the third vertex is arbitrary.
Expanding its cube gives an ordered five-tuple. Summing over the three
independent remaining coordinates recovers the cube.
-/

namespace DeckGraphs

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n : ℕ}

abbrev PairFactor := Bool → Bool → ℕ
abbrev ThirdFactor := Bool → Bool → Bool → Bool → ℕ

def pairCubic (α : PairFactor) (H : ThirdFactor)
    (r : Fin n → Fin n → Prop) [DecidableRel r] : ℕ :=
  ∑ i, ∑ j, α (decide (r i j)) (decide (r j i)) *
    (∑ z, H (decide (r i z)) (decide (r z i)) (decide (r j z)) (decide (r z j)))^3

private def pattern (α : PairFactor) (H : ThirdFactor) (A : Fin 5 → Fin 5 → Bool) : ℕ :=
  let weight := fun z => H (A 0 z) (A z 0) (A 1 z) (A z 1)
  α (A 0 1) (A 1 0) * weight 2 * weight 3 * weight 4

private def coords (X : Type*) : (Fin 5 → X) ≃ X × X × X × X × X where
  toFun f := (f 0, f 1, f 2, f 3, f 4)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _⟩; rfl

private theorem cubic_eq (α : PairFactor) (H : ThirdFactor)
    (r : Fin n → Fin n → Prop) [DecidableRel r] :
    (∑ x : Fin 5 → Fin n, pattern α H (fun i j => decide (r (x i) (x j)))) = pairCubic α H r := by
  let t (i j z : Fin n) := H (decide (r i z)) (decide (r z i)) (decide (r j z)) (decide (r z j))
  let term (p : Fin n × Fin n × Fin n × Fin n × Fin n) :=
    α (decide (r p.1 p.2.1)) (decide (r p.2.1 p.1)) * t p.1 p.2.1 p.2.2.1 *
      t p.1 p.2.1 p.2.2.2.1 * t p.1 p.2.1 p.2.2.2.2
  calc
    _ = ∑ p, term p := Fintype.sum_equiv (coords (Fin n)) _ _ (fun _ => rfl)
    _ = _ := by
      simp only [Fintype.sum_prod_type, term, pairCubic]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      let coeff := α (decide (r i j)) (decide (r j i))
      change (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, coeff * t i j u * t i j v * t i j w) =
        coeff * (∑ z, t i j z)^3
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring

theorem pairCubic_of_sameDeck (α : PairFactor) (H : ThirdFactor)
    {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (h : ∀ j ≤ 5, SameDeck r s j) : pairCubic α H r = pairCubic α H s :=
  (cubic_eq α H r).symm.trans ((tupleWeight_of_sameDeck (pattern α H) h).trans (cubic_eq α H s))

theorem pairCubic_of_iso (α : PairFactor) (H : ThirdFactor)
    {m : ℕ} {r : Fin n → Fin n → Prop} {s : Fin m → Fin m → Prop}
    [DecidableRel r] [DecidableRel s] (e : r ≃r s) : pairCubic α H r = pairCubic α H s := by
  rw [← cubic_eq, ← cubic_eq]
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin 5)) e.toEquiv)
  intro x
  congr 1
  funext i j
  exact decide_eq_decide.mpr e.map_rel_iff.symm

/-- For the ordered pair i,j, the arguments describe iz, zi, jz, zj. -/
def pairEntry (a b c d : Bool) : ℕ :=
  a.toNat + 2*b.toNat + c.toNat + 2*d.toNat +
    3*(a && c).toNat + 5*(b && d).toNat + 7*((a && d).toNat + (b && c).toNat)

/-- Full ordered pair sum, including the diagonal. -/
def pairMoment (r : Fin n → Fin n → Prop) [DecidableRel r] : ℕ :=
  pairCubic (fun _ _ => 1) pairEntry r

theorem pairMoment_of_sameDeck {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (h : ∀ j ≤ 5, SameDeck r s j) : pairMoment r = pairMoment s :=
  pairCubic_of_sameDeck _ _ h

theorem pairMoment_of_iso {m : ℕ} {r : Fin n → Fin n → Prop} {s : Fin m → Fin m → Prop}
    [DecidableRel r] [DecidableRel s] (e : r ≃r s) : pairMoment r = pairMoment s :=
  pairCubic_of_iso _ _ e

end DeckGraphs
