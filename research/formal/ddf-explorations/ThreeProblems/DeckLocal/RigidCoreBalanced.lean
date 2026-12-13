import DeckLocal.RigidCoreBalancedMath
import DeckLocal.RigidCoreSymmetry

/-! Reconstruction with arbitrary quotient symmetry when the twin-class
sizes differ by at most one. The smaller level is tagged jointly. -/

namespace DeckLocal.RigidCore

open Finset MvPolynomial
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {I : Type*} [Fintype I]

private theorem sizes_sum {n : ℕ} (f : Fin n → I) : (∑ i, fiberSize f i) = n := by
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv f)
  simpa only [Nat.card_sigma,Nat.card_fin,fiberSize] using h

private theorem levels_iso {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) {I : Type*} [Fintype I] {H : I → I → Prop}
    (free : TwinFree H) (cr cs : Fin n → I) (onto : Function.Surjective cr)
    (pr : ∀ x y, r x y ↔ H (cr x) (cr y)) (ps : ∀ x y, s x y ↔ H (cs x) (cs y))
    {a b : ℕ} (ab : a < b)
    (hw : ∀ i, fiberSize cr i = a ∨ fiberSize cr i = b)
    (hv : ∀ i, fiberSize cs i = a ∨ fiberSize cs i = b)
    (room : Fintype.card I + min (levelCount (fiberSize cr) a) (levelCount (fiberSize cr) b) ≤ k) :
    Nonempty (r ≃r s) := by
  classical
  have total : (∑ i, fiberSize cr i) = ∑ i, fiberSize cs i := (sizes_sum _).trans (sizes_sum _).symm
  have moments := placement_moments deck hkn free cr cs onto pr ps room
  obtain ⟨g,same⟩ := two_level_alignment (fun e : H ≃r H => e.toEquiv) (RelIso.refl H) (fun _ => rfl)
    ab (fiberSize cr) (fiberSize cs) hw hv total moments
  let adjusted := g.toEquiv.symm ∘ cs
  have ps' (x y : Fin n) : s x y ↔ H (adjusted x) (adjusted y) := (ps x y).trans g.symm.map_rel_iff.symm
  apply isomorphic_of_fibers cr adjusted pr ps'
  intro i
  have eq : Nat.card {x // adjusted x = i} = fiberSize cs (g i) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => g.toEquiv.symm_apply_eq)
  exact (same i).trans eq.symm


/-- If all twin-class sizes are a or a+1, the quotient and a jointly
marked copy of its rarer size level reconstruct the relation. -/
theorem balanced_reconstruct {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) {a : ℕ} (apos : 0 < a)
    (hw : ∀ i, fiberSize (classOf r) i = a ∨ fiberSize (classOf r) i = a+1)
    (small : Fintype.card (Classes r) < k)
    (room : Fintype.card (Classes r) +
      min (levelCount (fiberSize (classOf r)) a) (levelCount (fiberSize (classOf r)) (a+1)) ≤ k) :
    Nonempty (r ≃r s) := by
  classical
  obtain ⟨e⟩ := quotient_of_small deck hkn small
  let H := quotientRel r
  let cs := e.toEquiv.symm ∘ classOf s
  let w := fiberSize (classOf r)
  let v := fiberSize cs
  have pr := fun x y => (quotient_pull r x y).symm
  have ps (x y : Fin n) : s x y ↔ H (cs x) (cs y) :=
    (quotient_pull s x y).symm.trans e.symm.map_rel_iff.symm
  have prod := base_product_eq deck hkn (quotient_twinFree r) (classOf r) cs pr ps small.le
  have total : (∑ i, w i) = ∑ i, v i := (sizes_sum _).trans (sizes_sum _).symm
  have on : Function.Surjective cs := e.toEquiv.symm.surjective.comp (class_onto s)
  have positive (i : Classes r) : 0 < v i := by
    obtain ⟨x,hx⟩ := on i
    exact Nat.card_pos_iff.mpr ⟨⟨x,hx⟩,inferInstance⟩
  have hv := balanced_levels apos w v hw positive total prod
  exact levels_iso deck hkn (quotient_twinFree r) (classOf r) cs (class_onto r) pr ps (Nat.lt_succ_self a) hw hv room

private theorem level_counts {a : ℕ} (w : I → ℕ) (h : ∀ i, w i = a ∨ w i = a+1) :
    levelCount w a + levelCount w (a+1) = Fintype.card I ∧
      (∑ i, w i) = Fintype.card I * a + levelCount w (a+1) := by
  classical
  have cnt (b : ℕ) : (∑ i, if w i = b then 1 else 0) = levelCount w b := by
    simp [levelCount]
  constructor
  · calc
      _ = ∑ i, ((if w i = a then 1 else 0) + (if w i = a+1 then 1 else 0)) := by
        rw [sum_add_distrib,cnt,cnt]
      _ = ∑ _i : I, 1 := by
        apply sum_congr rfl
        intro i _
        rcases h i with hi|hi <;> simp [hi]
      _ = _ := by simp
  · calc
      _ = ∑ i, (a + if w i = a+1 then 1 else 0) := by
        apply sum_congr rfl
        intro i _
        rcases h i with hi|hi <;> simp [hi]
      _ = _ := by rw [sum_add_distrib,cnt]; simp

/-- Any balanced blowup of a d-point twin quotient is reconstructible
once the card has room for at least floor(d/2) more vertices. -/
theorem balanced_half {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) {a : ℕ} (apos : 0 < a)
    (hw : ∀ i, fiberSize (classOf r) i = a ∨ fiberSize (classOf r) i = a+1)
    (small : Fintype.card (Classes r) < k)
    (room : Fintype.card (Classes r) + Fintype.card (Classes r) / 2 ≤ k) :
    Nonempty (r ≃r s) := by
  apply balanced_reconstruct deck hkn apos hw small
  have split := (level_counts _ hw).1
  omega

/-- For n=14 or 15 the ordinary nine-deck recovers every balanced
blowup with at most seven twin classes; at n=15 eight also suffice. -/
theorem balanced_nine {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) {a : ℕ} (apos : 0 < a)
    (hw : ∀ i, fiberSize (classOf r) i = a ∨ fiberSize (classOf r) i = a+1)
    (frontier : n = 14 ∨ n = 15)
    (classes : Fintype.card (Classes r) ≤ 7 ∨ (Fintype.card (Classes r) = 8 ∧ n = 15)) :
    Nonempty (r ≃r s) := by
  have hkn : 9 ≤ n := by omega
  have small : Fintype.card (Classes r) < 9 := by omega
  by_cases few : Fintype.card (Classes r) ≤ 6
  · apply balanced_half deck hkn apos hw small
    omega
  apply balanced_reconstruct deck hkn apos hw small
  obtain ⟨cnt,total⟩ := level_counts _ hw
  rw [sizes_sum] at total
  rcases classes with seven | ⟨eight,hn⟩
  · have d : Fintype.card (Classes r) = 7 := by omega
    rw [d] at cnt total ⊢
    omega
  · rw [eight] at cnt total ⊢
    omega

private theorem two_level_partition {a b : ℕ} (ab : a ≠ b) (w : I → ℕ) (hw : ∀ i, w i = a ∨ w i = b) :
    levelCount w a + levelCount w b = Fintype.card I := by
  classical
  let A := univ.filter fun i => w i = a
  let B := univ.filter fun i => w i = b
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun i ha hb =>
    ab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  have all : A ∪ B = univ := by
    apply Finset.eq_univ_of_forall
    intro i
    rcases hw i with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_univ _,h⟩)
  calc
    _ = (A∪B).card := (Finset.card_union_of_disjoint dis).symm
    _ = _ := by rw [all,card_univ]

/-- Four extra vertices detect any two size levels. Three suffice when
the smaller level is one. The smaller of the two level sets is then tagged. -/
theorem two_size_reconstruct {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) {a b : ℕ} (ab : a < b)
    (hw : ∀ i, fiberSize (classOf r) i = a ∨ fiberSize (classOf r) i = b)
    (room : Fintype.card (Classes r) + max (if a = 1 then 3 else 4)
      (min (levelCount (fiberSize (classOf r)) a) (levelCount (fiberSize (classOf r)) b)) ≤ k) :
    Nonempty (r ≃r s) := by
  classical
  let d := Fintype.card (Classes r)
  let w := fiberSize (classOf r)
  let m := if a = 1 then 1 else 2
  have hm : 0 < m := by dsimp [m]; split <;> decide
  have budget : d + (m+2) ≤ k := by
    change d + max _ (min (levelCount w a) (levelCount w b)) ≤ k at room
    by_cases h : a = 1 <;> simp only [m,h,ite_true,ite_false] at * <;> omega
  have small : Fintype.card (Classes r) < k := by change d < k; omega
  obtain ⟨e⟩ := quotient_of_small deck hkn small
  let H := quotientRel r
  let cs := e.toEquiv.symm ∘ classOf s
  let v := fiberSize cs
  have pr := fun x y => (quotient_pull r x y).symm
  have ps (x y : Fin n) : s x y ↔ H (cs x) (cs y) :=
    (quotient_pull s x y).symm.trans e.symm.map_rel_iff.symm
  have on : Function.Surjective cs := e.toEquiv.symm.surjective.comp (class_onto s)
  have sign (i : Classes r) : 0 ≤ ((v i : ℤ)-a)^m := by
    by_cases h : a = 1
    · have pos : 0 < v i := by
        obtain ⟨x,hx⟩ := on i
        exact Nat.card_pos_iff.mpr ⟨⟨x,hx⟩,inferInstance⟩
      simp only [m,h,ite_true,pow_one,Nat.cast_one]
      omega
    · simpa only [m,ite_eq_right h] using sq_nonneg ((v i : ℤ)-a)
  have moments := placement_moments deck hkn (quotient_twinFree r) (classOf r) cs (class_onto r) pr ps budget
  have target := two_level_detection (fun g : H ≃r H => g.toEquiv) (RelIso.refl H) (fun _ => rfl)
    a b w v hw m hm sign moments
  apply levels_iso deck hkn (quotient_twinFree r) (classOf r) cs (class_onto r) pr ps ab hw target
  omega

theorem two_size_nine {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (large : 9 ≤ n) {a b : ℕ} (ab : a < b)
    (hw : ∀ i, fiberSize (classOf r) i = a ∨ fiberSize (classOf r) i = b)
    (small : Fintype.card (Classes r) ≤ 5 ∨ (a = 1 ∧ Fintype.card (Classes r) ≤ 6)) :
    Nonempty (r ≃r s) := by
  apply two_size_reconstruct deck large ab hw
  have cnt := two_level_partition ab.ne _ hw
  by_cases one : a = 1
  · subst a
    rw [ite_eq_left rfl]
    omega
  · rw [ite_eq_right one]
    omega

#print axioms two_size_reconstruct
#print axioms two_size_nine

#print axioms balanced_half
#print axioms balanced_nine

#print axioms balanced_reconstruct

end DeckLocal.RigidCore
