import DeckFork.Alignment
import DeckLocal.CardCount

/-! # Marked tuple tests and products sharing a chosen root -/

namespace DeckFork

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical BigOperators
noncomputable section

abbrev Probe (I : Type*) := (I → I → Bool) → (I → I → Bool) → ℤ

/-- A signed test can inspect all equalities and directed comparisons of its entries. -/
def evalProbe {n : ℕ} {I : Type*} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (P : Probe I) (x : I → Fin n) : ℤ :=
  P (fun i j => decide (x i=x j)) (fun i j => decide (r (x i) (x j)))

def total {n : ℕ} {I : Type*} [Fintype I] (r : Fin n → Fin n → Prop) [DecidableRel r]
    (P : Probe I) : ℤ := ∑ x, evalProbe r P x

/-- Read a test on a specified list of coordinates of a larger test. -/
def restrictProbe {I J : Type*} (f : I → J) (P : Probe I) : Probe J :=
  fun E A => P (fun i j => E (f i) (f j)) (fun i j => A (f i) (f j))

theorem eval_restrict {n : ℕ} {I J : Type*} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (f : I → J) (P : Probe I) (x : J → Fin n) :
    evalProbe r (restrictProbe f P) x = evalProbe r P (x ∘ f) := rfl

def rooted {n : ℕ} {M X : Type*} [Fintype X] (r : Fin n → Fin n → Prop) [DecidableRel r]
    (P : Probe (M ⊕ X)) (z : M → Fin n) : ℤ := ∑ x, evalProbe r P (Sum.elim z x)

private theorem sum_disjoint {n : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    (F : (X ⊕ Y → Fin n) → ℤ) :
    ∑ z, F z = ∑ x : X → Fin n, ∑ y : Y → Fin n, F (Sum.elim x y) := by
  calc
    _ = ∑ p : (X → Fin n) × (Y → Fin n), F (Sum.elim p.1 p.2) :=
      ((Equiv.sumArrowEquivProdArrow X Y (Fin n)).symm.sum_comp F).symm
    _ = _ := Fintype.sum_prod_type _

theorem total_rooted {n : ℕ} {M X : Type*} [Fintype M] [Fintype X]
    (r : Fin n → Fin n → Prop) [DecidableRel r] (P : Probe (M ⊕ X)) :
    total r P = ∑ z, rooted r P z := by
  unfold total rooted
  convert! sum_disjoint (X := M) (Y := X) (evalProbe r P) using 2; ext; simp

/-- The two tests share all marked entries. Their other entries may coincide. -/
def glue {M X Y : Type*} (P : Probe (M ⊕ X)) (Q : Probe (M ⊕ Y)) : Probe (M ⊕ (X ⊕ Y)) :=
  fun E A => restrictProbe (Sum.map id Sum.inl) P E A * restrictProbe (Sum.map id Sum.inr) Q E A

private theorem glue_entries {n : ℕ} {M X Y : Type*} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (P : Probe (M ⊕ X)) (Q : Probe (M ⊕ Y)) (z : M → Fin n) (x : X → Fin n) (y : Y → Fin n) :
    evalProbe r (glue P Q) (Sum.elim z (Sum.elim x y)) =
      evalProbe r P (Sum.elim z x) * evalProbe r Q (Sum.elim z y) := by
  have hX : Sum.elim z (Sum.elim x y) ∘ Sum.map id Sum.inl = Sum.elim z x := by
    funext i; cases i <;> rfl
  have hY : Sum.elim z (Sum.elim x y) ∘ Sum.map id Sum.inr = Sum.elim z y := by
    funext i; cases i <;> rfl
  change evalProbe r P (Sum.elim z (Sum.elim x y) ∘ Sum.map id Sum.inl) *
    evalProbe r Q (Sum.elim z (Sum.elim x y) ∘ Sum.map id Sum.inr) = _
  rw [hX,hY]

theorem rooted_glue {n : ℕ} {M X Y : Type*} [Fintype X] [Fintype Y]
    (r : Fin n → Fin n → Prop) [DecidableRel r] (P : Probe (M ⊕ X)) (Q : Probe (M ⊕ Y))
    (z : M → Fin n) : rooted r (glue P Q) z = rooted r P z * rooted r Q z := by
  unfold rooted
  calc
    _ = ∑ x : X → Fin n, ∑ y : Y → Fin n,
        evalProbe r (glue P Q) (Sum.elim z (Sum.elim x y)) := by
      convert! sum_disjoint (X := X) (Y := Y) (fun v => evalProbe r (glue P Q) (Sum.elim z v)) using 2; ext; simp
    _ = _ := by simp only [glue_entries,←Finset.mul_sum,←Finset.sum_mul]

/-- Read a marked test at selected entries of a larger marked tuple. -/
def focus {M N X : Type*} (f : M → N) (P : Probe (M ⊕ X)) : Probe (N ⊕ X) :=
  restrictProbe (Sum.map f id) P

theorem rooted_focus {n : ℕ} {M N X : Type*} [Fintype X]
    (r : Fin n → Fin n → Prop) [DecidableRel r] (f : M → N) (P : Probe (M ⊕ X))
    (z : N → Fin n) : rooted r (focus f P) z = rooted r P (z ∘ f) := by
  apply Finset.sum_congr rfl
  intro x _
  rw [focus,eval_restrict]
  congr 1
  funext i; cases i <;> rfl

/-- A multiplier that tests only the common marked tuple. -/
def gate {M X : Type*} (G : Probe M) (P : Probe (M ⊕ X)) : Probe (M ⊕ X) :=
  fun E A => restrictProbe Sum.inl G E A * P E A

theorem rooted_gate {n : ℕ} {M X : Type*} [Fintype X] (r : Fin n → Fin n → Prop)
    [DecidableRel r] (G : Probe M) (P : Probe (M ⊕ X)) (z : M → Fin n) :
    rooted r (gate G P) z = evalProbe r G z * rooted r P z := by
  unfold rooted
  rw [Finset.mul_sum]
  rfl

theorem rooted_reindex {n : ℕ} {M X Y : Type*} [Fintype X] [Fintype Y]
    (r : Fin n → Fin n → Prop) [DecidableRel r] (e : X ≃ Y) (P : Probe (M ⊕ X))
    (z : M → Fin n) : rooted r (restrictProbe (Sum.map id e) P) z = rooted r P z := by
  unfold rooted
  apply Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Fin n)))
  intro y
  rw [eval_restrict]
  congr 1
  funext i; cases i <;> rfl

abbrev RootProbe (d : ℕ) := Probe (Unit ⊕ Fin d)

def atRoot {n d : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (P : RootProbe d) (x : Fin n) : ℤ := rooted r P (fun _ => x)

def mulProbe {d e : ℕ} (P : RootProbe d) (Q : RootProbe e) : RootProbe (d+e) :=
  restrictProbe (Sum.map id finSumFinEquiv) (glue P Q)

@[simp] theorem atRoot_mulProbe {n d e : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (P : RootProbe d) (Q : RootProbe e) (x : Fin n) :
    atRoot r (mulProbe P Q) x = atRoot r P x * atRoot r Q x :=
  (rooted_reindex r finSumFinEquiv (glue P Q) _).trans (rooted_glue r P Q _)

private theorem sum_unit {n : ℕ} (f : (Unit → Fin n) → ℤ) :
    ∑ z, f z = ∑ i, f (fun _ => i) := by
  let e : (Unit → Fin n) ≃ Fin n := ⟨fun f => f (),fun i _ => i,by intro g; ext u; cases u; rfl,by intro i; rfl⟩
  exact (e.symm.sum_comp f).symm

theorem total_one_root {n d : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (P : RootProbe d) : total r P = ∑ x, atRoot r P x :=
  by
  rw [total_rooted]
  unfold atRoot
  convert! sum_unit (rooted r P) using 2; ext; simp

def edgeProbe {d e : ℕ} (P : RootProbe d) (Q : RootProbe e) :
    Probe ((Unit ⊕ Unit) ⊕ (Fin d ⊕ Fin e)) :=
  gate (fun _ A => if A (Sum.inl ()) (Sum.inr ()) then 1 else 0)
    (glue (focus Sum.inl P) (focus Sum.inr Q))

theorem total_edgeProbe {n d e : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (P : RootProbe d) (Q : RootProbe e) :
    total r (edgeProbe P Q) =
      ∑ x, ∑ y, if r x y then atRoot r P x * atRoot r Q y else 0 := by
  rw [edgeProbe,total_rooted]
  simp only [rooted_gate,rooted_glue,rooted_focus]
  let F := fun z : Unit ⊕ Unit → Fin n =>
    evalProbe r (fun _ A => if A (Sum.inl ()) (Sum.inr ()) then 1 else 0) z *
      (rooted r P (z ∘ Sum.inl) * rooted r Q (z ∘ Sum.inr))
  trans ∑ z, F z
  · congr 1; ext; simp
  have step : (∑ z, F z) = ∑ x : Unit → Fin n, ∑ y : Unit → Fin n, F (Sum.elim x y) := by
    convert! sum_disjoint (X := Unit) (Y := Unit) F using 2
    all_goals try (ext; simp)
    congr 1; ext; simp
  rw [step,sum_unit (fun x => ∑ y, F (Sum.elim x y))]
  apply Finset.sum_congr rfl
  intro x _
  rw [sum_unit (fun y => F (Sum.elim (fun _ => x) y))]
  apply Finset.sum_congr rfl
  intro y _
  change (if decide (r x y) then (1:ℤ) else 0) * (atRoot r P x * atRoot r Q y) = _
  by_cases h : r x y <;> simp [h]


/-- A natural-valued observation of all tuple matrices determines every signed observation. -/
theorem signed_of_nat {n : ℕ} {I : Type*} [Fintype I]
    (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (h : ∀ W : (I → I → Bool) → (I → I → Bool) → ℕ,
      (∑ f : I → Fin n, W (fun i j => decide (f i = f j))
        (fun i j => decide (r (f i) (f j)))) =
      ∑ f : I → Fin n, W (fun i j => decide (f i = f j))
        (fun i j => decide (s (f i) (f j)))) (P : Probe I) : total r P = total s P := by
  have split (F : (I → Fin n) → ℤ) :
      (∑ f, F f) = ((∑ f, (F f).toNat : ℕ) : ℤ) - ((∑ f, (-(F f)).toNat : ℕ) : ℤ) := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => (F f).toNat_sub_toNat_neg.symm
  unfold total
  rw [split (evalProbe r P),split (evalProbe s P)]
  have pos := h (fun E A => (P E A).toNat)
  have neg := h (fun E A => (-(P E A)).toNat)
  change (∑ f, (evalProbe r P f).toNat) = ∑ f, (evalProbe s P f).toNat at pos
  change (∑ f, (-(evalProbe r P f)).toNat) = ∑ f, (-(evalProbe s P f)).toNat at neg
  rw [pos,neg]

section Observed
variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

/-- All signed tests below the tuple budget have the same totals. -/
def Observes (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s] (k : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (P : Probe I), Fintype.card I ≤ k → total r P = total s P

theorem rootTotal_of_observes (h : Observes r s k) {d : ℕ}
    (P : RootProbe d) (budget : 1+d ≤ k) :
    (∑ x, atRoot r P x) = ∑ x, atRoot s P x :=
  (total_one_root r P).symm.trans ((h _ P (by simpa using budget)).trans (total_one_root s P))

theorem edgePair_of_observes (h : Observes r s k) {d e : ℕ}
    (P : RootProbe d) (Q : RootProbe e) (budget : 2+d+e ≤ k) :
    (∑ x, ∑ y, if r x y then atRoot r P x * atRoot r Q y else 0) =
      ∑ x, ∑ y, if s x y then atRoot s P x * atRoot s Q y else 0 := by
  apply (total_edgeProbe r P Q).symm.trans
  apply Eq.trans _ (total_edgeProbe s P Q)
  exact h _ (edgeProbe P Q) (by simpa [Nat.add_assoc] using budget)


/-- An ordinary deck at one size suffices, also for signed and repeated-entry tests. -/
theorem observes_of_sameDeck (h : SameDeck r s k) (hkn : k ≤ n) : Observes r s k := by
  intro I _ P budget
  exact signed_of_nat r s (fun W => DeckLocal.allMapWeight_eq h hkn W budget) P

theorem rootTotal_eq (h : SameDeck r s k) (hkn : k ≤ n) {d : ℕ}
    (P : RootProbe d) (budget : 1+d ≤ k) :
    (∑ x, atRoot r P x) = ∑ x, atRoot s P x :=
  rootTotal_of_observes (observes_of_sameDeck h hkn) P budget

theorem sameRootPair_eq (h : SameDeck r s k) (hkn : k ≤ n) {d e : ℕ}
    (P : RootProbe d) (Q : RootProbe e) (budget : 1+d+e ≤ k) :
    (∑ x, atRoot r P x * atRoot r Q x) = ∑ x, atRoot s P x * atRoot s Q x := by
  simpa only [atRoot_mulProbe] using rootTotal_eq h hkn (mulProbe P Q) (by omega)

theorem sameRootTriple_eq (h : SameDeck r s k) (hkn : k ≤ n) {d e f : ℕ}
    (P : RootProbe d) (Q : RootProbe e) (T : RootProbe f) (budget : 1+d+e+f ≤ k) :
    (∑ x, atRoot r P x * atRoot r Q x * atRoot r T x) =
      ∑ x, atRoot s P x * atRoot s Q x * atRoot s T x := by
  simpa only [atRoot_mulProbe] using rootTotal_eq h hkn (mulProbe (mulProbe P Q) T) (by omega)

theorem sameRootFour_eq (h : SameDeck r s k) (hkn : k ≤ n) {d e f g : ℕ}
    (P : RootProbe d) (Q : RootProbe e) (T : RootProbe f) (U : RootProbe g)
    (budget : 1+d+e+f+g ≤ k) :
    (∑ x, atRoot r P x * atRoot r Q x * atRoot r T x * atRoot r U x) =
      ∑ x, atRoot s P x * atRoot s Q x * atRoot s T x * atRoot s U x := by
  simpa only [atRoot_mulProbe] using
    rootTotal_eq h hkn (mulProbe (mulProbe (mulProbe P Q) T) U) (by omega)

theorem edgePair_eq (h : SameDeck r s k) (hkn : k ≤ n) {d e : ℕ}
    (P : RootProbe d) (Q : RootProbe e) (budget : 2+d+e ≤ k) :
    (∑ x, ∑ y, if r x y then atRoot r P x * atRoot r Q y else 0) =
      ∑ x, ∑ y, if s x y then atRoot s P x * atRoot s Q y else 0 :=
  edgePair_of_observes (observes_of_sameDeck h hkn) P Q budget

#print axioms edgePair_eq

end Observed


/-- The signed multiplicity at each marked tuple, for an equally weighted pair of marks. -/
def TwoMarks {α : Type*} [DecidableEq α] (m : α → ℤ) (a b : α) (w : ℤ) : Prop :=
  ∀ z, m z = (if z = a then w else 0) + (if z = b then w else 0)

theorem TwoMarks.weighted {α : Type*} [Fintype α] [DecidableEq α] {m : α → ℤ}
    {a b : α} {w : ℤ} (h : TwoMarks m a b w) (F : α → ℤ) :
    (∑ z, m z * F z) = w*(F a + F b) := by
  calc
    _ = ∑ z, ((if z = a then w else 0) + (if z = b then w else 0)) * F z :=
      Finset.sum_congr rfl fun z _ => congrArg (· * F z) (h z)
    _ = _ := by simp [add_mul,ite_mul,Finset.sum_add_distrib,mul_add]

theorem TwoMarks.mass {α : Type*} [Fintype α] [DecidableEq α] {m : α → ℤ}
    {a b : α} {w : ℤ} (h : TwoMarks m a b w) : (∑ z, m z) = w+w := by
  simpa [mul_two] using h.weighted (fun _ => 1)

section Marked
variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
variable {M V : Type} [Fintype M] [Fintype V]

/-- One deck counts feature completions at the pair of marked tuples. The mark
multiplicities may be unknown in each relation. Their sum determines them. -/
theorem marked_sum_eq (h : SameDeck r s k) (hkn : k ≤ n) (G : Probe (M ⊕ V))
    {a b c d : M → Fin n} {wr ws : ℤ} (left : TwoMarks (rooted r G) a b wr)
    (right : TwoMarks (rooted s G) c d ws) (hw : wr ≠ 0)
    {X : Type} [Fintype X] (P : Probe (M ⊕ X))
    (budget : Fintype.card M + Fintype.card V + Fintype.card X ≤ k) :
    rooted r P a + rooted r P b = rooted s P c + rooted s P d := by
  have observes := observes_of_sameDeck h hkn
  have mass := observes _ G (by simp only [Fintype.card_sum]; omega)
  rw [total_rooted,total_rooted,left.mass,right.mass] at mass
  have e : wr = ws := by omega
  subst ws
  have moments := observes _ (glue G P) (by simp only [Fintype.card_sum]; omega)
  rw [total_rooted,total_rooted] at moments
  simp only [rooted_glue] at moments
  rw [left.weighted,right.weighted] at moments
  exact mul_left_cancel₀ hw moments

/-- Vector of signed rooted test counts at one marked tuple. -/
def profile {ι : Type*} {arity : ι → ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (P : (i : ι) → Probe (M ⊕ Fin (arity i))) (z : M → Fin n) : ι → ℤ := fun i => rooted r (P i) z

/-- The same global pairing works for every feature, however many features are used. -/
theorem align_marked_profiles {ι : Type*} (h : SameDeck r s k) (hkn : k ≤ n)
    (G : Probe (M ⊕ V)) {a b c d : M → Fin n} {wr ws : ℤ}
    (left : TwoMarks (rooted r G) a b wr) (right : TwoMarks (rooted s G) c d ws) (hw : wr ≠ 0)
    {arity : ι → ℕ} (P : (i : ι) → Probe (M ⊕ Fin (arity i)))
    (budget : ∀ i j, Fintype.card M + Fintype.card V + arity i + arity j ≤ k) :
    (profile r P a = profile s P c ∧ profile r P b = profile s P d) ∨
    (profile r P a = profile s P d ∧ profile r P b = profile s P c) := by
  apply align_of_moments
  · intro i
    exact marked_sum_eq h hkn G left right hw (P i) (by simpa using (show
      Fintype.card M + Fintype.card V + arity i ≤ k by have := budget i i; omega))
  · intro i j
    have eq := marked_sum_eq h hkn G left right hw (glue (P i) (P j)) (by
      simp only [Fintype.card_sum,Fintype.card_fin]; have := budget i j; omega)
    simpa only [rooted_glue,profile] using eq

/-- A separating feature allows every other feature to use the full residual budget. -/
theorem align_marked_pivot {ι : Type*} (h : SameDeck r s k) (hkn : k ≤ n)
    (G : Probe (M ⊕ V)) {a b c d : M → Fin n} {wr ws : ℤ}
    (left : TwoMarks (rooted r G) a b wr) (right : TwoMarks (rooted s G) c d ws) (hw : wr ≠ 0)
    {arity : ι → ℕ} (P : (i : ι) → Probe (M ⊕ Fin (arity i))) (p : ι)
    (different : rooted r (P p) a ≠ rooted r (P p) b)
    (budget : ∀ j, Fintype.card M + Fintype.card V + arity p + arity j ≤ k) :
    (profile r P a = profile s P c ∧ profile r P b = profile s P d) ∨
    (profile r P a = profile s P d ∧ profile r P b = profile s P c) := by
  apply align_of_pivot _ _ _ _ p different
  · intro i
    exact marked_sum_eq h hkn G left right hw (P i) (by
      simp only [Fintype.card_fin]; have := budget i; omega)
  · intro j
    have eq := marked_sum_eq h hkn G left right hw (glue (P p) (P j)) (by
      simp only [Fintype.card_sum,Fintype.card_fin]; have := budget j; omega)
    simpa only [rooted_glue,profile] using eq

end Marked


section LocalDegree
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
variable {n : ℕ} {M : Type*}
variable (r : Fin n → Fin n → Prop) [DecidableRel r]

theorem rooted_one_witness (P : Probe (M ⊕ Unit)) (z : M → Fin n) :
    rooted r P z = ∑ x, evalProbe r P (Sum.elim z (fun _ => x)) := by
  unfold rooted
  convert! sum_unit (fun f => evalProbe r P (Sum.elim z f)) using 2; ext; simp

/-- A strict in-degree, with a fixed constant subtracted once. -/
def lowerDegree (i : M) (offset : ℤ) : Probe (M ⊕ Unit) := fun E A =>
  (if A (Sum.inr ()) (Sum.inl i) then 1 else 0) -
  (if E (Sum.inr ()) (Sum.inl i) then offset else 0)

/-- A strict out-degree, with a fixed constant subtracted once. -/
def upperDegree (i : M) (offset : ℤ) : Probe (M ⊕ Unit) := fun E A =>
  (if A (Sum.inl i) (Sum.inr ()) then 1 else 0) -
  (if E (Sum.inr ()) (Sum.inl i) then offset else 0)

/-- The number of common strict predecessors, with a fixed constant subtracted once. -/
def commonLowerDegree (i j : M) (offset : ℤ) : Probe (M ⊕ Unit) := fun E A =>
  (if A (Sum.inr ()) (Sum.inl i) && A (Sum.inr ()) (Sum.inl j) then 1 else 0) -
  (if E (Sum.inr ()) (Sum.inl i) then offset else 0)

def commonPredCount (x y : Fin n) : ℕ :=
  (Finset.univ.filter (fun t => r t x ∧ r t y)).card

private theorem degree_sum (q : Fin n → Prop) [DecidablePred q] (a : Fin n) (t : ℤ) :
    (∑ v, ((if q v then (1:ℤ) else 0) - (if v = a then t else 0))) =
      ((Finset.univ.filter q).card : ℤ) - t := by
  simp [Finset.sum_sub_distrib,Finset.sum_boole]

theorem rooted_lowerDegree (i : M) (t : ℤ) (z : M → Fin n) :
    rooted r (lowerDegree i t) z = (inDeg r (z i) : ℤ) - t := by
  rw [rooted_one_witness]
  rw [inDeg, ← degree_sum (fun v => r v (z i)) (z i) t]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : r v (z i) <;> by_cases eq : v = z i <;> simp [evalProbe,lowerDegree,hv,eq]

theorem rooted_upperDegree (i : M) (t : ℤ) (z : M → Fin n) :
    rooted r (upperDegree i t) z = (outDeg r (z i) : ℤ) - t := by
  rw [rooted_one_witness]
  rw [outDeg, ← degree_sum (fun v => r (z i) v) (z i) t]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : r (z i) v <;> by_cases eq : v = z i <;> simp [evalProbe,upperDegree,hv,eq]

theorem rooted_commonLowerDegree (i j : M) (t : ℤ) (z : M → Fin n) :
    rooted r (commonLowerDegree i j t) z = (commonPredCount r (z i) (z j) : ℤ) - t := by
  rw [rooted_one_witness]
  rw [commonPredCount, ← degree_sum (fun v => r v (z i) ∧ r v (z j)) (z i) t]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hi : r v (z i) <;> by_cases hj : r v (z j) <;> by_cases eq : v = z i <;>
    simp [evalProbe,commonLowerDegree,hi,hj,eq]

end LocalDegree


section BranchTest
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
variable {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]

/-- One free slot for common predecessors and one per branch for successors. -/
def forkProbe : Probe (Bool ⊕ (Unit ⊕ (Unit ⊕ Unit))) :=
  gate (fun E A => if E false true || A false true || A true false then 0 else 1)
    (glue (commonLowerDegree false true 1) (glue (upperDegree false 1) (upperDegree true 1)))

def forkWeight (x y : Fin n) : ℤ :=
  ((commonPredCount r x y : ℤ) - 1) * (((outDeg r x : ℤ) - 1) * ((outDeg r y : ℤ) - 1))

theorem commonPredCount_comm (x y : Fin n) : commonPredCount r x y = commonPredCount r y x := by
  simp [commonPredCount,and_comm]

theorem forkWeight_comm (x y : Fin n) : forkWeight r x y = forkWeight r y x := by
  rw [forkWeight,forkWeight,commonPredCount_comm r x y,mul_comm ((outDeg r x : ℤ) - 1)]

theorem rooted_forkProbe (z : Bool → Fin n) :
    rooted r forkProbe z = if z false ≠ z true ∧ ¬r (z false) (z true) ∧ ¬r (z true) (z false)
      then forkWeight r (z false) (z true) else 0 := by
  rw [forkProbe,rooted_gate,rooted_glue,rooted_glue,rooted_commonLowerDegree,
    rooted_upperDegree,rooted_upperDegree]
  by_cases eq : z false = z true <;> by_cases xy : r (z false) (z true) <;>
    by_cases yx : r (z true) (z false) <;> simp [evalProbe,eq,xy,yx,forkWeight]

/-- Ordered coordinates for the two possible orientations of a pair of branches. -/
def branchPair (a b : Fin n) : Bool → Fin n := fun i => cond i b a

private theorem eq_branchPair {x y : Fin n} {z : Bool → Fin n} (hx : z false = x)
    (hy : z true = y) : z = branchPair x y := by
  funext i; cases i
  · exact hx
  · exact hy

end BranchTest

end
end DeckFork

