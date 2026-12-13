import DeckGraphs.EdgeMoments

/-! Exact changes in directed pattern counts under a two-by-two switch.
The unconditional four-chain identity holds on finite relations and therefore
also on bounded causal sets. All counts use the production definitions. -/

namespace DeckLocal.SmallWitness

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

variable {α : Type*} {r s : α → α → Prop} {a b c d : α}

/-- Two occupied entries of a directed relation exchange their columns.
Rows and columns may be drawn from the same ambient vertex set. -/
structure Switch (r s : α → α → Prop) (a b c d : α) : Prop where
  rows : a ≠ b
  cols : c ≠ d
  ac : r a c
  bd : r b d
  ad : ¬ r a d
  bc : ¬ r b c
  ac' : ¬ s a c
  bd' : ¬ s b d
  ad' : s a d
  bc' : s b c
  away : ∀ x y, (x ≠ a ∧ x ≠ b) ∨ (y ≠ c ∧ y ≠ d) → (r x y ↔ s x y)

variable [DecidableEq α] [Fintype α] [DecidableRel r] [DecidableRel s]

def entry (r : α → α → Prop) [DecidableRel r] (x y : α) : ℤ := if r x y then 1 else 0

private def pin (a x : α) : ℤ := if x = a then 1 else 0

private theorem pin_pairing (a : α) (u : α → ℤ) : ∑ x, pin a x * u x = u a := by
  simp [pin, ite_mul]

omit [Fintype α] in
private theorem Switch.difference (h : Switch r s a b c d) (x y : α) :
    entry r x y - entry s x y = (pin a x - pin b x) * (pin c y - pin d y) := by
  by_cases xx : x = a ∨ x = b
  · by_cases yy : y = c ∨ y = d
    · rcases xx with rfl | rfl <;> rcases yy with rfl | rfl <;>
        simp [entry, pin, h.ac, h.bd, h.ac', h.bd', h.ad, h.bc, h.ad', h.bc',
          h.rows, h.cols, Ne.symm h.rows, Ne.symm h.cols]
    · push Not at yy
      simp [entry, pin, yy.1, yy.2, h.away x y (Or.inr yy)]
  · push Not at xx
    simp [entry, pin, xx.1, xx.2, h.away x y (Or.inl xx)]

/-- An integer weight at each end of a directed edge. -/
def edgeTest (r : α → α → Prop) [DecidableRel r] (u v : α → ℤ) : ℤ :=
  ∑ x, ∑ y, entry r x y * u x * v y

/-- The signed change of every separable edge statistic is an outer product. -/
theorem Switch.edgeTest_sub (h : Switch r s a b c d) (u v : α → ℤ) :
    edgeTest r u v - edgeTest s u v = (u a-u b)*(v c-v d) := by
  calc
    _ = ∑ x, ∑ y, (entry r x y - entry s x y) * u x * v y := by
      simp only [edgeTest, sub_mul, sum_sub_distrib]
    _ = ∑ x, ((pin a x - pin b x) * u x) *
        (∑ y, (pin c y - pin d y) * v y) := by
      simp only [h.difference, mul_sum]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      ring
    _ = _ := by rw [← sum_mul]; simp only [sub_mul, sum_sub_distrib, pin_pairing]

omit [DecidableEq α] in
private theorem rowSum (q : α → α → Prop) [DecidableRel q] (x : α) :
    ∑ y, entry q x y = (outDeg q x : ℤ) := by simp [entry, outDeg]

omit [DecidableEq α] in
private theorem colSum (q : α → α → Prop) [DecidableRel q] (y : α) :
    ∑ x, entry q x y = (inDeg q y : ℤ) := by simp [entry, inDeg]

/-- Both indexed margins are unchanged, including outside the switched square. -/
theorem Switch.degrees (h : Switch r s a b c d) (x : α) :
    outDeg r x = outDeg s x ∧ inDeg r x = inDeg s x := by
  have row (q : α → α → Prop) [DecidableRel q] :
      edgeTest q (pin x) (fun _ => 1) = (outDeg q x : ℤ) := by
    simp only [edgeTest, mul_one, ← sum_mul, rowSum]
    simpa only [mul_comm] using pin_pairing x (fun y => (outDeg q y : ℤ))
  have col (q : α → α → Prop) [DecidableRel q] :
      edgeTest q (fun _ => 1) (pin x) = (inDeg q x : ℤ) := by
    unfold edgeTest
    rw [sum_comm]
    simp only [mul_one, ← sum_mul, colSum]
    simpa only [mul_comm] using pin_pairing x (fun y => (inDeg q y : ℤ))
  have left := h.edgeTest_sub (pin x) (fun _ => 1)
  have right := h.edgeTest_sub (fun _ => 1) (pin x)
  simp only [row, col, sub_self, mul_zero, zero_mul, sub_eq_zero, Int.natCast_inj] at left right
  exact ⟨left,right⟩

private abbrev Four (α : Type*) := α × α × α × α

private def word (p : Four α) : List α := [p.2.2.1, p.1, p.2.1, p.2.2.2]

private def valid (r : α → α → Prop) (p : Four α) : Prop :=
  r p.2.2.1 p.1 ∧ r p.1 p.2.1 ∧ r p.2.1 p.2.2.2

/-- Four-event causal chains have a unique middle edge, with independent
choices of a predecessor below its first endpoint and a successor above its last. -/
theorem chain4_eq_edgeTest (r : α → α → Prop) [DecidableRel r] :
    (chainHistogram r 4 : ℤ) =
      edgeTest r (fun x => (inDeg r x : ℤ)) (fun y => (outDeg r y : ℤ)) := by
  classical
  let T := (univ : Finset (Four α)).filter (valid r)
  have count : T.card = chainHistogram r 4 := by
    unfold chainHistogram
    apply card_bij (fun p _ => word p)
    · intro p hp
      have v := (mem_filter.mp hp).2
      simpa [word, mem_chainWords, valid, List.isChain_cons_cons] using v
    · rintro ⟨x,y,z,t⟩ _ ⟨x',y',z',t'⟩ _ eq
      simpa [word, and_assoc, and_left_comm, and_comm] using eq
    · intro l hl
      rw [mem_chainWords] at hl
      obtain ⟨len,hc⟩ := hl
      rcases l with _ | ⟨p, _ | ⟨x, _ | ⟨y, _ | ⟨q, _ | ⟨e,t⟩⟩⟩⟩⟩ <;> simp_all
      exact ⟨x,y,p,q, by simpa [T, valid, List.isChain_cons_cons] using hc, rfl⟩
  have term (p : Four α) : (if valid r p then (1:ℤ) else 0) =
      entry r p.1 p.2.1 * entry r p.2.2.1 p.1 * entry r p.2.1 p.2.2.2 := by
    unfold valid entry
    split_ifs <;> simp_all
  rw [← count]
  calc
    _ = ∑ p : Four α, if valid r p then (1:ℤ) else 0 := by simp [T]
    _ = _ := by
      simp only [term, Fintype.sum_prod_type, edgeTest, ← mul_sum, ← sum_mul, rowSum, colSum]

/-- Signed four-chain change, with no assumption that the four-chain counts agree. -/
theorem Switch.chain4_sub (h : Switch r s a b c d) :
    (chainHistogram r 4 : ℤ) - chainHistogram s 4 =
      ((inDeg r a : ℤ)-inDeg r b)*((outDeg r c : ℤ)-outDeg r d) := by
  simp only [chain4_eq_edgeTest]
  have i (x) := (h.degrees x).2.symm
  have o (x) := (h.degrees x).1.symm
  simp only [i,o]
  exact h.edgeTest_sub _ _

/-- A causal switch preserving the four-chain count requires tied past
degrees on the two sources or tied future degrees on the two targets. -/
theorem switch_chain4 (P Q : CausalSet α) [DecidableRel P.before] [DecidableRel Q.before]
    (h : Switch P.before Q.before a b c d)
    (chains : chainHistogram P.before 4 = chainHistogram Q.before 4) :
    inDeg P.before a = inDeg P.before b ∨ outDeg P.before c = outDeg P.before d := by
  have z := h.chain4_sub
  rw [chains, sub_self, eq_comm, mul_eq_zero] at z
  simpa only [sub_eq_zero, Int.natCast_inj] using z

#print axioms switch_chain4

private def degree (q : α → α → Prop) [DecidableRel q] (future : Bool) (x : α) : ℕ :=
  if future then outDeg q x else inDeg q x

private def leg {β : Type*} (A : β → β → Bool) (future : Bool) (x z : β) : ℕ :=
  if (if future then A x z else A z x) then 1 else 0

omit [DecidableEq α] in
private theorem leg_sum (q : α → α → Prop) [DecidableRel q] (future : Bool) (x : α) :
    ∑ z, leg (fun i j => decide (q i j)) future x z = degree q future x := by
  cases future <;> simp [leg, degree, inDeg, outDeg]

private def fourPattern (u v : Bool) (A : Fin 4 → Fin 4 → Bool) : ℕ :=
  if A 0 1 then leg A u 0 2 * leg A v 1 3 else 0

private def coord (α : Type*) : (Fin 4 → α) ≃ Four α where
  toFun f := (f 0, f 1, f 2, f 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨_,_,_,_⟩; rfl

private theorem four_as_edges {n : ℕ} (q : Fin n → Fin n → Prop) [DecidableRel q]
    (u v : Bool) :
    Int.ofNat (∑ f : Fin 4 → Fin n, fourPattern u v (fun i j => decide (q (f i) (f j)))) =
      edgeTest q (fun x => degree q u x) (fun y => degree q v y) := by
  let A := fun x y => decide (q x y)
  let term (p : Four (Fin n)) := if q p.1 p.2.1 then
    leg A u p.1 p.2.2.1 * leg A v p.2.1 p.2.2.2 else 0
  have rearrange : (∑ f : Fin 4 → Fin n, fourPattern u v (fun i j => decide (q (f i) (f j)))) =
      ∑ p, term p := Fintype.sum_equiv (coord (Fin n)) _ term (fun f => by
        simp only [fourPattern, term, A, coord, Equiv.coe_fn_mk, decide_eq_true_eq, leg])
  have natCount : (∑ p, term p) =
      ∑ x, ∑ y, if q x y then degree q u x * degree q v y else 0 := by
    simp only [Fintype.sum_prod_type, term]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    by_cases xy : q x y
    · simp only [xy, ite_true, ← mul_sum, ← sum_mul, A, leg_sum]
    · simp [xy]
  rw [rearrange, natCount]
  change ((∑ x, ∑ y, if q x y then degree q u x * degree q v y else 0 : ℕ) : ℤ) = _
  simp only [edgeTest, entry, Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero,
    ite_mul, one_mul, zero_mul]

/-- All four products of indexed endpoint-degree differences must vanish.
An elementary switch between four-deck mates ties the complete joint degree
pair on the two rows or ties the complete joint degree pair on the two columns. -/
private theorem switch_color_of_tuples {n : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] {a b c d : Fin n} (sw : Switch r s a b c d)
    (transfer : ∀ W : (Fin 4 → Fin 4 → Bool) → ℕ,
      (∑ f : Fin 4 → Fin n, W (fun i j => decide (r (f i) (f j)))) =
      ∑ f : Fin 4 → Fin n, W (fun i j => decide (s (f i) (f j)))) :
    (outDeg r a = outDeg r b ∧ inDeg r a = inDeg r b) ∨
      (outDeg r c = outDeg r d ∧ inDeg r c = inDeg r d) := by
  have vanish (u v : Bool) : degree r u a = degree r u b ∨ degree r v c = degree r v d := by
    have tuples := transfer (fourPattern u v)
    have eq := congrArg Int.ofNat tuples
    simp only [four_as_edges] at eq
    have stable (t x) : degree s t x = degree r t x := by
      cases t <;> simp [degree, (sw.degrees x).1, (sw.degrees x).2]
    simp only [stable] at eq
    have diff := sw.edgeTest_sub (fun x => (degree r u x : ℤ)) (fun y => (degree r v y : ℤ))
    rw [eq, sub_self, eq_comm, mul_eq_zero] at diff
    simpa only [sub_eq_zero, Int.natCast_inj] using diff
  have oo := vanish true true
  have oi := vanish true false
  have io := vanish false true
  have ii := vanish false false
  simp only [degree, ite_true, ite_false, Bool.false_eq_true] at oo oi io ii
  tauto

theorem switch_degreeColor_fourDeck {n : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] {a b c d : Fin n} (sw : Switch r s a b c d)
    (hd : ∀ j ≤ 4, SameDeck r s j) :
    (outDeg r a = outDeg r b ∧ inDeg r a = inDeg r b) ∨
      (outDeg r c = outDeg r d ∧ inDeg r c = inDeg r d) :=
  switch_color_of_tuples sw (fun W => DeckGraphs.tupleWeight_of_sameDeck W hd)

/-- The second relation may be relabelled before the switch is exhibited. -/
theorem switch_degreeColor_fourDeck_of_iso {n : ℕ} {r s q : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] [DecidableRel q] {a b c d : Fin n}
    (sw : Switch r s a b c d) (e : s ≃r q) (hd : ∀ j ≤ 4, SameDeck r q j) :
    (outDeg r a = outDeg r b ∧ inDeg r a = inDeg r b) ∨
      (outDeg r c = outDeg r d ∧ inDeg r c = inDeg r d) := by
  apply switch_color_of_tuples sw
  intro W
  apply (DeckGraphs.tupleWeight_of_sameDeck W hd).trans
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin 4)) e.symm.toEquiv)
  intro f
  congr 1
  funext i j
  exact decide_eq_decide.mpr e.symm.map_rel_iff.symm

#print axioms switch_degreeColor_fourDeck
#print axioms switch_degreeColor_fourDeck_of_iso

end DeckLocal.SmallWitness
