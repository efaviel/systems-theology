import OrderedIso
import Mathlib.SetTheory.Cardinal.Finite

open scoped Classical
noncomputable section
namespace Paper7Threshold.Ordered

set_option maxHeartbeats 1600000
variable {n : ℕ}

def rel (n : ℕ) : Setoid (Winners n) where
  r x y := Iso x.val y.val
  iseqv := ⟨fun _ => isoRefl _, fun h => isoSymm h, fun h g => isoTrans h g⟩

abbrev Classes (n : ℕ) := Quotient (rel n)
def numClasses (n : ℕ) := Nat.card (Classes n)
def OneClass (n : ℕ) := ∀ G H : Winners n, Iso G.val H.val

theorem hasWinner (n : ℕ) : Nonempty (Winners n) := by
  obtain ⟨G,a,b,h⟩ := Deletion.maximum n
  exact ⟨⟨G,a,b,h.symm⟩⟩

theorem choosePrefix (h : Classified n) : Nonempty (Prefix n) := by
  obtain ⟨G⟩ := hasWinner n
  obtain ⟨p,_⟩ := (h G.val).mp G.property
  exact ⟨p⟩

def appendWinner (h : Classified n) (p : Prefix n) (G : Winners (n-4)) : Winners n :=
  ⟨make p G.val,(h _).mpr ⟨p,_,G.property,rfl⟩⟩

theorem classEquiv (hn : 8 ≤ n) (h : Classified n) : Nonempty (Classes (n-4) ≃ Classes n) := by
  obtain ⟨p⟩ := choosePrefix h
  let f : Classes (n-4) → Classes n :=
    Quotient.lift (fun G : Winners (n-4) => Quotient.mk (rel n) (appendWinner h p G))
      (fun G H eq => Quotient.sound ((isoIff hn p p G.val H.val).mpr eq))
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro G H eq
    apply Quotient.sound
    apply (isoIff hn p p G.val H.val).mp
    exact @Quotient.exact _ (rel n) (appendWinner h p G) (appendWinner h p H) eq
  · intro y
    refine Quotient.inductionOn y ?_
    rintro ⟨H,w⟩
    obtain ⟨q,G,gw,rfl⟩ := (h H).mp w
    refine ⟨Quotient.mk (rel (n-4)) ⟨G,gw⟩,?_⟩
    apply Quotient.sound
    exact (isoIff hn p q G G).mpr (isoRefl G)

theorem countClasses (hn : 8 ≤ n) (h : Classified n) : numClasses n = numClasses (n-4) := by
  obtain ⟨e⟩ := classEquiv hn h
  exact (Nat.card_congr e).symm

theorem uniqueness (hn : 8 ≤ n) (h : Classified n) : OneClass n ↔ OneClass (n-4) := by
  constructor
  · intro unique G H
    obtain ⟨p⟩ := choosePrefix h
    exact (isoIff hn p p G.val H.val).mp (unique (appendWinner h p G) (appendWinner h p H))
  · rintro unique ⟨G,u⟩ ⟨H,v⟩
    obtain ⟨p,K,w,rfl⟩ := (h G).mp u
    obtain ⟨q,L,z,rfl⟩ := (h H).mp v
    exact (isoIff hn p q K L).mpr (unique ⟨K,w⟩ ⟨L,z⟩)

def AtOrders : Prop := ∀ n, StepOrders n → Classified n
def Base (b : ℕ) : Prop := b = 11 ∨ b = 13 ∨ b = 14 ∨ b = 16

theorem chain (h : AtOrders) {b : ℕ} (hb : Base b) (k : ℕ) :
    numClasses (b+4*k) = numClasses b ∧
    (OneClass (b+4*k) ↔ OneClass b) ∧
    4^k * b.factorial * count (b+4*k) = (b+4*k).factorial * count b := by
  induction k with
  | zero => simp
  | succ k ih =>
    let m := b+4*k
    change numClasses m = _ ∧ (OneClass m ↔ _) ∧
      4^k * b.factorial * count m = m.factorial * count b at ih
    have step : StepOrders (m+4) := by unfold m StepOrders; unfold Base at hb; omega
    have big : 8 ≤ m+4 := by unfold StepOrders at step; omega
    have c := countClasses big (h _ step)
    have u := uniqueness big (h _ step)
    have j := factorial big (h _ step)
    rw [Nat.add_sub_cancel] at c u j
    rw [show b+4*(k+1) = m+4 by unfold m; omega]
    refine ⟨c.trans ih.1,u.trans ih.2.1,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m)
    calc
      _ = 4^k * b.factorial * (4 * m.factorial * count (m+4)) := by ring
      _ = (m+4).factorial * (4^k * b.factorial * count m) := by rw [j]; ring
      _ = m.factorial * ((m+4).factorial * count b) := by rw [ih.2.2]; ring

theorem residueThree (h : AtOrders) (unique11 : OneClass 11)
    (n : ℕ) (hn : 11 ≤ n) (hr : n%4 = 3) : OneClass n := by
  obtain ⟨k,hk⟩ : ∃ k, n = 11 + 4*k := ⟨(n-11)/4,by omega⟩
  rw [hk]
  exact (chain h (b := 11) (Or.inl rfl) k).2.1.mpr unique11

theorem multipliers :
    ((15 : ℕ).choose 2) * ((13 : ℕ).choose 2) = 8190 ∧
    ((17 : ℕ).choose 2) * ((15 : ℕ).choose 2) = 14280 ∧
    ((18 : ℕ).choose 2) * ((16 : ℕ).choose 2) = 18360 ∧
    ((19 : ℕ).choose 2) * ((17 : ℕ).choose 2) = 23256 ∧
    ((20 : ℕ).choose 2) * ((18 : ℕ).choose 2) = 29070 ∧
    ((21 : ℕ).choose 2) * ((19 : ℕ).choose 2) = 35910 := by decide

#print axioms classEquiv
#print axioms countClasses
#print axioms uniqueness
#print axioms chain
#print axioms residueThree
#print axioms multipliers

end Paper7Threshold.Ordered
