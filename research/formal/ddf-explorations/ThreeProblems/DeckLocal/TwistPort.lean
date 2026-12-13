import Mathlib.Tactic

/-! On fewer than nine points, a strict order cannot give a rotating
triple of ports a genuinely chiral cyclic action. Fixed background
points may have arbitrary comparisons. The proof constructs a reflection
on the remaining rotating triple, when one exists. -/

namespace DeckLocal.Twist.Port

open Finset

abbrev I := Fin 3
abbrev Added (n : Nat) := I ⊕ (I ⊕ Fin n)
abbrev One (n : Nat) := I ⊕ Fin n

def shift (n : Nat) : Equiv.Perm (Added n) :=
  (Equiv.addRight (1 : I)).sumCongr ((Equiv.addRight (1 : I)).sumCongr (Equiv.refl _))

def mirror (t : I) : Equiv.Perm I where
  toFun x := t-x
  invFun x := t-x
  left_inv x := sub_sub_cancel t x
  right_inv x := sub_sub_cancel t x

def turn (n : Nat) (t : I) : Equiv.Perm (Added n) :=
  (mirror 0).sumCongr ((mirror t).sumCongr (Equiv.refl _))

variable {n : Nat}
abbrev Frame := Added n → Added n → Prop

def Invariant (r : Frame (n := n)) : Prop :=
  ∀ x y, r (shift n x) (shift n y) ↔ r x y

private theorem addAll {P : I → Prop} (hs : ∀ i, P (i+1) ↔ P i) (i : I) : P i ↔ P 0 := by
  fin_cases i
  · rfl
  · exact hs 0
  · exact (hs 1).trans (hs 0)

private theorem both (r : Frame (n := n)) (hs : Invariant r) (p q : I → Added n)
    (hp : ∀ i, shift n (p i)=p (i+1)) (hq : ∀ i, shift n (q i)=q (i+1))
    (i j : I) : r (p i) (q j) ↔ r (p 0) (q (j-i)) := by
  have all := addAll (P := fun a => r (p a) (q (a+(j-i)))) (fun a => by
    have h := hs (p a) (q (a+(j-i)))
    rw [hp,hq] at h
    have ar : a+1+(j-i)=a+(j-i)+1 := by abel
    simpa only [ar] using h) i
  simpa only [add_sub_cancel,zero_add,add_comm i (j-i),sub_add_cancel] using all

private theorem fixedRight (r : Frame (n := n)) (hs : Invariant r) (p : I → Added n)
    (hp : ∀ i, shift n (p i)=p (i+1)) (z : Added n) (hz : shift n z=z) (i j : I) :
    (r (p i) z ↔ r (p j) z) ∧ (r z (p i) ↔ r z (p j)) := by
  have one (i : I) : r (p i) z ↔ r (p 0) z := addAll (P := fun a => r (p a) z)
    (fun a => by simpa only [hp,hz] using hs (p a) z) i
  have two (i : I) : r z (p i) ↔ r z (p 0) := addAll (P := fun a => r z (p a))
    (fun a => by simpa only [hp,hz] using hs z (p a)) i
  exact ⟨(one i).trans (one j).symm,(two i).trans (two j).symm⟩

private theorem oneWay (r : Frame (n := n)) (hs : Invariant r)
    (tr : ∀ ⦃x y z⦄, r x y → r y z → r x z) (ir : ∀ x, ¬r x x)
    (p : I → Added n) (hp : ∀ i, shift n (p i)=p (i+1)) (i j : I) : ¬r (p i) (p j) := by
  intro xy
  let d := j-i
  have edge (k : I) : r (p k) (p (k+d)) := by
    have eq : (k+d)-k=d := by abel
    apply (both r hs p p hp hp _ _).mpr
    rw [eq]
    exact (both r hs p p hp hp i j).mp xy
  have h : i+d+d+d=i := by
    have e : ∀ a b : I, a+b+b+b=a := by decide +kernel
    exact e i d
  have loop := tr (edge i) (tr (edge (i+d)) (edge (i+d+d)))
  rw [h] at loop
  exact ir _ loop

private theorem noOpposite (r : Frame (n := n)) (hs : Invariant r)
    (tr : ∀ ⦃x y z⦄, r x y → r y z → r x z) (ir : ∀ x, ¬r x x)
    (p q : I → Added n) (hp : ∀ i, shift n (p i)=p (i+1))
    (hq : ∀ i, shift n (q i)=q (i+1)) (i j : I) (h : r (p i) (q j)) (a b : I) :
    ¬r (q a) (p b) := by
  intro opp
  have h2 : r (q j) (p (b+(j-a))) := by
    apply (both r hs q p hq hp j _).mpr
    have v : b+(j-a)-j=b-a := by abel
    rw [v]
    exact (both r hs q p hq hp _ _).mp opp
  exact (oneWay r hs tr ir p hp i _) (tr h h2)

private theorem binary_mirror (P : I → Prop) : ∃ t : I, ∀ i, P (t-i) ↔ P i := by
  classical
  have all : ∀ a b c : Bool, ∃ t : I, ∀ i : I,
      (![a,b,c] (t-i) : Bool) = ![a,b,c] i := by decide +kernel
  obtain ⟨t,h⟩ := all (decide (P 0)) (decide (P 1)) (decide (P 2))
  have eq (i : I) : (![decide (P 0),decide (P 1),decide (P 2)] i : Bool) = decide (P i) := by
    fin_cases i <;> rfl
  exact ⟨t,fun i => decide_eq_decide.mp <| (eq (t-i)).symm.trans ((h i).trans (eq i))⟩

private theorem bothMirror (r : Frame (n := n)) (hs : Invariant r) (p q : I → Added n)
    (hp : ∀ i, shift n (p i)=p (i+1)) (hq : ∀ i, shift n (q i)=q (i+1))
    (a b : I) (mx : ∀ d : I, r (p 0) (q ((b-a)-d)) ↔ r (p 0) (q d)) (i j : I) :
    r (p (a-i)) (q (b-j)) ↔ r (p i) (q j) := by
  have ar : b-j-(a-i)=(b-a)-(j-i) := by abel
  rw [both r hs p q hp hq (a-i) (b-j),ar,mx (j-i)]
  exact (both r hs p q hp hq i j).symm

private theorem two_cross (r : Frame (n := n)) (hs : Invariant r)
    (tr : ∀ ⦃x y z⦄, r x y → r y z → r x z) (ir : ∀ x, ¬r x x)
    (p q : I → Added n) (hp : ∀ i, shift n (p i)=p (i+1))
    (hq : ∀ i, shift n (q i)=q (i+1)) :
    ∃ t : I, (∀ i j, r (p (0-i)) (q (t-j)) ↔ r (p i) (q j)) ∧
      ∀ i j, r (q (t-i)) (p (0-j)) ↔ r (q i) (p j) := by
  by_cases forward : ∃ i j, r (p i) (q j)
  · obtain ⟨i,j,h⟩ := forward
    obtain ⟨t,ht⟩ := binary_mirror (fun d => r (p 0) (q d))
    refine ⟨t,bothMirror r hs p q hp hq 0 t (by simpa using ht),?_⟩
    intro a b
    simp only [noOpposite r hs tr ir p q hp hq i j h]
  · obtain ⟨t,ht⟩ := binary_mirror (fun d => r (q 0) (p d))
    refine ⟨-t,?_,bothMirror r hs q p hq hp (-t) 0 (by simpa using ht)⟩
    intro i j
    push Not at forward
    simp only [forward]

/-- For any number of fixed points, two moving triples cannot force a
cyclic orientation: reflection of the ports extends to an automorphism. -/
theorem two_triples (r : Frame (n := n)) (hs : Invariant r)
    (tr : ∀ ⦃x y z⦄, r x y → r y z → r x z) (ir : ∀ x, ¬r x x) :
    ∃ t : I, ∀ x y, r (turn n t x) (turn n t y) ↔ r x y := by
  let p (i : I) : Added n := Sum.inl i
  let q (i : I) : Added n := Sum.inr (Sum.inl i)
  let z (a : Fin n) : Added n := Sum.inr (Sum.inr a)
  have hp (i : I) : shift n (p i)=p (i+1) := rfl
  have hq (i : I) : shift n (q i)=q (i+1) := rfl
  have hz (a : Fin n) : shift n (z a)=z a := rfl
  obtain ⟨t,pq,qp⟩ := two_cross r hs tr ir p q hp hq
  refine ⟨t,?_⟩
  rintro (i | i | a) (j | j | b)
  · exact iff_of_false (oneWay r hs tr ir p hp _ _) (oneWay r hs tr ir p hp _ _)
  · exact pq i j
  · exact (fixedRight r hs p hp _ (hz b) (0-i) i).1
  · exact qp i j
  · exact iff_of_false (oneWay r hs tr ir q hq _ _) (oneWay r hs tr ir q hq _ _)
  · exact (fixedRight r hs q hq _ (hz b) (t-i) i).1
  · exact (fixedRight r hs p hp _ (hz a) (0-j) j).2
  · exact (fixedRight r hs q hq _ (hz a) (t-j) j).2
  · rfl

#print axioms two_triples

end DeckLocal.Twist.Port
