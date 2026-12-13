import DeckParity.Rigidity
import Mathlib

/-! The ordered walk in the signed-face detector fixes the full sign. -/

namespace DeckPaths.SignedFlag

open DeckParity Finset

variable {α : Type*} [LinearOrder α]

inductive Walk : ℕ → Face α → Face α → Prop where
  | nil (x : Face α) : Walk 0 x x
  | cons {n : ℕ} {x y z : Face α} (edge : Link x y) (rest : Walk n y z) : Walk (n+1) x z

theorem Walk.card_bounds {j : ℕ} {x y : Face α} (w : Walk j x y) :
    x.1.card ≤ y.1.card+j ∧ y.1.card ≤ x.1.card+j := by
  induction w with
  | nil => simp
  | cons ed _ ih =>
    rcases ed with d | d <;> have h := d.card <;> omega

theorem Walk.subset_of_drop {j : ℕ} {x y : Face α} (w : Walk j x y)
    (h : x.1.card=y.1.card+j) : y.1 ⊆ x.1 := by
  induction w with
  | nil => exact fun _ hz => hz
  | @cons n x z y ed w ih =>
    have bound := w.card_bounds
    rcases ed with d | d
    · have e := d.card
      obtain ⟨i,_,he⟩ := d
      have hzy : y.1 ⊆ z.1 := ih (by omega)
      rw [he] at hzy
      exact hzy.trans (Finset.erase_subset _ _)
    · have e := d.card
      omega

private theorem segment (f : ℕ → Face α) (a n : ℕ)
    (edges : ∀ j < n, Link (f (a+j)) (f (a+j+1))) : Walk n (f a) (f (a+n)) := by
  induction n generalizing a with
  | zero => simpa using Walk.nil (f a)
  | succ n ih =>
    have head : Link (f a) (f (a+1)) := by simpa using edges 0 (Nat.zero_lt_succ _)
    have tail := ih (a+1) (fun j hj => by
      simpa only [Nat.add_assoc,Nat.add_comm 1] using edges (j+1) (by omega))
    simpa only [Nat.add_assoc,Nat.add_comm 1] using Walk.cons head tail

def initialLabels (r j : ℕ) : Finset (Fin r) := univ.filter (fun i => i.val < j)

private theorem mem_prefix {r j : ℕ} {i : Fin r} : i ∈ initialLabels r j ↔ i.val < j := by
  simp [initialLabels]

private theorem prefix_succ (r j : ℕ) (hj : j < r) :
    initialLabels r (j+1) = insert ⟨j,hj⟩ (initialLabels r j) := by
  ext i
  simp only [mem_prefix,Finset.mem_insert,Fin.ext_iff]
  omega

private theorem card_prefix {r j : ℕ} (hj : j ≤ r) : (initialLabels r j).card=j := by
  induction j with
  | zero => simp [initialLabels]
  | succ j ih =>
    rw [prefix_succ r j (by omega),Finset.card_insert_of_notMem,ih (by omega)]
    exact fun h => Nat.lt_irrefl j (mem_prefix.mp h)

private theorem twist {r j : ℕ} (hj : j<r) :
    rankBit (initialLabels r (j+1)) (⟨j,hj⟩ : Fin r) = (j : Bit) := by
  rw [rankBit_eq_card]
  have e : (initialLabels r (j+1)).filter (· < (⟨j,hj⟩ : Fin r)) = initialLabels r j := by
    ext i
    simp only [Finset.mem_filter,mem_prefix,Fin.lt_def]
    omega
  rw [e,card_prefix hj.le]

/-- The bit is the parity of the successive zero-based positions of the new maximum. -/
def signAt : ℕ → Bit
  | 0 => 0
  | j+1 => signAt j + ((j+1 : ℕ) : Bit)

theorem signAt_choose (j : ℕ) : signAt j = ((j+1).choose 2 : Bit) := by
  induction j with
  | zero => decide
  | succ j ih =>
    simp only [signAt,ih,Nat.choose_succ_succ (j+1) 1,Nat.choose_one_right,Nat.cast_add]
    exact add_comm _ _

/-- The hypotheses are exactly the increasing sequence and singleton walk tests after
the full-rank gate and the positive port tuple have been recovered. -/
theorem ordered_walk_sign {r : ℕ} (hr : 0 < r) (f : ℕ → Face (Fin r))
    (start : f 0 = ({⟨0,hr⟩},0))
    (top : (f (r-1)).1=univ)
    (steps : ∀ j, j+1 < r → Link (f j) (f (j+1)))
    (members : ∀ j (hj : j<r), ∃ b : Bit, Walk j (f j) ({⟨j,hj⟩},b)) :
    (f (r-1)).2=signAt (r-1) := by
  have ranks (j : ℕ) (hj : j<r) : (f j).1.card=j+1 := by
    have left := (segment f 0 j (fun i hi => by simpa using steps i (by omega))).card_bounds
    have right := (segment f j (r-1-j) (fun i hi => steps (j+i) (by omega))).card_bounds
    have cut : j+(r-1-j)=r-1 := by omega
    rw [cut,top] at right
    simp only [Finset.card_univ,Fintype.card_fin] at right
    simp only [Nat.zero_add,start,Finset.card_singleton] at left
    omega
  have prefixes (j : ℕ) (hj : j < r) : f j = (initialLabels r (j+1),signAt j) := by
    induction j with
    | zero =>
      rw [start]
      apply Prod.ext
      · change {⟨0,hr⟩} = initialLabels r 1
        rw [prefix_succ r 0 hr]
        simp [initialLabels]
      · rfl
    | succ j ih =>
      let u : Fin r := ⟨j+1,hj⟩
      have old := ih (by omega)
      have bound := ranks j (by omega)
      have now := ranks (j+1) hj
      obtain ⟨b,walk⟩ := members (j+1) hj
      have has : u ∈ (f (j+1)).1 := by
        apply walk.subset_of_drop (by simp only [Finset.card_singleton]; omega)
        simp [u]
      have down : Down (f (j+1)) (f j) := by
        rcases steps j hj with h | h
        · have hc := h.card
          omega
        · exact h
      obtain ⟨del,hd,erase⟩ := down
      have choice : del=u := by
        by_contra h
        have hu : u ∈ (eraseAt (f (j+1)) del).1 := Finset.mem_erase.mpr ⟨Ne.symm h,has⟩
        rw [←erase,old] at hu
        exact Nat.lt_irrefl _ (mem_prefix.mp hu)
      subst del
      have support : (f (j+1)).1 = initialLabels r (j+1+1) := by
        rw [prefix_succ r (j+1) hj]
        have e := congrArg Prod.fst (old.symm.trans erase)
        change initialLabels r (j+1) = (f (j+1)).1.erase u at e
        rw [e]
        exact (Finset.insert_erase has).symm
      apply Prod.ext support
      have bit := congrArg Prod.snd (old.symm.trans erase)
      change signAt j = (f (j+1)).2 + rankBit (f (j+1)).1 u at bit
      rw [support,twist hj] at bit
      change (f (j+1)).2 = signAt j + ((j+1 : ℕ) : Bit)
      rw [bit,CharTwo.add_cancel_right]
  exact congrArg Prod.snd (prefixes (r-1) (by omega))

#print axioms ordered_walk_sign

end DeckPaths.SignedFlag
