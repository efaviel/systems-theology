import DeckFour.FiveTree
import Mathlib.Tactic

/-! # Ordered certificates for five-card separation

Each row of the coverage catalogue names a rank in a second exact table.
A strictly increasing sequence of mathematical scores has no repetitions.
Checking the inverse lookup once per entry suffices to transfer this
conclusion back to the original catalogue.
-/

namespace ThreeProblems.FiveOrder

structure Score where
  degree : ℕ
  edge : ℕ
  card : ℕ

def Before (a b : Score) : Prop :=
  a.degree < b.degree ∨ (a.degree = b.degree ∧
    (a.edge < b.edge ∨ (a.edge = b.edge ∧ a.card < b.card)))

theorem before_trans {a b c : Score} (h : Before a b) (g : Before b c) : Before a c := by
  unfold Before at *
  rcases h with h | ⟨h,h' | ⟨h',h''⟩⟩ <;>
    rcases g with g | ⟨g,g' | ⟨g',g''⟩⟩ <;> omega

theorem before_ne {a b : Score} (h : Before a b) : a ≠ b := by
  rintro rfl
  unfold Before at h
  omega

/-- Later scores are evaluated only for earlier-score ties. -/
def lessScore (d e w : ℕ → ℕ) (a b : ℕ) : Bool :=
  let u := d a
  let v := d b
  if u < v then true else if u = v then
    let x := e a
    let y := e b
    if x < y then true else if x = y then decide (w a < w b) else false
  else false

theorem lessScore_sound {d e w : ℕ → ℕ} {a b : ℕ} (h : lessScore d e w a b = true) :
    Before ⟨d a,e a,w a⟩ ⟨d b,e b,w b⟩ := by
  unfold lessScore at h
  dsimp only at h
  by_cases h₁ : d a < d b
  · exact Or.inl h₁
  by_cases h₂ : d a = d b
  · refine Or.inr ⟨h₂,?_⟩
    by_cases h₃ : e a < e b
    · exact Or.inl h₃
    by_cases h₄ : e a = e b
    · exact Or.inr ⟨h₄, by simpa [h₁,h₂,h₃,h₄] using h⟩
    · simp [h₂,h₃,h₄] at h
  · simp [h₁,h₂] at h

def Span (p : ℕ → Prop) (lo hi : ℕ) : Prop := ∀ i, lo ≤ i → i < hi → p i

theorem join {p : ℕ → Prop} {lo mid hi : ℕ} (l : Span p lo mid) (r : Span p mid hi) :
    Span p lo hi := by
  intro i hl hh
  by_cases hm : i < mid
  · exact l i hl hm
  · exact r i (by omega) hh

def check (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (lo+n) && check p lo n

theorem checked {p : ℕ → Bool} {lo len : ℕ} (ok : check p lo len = true) :
    Span (fun i => p i = true) lo (lo+len) := by
  intro i hl hi
  induction len with
  | zero => omega
  | succ t ih =>
    rw [check, Bool.and_eq_true] at ok
    by_cases h : i = lo+t
    · exact h ▸ ok.1
    · exact ih ok.2 (by omega)

def accepts (size : ℕ) (source sorted rank d e w : ℕ → ℕ) (i : ℕ) : Bool :=
  decide (rank i < size) && (sorted (rank i) == source i) &&
    (decide (size ≤ i+1) || lessScore d e w (sorted i) (sorted (i+1)))

private theorem increasing {t : ℕ → Score} {n : ℕ}
    (f : ∀ i, i+1 < n → Before (t i) (t (i+1))) {i j : ℕ} (h : i < j) (hj : j < n) :
    Before (t i) (t j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i=j
    · simpa [he] using f j hj
    · exact before_trans (ih (by omega) (by omega)) (f j hj)

theorem injective_code {n : ℕ} {source sorted rank d e w : ℕ → ℕ}
    (h : Span (fun i => accepts n source sorted rank d e w i = true) 0 n)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hd : d (source i) = d (source j))
    (he : e (source i) = e (source j)) (hw : w (source i) = w (source j)) :
    source i = source j := by
  let t := fun k => (⟨d (sorted k), e (sorted k), w (sorted k)⟩ : Score)
  have view (k : ℕ) (hk : k < n) := h k (Nat.zero_le _) hk
  have data (k : ℕ) (hk : k < n) : rank k < n ∧ sorted (rank k) = source k := by
    have H := view k hk
    simp only [accepts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at H
    exact H.1
  obtain ⟨hi',hs⟩ := data i hi
  obtain ⟨hj',ht⟩ := data j hj
  have steps (k : ℕ) (hk : k+1 < n) : Before (t k) (t (k+1)) := by
    have H := view k (by omega)
    exact lessScore_sound (by simpa [accepts, show ¬ n ≤ k+1 by omega] using
      (Bool.and_eq_true_iff.mp H).2)
  have eq : t (rank i) = t (rank j) := by
    simp [t,hs,ht,hd,he,hw]
  rcases lt_trichotomy (rank i) (rank j) with a | a | a
  · exact (before_ne (increasing steps a hj') eq).elim
  · rw [← hs,←ht,a]
  · exact (before_ne (increasing steps a hi') eq.symm).elim

#print axioms injective_code

end ThreeProblems.FiveOrder
