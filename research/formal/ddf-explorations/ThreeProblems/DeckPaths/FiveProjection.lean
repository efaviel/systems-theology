import DeckCensus.Projection

/-! A directed five-card score and its enumeration on increasing tuples. -/

namespace DeckPaths.FiveProjection

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

/-- Each occurrence in the list contributes separately to both degree counts. -/
def listWeight {α : Type*} (q : α → α → Bool) (l : List α) : ℕ :=
  ((l.map fun x => (1 + l.countP (q x) + 7 * l.countP (fun y => q y x)) ^ 3).sum) ^ 3

private def matrixWeight (m : DeckCensus.CardMatrix) : ℕ :=
  ((List.ofFn fun i : Fin m.length =>
    (1 + (m[i.val]?.getD []).countP id +
      7 * m.countP (fun row => row[i.val]?.getD false)) ^ 3).sum) ^ 3

private theorem matrixWeight_cardMatrix (q : Fin n → Fin n → Prop) [DecidableRel q]
    (l : List (Fin n)) :
    matrixWeight (cardMatrix q l) = listWeight (fun x y => decide (q x y)) l := by
  unfold matrixWeight cardMatrix listWeight
  simp only [List.length_map, Fin.val_cast]
  rw [← List.ofFn_getElem_eq_map l (fun x =>
    (1 + l.countP (fun y => decide (q x y)) + 7 * l.countP (fun y => decide (q y x))) ^ 3)]
  apply congrArg (fun t : List ℕ => t.sum ^ 3)
  apply congrArg List.ofFn
  funext i
  simp [List.countP_map, Function.comp_def]

private theorem listWeight_perm {α : Type*} (q : α → α → Bool) {a b : List α}
    (h : a.Perm b) : listWeight q a = listWeight q b := by
  simp only [listWeight, h.countP_eq]
  exact congrArg (fun x : ℕ => x ^ 3) ((h.map _).sum_eq)

private def weight (n : ℕ) : DeckCensus.CardWeight n ℕ where
  weight := matrixWeight
  perm q _ a b h := by
    rw [matrixWeight_cardMatrix, matrixWeight_cardMatrix]
    exact listWeight_perm _ h

/-- The sum of the scalar over every induced five-point set, with multiplicities. -/
def fiveScore (r : Fin n → Fin n → Prop) [DecidableRel r] : ℕ :=
  DeckCensus.projection (weight n) r 5

theorem fiveScore_eq_of_sameDeck (h : SameDeck r s 5) : fiveScore r = fiveScore s :=
  DeckCensus.projection_eq_of_sameDeck _ h

theorem fiveScore_eq_of_iso (e : r ≃r s) : fiveScore r = fiveScore s :=
  DeckCensus.projection_eq_of_iso _ e

/-- Enumerate each fixed-size subsequence once, presenting its points as a tuple. -/
def chooseSum {α : Type*} : (k : ℕ) → List α → ((Fin k → α) → ℕ) → ℕ
  | 0, _, f => f Fin.elim0
  | _ + 1, [], _ => 0
  | k + 1, a :: l, f =>
    chooseSum (k+1) l f + chooseSum k l (fun v => f (Fin.cons a v))

theorem chooseSum_eq_sublistsLen {α : Type*} (l : List α) (k : ℕ) (f : List α → ℕ) :
    chooseSum k l (fun v => f (List.ofFn v)) = ((l.sublistsLen k).map f).sum := by
  induction l generalizing k f with
  | nil =>
    cases k <;> simp [chooseSum]
  | cons a l ih =>
    cases k with
    | zero => simp [chooseSum]
    | succ k =>
      simp only [chooseSum, List.sublistsLen_succ_cons, List.map_append, List.sum_append,
        List.map_map, Function.comp_def]
      rw [ih]
      have hc (v : Fin k → α) : List.ofFn (Fin.cons a v) = a :: List.ofFn v := by
        rw [List.ofFn_succ]
        simp
      simp only [hc]
      exact congrArg (_ + ·) (ih k (fun t => f (a :: t)))

/-- Sum a callback over increasing five-tuples in the natural order. -/
def allFive (n : ℕ) (f : (Fin 5 → Fin n) → ℕ) : ℕ :=
  chooseSum 5 (List.finRange n) f

private theorem chooseSum_congr_sublist {α : Type*} (l : List α) (k : ℕ)
    (f g : (Fin k → α) → ℕ)
    (h : ∀ v, (List.ofFn v).Sublist l → f v = g v) : chooseSum k l f = chooseSum k l g := by
  induction l generalizing k f g with
  | nil =>
    cases k with
    | zero => exact h _ (by simp)
    | succ k => rfl
  | cons a l ih =>
    cases k with
    | zero => exact h _ (by simp)
    | succ k =>
      simp only [chooseSum]
      congr 1
      · apply ih
        exact fun v hv => h v (hv.cons a)
      · apply ih
        intro v hv
        apply h
        simpa [List.ofFn_succ] using hv.cons_cons a

/-- A lookup callback only needs to agree on the increasing tuples it receives. -/
theorem allFive_congr_increasing (n : ℕ) (f g : (Fin 5 → Fin n) → ℕ)
    (h : ∀ v, StrictMono v → f v = g v) : allFive n f = allFive n g := by
  apply chooseSum_congr_sublist
  intro v hv
  exact h v (List.pairwise_ofFn.mp ((List.sortedLT_finRange n).pairwise.sublist hv))

/-- Weight of a Boolean relation on the five tuple positions. -/
def fiveWeight (q : Fin 5 → Fin 5 → Bool) : ℕ :=
  listWeight q (List.ofFn id)

private theorem listWeight_map {α β : Type*} (q : β → β → Bool) (v : α → β) (l : List α) :
    listWeight q (l.map v) = listWeight (fun i j => q (v i) (v j)) l := by
  simp only [listWeight, List.map_map, List.countP_map, Function.comp_def]

theorem fiveScore_eq_allFive (r : Fin n → Fin n → Prop) [DecidableRel r] :
    fiveScore r = allFive n (fun v => fiveWeight (fun i j => decide (r (v i) (v j)))) := by
  have hw (v : Fin 5 → Fin n) : fiveWeight (fun i j => decide (r (v i) (v j))) =
      listWeight (fun i j => decide (r i j)) (List.ofFn v) := by
    simpa [fiveWeight, Function.comp_def] using
      (listWeight_map (fun i j => decide (r i j)) v (List.ofFn id)).symm
  simp only [hw, allFive, chooseSum_eq_sublistsLen, fiveScore,
    DeckCensus.projection_eq_list, weight, matrixWeight_cardMatrix, eventCards]

/-- Use an implementation specialized to the actual sorted labels of a card. -/
theorem fiveScore_eq_callback (r : Fin n → Fin n → Prop) [DecidableRel r]
    (f : (Fin 5 → Fin n) → ℕ)
    (h : ∀ v, StrictMono v → fiveWeight (fun i j => decide (r (v i) (v j))) = f v) :
    fiveScore r = allFive n f :=
  (fiveScore_eq_allFive r).trans (allFive_congr_increasing n _ _ h)

-- A bounded order whose only incomparable pair consists of points two and three.
example : allFive 5 (fun v => fiveWeight (fun i j =>
    decide (v i < v j ∧ ((v i).val ≠ 2 ∨ (v j).val ≠ 3)))) = 34037 ^ 3 := by decide

end DeckPaths.FiveProjection
