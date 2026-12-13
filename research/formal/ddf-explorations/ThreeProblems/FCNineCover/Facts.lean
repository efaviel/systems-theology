import FCNineCover.Invariant

namespace ThreeProblems.FCNineCover

def checkFacts (n : ℕ) (value : List ℕ → ℕ) (allowed : ℕ → Bool)
    (rows : List (List ℕ)) : Bool :=
  rows.all fun A => decide A.Nodup && A.all (fun a => decide (a < 2^n)) && allowed (value A)

theorem facts_of_check {n : ℕ} {value : List ℕ → ℕ} {allowed : ℕ → Bool}
    {rows : List (List ℕ)} (ok : checkFacts n value allowed rows = true) :
    ∀ A ∈ rows, Good n A ∧ allowed (value A) = true := by
  simpa only [checkFacts, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Good] using ok

def Checked (n : ℕ) (value : List ℕ → ℕ) (allowed : ℕ → Bool)
    (keep : Array (List ℕ)) (blocks : List ℕ) (parents : List (List ℕ)) : Prop :=
  ∀ A ∈ parents, ∀ g ∈ blocks, ∃ w, branch n value allowed keep A g w

theorem checked_of_layer {n : ℕ} {value : List ℕ → ℕ} {allowed : ℕ → Bool}
    {keep : Array (List ℕ)} {blocks : List ℕ} {parents : List (List ℕ)} {ws : List (ℕ × List ℕ)}
    (ok : layer n value allowed keep blocks parents ws) : Checked n value allowed keep blocks parents :=
  fun _ hr _ hg => layer_at ok hr hg

theorem Checked.join {n : ℕ} {value : List ℕ → ℕ} {allowed : ℕ → Bool}
    {keep : Array (List ℕ)} {blocks : List ℕ} {l r : List (List ℕ)}
    (hl : Checked n value allowed keep blocks l) (hr : Checked n value allowed keep blocks r) :
    Checked n value allowed keep blocks (l++r) := by
  intro A h
  rcases List.mem_append.mp h with h | h
  · exact hl A h
  · exact hr A h

end ThreeProblems.FCNineCover
