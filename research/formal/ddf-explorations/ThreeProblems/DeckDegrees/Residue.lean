import Mathlib

/-! A seven-residue integer table of total mass zero and absolute mass at most
four is recovered from its two nonconstant power moments modulo seven. -/

namespace ThreeProblems.DeckDegrees

open Finset

private def choices (b : ℕ) : List ℤ :=
  (List.range (b+1)).map Int.ofNat ++ (List.range b).map Int.negSucc

private theorem mem_choices (a : ℤ) (b : ℕ) (ha : a.natAbs ≤ b) : a ∈ choices b := by
  cases a with
  | ofNat n =>
    apply List.mem_append_left
    apply List.mem_map.mpr
    exact ⟨n, List.mem_range.mpr (by simp at ha; omega), rfl⟩
  | negSucc n =>
    apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨n, List.mem_range.mpr (by change n+1 ≤ b at ha; omega), rfl⟩

private def smallVectors : ℕ → ℕ → List (List ℤ)
  | 0, _ => [[]]
  | n+1, b => (choices b).flatMap fun k =>
    (smallVectors n (b - k.natAbs)).map (k :: ·)

private theorem mem_smallVectors (l : List ℤ) (b : ℕ) (hb : (l.map Int.natAbs).sum ≤ b) :
    l ∈ smallVectors l.length b := by
  induction l generalizing b with
  | nil => simp [smallVectors]
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons] at hb
    apply List.mem_flatMap.mpr
    refine ⟨k, mem_choices k b (by omega), List.mem_map.mpr ?_⟩
    exact ⟨ks, ih _ (by omega), rfl⟩

private def fromList (l : List ℤ) (r : Fin 7) : ℤ :=
  if h : r.val < l.length then l[r.val] else 0

private theorem fromList_ofFn (v : Fin 7 → ℤ) : fromList (List.ofFn v) = v := by
  funext r
  fin_cases r <;> rfl

private def smallProperty (v : Fin 7 → ℤ) : Prop :=
  (∑ r, v r) = 0 →
  (∑ r, (r.val : ℤ) * v r) % 7 = 0 →
  (∑ r, ((r.val.choose 2 : ℕ) : ℤ) * v r) % 7 = 0 →
  ∀ r, v r = 0

private instance (v : Fin 7 → ℤ) : Decidable (smallProperty v) := by
  unfold smallProperty
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem small_checked :
    (smallVectors 7 4).all (fun l => decide (smallProperty (fromList l))) = true := by decide +kernel

theorem seven_sparse (w : Fin 7 → ℤ) (hm : (∑ r, |w r|) ≤ 4)
    (hs : (∑ r, w r) = 0) (hf : (∑ r, (r.val : ℤ) * w r) % 7 = 0)
    (hq : (∑ r, ((r.val.choose 2 : ℕ) : ℤ) * w r) % 7 = 0) : ∀ r, w r = 0 := by
  have hn : (∑ r, (w r).natAbs) ≤ 4 := by
    exact_mod_cast (show ((∑ r, (w r).natAbs) : ℤ) ≤ 4 by simpa using hm)
  have h := mem_smallVectors (List.ofFn w) 4 (by simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_apply] using hn)
  rw [List.length_ofFn] at h
  have ok := of_decide_eq_true (List.all_eq_true.mp small_checked _ h)
  rw [fromList_ofFn] at ok
  exact ok hs hf hq

end ThreeProblems.DeckDegrees
