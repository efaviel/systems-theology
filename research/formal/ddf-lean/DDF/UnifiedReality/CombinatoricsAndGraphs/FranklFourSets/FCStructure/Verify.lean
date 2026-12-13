import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

/-!
# Local certificates for four-uniform Frankl forcing

A leaf receives credit for every positive-share set already known present and every
negative-share set already known absent. A split tests membership of a set. A force
instruction uses either union closure or stability under a generator. Integers in
the certificate are untrusted data. The two rules and the credit bound are proved
below independently of how the search tree was found.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

def byte (t i : ℕ) : ℕ := (t >>> (8*i)) &&& 255

/-- Masks use one bit per subset. The two score tables store one byte per subset.
A force node uses 13 bits. A split uses 27 bits including the length of its left
subtree. A zero budget is a successful leaf. -/
def replay (N G p m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, need => need == 0
  | k+1, code, F, U, need =>
    need == 0 ||
    (let a := (code >>> 1) &&& 63
     if code.testBit 0 then
       let b := (code >>> 7) &&& 63
       let x := a ||| b
       decide (x < N) && F.testBit a && (F ||| G).testBit b && !F.testBit x &&
         (U.testBit x || replay N G p m k (code >>> 13) (F ||| 2^x) (U ||| 2^x)
            (need - byte p x))
     else
       let j := (code >>> 7) &&& 1048575
       decide (a < N) && !U.testBit a &&
         replay N G p m k ((code >>> 27) % (2^j)) (F ||| 2^a) (U ||| 2^a)
            (need - byte p a) &&
         replay N G p m k (code >>> (27+j)) F (U ||| 2^a) (need - byte m a))

section Soundness
variable {N G p m : ℕ} (B : ℕ → Prop) [DecidablePred B]

def leftCredit (N p m U : ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, if U.testBit i then 0 else if B i then byte p i else byte m i

theorem leftCredit_step {U x : ℕ} (hx : x < N) (hu : U.testBit x = false) :
    leftCredit B N p m U = (if B x then byte p x else byte m x) +
      leftCredit B N p m (U ||| 2^x) := by
  unfold leftCredit
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hx)]
  conv_rhs =>
    rhs
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hx)]
  simp only [hu, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow,
    decide_true, Bool.or_true, zero_add]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hxi := (Finset.ne_of_mem_erase hi).symm
  simp [hxi]

theorem replay_sound
    (closed : ∀ a b, B a → B b → B (a ||| b))
    (stable : ∀ a b, B a → G.testBit b = true → B (a ||| b))
    {k code F U need : ℕ}
    (yes : ∀ i, F.testBit i = true → B i)
    (no : ∀ i, U.testBit i = true → B i → F.testBit i = true)
    (ok : replay N G p m k code F U need = true) :
    need ≤ leftCredit B N p m U := by
  induction k generalizing code F U need with
  | zero =>
    simp [replay] at ok
    exact ok ▸ Nat.zero_le _
  | succ k ih =>
    have takeYes {x t : ℕ} (hx : x < N) (hu : U.testBit x = false) (hb : B x)
        (h : replay N G p m k t (F ||| 2^x) (U ||| 2^x) (need - byte p x) = true) :
        need ≤ leftCredit B N p m U := by
      have r := ih (code := t) (F := F ||| 2^x) (U := U ||| 2^x) (need := need - byte p x)
        (by
          intro i hi
          simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hi
          rcases hi with hi | rfl
          · exact yes i hi
          · exact hb)
        (by
          intro i hi hbi
          simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hi ⊢
          exact hi.imp_left fun hui => no i hui hbi) h
      rw [leftCredit_step B hx hu, ite_eq_left hb]
      omega
    simp only [replay, Bool.or_eq_true, beq_iff_eq] at ok
    rcases ok with h | h
    · exact h ▸ Nat.zero_le _
    split at h
    · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        Nat.testBit_or] at h
      obtain ⟨⟨⟨⟨hx,ha⟩,hb⟩,hf⟩,h⟩ := h
      have hit := yes _ ha
      have joined := hb.elim (fun h' => closed _ _ hit (yes _ h')) (stable _ _ hit)
      rcases h with hu | h
      · have bad := no _ hu joined
        simp [bad] at hf
      · apply takeYes hx _ joined h
        by_contra! hu
        exact Bool.false_ne_true (hf.symm.trans (no _ (by simpa using hu) joined))
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      obtain ⟨⟨⟨hx,hu⟩,ht⟩,hf⟩ := h
      let a := (code >>> 1) &&& 63
      by_cases hb : B a
      · exact takeYes hx hu hb ht
      · have r := ih yes (U := U ||| 2^a) (by
          intro i hi hbi
          simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hi
          rcases hi with hi | heq
          · exact no i hi hbi
          · exact (hb (heq ▸ hbi)).elim) hf
        rw [leftCredit_step B hx hu, ite_eq_right hb]
        change need - byte m a ≤ leftCredit B N p m (U ||| 2^a) at r
        change need ≤ byte m a + leftCredit B N p m (U ||| 2^a)
        omega

end Soundness

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure

