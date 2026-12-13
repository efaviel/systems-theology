import DeckFork.ForkGuardPlacement

/-! A directly checkable two-point orienting criterion using the indegrees of
two branch-specific successors. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open Finset
open scoped BigOperators Classical
noncomputable section

variable {m : ℕ} {P : BoundedCausalSet (Fin (m+1))} [DecidableRel P.before]

private def predEdge : Probe (ForkRoot ⊕ Fin 2) := fun _ A =>
  if A (Sum.inr 1) (Sum.inr 0) then 1 else 0

private theorem value {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (z : ForkRoot → Fin n) (u : Fin n)
    (unique : ∀ x, (r (z 1) x ∧ ¬r (z 2) x) ↔ x = u) :
    rooted r (requireExclusive predEdge) z = (inDeg r u : ℤ) := by
  let _ : DecidableEq (Fin 2) := fun i j => Classical.propDecidable (i=j)
  unfold rooted
  calc
    _ = ∑ p : Fin n × Fin n, if p.1 = u then (if r p.2 u then (1:ℤ) else 0) else 0 := by
      apply Fintype.sum_equiv (finTwoArrowEquiv (Fin n)) _ _
      intro f
      change (if decide (r (z 1) (f 0)) && !decide (r (z 2) (f 0)) then
        (if decide (r (f 1) (f 0)) then (1:ℤ) else 0) else 0) = _
      have select := unique (f 0)
      by_cases hit : f 0 = u
      · obtain ⟨yes,no⟩ := select.mpr hit
        rw [hit] at yes no ⊢
        simp [yes,no,hit]
      · have bad := select.not.mpr hit
        simpa [hit] using (ite_eq_right (by simpa using bad) :
          (if decide (r (z 1) (f 0)) && !decide (r (z 2) (f 0)) then
            (if decide (r (f 1) (f 0)) then (1:ℤ) else 0) else 0) = 0)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      rw [← Finset.sum_filter]
      simp [inDeg]

/-- Each branch has a unique successor outside the other's future. Distinct
indegrees of those successors then distinguish the branches in the nine-deck.
The branches themselves may have equal degree pairs. -/
theorem futurePivot_of_distinct_indegrees (F : MiddleFork P) (u v : Fin (m+1))
    (left : ∀ x, (P.before F.left x ∧ ¬P.before F.right x) ↔ x = u)
    (right : ∀ x, (P.before F.right x ∧ ¬P.before F.left x) ↔ x = v)
    (different : inDeg P.before u ≠ inDeg P.before v) : FuturePivot F := by
  have nt {a x : Fin (m+1)} (edge : P.before a x) : x ≠ P.bot := by
    intro h
    by_cases ab : a = P.bot
    · exact P.irrefl _ (ab ▸ h ▸ edge)
    · exact P.asymm (P.bot_before a ab) (h ▸ edge)
  obtain ⟨i,hu⟩ := skip_onto P (nt ((left u).2 rfl).1)
  obtain ⟨j,hv⟩ := skip_onto P (nt ((right v).2 rfl).1)
  have one (b : Bool) (x : Fin m) (q : Fin m) (h : ∀ y, (P.before (F.order b 1) y ∧
      ¬P.before (F.order b 2) y) ↔ y = skip P q) :
      (trimRel P (F.trimOrder b 1) x ∧ ¬trimRel P (F.trimOrder b 2) x) ↔ x=q := by
    simpa only [trimRel,F.skip_trimOrder,Function.Embedding.apply_eq_iff_eq] using h (skip P x)
  refine ⟨predEdge,?_⟩
  intro eq
  have l := value (trimRel P) (F.trimOrder false) i (fun x => one false x i (hu ▸ left))
  have r := value (trimRel P) (F.trimOrder true) j (fun x => one true x j (hv ▸ right))
  have deg : inDeg (trimRel P) i = inDeg (trimRel P) j := by exact_mod_cast l.symm.trans (eq.trans r)
  have di := trim_in (P:=P) i
  have dj := trim_in (P:=P) j
  rw [hu] at di
  rw [hv] at dj
  exact different (di.symm.trans ((congrArg (·+1) deg).trans dj))

#print axioms futurePivot_of_distinct_indegrees
end
end DeckFork
