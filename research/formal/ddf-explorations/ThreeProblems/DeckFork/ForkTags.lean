import DeckFork.ForkMarker

/-! The nine-deck determines every one-point attachment type to the entire fork,
with a single coherent global choice of orientation. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

/-- Each coordinate records equality, strict precedence, and strict succession
with respect to one of the three marked middle vertices. -/
abbrev ForkTag := ForkRoot → Bool × Bool × Bool

def attachTag {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (z : ForkRoot → Fin n)
    (x : Fin n) : ForkTag :=
  fun i => (decide (x = z i), decide (r x (z i)), decide (r (z i) x))

def tagProbe (u : ForkTag) : Probe (ForkRoot ⊕ Fin 1) := fun E A =>
  if (fun i => (E (Sum.inr 0) (Sum.inl i), A (Sum.inr 0) (Sum.inl i),
    A (Sum.inl i) (Sum.inr 0))) = u then 1 else 0

theorem rooted_tagProbe {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (z : ForkRoot → Fin n) (u : ForkTag) :
    rooted r (tagProbe u) z = (Fintype.card {x // attachTag r z x = u} : ℤ) := by
  let _ : DecidableEq (Fin 1) := fun a b => Classical.propDecidable (a = b)
  unfold rooted
  calc
    _ = ∑ x : Fin n, if attachTag r z x = u then (1 : ℤ) else 0 := by
      apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _
      intro y
      rfl
    _ = _ := by
      rw [← Finset.sum_filter,Fintype.card_subtype]
      simp

/-- The label preserving equivalence includes all vertices, even the bounds.
Its middle images agree with the single orientation found by the nine-deck. -/
theorem align_tags {n k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (F : MiddleFork P) (G : MiddleFork Q)
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ n) (hk : 9 ≤ k) :
    ∃ (flip : Bool) (e : Equiv.Perm (Fin n)), ∀ x,
      attachTag Q.before (G.order flip) (e x) = attachTag P.before (F.order false) x := by
  let R (i : ForkTag) : Probe (ForkRoot ⊕ Fin 1) := tagProbe i
  have budget (i j : ForkTag) : Fintype.card ForkRoot + Fintype.card ForkWitness + 1 + 1 ≤ k := by
    simpa [ForkRoot,ForkWitness] using hk
  have h := align_marked_profiles (arity := fun _ : ForkTag => 1) deck hkn forkMarker F.marker G.marker
    F.weight_pos.ne' R budget
  obtain ⟨flip,same⟩ : ∃ b : Bool, profile P.before R (F.order false) = profile Q.before R (G.order b) := by
    rcases h with h | h
    · exact ⟨false,h.1⟩
    · exact ⟨true,h.1⟩
  have cards (t : ForkTag) : Fintype.card {x // attachTag P.before (F.order false) x = t} =
      Fintype.card {x // attachTag Q.before (G.order flip) x = t} := by
    have eq := congrFun same t
    change rooted P.before (tagProbe t) _ = rooted Q.before (tagProbe t) _ at eq
    rw [rooted_tagProbe,rooted_tagProbe] at eq
    exact_mod_cast eq
  let piece t := Fintype.equivOfCardEq (cards t)
  exact ⟨flip,Equiv.ofFiberEquiv piece,Equiv.ofFiberEquiv_map piece⟩

def outsideProbe : Probe (ForkRoot ⊕ Fin 2) := fun E A =>
  if (∀ i : ForkRoot, E (Sum.inr 0) (Sum.inl i) = false) ∧
     (∀ i : ForkRoot, E (Sum.inr 1) (Sum.inl i) = false) ∧
     A (Sum.inr 0) (Sum.inr 1) = true then 1 else 0

def away {n : ℕ} (z : ForkRoot → Fin n) (x : Fin n) : Prop := ∀ i, x ≠ z i

theorem MiddleFork.away_iff {n : ℕ} {P : BoundedCausalSet (Fin n)} [DecidableRel P.before]
    (F : MiddleFork P) (flip : Bool) (x : Fin n) : away (F.order flip) x ↔ ¬ IsMiddle P.before x := by
  rw [F.exhaustive]
  have av (a b c : Fin n) : away ![a,b,c] x ↔ x ≠ a ∧ x ≠ b ∧ x ≠ c := by
    constructor
    · intro h
      exact ⟨h 0,h 1,h 2⟩
    · rintro ⟨ha,hb,hc⟩ i
      fin_cases i <;> assumption
  cases flip <;> simp [av, not_or, and_comm]

def outsidePairs {n : ℕ} (P : BoundedCausalSet (Fin n)) [DecidableRel P.before] :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => ¬IsMiddle P.before p.1 ∧ ¬IsMiddle P.before p.2 ∧ P.before p.1 p.2

private def pairFunEquiv (α : Type) : (Fin 2 → α) ≃ α × α where
  toFun f := (f 0,f 1)
  invFun x := ![x.1,x.2]
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv x := by cases x; rfl

theorem rooted_outsideProbe {n : ℕ} {P : BoundedCausalSet (Fin n)} [DecidableRel P.before]
    (F : MiddleFork P) (flip : Bool) :
    rooted P.before outsideProbe (F.order flip) = ((outsidePairs P).card : ℤ) := by
  let _ : DecidableEq (Fin 2) := fun a b => Classical.propDecidable (a = b)
  unfold rooted
  have eval (p : Fin n × Fin n) : evalProbe P.before outsideProbe
      (Sum.elim (F.order flip) ((pairFunEquiv (Fin n)).symm p)) =
      if ¬IsMiddle P.before p.1 ∧ ¬IsMiddle P.before p.2 ∧ P.before p.1 p.2 then (1 : ℤ) else 0 := by
    have au (x : Fin n) : (∀ i, decide (x = F.order flip i) = false) ↔ ¬IsMiddle P.before x := by
      exact (forall_congr' fun _ => decide_eq_false_iff_not).trans (F.away_iff flip x)
    change (if (∀ i, decide (p.1 = F.order flip i) = false) ∧
        (∀ i, decide (p.2 = F.order flip i) = false) ∧ decide (P.before p.1 p.2) = true then (1 : ℤ)
        else 0) = _
    have iff := and_congr (au p.1) (and_congr (au p.2) (decide_eq_true_iff (p := P.before p.1 p.2)))
    by_cases hit : ¬IsMiddle P.before p.1 ∧ ¬IsMiddle P.before p.2 ∧ P.before p.1 p.2
    · exact (ite_eq_left (iff.mpr hit)).trans (ite_eq_left hit).symm
    · exact (ite_eq_right (iff.not.mpr hit)).trans (ite_eq_right hit).symm
  calc
    _ = ∑ p : Fin n × Fin n, if ¬IsMiddle P.before p.1 ∧ ¬IsMiddle P.before p.2 ∧
        P.before p.1 p.2 then (1 : ℤ) else 0 := by
      apply Fintype.sum_equiv (pairFunEquiv (Fin n)) _ _
      intro y
      simpa only [Equiv.symm_apply_apply] using eval (pairFunEquiv (Fin n) y)
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [outsidePairs]

/-- The comparison count on all nonmiddle vertices is determined by the
nine-deck without first identifying any of the extremal vertices by degree. -/
theorem outside_pairs_card_eq {n k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (F : MiddleFork P) (G : MiddleFork Q)
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ n) (hk : 9 ≤ k) :
    (outsidePairs P).card = (outsidePairs Q).card := by
  have eq := marked_sum_eq deck hkn forkMarker F.marker G.marker F.weight_pos.ne'
    outsideProbe (by simpa [ForkRoot,ForkWitness] using hk)
  simp only [rooted_outsideProbe] at eq
  omega

#print axioms align_tags
#print axioms outside_pairs_card_eq
end
end DeckFork
