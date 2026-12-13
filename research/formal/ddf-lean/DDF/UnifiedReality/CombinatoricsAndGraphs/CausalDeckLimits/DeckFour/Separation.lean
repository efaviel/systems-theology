import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckFour.Cover
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckFour.Moments

/-!
# Certifying separation by a sorted list

Check the two scores in lexicographic order, evaluating the four-deck sum
only on ties of the degree score. A tie of both scores must exhibit a
permutation to the order dual. The fixed permutation below is sufficient
for the lone tie in the seven-event interior table.
-/

namespace DeckFour

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

set_option maxHeartbeats 2000000

def boundedEdge (n a i j : ℕ) : Bool :=
  (i == 0 && decide (0 < j)) ||
  (decide (i < n+1) && j == n+1) ||
  (decide (1 ≤ i) && decide (i ≤ n) && decide (1 ≤ j) && decide (j ≤ n) &&
    edge a (i-1) (j-1))

def bounded (n a : ℕ) (i j : Fin (n+2)) : Prop := boundedEdge n a i.val j.val = true

instance (n a : ℕ) : DecidableRel (bounded n a) := fun i j =>
  inferInstanceAs (Decidable (boundedEdge n a i.val j.val = true))

theorem bounded_eq (n a : ℕ) : bounded n a = addBoundsRel (rel n a) := by
  funext i j
  simp [bounded, boundedEdge, addBoundsRel, rel, and_assoc]
  tauto

def D (n z : ℕ) := degreeMoment (bounded n (code z))
def Q (n z : ℕ) := deckMoment (bounded n (code z))
def E (n z : ℕ) := rel n (code z)

def Step (n a b : ℕ) : Prop :=
  D n a < D n b ∨
  (D n a = D n b ∧ (Q n a < Q n b ∨
    (Q n a = Q n b ∧ IsoOrDual (E n a) (E n b))))

instance (n : ℕ) : Trans (Step n) (Step n) (Step n) where
  trans := by
    intro a b c hab hbc
    rcases hab with h | ⟨h,j | ⟨j,k⟩⟩ <;> rcases hbc with h' | ⟨h',j' | ⟨j',k'⟩⟩
    all_goals first
      | exact Or.inl (by omega)
      | exact Or.inr ⟨h.trans h', Or.inl (by omega)⟩
      | exact Or.inr ⟨h.trans h', Or.inr ⟨j.trans j', k.trans k'⟩⟩

def stepCheck (n a b : ℕ) : Bool :=
  decide (D n a < D n b) ||
    (D n a == D n b && (decide (Q n a < Q n b) ||
      (Q n a == Q n b &&
        isoCheck n (edge (code a)) (fun i j => edge (code b) j i) 42798)))

theorem stepCheck_sound {n a b : ℕ} (h : stepCheck n a b = true) : Step n a b := by
  simp only [stepCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with h | ⟨d, q | ⟨q,e⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨d, Or.inl q⟩
  · exact Or.inr ⟨d, Or.inr ⟨q, Or.inr (isoCheck_sound e)⟩⟩

def orderedFrom (n : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: t => stepCheck n a b && orderedFrom n b t

def ordered (n : ℕ) : List ℕ → Bool
  | [] => true
  | a :: t => orderedFrom n a t

theorem ordered_sound {n : ℕ} {l : List ℕ} (h : ordered n l = true) :
    l.Pairwise (Step n) := by
  apply List.isChain_iff_pairwise.mp
  cases l with
  | nil => exact .nil
  | cons a t =>
    change orderedFrom n a t = true at h
    induction t generalizing a with
    | nil => exact .singleton _
    | cons b t ih =>
      rw [orderedFrom, Bool.and_eq_true] at h
      exact List.isChain_cons_cons.mpr ⟨stepCheck_sound h.1, ih b h.2⟩

theorem iso_of_equal {n a b : ℕ} {l : List ℕ} (h : ordered n l = true)
    (ha : a ∈ l) (hb : b ∈ l) (hd : D n a = D n b) (hq : Q n a = Q n b) :
    IsoOrDual (E n a) (E n b) := by
  have aux {x y : ℕ} (s : Step n x y) (d : D n x = D n y) (q : Q n x = Q n y) :
      IsoOrDual (E n x) (E n y) := by
    rcases s with hlt | ⟨_,hlt | ⟨_,hi⟩⟩
    · exact False.elim (hlt.ne d)
    · exact False.elim (hlt.ne q)
    · exact hi
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hb
  have hp := List.pairwise_iff_getElem.mp (ordered_sound h)
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact aux (hp i j hi hj hlt) hd hq
  · subst j
    exact IsoOrDual.refl _
  · exact (aux (hp j i hj hi hgt) hd.symm hq.symm).symm

theorem classified {n : ℕ} {t : Table} (ht : Covers n t)
    (A : BoundedCausalSet (Fin (n+2))) :
    ∃ z ∈ t.flatten, Nonempty (A.before ≃r bounded n (code z)) := by
  obtain ⟨r, hu, htr, ⟨e⟩⟩ := A.exists_iso_addBounds (m := n) (Fintype.card_fin _)
  obtain ⟨z, hz, ⟨f⟩⟩ := ht r hu htr
  refine ⟨z,hz,?_⟩
  rw [bounded_eq]
  exact ⟨e.trans (addBoundsRel_congr f)⟩

theorem separation {n : ℕ} {t : Table} (ht : Covers n t)
    (ho : ordered n t.flatten = true) (A B : BoundedCausalSet (Fin (n+2)))
    [DecidableRel A.before] [DecidableRel B.before]
    (hd : degreeMoment A.before = degreeMoment B.before)
    (hq : deckMoment A.before = deckMoment B.before) :
    IsoOrDual A.before B.before := by
  obtain ⟨a,ha,⟨e⟩⟩ := classified ht A
  obtain ⟨b,hb,⟨f⟩⟩ := classified ht B
  have hd' : D n a = D n b := by
    unfold D degreeMoment
    rw [← degreeProfile_congr e, ← degreeProfile_congr f]
    exact hd
  have hq' : Q n a = Q n b := (deckMoment_congr e).symm.trans (hq.trans (deckMoment_congr f))
  have hab := addBoundsRel_isoOrDual (iso_of_equal ho ha hb hd' hq')
  unfold E at hab
  rw [← bounded_eq, ← bounded_eq] at hab
  exact IsoOrDual.trans (Or.inl ⟨e⟩) (hab.trans (Or.inl ⟨f.symm⟩))

end DeckFour
