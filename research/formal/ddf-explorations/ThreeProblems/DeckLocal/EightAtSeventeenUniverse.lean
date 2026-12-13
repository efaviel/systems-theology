import DeckLocal.EightAtSeventeenEvidence
import DeckLocal.ComponentsConnected
import DeckFour.FiveClassified8

/-! Recognition of rigid, disconnected and non-reduced entries of the
existing eight-vertex poset catalogue. A ranked fixed-point certificate
can be checked directly from degrees and comparisons to earlier points. -/

namespace DeckLocal.EightAtSeventeen.Universe

open Evidence DeckLocal.RigidCore

def twinTest (a z : ℕ) : Bool :=
  let x := digit z (0 : Fin 2)
  let y := digit z (1 : Fin 2)
  decide (x ≠ y ∧ ∀ i : V, key a x i = key a y i ∧ key a i x = key a i y)

theorem twins {a z : ℕ} (hc : twinTest a z = true) : ¬TwinFree (Rel a) := by
  obtain ⟨ne,eq⟩ := of_decide_eq_true hc
  intro free
  apply ne
  apply free
  funext i
  exact Prod.ext (propext (Bool.eq_iff_iff.mp (eq i).1)) (propext (Bool.eq_iff_iff.mp (eq i).2))

def cutTest (a z : ℕ) : Bool :=
  z.testBit 0 &&
  decide (∃ i : V, z.testBit i.val = false) &&
  decide (∀ i j : V, Rel a i j → z.testBit i.val = z.testBit j.val)

theorem cut {a z : ℕ} (hc : cutTest a z = true) : ¬Components.Connected (Rel a) := by
  obtain ⟨h,edges⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨zero,ex⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨x,hx⟩ := of_decide_eq_true ex
  intro conn
  have stable {i j : V} (walk : Relation.EqvGen (Rel a) i j) : z.testBit i.val = z.testBit j.val := by
    induction walk with
    | rel i j h => exact of_decide_eq_true edges i j h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h k => exact h.trans k
  have conflict := stable (conn.2 0 x)
  change z.testBit 0 = _ at conflict
  simp only [zero,hx] at conflict
  contradiction

def ranked (a z : ℕ) : Bool :=
  decide (∀ i j : V, degree a i = degree a j →
    (∀ l : V, (digit z l).val < (digit z i).val →
      key a i l = key a j l ∧ key a l i = key a l j) → i = j)

theorem rigid_of_rank {a z : ℕ} (hc : ranked a z = true) : Rigid (Rel a) := by
  intro g
  have holds (n : ℕ) : ∀ x : V, (digit z x).val = n → g x = x := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx
      symm
      apply of_decide_eq_true hc x (g x) (degree_preserved a g x)
      intro l lt
      have fixed := ih _ (lt.trans_eq hx) l rfl
      have left : key a (g x) (g l) = key a x l := Bool.eq_iff_iff.mpr g.map_rel_iff
      have right : key a (g l) (g x) = key a l x := Bool.eq_iff_iff.mpr g.map_rel_iff
      rw [fixed] at left right
      exact ⟨left.symm,right.symm⟩
  exact fun i => holds _ i rfl

def idCode := 16434824

private theorem id_digit : ∀ i : V, digit idCode i = i := by decide +kernel

theorem rigid_of_cover {a : ℕ} (hc : fullCover a [idCode] = true) : Rigid (Rel a) := by
  intro g
  obtain ⟨p,hp,eq⟩ := list_autos hc g
  obtain rfl := List.mem_singleton.mp hp
  exact fun i => (eq i).trans (id_digit i)

def classify (names : List ℕ) (i a token : ℕ) : Bool :=
  let val := token / 5
  if token%5 = 0 then names[val]? == some i
  else if token%5 = 1 then twinTest a val
  else if token%5 = 2 then cutTest a val
  else if token%5 = 3 then ranked a val
  else fullCover a [idCode]

theorem classify_sound {names : List ℕ} {i a token : ℕ} (hc : classify names i a token = true)
    (free : TwinFree (Rel a)) (conn : Components.Connected (Rel a)) : i ∈ names ∨ Rigid (Rel a) := by
  dsimp only [classify] at hc
  split at hc
  · exact Or.inl (List.mem_iff_getElem?.mpr ⟨_,eq_of_beq hc⟩)
  split at hc
  · exact (twins hc free).elim
  split at hc
  · exact (cut hc conn).elim
  split at hc
  · exact Or.inr (rigid_of_rank hc)
  · exact Or.inr (rigid_of_cover hc)

#print axioms classify_sound

end DeckLocal.EightAtSeventeen.Universe
