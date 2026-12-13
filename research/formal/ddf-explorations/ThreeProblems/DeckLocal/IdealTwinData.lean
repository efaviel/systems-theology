import DeckLocal.IdealMinority
import DeckLocal.IdealForkAlgebra
import DeckLocal.IdealForkMoments

/-! The four exclusive predecessor classes of a pair of exceptional columns
after aligning vertex degrees. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

variable {α : Type} [Fintype α] {r s : α → α → Prop} [DecidableRel r] [DecidableRel s] {c d : α}

structure TwoColumns (r s : α → α → Prop) [DecidableRel r] [DecidableRel s] (c d : α) : Prop where
  distinct : c ≠ d
  outgoing : ∀ x, outDeg r x = outDeg s x
  incoming : ∀ x, inDeg r x = inDeg s x
  away : ∀ x y, y ≠ c → y ≠ d → (r x y ↔ s x y)

theorem two_terms {M : Type*} [AddCancelCommMonoid M] (c d : α) (ne : c≠d)
    (f g : α → M) (eqn : (∑ x, f x) = ∑ x, g x)
    (away : ∀ x, x≠c → x≠d → f x=g x) : f c+f d=g c+g d := by
  classical
  let U := (univ.erase c).erase d
  have hd : d∈univ.erase c := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have split (F : α → M) : (∑ x, F x) = (∑ x∈U,F x)+(F c+F d) := by
    rw [← sum_erase_add univ F (mem_univ c),← sum_erase_add (univ.erase c) F hd]
    dsimp [U]
    ac_rfl
  have rest : (∑ x∈U,f x) = ∑ x∈U,g x := by
    refine sum_congr rfl (fun x hx => ?_)
    obtain ⟨xd,hc⟩ := mem_erase.mp hx
    exact away x (mem_erase.mp hc).1 xd
  rw [split f,split g,rest] at eqn
  exact add_left_cancel eqn

def mark (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

theorem TwoColumns.places (h : TwoColumns r s c d) (x : α) :
    mark (r x c)+mark (r x d)=mark (s x c)+mark (s x d) := by
  apply two_terms c d h.distinct
  · simpa [mark,outDeg] using h.outgoing x
  · intro y yc yd
    simp only [mark,h.away x y yc yd]

def lost (r s : α → α → Prop) [DecidableRel r] [DecidableRel s] (c : α) : Finset α :=
  univ.filter fun x => r x c ∧ ¬s x c

def kept (r s : α → α → Prop) [DecidableRel r] [DecidableRel s] (c d : α) : Finset α :=
  univ.filter fun x => r x c ∧ ¬r x d ∧ s x c

def shared (r : α → α → Prop) [DecidableRel r] (c d : α) : Finset α :=
  univ.filter fun x => r x c ∧ r x d

@[simp] theorem mem_lost {x : α} : x∈lost r s c ↔ r x c ∧ ¬s x c := by simp [lost]
@[simp] theorem mem_kept {x : α} : x∈kept r s c d ↔ r x c ∧ ¬r x d ∧ s x c := by simp [kept]

theorem TwoColumns.loss_data (h : TwoColumns r s c d) {x : α} (hx : x∈lost r s c) :
    r x c ∧ ¬r x d ∧ ¬s x c ∧ s x d := by
  obtain ⟨rc,sc⟩ := mem_lost.mp hx
  have places := h.places x
  by_cases rd : r x d <;> by_cases sd : s x d <;> simp_all [mark]

theorem TwoColumns.swap (h : TwoColumns r s c d) : TwoColumns s r c d :=
  ⟨h.distinct,fun x => (h.outgoing x).symm,fun x => (h.incoming x).symm,
    fun x y yc yd => (h.away x y yc yd).symm⟩

theorem TwoColumns.agree_outside_loss (h : TwoColumns r s c d) {x : α}
    (minus : x∉lost r s c) (plus : x∉lost s r c) (y : α) : r x y ↔ s x y := by
  have together : r x c ↔ s x c := by
    simp only [mem_lost,not_and,not_not] at minus plus
    exact ⟨minus,plus⟩
  by_cases yc : y=c
  · exact yc ▸ together
  by_cases yd : y=d
  · subst y
    have places := h.places x
    by_cases rc : r x c <;> by_cases rd : r x d <;> by_cases sd : s x d <;> simp_all [mark]
  exact h.away x y yc yd

theorem TwoColumns.down_away (h : TwoColumns r s c d) (i : ℕ) {y : α}
    (yc : y≠c) (yd : y≠d) : downPower r i y=downPower s i y := by
  unfold downPower
  apply sum_congr rfl
  intro x _
  simp only [h.away x y yc yd,h.incoming x]

theorem TwoColumns.down_parts (h : TwoColumns r s c d) (i : ℕ) :
    let W := fun T => powers T (inDeg r) i
    let J := W (shared r c d)
    let A := W (lost r s c)
    let B := W (lost s r c)
    let C := W (kept r s c d)
    let D := W (kept r s d c)
    (downPower r i c : ℤ)=J+A+C ∧ (downPower r i d : ℤ)=J+B+D ∧
      (downPower s i c : ℤ)=J+B+C ∧ (downPower s i d : ℤ)=J+A+D := by
  classical
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    simp only [downPower,powers,shared,lost,kept,sum_filter,Nat.cast_sum,Nat.cast_ite,
      Nat.cast_pow,Nat.cast_zero,← sum_add_distrib,← h.incoming]
    apply sum_congr rfl
    intro x _
    have cells := h.places x
    by_cases rc : r x c <;> by_cases rd : r x d <;> by_cases sc : s x c <;>
      by_cases sd : s x d <;> simp_all [mark]

theorem TwoColumns.equal_losses (h : TwoColumns r s c d) : (lost r s c).card=(lost s r c).card := by
  classical
  let A := univ.filter (fun x => r x c)
  let B := univ.filter (fun x => s x c)
  have eqn : A.card=B.card := h.incoming c
  have left : A\B=lost r s c := by ext x; simp [A,B]
  have right : B\A=lost s r c := by ext x; simp [A,B]
  rw [← left,← right]
  exact card_sdiff_comm eqn

theorem TwoColumns.vanish (h : TwoColumns r s c d) (i j : ℕ)
    (fork : (∑ y, downPower r i y * downPower r j y) = ∑ y, downPower s i y * downPower s j y) :
    let F := inDeg r
    let A := lost r s c
    let B := lost s r c
    let C := kept r s c d
    let D := kept r s d c
    (powers A F i-powers B F i)*(powers C F j-powers D F j) +
      (powers C F i-powers D F i)*(powers A F j-powers B F j)=0 := by
  have eq := two_terms c d h.distinct _ _ fork (fun y yc yd =>
    congrArg₂ (·*·) (h.down_away i yc yd) (h.down_away j yc yd))
  have z : (downPower r i c : ℤ)*downPower r j c+(downPower r i d : ℤ)*downPower r j d =
      (downPower s i c : ℤ)*downPower s j c+(downPower s i d : ℤ)*downPower s j d := by
    exact_mod_cast eq
  obtain ⟨ri,di,si,ti⟩ := h.down_parts i
  obtain ⟨rj,dj,sj,tj⟩ := h.down_parts j
  rw [ri,di,si,ti,rj,dj,sj,tj] at z
  dsimp only
  linear_combination z

#print axioms TwoColumns.vanish

end DeckLocal.Ideal

