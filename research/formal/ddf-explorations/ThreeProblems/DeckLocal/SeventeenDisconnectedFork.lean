import DeckLocal.SeventeenDisconnectedUniversal
import DeckLocal.SeventeenDisconnectedActive

/-! Counting each unordered pair of maximal tips once in a rooted fork. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Components DeckLocal.Overlaps
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness

def ForkRel (i j : Fin 3) := i=0 ∧ j≠0
instance : DecidableRel ForkRel := fun i j => inferInstanceAs (Decidable (i=0 ∧ j≠0))
abbrev forkShape := Diagram ForkRel

def tipSwap : Equiv.Perm (Fin 3) := Equiv.swap 1 2

@[simp] theorem swap_root : tipSwap 0=0 := by decide
@[simp] theorem swap_first : tipSwap 1=2 := by decide
@[simp] theorem swap_second : tipSwap 2=1 := by decide
@[simp] theorem swap_swap_tip (i : Fin 3) : tipSwap (tipSwap i)=i := Equiv.swap_apply_self .. 

def swapped {A : Type} (f : Fin 3 → A) (i : Fin 3) := f (tipSwap i)
@[simp] theorem swapped_self {A : Type} (f : Fin 3 → A) : swapped (swapped f)=f := by funext i; simp [swapped]

variable {n : ℕ} {r : Fin n → Fin n → Prop} [DecidableRel r]

theorem fork_swap_copy {a : Fin 3 → Fin n} (ok : IsCopy forkShape r a) : IsCopy forkShape r (swapped a) := by
  refine ⟨ok.1.comp tipSwap.injective,fun i j => ?_⟩
  calc
    _ = forkShape (tipSwap i) (tipSwap j) := ok.2 _ _
    _ = _ := by fin_cases i <;> fin_cases j <;> decide

noncomputable abbrev forkMarks (r : Fin n → Fin n → Prop) [DecidableRel r] := marked forkShape r 0 (2,0)

theorem swapped_mark {a : Fin 3 → Fin n} (ha : a∈forkMarks r) : swapped a∈forkMarks r := by
  obtain ⟨h,root⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨mem_copies.mpr (fork_swap_copy (mem_copies.mp h)),by simpa [swapped] using root⟩

noncomputable def forkReps (r : Fin n → Fin n → Prop) [DecidableRel r] := (forkMarks r).filter fun a => a 1<a 2

def forkScore (r : Fin n → Fin n → Prop) [DecidableRel r] (a : Fin 3 → Fin n) := inDeg r (a 1)+inDeg r (a 2)

theorem sum_fork_twice {r : Fin n → Fin n → Prop} [DecidableRel r] (w : ℕ → ℤ) :
    (∑ a∈forkMarks r,w (forkScore r a)) = 2*∑ a∈forkReps r,w (forkScore r a) := by
  classical
  let up := forkReps r
  let down := (forkMarks r).filter fun a => ¬a 1<a 2
  have swap {a : Fin 3 → Fin n} (m : a∈forkMarks r) : a 1≠a 2 := fun eq =>
    (by decide : (1 : Fin 3)≠2) ((mem_copies.mp (mem_filter.mp m).1).1 eq)
  have toDown (a) (h : a∈up) : swapped a∈down := by
    obtain ⟨m,lt⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨swapped_mark m,by simpa [swapped] using not_lt_of_ge lt.le⟩
  have toUp (b) (h : b∈down) : swapped b∈up := by
    obtain ⟨m,lt⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨swapped_mark m,by simpa [swapped] using lt_of_le_of_ne (le_of_not_gt lt) (swap m).symm⟩
  have eq : (∑ a∈up,w (forkScore r a))=∑ b∈down,w (forkScore r b) := by
    apply sum_bij (fun a _ => swapped a)
    · exact toDown
    · intro a _ b _ eq
      simpa using congrArg swapped eq
    · intro b h
      exact ⟨swapped b,toUp b h,swapped_self b⟩
    · intro a _
      simp [forkScore,swapped,add_comm]
  have orig := sum_filter_add_sum_filter_not (s:=forkMarks r) (p:=fun a => a 1<a 2) (f:=fun a => w (forkScore r a))
  change (∑ a∈up,w (forkScore r a))+(∑ b∈down,w (forkScore r b))=_ at orig
  linarith

theorem fork_tips {a : Fin 3 → Fin n} (m : a∈forkMarks r) :
    univ.filter (r (a 0))={a 1,a 2} := by
  classical
  obtain ⟨h,cl⟩ := mem_filter.mp m
  have ok := mem_copies.mp h
  let e := copyEmbedding ok
  have ab : a 1≠a 2 := fun eq => (by decide : (1 : Fin 3)≠2) (ok.1 eq)
  have lo (i : Fin 3) (hi : i≠0) : r (a 0) (a i) := e.map_rel_iff.mpr ⟨rfl,hi⟩
  have sub : {a 1,a 2}⊆univ.filter (r (a 0)) := by
    intro x hx
    have d : x=a 1 ∨ x=a 2 := by simpa using hx
    rcases d with rfl|rfl
    · exact mem_filter.mpr ⟨mem_univ _,lo _ (by decide)⟩
    · exact mem_filter.mpr ⟨mem_univ _,lo _ (by decide)⟩
  apply (eq_of_subset_of_card_le sub _).symm
  rw [card_pair ab]
  exact (filter_card_irrel ..).le.trans (show outDeg r (a 0)≤2 from (congrArg Prod.fst cl).le)

theorem forkReps_bound (r : Fin n → Fin n → Prop) [DecidableRel r] :
    (forkReps r).card ≤ frequency (color r) (2,0) := by
  classical
  apply card_le_card_of_injOn (fun a => a 0)
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp ha).1).2⟩
  · intro a ha b hb root
    obtain ⟨am,a12⟩ := mem_filter.mp ha
    obtain ⟨bm,b12⟩ := mem_filter.mp hb
    have tips := (fork_tips am).symm.trans ((congrArg (fun z => univ.filter (r z)) root).trans (fork_tips bm))
    have one : a 1=b 1 ∨ a 1=b 2 := by
      have h : a 1∈({b 1,b 2} : Finset _) := by rw [←tips]; simp
      simpa using h
    have two : a 2=b 1 ∨ a 2=b 2 := by
      have h : a 2∈({b 1,b 2} : Finset _) := by rw [←tips]; simp
      simpa using h
    funext i
    fin_cases i
    · exact root
    · change a 1=b 1
      rcases one with h|h <;> rcases two with j|j <;> omega
    · change a 2=b 2
      rcases one with h|h <;> rcases two with j|j <;> omega

def ForkHit (P : CausalSet (Fin n)) [DecidableRel P.before] := ∃ a,a∈forkReps P.before ∧ forkScore P.before a=2

#print axioms forkReps_bound
#print axioms sum_fork_twice

end DeckLocal.Seventeen
