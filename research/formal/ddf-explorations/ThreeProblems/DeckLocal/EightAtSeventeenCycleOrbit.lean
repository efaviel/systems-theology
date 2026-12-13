import DeckLocal.EightAtSeventeenCycleFormula
import DeckLocal.EightAtSeventeenCases

namespace DeckLocal.EightAtSeventeen.Cycle

open Evidence Finset DeckLocal.RigidCore DeckLocal.EightAtSeventeen.Cubic

def Alias (word : ℕ → ℕ) (xs : List ℕ) : Prop :=
  ∃ i : Fin 464, ∃ p ∈ group, ∀ j : V, wordAt xs (digit p j) = repAt (word i.val) j

def aliasCheck (word : ℕ → ℕ) (xs : List ℕ) (ticket : ℕ) : Bool :=
  let i := ticket%512
  let p := ticket >>> 9
  decide (i<464) && group.contains p &&
    (List.finRange 8).all fun j => wordAt xs (digit p j) == repAt (word i) j

theorem alias_sound {word : ℕ → ℕ} {xs : List ℕ} {ticket : ℕ} (h : aliasCheck word xs ticket = true) :
    Alias word xs := by
  dsimp only [aliasCheck] at h
  obtain ⟨hh,c⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hi,hp⟩ := Bool.and_eq_true_iff.mp hh
  exact ⟨⟨_,of_decide_eq_true hi⟩,ticket >>> 9,List.contains_iff_mem.mp hp,
    fun j => eq_of_beq (List.all_eq_true.mp c j (List.mem_finRange j))⟩

def validateAliases (word : ℕ → ℕ) : List (List ℕ) → List ℕ → Bool
  | [],[] => true
  | x::xs,i::is => aliasCheck word x i && validateAliases word xs is
  | _,_ => false

theorem validated {word : ℕ → ℕ} {xs : List (List ℕ)} {ts : List ℕ} (h : validateAliases word xs ts = true) :
    ∀ x ∈ xs, Alias word x := by
  induction xs generalizing ts with
  | nil => simp
  | cons x xs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      obtain ⟨hx,rest⟩ := Bool.and_eq_true_iff.mp h
      intro y hy
      rcases List.mem_cons.mp hy with rfl|ht
      · exact alias_sound hx
      · exact ih rest _ ht

def pairBlock (h k : ℕ) :=
  (compositions 6 (7-h-k)).map (fun xs => (h+1) :: (k+1) :: xs)

theorem covers_pairs {word : ℕ → ℕ} (pairs : ∀ h k, h+k ≤ 7 → ∀ x ∈ pairBlock h k, Alias word x)
    {xs : List ℕ} (mem : xs ∈ compositions 8 7) : Alias word xs := by
  obtain ⟨h,hh,mt⟩ := List.mem_flatMap.mp mem
  obtain ⟨ys,ysmem,rfl⟩ := List.mem_map.mp mt
  obtain ⟨k,kk,mt⟩ := List.mem_flatMap.mp ysmem
  obtain ⟨zs,zm,rfl⟩ := List.mem_map.mp mt
  have lt := List.mem_range.mp hh
  have kt := List.mem_range.mp kk
  exact pairs h k (by omega) _ (List.mem_map.mpr ⟨zs,zm,rfl⟩)

private def a := FiveRows.get8 798
private theorem good : group.all (valid a) = true := by decide +kernel
private theorem full : fullCover a group = true := by decide +kernel
private theorem separate : separateCodes group = true := by decide +kernel

private theorem cubic_relabel (w : V → ℕ) (g : Rel a ≃r Rel a) : cubic group w = cubic group (fun i => w (g i)) := by
  classical
  apply cubic_eq good full separate
  intro d _
  let reindex : (Rel a ≃r Rel a) ≃ (Rel a ≃r Rel a) :=
    { toFun := fun h => h.trans g
      invFun := fun h => h.trans g.symm
      left_inv := fun h => by ext; simp
      right_inv := fun h => by ext; simp }
  symm
  exact Fintype.sum_equiv reindex _ _ (fun _ => rfl)

theorem decode_aliases (word score : ℕ → ℕ)
    (rows : ∀ i : Fin 464, fastStat (repAt (word i.val)) = score i.val ∧ decode (score i.val) = word i.val)
    (all : ∀ xs ∈ compositions 8 7, Alias word xs) :
    (compositions 8 7).all (agrees group decode) = true := by
  apply List.all_eq_true.mpr
  intro xs mem
  obtain ⟨i,p,hp,coords⟩ := all xs mem
  let g := autoOf a p ((List.all_eq_true.mp good) _ hp)
  have rep : (fun j => wordAt xs (g j)) = repAt (word i.val) := funext coords
  have ec := cubic_relabel (wordAt xs) g
  rw [rep,← fast_eq (repAt (word i.val)),(rows i).1] at ec
  have finalWord := (congrArg decode ec).trans (rows i).2
  apply List.any_eq_true.mpr
  refine ⟨p,hp,List.all_eq_true.mpr fun j _ => ?_⟩
  exact beq_iff_eq.mpr ((coords j).trans (congrArg (fun v => repAt v j) finalWord).symm)

#print axioms decode_aliases

end DeckLocal.EightAtSeventeen.Cycle
