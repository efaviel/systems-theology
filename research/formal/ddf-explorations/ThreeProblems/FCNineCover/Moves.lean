import FCSeedEight.Swaps

/-! # Simultaneous permutation of a packed family on an arbitrary number of points -/

namespace ThreeProblems.FCNineCover.Moves

open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open ThreeProblems.FCSeedEight.Fast (Swap move)
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def swapValid (n : Nat) (s : Swap) : Bool :=
  valid n s.perm && (List.range (2^n)).all fun i =>
    let j := pull s.perm i n
    decide (j < 2^n) &&
      ((s.fixed.testBit i && decide (j=i)) ||
       (s.up.testBit i && decide (j=i+s.offset)) ||
       (s.down.testBit i && decide (i=j+s.offset)))

private theorem move_one {n x i : Nat} {t : Swap} (ht : swapValid n t) (hi : i < 2^n)
    (hx : x.testBit i) :
    (pull t.perm i n < 2^n) ∧ (move t x).testBit (pull t.perm i n) = true := by
  have hh := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ht).2 i (List.mem_range.mpr hi)
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hh
  refine ⟨of_decide_eq_true h₁,?_⟩
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h₂
  rcases h₂ with (⟨hf,he⟩ | ⟨hu,he⟩) | ⟨hd,he⟩
  · simp [move,he,hx,hf]
  · simp [move,he,hx,hu]
  · have hv : t.offset + pull t.perm i n = i := by omega
    simp [move,hv,hx,hd]

def action (table : Array Swap) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | f+1, word, x =>
    if word = 0 then x else
      match table[(word%64)-1]? with
      | none => x
      | some t => action table f (word >>> 6) (move t x)

def Realizes (n : Nat) (row : List Nat) (x : Nat) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ a ∈ row, ∃ b : Fin (2^n),
    x.testBit b.val = true ∧ e.finsetCongr (maskSet n b.val) = maskSet n a

private theorem realizes_move {n : Nat} {row : List Nat} {x : Nat} {t : Swap}
    (ht : swapValid n t) (h : Realizes n row x) : Realizes n row (move t x) := by
  obtain ⟨e,he⟩ := h
  have hp : valid n t.perm := (Bool.and_eq_true_iff.mp ht).1
  refine ⟨(permutation hp).trans e,?_⟩
  intro a ha
  obtain ⟨b,hx,hm⟩ := he a ha
  obtain ⟨hb,hy⟩ := move_one ht b.isLt hx
  refine ⟨⟨_,hb⟩,hy,?_⟩
  change (maskSet n (pull t.perm b.val n)).map ((permutation hp).trans e).toEmbedding = _
  rw [show ((permutation hp).trans e).toEmbedding =
    (permutation hp).toEmbedding.trans e.toEmbedding from rfl, ← Finset.map_map]
  change e.finsetCongr ((permutation hp).finsetCongr (maskSet n (pull t.perm b.val n))) = _
  rw [image_pull hp]
  exact hm

theorem realizes_action {n : Nat} {table : Array Swap}
    (ok : ∀ t ∈ table, swapValid n t) (fuel word x : Nat) {row : List Nat}
    (h : Realizes n row x) : Realizes n row (action table fuel word x) := by
  induction fuel generalizing word x with
  | zero => exact h
  | succ fuel ih =>
    unfold action
    split
    · exact h
    · split
      · exact h
      · rename_i t ht
        exact ih _ _ (realizes_move (ok t (Array.mem_of_getElem? ht)) h)

theorem hit {n : Nat} {table : Array Swap} (ok : ∀ t ∈ table, swapValid n t)
    {row : List Nat} {packed source word fuel : Nat} {H : Family (Fin n)}
    (start : Realizes n row packed)
    (provided : ∀ i : Fin (2^n), source.testBit i.val = true → maskSet n i.val ∈ H)
    (check : action table fuel word packed &&& source = action table fuel word packed) :
    ∃ e : Equiv.Perm (Fin n), unpack n row ⊆ rename e H := by
  obtain ⟨e,he⟩ := realizes_action ok fuel word packed start
  refine ⟨e,?_⟩
  intro b hb
  obtain ⟨a,ha,rfl⟩ := mem_maskFamily.mp hb
  obtain ⟨i,hi,eqn⟩ := he _ ha
  have hv := congrArg (fun q : Nat => q.testBit i.val) check
  simp only [Nat.testBit_and,hi,Bool.true_and] at hv
  exact Finset.mem_map.mpr ⟨_,provided i hv,eqn⟩

end ThreeProblems.FCNineCover.Moves
