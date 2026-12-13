import FCNineCover.Moves
import FCNineCover.Sieve
import FCSeedEight.Fast

/-! # Marked-vertex certificates using packed families of nine-point blocks -/

namespace ThreeProblems.FCNineCover.Moves

open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual ThreeProblems.FCSearch.Augment
open ThreeProblems.FCSeedEight
open ThreeProblems.FCSeedEight.Fast (Swap bits bits_mem)
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def Subject (n k : Nat) (target : List (List Nat)) (p : Nat) : Prop :=
  ∃ row, Realizes n row p ∧ (¬HasDeficientExtension (unpack n row) ∨
    row ∈ target ∧ (unpack n row).card = k)

theorem realizes_bits {n : Nat} {r : List Nat} (small : ∀ a∈r, a < 2^n) :
    Realizes n r (bits r) := by
  refine ⟨Equiv.refl _,fun a ha => ⟨⟨a,small a ha⟩,(bits_mem _ _).mpr ha,?_⟩⟩
  simp

def markedBits (pool : Array Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | d+1,u => if u=0 then 0 else
      2^(vertex pool u.log2) ||| markedBits pool d (u % 2^u.log2)

private theorem supplied {n : Nat} (pool : Array Nat) (d u : Nat) (H : Family (Fin n))
    (marks : ∀ i : Nat, u.testBit i = true → maskSet n (vertex pool i) ∈ H)
    (b : Nat) (hb : (markedBits pool d u).testBit b = true) : maskSet n b ∈ H := by
  induction d generalizing u with
  | zero => simp [markedBits] at hb
  | succ d ih =>
    by_cases hu : u=0
    · simp [markedBits,hu] at hb
    · rw [markedBits,ite_eq_right hu,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
        decide_eq_true_eq] at hb
      rcases hb with rfl | h
      · exact marks _ (Nat.testBit_log2 hu)
      · apply ih (u % 2^u.log2) _ h
        intro i hi
        exact marks i (Bool.and_eq_true_iff.mp (Nat.testBit_mod_two_pow .. ▸ hi)).2

def accepts (table : Array Swap) (patterns pool : Array Nat) (base d fuel u w : Nat) : Bool :=
  patterns[w%65536]?.any fun p =>
    let packed := action table fuel (w/65536) p
    decide (packed &&& (base ||| markedBits pool d u) = packed)

theorem accepts_sound {n k : Nat} {table : Array Swap} {patterns pool : Array Nat}
    {A : List Nat} {d fuel u w : Nat} {target : List (List Nat)} {H : Family (Fin n)}
    (ok : ∀ t ∈ table, swapValid n t) (good : ∀ p ∈ patterns, Subject n k target p)
    (old : ∀ a∈A, maskSet n a ∈ H) (marks : ∀ i : Nat, u.testBit i → maskSet n (vertex pool i) ∈ H)
    (size : H.card = k) (bad : HasDeficientExtension H)
    (checked : accepts table patterns pool (bits A) d fuel u w) : Covered H target := by
  unfold accepts at checked
  cases hn : patterns[w%65536]? with
  | none => simp [hn] at checked
  | some p =>
    rw [hn] at checked
    obtain ⟨r,hs,yes⟩ := good p (Array.mem_of_getElem? hn)
    have contains (i : Fin (2^n)) (hi : (bits A ||| markedBits pool d u).testBit i.val) :
        maskSet n i.val ∈ H := by
      rcases Bool.or_eq_true_iff.mp (Nat.testBit_or .. ▸ hi) with h | h
      · exact old _ ((bits_mem _ _).mp h)
      · exact supplied pool d u H marks _ h
    obtain ⟨e,sub⟩ := hit ok hs contains (of_decide_eq_true checked)
    rcases yes with pos | ⟨mem,card⟩
    · exact (pos (deficient_subset sub (deficient_rename e bad))).elim
    · exact ⟨r,mem,e,(Finset.eq_of_subset_of_card_le sub
        (by rw [rename,Finset.card_map,size,card])).symm⟩

theorem row_by_moves (table : Array Swap) (A : List Nat) (patterns pool : Array Nat)
    (target : List (List Nat)) (d fuel : Nat) (t : Table)
    (moves : ∀ s∈table, swapValid 9 s)
    (good : ∀ a∈A, a < 2^8) (valid : ∀ p∈patterns, Subject 9 13 target p)
    (full : ∀ b : Finset (Fin 8), b.card = 3 →
      ∃ i < pool.size, maskSet 9 (vertex pool i) = markedBlock b)
    (words : t.cells.toList.all (genericCheckCell (accepts table patterns pool (bits A) d fuel)))
    (verified : scanN pool.size t d 0 [0]) : Augment13 A d target := by
  intro T ht ut H size _ bad
  obtain ⟨L,hL,len,live⟩ := choose_indices pool full (B := unpack 8 A) ut
  rw [ht] at len
  by_contra fail
  apply scanN_covered pool.size t d _ words verified
    (fun i => maskSet 9 (vertex pool i) ∈ H) _ L hL len live
  exact fun u w hw all => fail (accepts_sound moves valid (fun _ h => old_in_restore good T h)
    all size bad hw)

end ThreeProblems.FCNineCover.Moves
