import FCSearch.PackedSupport

/-! Completion on triples containing a specified second point. -/

namespace ThreeProblems.FCSearch.PairCompletion

open ThreeProblems.FCSearch
open ThreeProblems.FCSearch.Augment ThreeProblems.FCSearch.Screen
open ThreeProblems.FCSearch.Hyper ThreeProblems.FCSearch.Colors
open ThreeProblems.FCSearch.PackedSupport (Support)

set_option maxHeartbeats 2000000

def fixedOK (r : Record) (ids : List Nat) : Bool :=
  ids.all fun i => r.anchor.allowed.testBit i &&
    ids.all (fun j => i == j || (vertex r.anchor.neighbors i).testBit j)

def through (pool : Array Nat) (y : Nat) : Nat :=
  Fast.pack ((List.range pool.size).filter fun i => (vertex pool i).testBit y)

def available (r : Record) (pool : Array Nat) (y : Nat) : List Nat → Nat
  | [] => r.anchor.allowed &&& through pool y
  | i::is => available r pool y is &&& vertex r.anchor.neighbors i

def check (r : Record) (pool : Array Nat) (d y : Nat) (ids : List Nat) (t : Colors.Tree) : Bool :=
  !fixedOK r ids || verify r.anchor r.cuts t (d-ids.length) (Fast.pack ids) (available r pool y ids)

theorem sound {pool : Array Nat} {r : Record} {P : Nat → Prop} {d y : Nat} {ids : List Nat} {t : Colors.Tree}
    (support : Support pool r P) (fixed : ∀ i ∈ ids, i < pool.size ∧ P i)
    {s : Finset Nat} (card : s.card = d) (chosen : ∀ i ∈ s, i < pool.size ∧ P i)
    (cover : ∀ i ∈ s, i ∉ ids → (vertex pool i).testBit y = true)
    (result : check r pool d y ids t) : False := by
  have good : fixedOK r ids := by
    apply List.all_eq_true.mpr
    intro i hi
    obtain ⟨bound,p⟩ := fixed i hi
    refine Bool.and_eq_true_iff.mpr ⟨support.allowed i bound p,List.all_eq_true.mpr ?_⟩
    intro j hj
    by_cases eq : i = j
    · simp [eq]
    · exact Bool.or_eq_true_iff.mpr (Or.inr (support.edges i bound j (fixed j hj).1 eq p (fixed j hj).2))
  have run : verify r.anchor r.cuts t (d-ids.length) (Fast.pack ids) (available r pool y ids) = true := by
    simpa only [check,good,Bool.not_true,Bool.false_or] using result
  have count := Finset.le_card_sdiff ids.toFinset s
  have upper := List.toFinset_card_le ids
  obtain ⟨v,sub,hv⟩ := Finset.exists_subset_card_eq
    (show d - ids.length ≤ (s \ ids.toFinset).card by omega)
  have src (i : Nat) (hi : i ∈ v) := Finset.mem_sdiff.mp (sub hi)
  have prop (i : Nat) (hi : i ∈ v) := chosen i (src i hi).1
  have inPool (i : Nat) (hi : i ∈ v) (ls : List Nat) (hls : ls ⊆ ids) :
      present (available r pool y ls) i := by
    induction ls with
    | nil =>
      simp only [available,present,Nat.testBit_and,Bool.and_eq_true,through,Fast.pack_bit,List.mem_filter,List.mem_range]
      exact ⟨support.allowed i (prop i hi).1 (prop i hi).2,(prop i hi).1,
        cover i (src i hi).1 (by simpa using (src i hi).2)⟩
    | cons j js ih =>
      have hj := hls List.mem_cons_self
      have ne : j ≠ i := fun eq => (src i hi).2 (List.mem_toFinset.mpr (eq ▸ hj))
      simp only [available,present,Nat.testBit_and,Bool.and_eq_true]
      exact ⟨ih (fun _ hz => hls (List.mem_cons_of_mem _ hz)),
        support.edges j (fixed j hj).1 i (prop i hi).1 ne (fixed j hj).2 (prop i hi).2⟩
  exact verify_sound support.deny t (s := v) (fun i hi => (fixed i ((Fast.pack_bit _ _).mp hi)).2)
    (fun i hi => (prop i hi).2) (fun i hi => inPool i hi ids (fun _ h => h))
    (fun i hi j hj ne => support.edges i (prop i hi).1 j (prop j hj).1 ne (prop i hi).2 (prop j hj).2)
    hv run

end ThreeProblems.FCSearch.PairCompletion
