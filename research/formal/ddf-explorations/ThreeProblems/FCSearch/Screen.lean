import FCSearch.Clique
import FCSearch.IndexPool

namespace ThreeProblems.FCSearch.Screen

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCDual
open ThreeProblems.FCSearch.Clique
open ThreeProblems.FCSearch.Augment

structure Anchor where
  base : List Nat
  allowed : Nat
  neighbors : Array Nat
  singles : Nat
  pairs : Array Nat
  ends : List (Nat × Nat)
  direct : Option Nat

def PackedWitness (db : Array Pattern) (n : Nat) (target : List Nat) (w : Nat) : Bool :=
  db[w % 8192]?.any fun q => agrees n q (w >>> 13) target

theorem packed_excludes {db : Array Pattern} {n : Nat} {target : List Nat} {w : Nat}
    (pos : ∀ q ∈ db, ¬ HasDeficientExtension (maskFamily q.n q.blocks))
    (checked : PackedWitness db n target w) {H : Family (Fin n)}
    (contains : ∀ a ∈ target, maskSet n a ∈ H) : ¬ HasDeficientExtension H := by
  unfold PackedWitness at checked
  cases e : db[w % 8192]? with
  | none => simp [e] at checked
  | some p =>
    simp only [e,Option.any_some] at checked
    exact excludes checked (pos p (Array.mem_of_getElem? e)) contains

def chunk (x i : Nat) := (x >>> (52*i)) % 2^52

def pair (C : Anchor) (i j : Nat) : Bool :=
  (vertex C.neighbors (max i j)).testBit (min i j)

def checkSingles (db : Array Pattern) (n : Nat) (pool : Array Nat) (C : Anchor) : Bool :=
  (List.range pool.size).all fun i => C.allowed.testBit i ||
    PackedWitness db n (vertex pool i :: C.base) (chunk C.singles i)

def checkPairs (db : Array Pattern) (n : Nat) (pool : Array Nat) (C : Anchor) : Bool :=
  (List.range pool.size).all fun i => !C.allowed.testBit i ||
    (List.range i).all fun j => !C.allowed.testBit j || pair C i j ||
      PackedWitness db n (vertex pool i :: vertex pool j :: C.base) (chunk (vertex C.pairs i) j)

def key (s : List Nat) : Nat := s.foldl (fun t i => 128*t+i+1) 0

def leaf (db : Array Pattern) (n : Nat) (pool : Array Nat) (C : Anchor) (s : List Nat) : Bool :=
  (C.ends.lookup (key s)).any (PackedWitness db n (s.map (vertex pool) ++ C.base))

def check (db : Array Pattern) (n d : Nat) (pool : Array Nat) (C : Anchor) : Bool :=
  match C.direct with
  | some w => PackedWitness db n C.base w
  | none =>
    checkSingles db n pool C && checkPairs db n pool C &&
      walk (pair C) (leaf db n pool C) pool.size d [] ((List.range pool.size).filter C.allowed.testBit)

theorem subclique {db : Array Pattern} {n : Nat} {pool : Array Nat} {C : Anchor}
    (positive : ∀ q ∈ db, ¬ HasDeficientExtension (maskFamily q.n q.blocks))
    (singles : checkSingles db n pool C = true) (pairs : checkPairs db n pool C = true)
    {H : Family (Fin n)} (base : ∀ a ∈ C.base, maskSet n a ∈ H)
    {s : List Nat} (sub : s.Sublist (List.range pool.size))
    (chosen : ∀ i ∈ s, maskSet n (vertex pool i) ∈ H) (fail : HasDeficientExtension H) :
    s.Sublist ((List.range pool.size).filter C.allowed.testBit) ∧
    s.Pairwise (fun i j => pair C i j = true) := by
  have slt (i : Nat) (hi : i ∈ s) : i < pool.size := List.mem_range.mp (sub.subset hi)
  have allowed (i : Nat) (hi : i ∈ s) : C.allowed.testBit i = true := by
    have t := List.all_eq_true.mp singles i (List.mem_range.mpr (slt i hi))
    simp only [Bool.or_eq_true] at t
    rcases t with h | bad
    · exact h
    · exfalso
      apply packed_excludes positive bad (fun a ha => ?_) fail
      rcases List.mem_cons.mp ha with rfl | ha
      · exact chosen i hi
      · exact base a ha
  have adj (i j : Nat) (hi : i ∈ s) (hj : j ∈ s) (lt : j < i) : pair C i j = true := by
    have o := List.all_eq_true.mp pairs i (List.mem_range.mpr (slt i hi))
    simp only [allowed i hi, Bool.not_true, Bool.false_or] at o
    have t := List.all_eq_true.mp o j (List.mem_range.mpr lt)
    simp only [allowed j hj, Bool.not_true, Bool.false_or, Bool.or_eq_true] at t
    rcases t with edge | bad
    · exact edge
    · exfalso
      apply packed_excludes positive bad (fun a ha => ?_) fail
      rcases List.mem_cons.mp ha with rfl | ha
      · exact chosen i hi
      rcases List.mem_cons.mp ha with rfl | ha
      · exact chosen j hj
      · exact base a ha
  have ir := List.pairwise_lt_range.sublist sub
  have edges : s.Pairwise (fun x y => pair C x y = true) :=
    ir.imp_of_mem fun {i j} hi hj hlt => by
      have := adj j i hj hi hlt
      simpa only [pair, max_comm i j, min_comm i j] using this
  have hs := sub.filter C.allowed.testBit
  rw [List.filter_eq_self.mpr allowed] at hs
  exact ⟨hs,edges⟩

theorem sound {db : Array Pattern} {n d : Nat} {pool : Array Nat} {C : Anchor}
    (positive : ∀ q ∈ db, ¬ HasDeficientExtension (maskFamily q.n q.blocks))
    (checked : check db n d pool C = true)
    {H : Family (Fin n)} (base : ∀ a ∈ C.base, maskSet n a ∈ H)
    {s : List Nat} (sub : s.Sublist (List.range pool.size)) (length : s.length = d)
    (chosen : ∀ i ∈ s, maskSet n (vertex pool i) ∈ H) :
    ¬ HasDeficientExtension H := by
  intro fail
  unfold check at checked
  cases hd : C.direct with
  | some w =>
    rw [hd] at checked
    exact packed_excludes positive checked base fail
  | none =>
    rw [hd] at checked
    obtain ⟨⟨singles,pairs⟩,search⟩ := Bool.and_eq_true_iff.mp checked |>.imp_left Bool.and_eq_true_iff.mp
    obtain ⟨hs,edges⟩ := subclique positive singles pairs base sub chosen fail
    have checkedLeaf := walk_sound (List.length_filter_le _ _ |>.trans_eq (List.length_range))
      hs length edges search
    simp only [List.append_nil, leaf] at checkedLeaf
    cases e : C.ends.lookup (key s.reverse) with
    | none => simp [e] at checkedLeaf
    | some w =>
      simp only [e, Option.any_some] at checkedLeaf
      apply packed_excludes positive checkedLeaf (fun a ha => ?_) fail
      rcases List.mem_append.mp ha with h | h
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
        exact chosen i (List.mem_reverse.mp hi)
      · exact base a h

theorem normalized {db : Array Pattern} {n d : Nat} {pool : Array Nat} {C : Anchor}
    (positive : ∀ q ∈ db, ¬ HasDeficientExtension (maskFamily q.n q.blocks))
    (checked : check db (n+1) d pool C = true) (old : ∀ a ∈ C.base, a < 2^n)
    (full : ∀ t : Finset (Fin n), t.card = 3 →
      ∃ i < pool.size, maskSet (n+1) (vertex pool i) = markedBlock t)
    {T : Family (Fin n)} (card : T.card = d) (uniform : ∀ t ∈ T, t.card = 3) :
    ¬ HasDeficientExtension (restore (maskFamily n C.base) T) := by
  obtain ⟨s, hs, len, h⟩ := choose_indices pool full uniform
  exact sound positive checked (fun _ ha => old_in_restore old T ha) hs (len.trans card) h

end ThreeProblems.FCSearch.Screen


