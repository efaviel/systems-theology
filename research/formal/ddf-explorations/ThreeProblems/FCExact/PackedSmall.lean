import FCExact.Catalogue

/-! Byte-packed rows for catalogues with many representatives. -/

namespace ThreeProblems.FCExact.Packed

open ThreeProblems.FCDual
open ThreeProblems.FCExact.Catalogue

def row : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => x % 256 :: row k (x >>> 8)

@[simp] theorem length_row (k x : Nat) : (row k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [row,ih]

theorem bounds (k x : Nat) : ∀ a ∈ row k x, a < 256 := by
  induction k generalizing x with
  | zero => simp [row]
  | succ k ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact Nat.mod_lt _ (by decide)
    · exact ih _ _ h

abbrev Pages := Array (Array Nat)

def get (pages : Pages) (i : Nat) : Option Nat := do
  let page ← pages[i/256]?
  page[i%256]?

def rows (k : Nat) (pages : Pages) : Array (List Nat) :=
  (pages.toList.flatMap fun p => p.toList.map (row k)).toArray

theorem get_mem {pages : Pages} {i x : Nat} (h : get pages i = some x) (k : Nat) :
    row k x ∈ (rows k pages).toList := by
  unfold get at h
  cases hp : pages[i/256]? with
  | none => simp [hp] at h
  | some p =>
    simp only [hp] at h
    simp only [rows,List.toList_toArray,List.mem_flatMap,List.mem_map]
    exact ⟨p,by simpa using Array.mem_of_getElem? hp,x,by simpa using Array.mem_of_getElem? h,rfl⟩

theorem family_card {k x : Nat} (h : (row k x).Nodup) : (unpack 8 (row k x)).card = k := by
  unfold unpack maskFamily
  rw [Finset.card_image_of_injOn]
  · simpa using List.toFinset_card_of_nodup h
  · intro a ha b hb eq
    have av : a < 2^8 := bounds k x a (List.mem_toFinset.mp ha)
    have bv : b < 2^8 := bounds k x b (List.mem_toFinset.mp hb)
    exact congrArg Fin.val ((maskSet_bijective 8).injective
      (show maskSet 8 (⟨a,av⟩ : Fin (2^8)).val = maskSet 8 (⟨b,bv⟩ : Fin (2^8)).val from eq))

end ThreeProblems.FCExact.Packed

