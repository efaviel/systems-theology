import FCExact.Bulk128

/-! A batch with the same original row and a separate permuted image per lane. -/

namespace ThreeProblems.FCExact.BulkBits

open ThreeProblems.FCSeedEight.Fast

def replicateCheck (input : Nat) (flags : List Nat) (images : Array Nat) : Bool :=
  let x := input * balance images.size
  decide (images.size≤128) && periodic images.size input x &&
    match execute (sharedInside 128) select128 (network 128) flags x with
    | none => false
    | some y => decide (y &&& pack images.toList = y)

theorem copies_checked {row : List Nat} {flags : List Nat} {images : Array Nat} {i x : Nat}
    (small : ∀ a ∈ row, a<256) (ok : replicateCheck (bits row) flags images)
    (item : images[i]? = some x) : Realizes row x := by
  obtain ⟨pair,out⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨size,periods⟩ := Bool.and_eq_true_iff.mp pair
  have index : i < images.size := (Array.getElem?_eq_some_iff.mp item).choose
  have hi : i<128 := by have := of_decide_eq_true size; omega
  let seed := bits row * balance images.size
  have initial : Realizes row (slice seed i) := by
    refine ⟨Equiv.refl _,?_⟩
    intro a ha
    have h := small a ha
    refine ⟨⟨a,h⟩,?_,by simp⟩
    rw [slice_bit _ _ _ h,periodic_bit periods index h]
    exact (bits_mem _ _).mpr ha
  cases hz : execute (sharedInside 128) select128 (network 128) flags seed with
  | none =>
    change (match execute (sharedInside 128) select128 (network 128) flags seed with
      | none => false | some v => decide (v &&& pack images.toList = v)) = true at out
    simp [hz] at out
  | some y =>
    have inclusion : y &&& pack images.toList = y := by
      change (match execute (sharedInside 128) select128 (network 128) flags seed with
        | none => false | some v => decide (v &&& pack images.toList = v)) = true at out
      simpa [hz] using out
    obtain ⟨inside,stages⟩ := Bool.and_eq_true_iff.mp kit128
    obtain ⟨e,he⟩ := execute_sound select128 (network 128) _ inside stages hi initial hz
    refine ⟨e,?_⟩
    intro a ha
    obtain ⟨b,hb,eq⟩ := he a ha
    rw [slice_bit _ _ _ b.isLt] at hb
    have cut := congrArg (fun v : Nat => v.testBit (256*i+b.val)) inclusion
    simp only [Nat.testBit_and,hb,Bool.true_and] at cut
    rw [←slice_bit _ _ _ b.isLt,pack_bit _ i b.val x b.isLt (by simpa using item)] at cut
    exact ⟨b,cut,eq⟩

#print axioms copies_checked

end ThreeProblems.FCExact.BulkBits

