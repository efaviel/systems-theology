import FCExact.CapLocal
import FCExact.BulkSmall

/-! Relabeling packets for the cap-three seed search. -/

namespace ThreeProblems.FCExact.CapThree

open ThreeProblems.FCExact ThreeProblems.FCExact.BulkBits ThreeProblems.FCSeedEight
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual ThreeProblems.FCSearch.Augment

def permitRef (r : Nat) : Bool :=
  if r%4=0 then Seven.positive[r/4]?.any (fun a => a.length==5)
  else if r%4=1 then eightPositiveMask.testBit (r/4) else true

def packetChoice (d : Nat) (base : List Nat) (blocks : Array (SmallPackets.Checked 7 codes base))
    (u w : Nat) : Bool :=
  if w%4=3 then accepted d base u w else
    blocks[w/512]?.any fun p => p.packet.items[(w/4)%128]?.any fun z => key z == u && permitRef (ref z)

private theorem from_any {α : Type} {v : Option α} {test : α → Bool} (h : v.any test) :
    ∃ x, v=some x ∧ test x=true := by
  cases v with
  | none => contradiction
  | some a => exact ⟨a,rfl,h⟩

theorem packet_row {d : Nat} {base : List Nat} (t : Table)
    (blocks : Array (SmallPackets.Checked 7 codes base)) (good : EightPositive)
    (cert : t.cells.toList.all (genericCheckCell (packetChoice d base blocks)))
    (scan : FCSeedEight.scan t d 0 [0]) : Row codes d base := by
  intro H size bad cap low high old L hL hlen hmarks
  by_contra hn
  apply scan_covered t d _ cert scan (fun i => maskSet 8 (vertex pool i) ∈ H) _ L hL hlen hmarks
  intro u w hit live
  unfold packetChoice at hit
  split at hit
  · exact hn (local_hit good size bad cap low high old live hit)
  · obtain ⟨p,_,selected⟩ := from_any hit
    obtain ⟨z,hz,keys⟩ := from_any selected
    obtain ⟨eq,permitted⟩ := Bool.and_eq_true_iff.mp keys
    apply hn
    apply p.proves_at hz _ _ H size bad old (beq_iff_eq.mp eq ▸ live)
    · intro h0 row hr
      have five : row.length=5 := by simpa [permitRef,h0,hr] using permitted
      exact ThreeProblems.FCBulk.seven_five_checked row (Array.mem_of_getElem? hr) five
    · intro h1 row hr
      have h0 : ¬ ref z%4=0 := by omega
      exact good _ (by simpa [permitRef,h0,h1] using permitted) row hr

#print axioms packet_row

end ThreeProblems.FCExact.CapThree
