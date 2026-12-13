import FCExact.SmallCoverage
import FCRegular.Normalize

/-! Pair constraints for eight-point deletions of regular ten-point families. -/

namespace ThreeProblems.FCExact.CapThree

open ThreeProblems.FCExact ThreeProblems.FCExact.Catalogue ThreeProblems.FCExact.SmallDegree
open ThreeProblems.FCDual ThreeProblems.FCSearch ThreeProblems.FCRegular
open ThreeProblems.FCSeedEight
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

def incident (v : Fin 8) : Fin 16 := ⟨8+v.val, by omega⟩

private theorem member_bit (v : Fin 8) (a : Fin 256) :
    (selector (incident v)).testBit a.val = a.val.testBit v.val := by
  have h := select_bits (incident v) a
  simpa only [incident,show ¬8+v.val<8 by omega,ite_false,
    show (8+v.val)%8=v.val by omega] using h

def pairTest (source : Nat) (u v : Fin 8) : Bool :=
  decide (u≠v) && exceeds 3 (source &&& selector (incident u) &&& selector (incident v))

theorem pairTest_false {H : Family (Fin 8)} {source : Nat} {u v : Fin 8}
    (cap : Capped 3 H)
    (available : ∀ b : Fin 256, source.testBit b.val = true → maskSet 8 b.val ∈ H)
    (check : pairTest source u v) : False := by
  obtain ⟨distinct,large⟩ := Bool.and_eq_true_iff.mp check
  have bound : source &&& selector (incident u) &&& selector (incident v) < 2^256 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (select_bound _)
  have exceed := exceeds_sound (A:=(H.filter (u ∈ ·)).filter (v ∈ ·)) bound (by
    intro b hb
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp (Nat.testBit_and .. ▸ hb)
    obtain ⟨found,middle⟩ := Bool.and_eq_true_iff.mp (Nat.testBit_and .. ▸ first)
    rw [member_bit] at last middle
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨available b found,by
      simpa [maskSet] using middle⟩,by simpa [maskSet] using last⟩) large
  exact (cap u v (of_decide_eq_true distinct)).not_gt exceed

def rowOK (pages : Packed.Pages) (d : Nat) (base : List Nat) (u w : Nat) : Bool :=
  if w%4=3 ∧ 16≤w/4 then
    let pairId := w/4-16
    pairTest (Fast.bits base ||| Fast.lifted u)
      ⟨(pairId/8)%8,Nat.mod_lt _ (by decide)⟩ ⟨pairId%8,Nat.mod_lt _ (by decide)⟩
  else SmallCoverage.accepts pages 7 d base u w

def Row (pages : Packed.Pages) (d : Nat) (base : List Nat) : Prop :=
  ∀ H : Family (Fin 8), H.card=7 → HasDeficientExtension H → Capped 3 H →
    (∀ v, d ≤ vertexDegree H v) → (∀ v, vertexDegree H v ≤ 28-7*d) →
    (∀ b ∈ base, maskSet 8 b ∈ H) → ∀ L : List Nat, L.Sublist (List.range 35) →
    L.length=d → (∀ i ∈ L, maskSet 8 (Augment.vertex pool i) ∈ H) →
    Covered H (Packed.rows 7 pages).toList

theorem checked_row {pages : Packed.Pages} {d : Nat} {base : List Nat} (t : Table)
    (b7 : Bad7) (b8 : Bad8)
    (yes : t.cells.toList.all (genericCheckCell (rowOK pages d base)))
    (scan : FCSeedEight.scan t d 0 [0]) : Row pages d base := by
  intro H size bad cap lo hi old L hL hlen hmarks
  by_contra hn
  apply scan_covered t d _ yes scan (fun i => maskSet 8 (Augment.vertex pool i) ∈ H) _ L hL hlen hmarks
  intro u w checked live
  unfold rowOK at checked
  split at checked
  · exact pairTest_false cap (fun _ hb => Fast.supply old live hb) checked
  · exact hn (SmallCoverage.accepts_sound b7 b8 H size bad lo hi old live checked)

#print axioms pairTest_false
#print axioms checked_row

end ThreeProblems.FCExact.CapThree
