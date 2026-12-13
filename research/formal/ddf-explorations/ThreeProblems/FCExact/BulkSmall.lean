import FCExact.Bulk128
import FCExact.SmallCoverage

/-! Transfer batched eight-point embeddings to the marked-vertex sieve. -/

namespace ThreeProblems.FCExact.SmallPackets

open ThreeProblems.FCExact ThreeProblems.FCExact.Catalogue ThreeProblems.FCExact.SmallCoverage
open ThreeProblems.FCExact.BulkBits
open ThreeProblems.FCSeedEight ThreeProblems.FCSeedEight.Fast
open ThreeProblems.FCSearch.Augment ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

def subject (m : Nat) (pages : Packed.Pages) (refId : Nat) : Option (List Nat) :=
  if refId%4=0 then Seven.positive[refId/4]?
  else if refId%4=1 then Eight.positive[refId/4]?
  else if refId%4=2 then (Packed.get pages (refId/4)).map (Packed.row m)
  else none

def permitted (m : Nat) (pages : Packed.Pages) (r : Nat) : Bool :=
  (subject m pages r).any fun a => r%4 != 2 || decide a.Nodup

def proposed (m : Nat) (pages : Packed.Pages) (r : Nat) : Nat :=
  ((subject m pages r).map bits).getD 0

structure Checked (m : Nat) (pages : Packed.Pages) (base : List Nat) where
  packet : Packet
  good : packet.check base (proposed m pages)
  refs : packet.items.toList.all (fun e => permitted m pages (ref e))

private theorem widths {as : Array (List Nat)} {limit : Nat}
    (h : as.toList.all (fun r => r.all (fun a => decide (a<limit)))) :
    ∀ r ∈ as, ∀ a ∈ r, a < limit := by
  intro r hr a ha
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h r (by simpa using hr)) a ha)

private theorem small7 : ∀ r ∈ Seven.positive, ∀ a ∈ r, a<128 := widths (by decide +kernel)
private theorem small8 : ∀ r ∈ Eight.positive, ∀ a ∈ r, a<256 := widths (by decide +kernel)

private theorem subject_some {α : Type} {v : Option α} {p : α → Bool} (h : v.any p = true) :
    ∃ x, v = some x ∧ p x = true := by
  cases v with
  | none => contradiction
  | some x => exact ⟨x,rfl,h⟩

theorem Checked.proves_at {pages : Packed.Pages} {base : List Nat} {m j z : Nat}
    (b : Checked m pages base) (hz : b.packet.items[j]?=some z)
    (b7 : ref z%4=0 → ∀ r, Seven.positive[ref z/4]? = some r → ¬HasDeficientExtension (unpack 7 r))
    (b8 : ref z%4=1 → ∀ r, Eight.positive[ref z/4]? = some r → ¬HasDeficientExtension (unpack 8 r))
    (H : Family (Fin 8)) (size : H.card=m) (bad : HasDeficientExtension H)
    (old : ∀ a ∈ base,maskSet 8 a∈H)
    (marks : ∀ i : Nat,(key z).testBit i=true → maskSet 8 (vertex pool i)∈H) :
    Covered H (Packed.rows m pages).toList := by
  have perm := List.all_eq_true.mp b.refs z (by simpa using Array.mem_of_getElem? hz)
  obtain ⟨r,hr,allowed⟩ := subject_some perm
  have image (bounds : ∀ a∈r,a<256) : ∃ e : Equiv.Perm (Fin 8), unpack 8 r ⊆ rename e H := by
    have start : Realizes r (proposed m pages (ref z)) := by
      simpa [proposed,hr] using input_realizes r bounds
    exact realized_subset (b.packet.at b.good hz start) old marks
  unfold subject at hr
  by_cases h0 : ref z%4=0
  · rw [ite_eq_left h0] at hr
    have member := Array.mem_of_getElem? hr
    obtain ⟨e,h⟩ := image (fun a ha => (small7 r member a ha).trans (by decide))
    exact False.elim (lift_positive (small7 r member) (b7 h0 r hr)
      (deficient_subset h (deficient_rename e bad)))
  rw [ite_eq_right h0] at hr
  by_cases h1 : ref z%4=1
  · rw [ite_eq_left h1] at hr
    have member := Array.mem_of_getElem? hr
    obtain ⟨e,h⟩ := image (small8 r member)
    exact False.elim (b8 h1 r hr (deficient_subset h (deficient_rename e bad)))
  rw [ite_eq_right h1] at hr
  by_cases h2 : ref z%4=2
  · rw [ite_eq_left h2] at hr
    cases gx : Packed.get pages (ref z/4) with
    | none => simp [gx] at hr
    | some x =>
      have eq : Packed.row m x = r := by simpa [gx] using hr
      subst r
      have nd : (Packed.row m x).Nodup := by simpa [h2] using allowed
      obtain ⟨e,sub⟩ := image (Packed.bounds m x)
      refine ⟨_,Packed.get_mem gx m,e,(Finset.eq_of_subset_of_card_le sub ?_).symm⟩
      rw [rename,Finset.card_map,size,Packed.family_card nd]
  · simp [h2] at hr

theorem Checked.proves {pages : Packed.Pages} {base : List Nat} {m j z : Nat}
    (b : Checked m pages base) (hz : b.packet.items[j]?=some z) (b7 : Bad7) (b8 : Bad8)
    (H : Family (Fin 8)) (size : H.card=m) (bad : HasDeficientExtension H)
    (old : ∀ a ∈ base,maskSet 8 a∈H)
    (marks : ∀ i : Nat,(key z).testBit i=true → maskSet 8 (vertex pool i)∈H) :
    Covered H (Packed.rows m pages).toList :=
  b.proves_at hz (fun _ r hr => b7 r (Array.mem_of_getElem? hr))
    (fun _ r hr => b8 r (Array.mem_of_getElem? hr)) H size bad old marks

def accepts (m d : Nat) (pages : Packed.Pages) (base : List Nat)
    (blocks : Array (Checked m pages base)) (u w : Nat) : Bool :=
  if w%4=3 then SmallDegree.boundTest (bits base ||| lifted u) m d ⟨(w/4)%16,Nat.mod_lt _ (by decide)⟩
  else blocks[w/512]?.any fun p => p.packet.items[(w/4)%128]?.any fun z => key z == u

theorem row_checked {m d : Nat} {pages : Packed.Pages} {base : List Nat} (t : Table)
    (blocks : Array (Checked m pages base)) (b7 : Bad7) (b8 : Bad8)
    (yes : t.cells.toList.all (genericCheckCell (accepts m d pages base blocks)))
    (scan : FCSeedEight.scan t d 0 [0]) : Row m d pages base := by
  intro H size bad lo hi old L hL hlen hmarks
  by_contra hn
  apply scan_covered t d _ yes scan (fun i => maskSet 8 (vertex pool i) ∈ H) _ L hL hlen hmarks
  intro u w hit live
  unfold accepts at hit
  by_cases hv : w%4=3
  · rw [ite_eq_left hv] at hit
    exact SmallDegree.boundTest_false size lo hi (fun b hb => supply old live hb) _ hit
  · rw [ite_eq_right hv] at hit
    obtain ⟨p,_,inside⟩ := subject_some hit
    obtain ⟨z,hz,he⟩ := subject_some inside
    exact hn (p.proves hz b7 b8 H size bad old (beq_iff_eq.mp he ▸ live))

#print axioms row_checked

end ThreeProblems.FCExact.SmallPackets
