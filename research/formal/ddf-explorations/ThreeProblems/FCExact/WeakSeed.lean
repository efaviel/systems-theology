import FCExact.WeakData
import FCExact.BulkSmall
import FCSeedEight.DegreeSeed
import FCNineCover.Invariant

/-! An alternative interpretation of the nine-block seed evidence. A
full-size target gives an orbit representative even when its positivity
has yet to be proved. -/

namespace ThreeProblems.FCExact.Weak

open ThreeProblems.FCExact ThreeProblems.FCExact.Catalogue ThreeProblems.FCExact.BulkBits
open ThreeProblems.FCSeedEight ThreeProblems.FCSeedEight.Fast
open ThreeProblems.FCSearch.Augment ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def LowPositive : Prop := ∀ r ∈ Eight.positive, r.length≤7 → ¬ HasDeficientExtension (unpack 8 r)

private theorem width7 : ∀ r ∈ Seven.positive, ∀ b ∈ r, b<128 :=
  SmallCoverage.widths (by decide +kernel)

private theorem info {table : Array (List Nat)}
    (check : table.toList.all fun r => decide r.Nodup && r.all (fun b => decide (b<256))) :
    ∀ r ∈ table, ThreeProblems.FCNineCover.Good 8 r := by
  intro r hr
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check r (by simpa using hr))
  exact ⟨of_decide_eq_true a,fun x hx => of_decide_eq_true (List.all_eq_true.mp b x hx)⟩

private theorem redInfo : ∀ r ∈ Eight.positive, ThreeProblems.FCNineCover.Good 8 r :=
  info (by decide +kernel)

private theorem keepInfo : ∀ r ∈ Eight.keep9, ThreeProblems.FCNineCover.Good 8 r :=
  info (by decide +kernel)

private theorem noEight : ∀ r ∈ Eight.positive, r.length≠8 := by
  have h : Eight.positive.toList.all (fun r => decide (r.length≠8)) := by decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h r (by simpa using hr))

private theorem keepLength : ∀ r ∈ Eight.keep9, r.length=9 := by
  have h : Eight.keep9.toList.all (fun r => decide (r.length=9)) := by decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h r (by simpa using hr))

private theorem equality_case {r : List Nat} {H : Family (Fin 8)} {e : Equiv.Perm (Fin 8)}
    (size : H.card=9) (valid : ThreeProblems.FCNineCover.Good 8 r) (len : r.length=9)
    (member : r ∈ rows) (sub : unpack 8 r ⊆ Catalogue.rename e H) : Covered H rows := by
  refine ⟨r,member,e,(Finset.eq_of_subset_of_card_le sub ?_).symm⟩
  rw [Catalogue.rename,Finset.card_map,size,ThreeProblems.FCNineCover.good_card valid,len]

private theorem red_case {r : List Nat} {H : Family (Fin 8)} {e : Equiv.Perm (Fin 8)}
    (good : LowPositive) (size : H.card=9) (bad : HasDeficientExtension H)
    (hr : r ∈ Eight.positive) (sub : unpack 8 r ⊆ Catalogue.rename e H) : Covered H rows := by
  by_cases small : r.length≤7
  · exact False.elim (good r hr small (deficient_subset sub (deficient_rename e bad)))
  · have card := Finset.card_le_card sub
    rw [ThreeProblems.FCNineCover.good_card (redInfo r hr),Catalogue.rename,Finset.card_map,size] at card
    have notEight := noEight r hr
    have len : r.length=9 := by omega
    apply equality_case size (redInfo r hr) len _ sub
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨by simpa using hr,by simp [len]⟩)

private theorem keep_case {r : List Nat} {H : Family (Fin 8)} {e : Equiv.Perm (Fin 8)}
    (size : H.card=9) (hr : r ∈ Eight.keep9) (sub : unpack 8 r ⊆ Catalogue.rename e H) : Covered H rows :=
  equality_case size (keepInfo r hr) (keepLength r hr) (List.mem_append_left _ (by simpa using hr)) sub

private theorem hit_any {α : Type} {v : Option α} {p : α → Bool} (h : v.any p) :
    ∃ x, v=some x ∧ p x=true := by
  cases v with
  | none => contradiction
  | some x => exact ⟨x,rfl,h⟩

theorem fast_hit {base : List Nat} {u w : Nat} (b7 : Bad7) (b8 : LowPositive)
    {H : Family (Fin 8)} (size : H.card=9) (bad : HasDeficientExtension H)
    (old : ∀ b∈base,maskSet 8 b∈H)
    (live : ∀ i, u.testBit i=true → maskSet 8 (vertex pool i)∈H)
    (check : acceptsFast base u w) : Covered H rows := by
  unfold acceptsFast at check
  by_cases h0 : w%4=0
  · rw [ite_eq_left h0] at check
    obtain ⟨r,hr,hits⟩ := hit_any check
    have mem := Array.mem_of_getElem? hr
    obtain ⟨e,sub⟩ := hit old live (fun a ha => (width7 r mem a ha).trans (by decide)) hits
    exact False.elim (lift_positive (width7 r mem) (b7 r mem) (deficient_subset sub (deficient_rename e bad)))
  rw [ite_eq_right h0] at check
  by_cases h1 : w%4=1
  · rw [ite_eq_left h1] at check
    obtain ⟨r,hr,hits⟩ := hit_any check
    have mem := Array.mem_of_getElem? hr
    obtain ⟨e,sub⟩ := hit old live (redInfo r mem).2 hits
    exact red_case b8 size bad mem sub
  · rw [ite_eq_right h1] at check
    obtain ⟨r,hr,hits⟩ := hit_any check
    have mem := Array.mem_of_getElem? hr
    obtain ⟨e,sub⟩ := hit old live (keepInfo r mem).2 hits
    exact keep_case size mem sub

theorem packet_hit {base : List Nat} {j z : Nat}
    (p : SmallPackets.Checked 9 Bounded.codes9 base) (hz : p.packet.items[j]?=some z)
    (b7 : Bad7) (b8 : LowPositive) {H : Family (Fin 8)}
    (size : H.card=9) (bad : HasDeficientExtension H) (old : ∀ b∈base,maskSet 8 b∈H)
    (live : ∀ i, (key z).testBit i=true → maskSet 8 (vertex pool i)∈H) : Covered H rows := by
  have permitted := List.all_eq_true.mp p.refs z (by simpa using Array.mem_of_getElem? hz)
  obtain ⟨r,hr,ok⟩ := hit_any permitted
  have locate (bound : ∀ a ∈ r, a<256) : ∃ e : Equiv.Perm (Fin 8), unpack 8 r ⊆ Catalogue.rename e H := by
    have start : Realizes r (SmallPackets.proposed 9 Bounded.codes9 (ref z)) := by
      simpa [SmallPackets.proposed,hr] using input_realizes r bound
    exact realized_subset (p.packet.at p.good hz start) old live
  unfold SmallPackets.subject at hr
  by_cases h0 : ref z%4=0
  · rw [ite_eq_left h0] at hr
    have mem := Array.mem_of_getElem? hr
    obtain ⟨e,sub⟩ := locate (fun a ha => (width7 r mem a ha).trans (by decide))
    exact False.elim (lift_positive (width7 r mem) (b7 r mem) (deficient_subset sub (deficient_rename e bad)))
  rw [ite_eq_right h0] at hr
  by_cases h1 : ref z%4=1
  · rw [ite_eq_left h1] at hr
    have mem := Array.mem_of_getElem? hr
    obtain ⟨e,sub⟩ := locate (redInfo r mem).2
    exact red_case b8 size bad mem sub
  rw [ite_eq_right h1] at hr
  by_cases h2 : ref z%4=2
  · rw [ite_eq_left h2] at hr
    cases hx : Packed.get Bounded.codes9 (ref z/4) with
    | none => simp [hx] at hr
    | some x =>
      have eq : Packed.row 9 x = r := by simpa [hx] using hr
      subst r
      have mem := Packed.get_mem hx 9
      rw [Bounded.codes9_rows] at mem
      obtain ⟨e,sub⟩ := locate (Packed.bounds 9 x)
      exact keep_case size (by simpa using mem) sub
  · simp [h2] at hr

theorem fast_row {d : Nat} {base : List Nat}
    (evidence : ∃ t : Table, t.cells.toList.all (genericCheckCell (acceptsFast base)) ∧ scan t d 0 [0])
    (b7 : Bad7) (b8 : LowPositive) : SmallCoverage.Row 9 d codes base := by
  obtain ⟨t,valid,complete⟩ := evidence
  intro H size bad low high old L hL hlen live
  rw [packed_eq]
  by_contra hn
  exact scan_covered t d _ valid complete (fun i => maskSet 8 (vertex pool i)∈H)
    (fun _ _ ok avail => hn (fast_hit b7 b8 size bad old avail ok)) L hL hlen live

theorem empty_row {base : List Nat} (evidence : ∃ w, acceptsFast base 0 w)
    (b7 : Bad7) (b8 : LowPositive) : SmallCoverage.Row 9 0 codes base := by
  obtain ⟨w,ok⟩ := evidence
  intro H size bad low high old L hL hlen live
  rw [packed_eq]
  exact fast_hit b7 b8 size bad old (by intro i hi; simp at hi) ok

theorem packet_row {base : List Nat} {d : Nat}
    (evidence : ∃ (t : Table) (p : Array (SmallPackets.Checked 9 Bounded.codes9 base)),
      t.cells.toList.all (genericCheckCell (SmallPackets.accepts 9 d Bounded.codes9 base p)) ∧ scan t d 0 [0])
    (b7 : Bad7) (b8 : LowPositive) : SmallCoverage.Row 9 d codes base := by
  obtain ⟨t,p,yes,search⟩ := evidence
  intro H size bad lo hi old L hL hlen hmarks
  rw [packed_eq]
  by_contra hn
  apply scan_covered t d _ yes search (fun i => maskSet 8 (vertex pool i)∈H) _ L hL hlen hmarks
  intro u w found live
  unfold SmallPackets.accepts at found
  by_cases cut : w%4=3
  · rw [ite_eq_left cut] at found
    exact SmallDegree.boundTest_false size lo hi (fun a hb => supply old live hb) _ found
  · rw [ite_eq_right cut] at found
    obtain ⟨b,_,here⟩ := hit_any found
    obtain ⟨z,hz,eq⟩ := hit_any here
    exact hn (packet_hit b hz b7 b8 size bad old (beq_iff_eq.mp eq ▸ live))

#print axioms fast_row
#print axioms packet_row

end ThreeProblems.FCExact.Weak
