import FCExact.BulkProgram
import FCSeedEight.Fast

/-! Batched numerical inclusion checks for eight-point labelled families. -/

namespace ThreeProblems.FCExact.BulkBits

open ThreeProblems.FCSeedEight.Fast ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def kitOK (n : Nat) : Bool :=
  periodic n (2^255-1) (sharedInside n) && (network n).all (stageOK n)

def compare (n : Nat) (select : Nat → Nat) (flags input output : List Nat) : Bool :=
  match execute (sharedInside n) select (network n) flags (pack input) with
  | none => false
  | some final => decide (final &&& pack output = final)

theorem compare_sound {n i a b : Nat} {r : List Nat} {select : Nat → Nat} {flags input output : List Nat}
    (kit : kitOK n) (ok : compare n select flags input output) (hi : i<n)
    (start : input[i]?=some a) (finish : output[i]?=some b) (orig : Realizes r a) :
    Realizes r b := by
  unfold compare at ok
  cases h : execute (sharedInside n) select (network n) flags (pack input) with
  | none => simp [h] at ok
  | some y =>
    have inclusion : y &&& pack output = y := by simpa [h] using ok
    obtain ⟨ins,steps⟩ := Bool.and_eq_true_iff.mp kit
    have first : Realizes r (slice (pack input) i) := by
      obtain ⟨e,he⟩ := orig
      refine ⟨e,?_⟩
      intro c hc
      obtain ⟨s,hs,st⟩ := he c hc
      exact ⟨s,(pack_bit input i s.val a s.isLt start).trans hs,st⟩
    obtain ⟨e,he⟩ := execute_sound select (network n) _ ins steps hi first h
    refine ⟨e,?_⟩
    intro c hc
    obtain ⟨s,hs,st⟩ := he c hc
    rw [slice_bit _ _ _ s.isLt] at hs
    have eq := congrArg (fun z : Nat => z.testBit (256*i+s.val)) inclusion
    simp only [Nat.testBit_and,hs,Bool.true_and] at eq
    rw [←slice_bit _ _ _ s.isLt,pack_bit output i s.val b s.isLt finish] at eq
    exact ⟨s,eq,st⟩

theorem input_realizes (r : List Nat) (small : ∀ a ∈ r, a<256) : Realizes r (bits r) := by
  refine ⟨Equiv.refl _,?_⟩
  intro a ha
  exact ⟨⟨a,small a ha⟩,(bits_mem r a).mpr ha,by simp⟩

theorem realized_subset {H : Family (Fin 8)} {r : List Nat} {base : List Nat} {u : Nat}
    (rep : Realizes r (bits base ||| lifted u))
    (old : ∀ a ∈ base, maskSet 8 a ∈ H)
    (marks : ∀ i : Nat, u.testBit i = true → maskSet 8 (ThreeProblems.FCSearch.Augment.vertex
      ThreeProblems.FCSeedEight.pool i) ∈ H) :
    ∃ e : Equiv.Perm (Fin 8), unpack 8 r ⊆ rename e H := by
  obtain ⟨e,he⟩ := rep
  refine ⟨e,?_⟩
  intro g hg
  obtain ⟨a,ha,rfl⟩ := mem_maskFamily.mp hg
  obtain ⟨b,hb,eq⟩ := he a ha
  exact Finset.mem_map.mpr ⟨_,supply old marks hb,eq⟩

#print axioms compare_sound

end ThreeProblems.FCExact.BulkBits
