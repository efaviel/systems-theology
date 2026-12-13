import FCSeedEight.Swaps
import FCSeedEight.Sieve

/-! # Checking a marked-augmentation witness with bitwise family operations -/

namespace ThreeProblems.FCSeedEight.Fast

open ThreeProblems.FCExact
open ThreeProblems.FCExact.Catalogue
open ThreeProblems.FCSearch.Augment
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def bits : List Nat → Nat
  | [] => 0
  | a::as => 2^a ||| bits as

theorem bits_mem (as : List Nat) (b : Nat) : (bits as).testBit b = true ↔ b ∈ as := by
  induction as with
  | nil => simp [bits]
  | cons a as ih =>
    simp only [bits,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,
      List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private theorem init {row : List Nat} (small : ∀ a ∈ row, a < 256) : Realizes row (bits row) := by
  refine ⟨Equiv.refl _,fun a ha => ⟨⟨a,small a ha⟩,(bits_mem _ _).mpr ha,?_⟩⟩
  simp

def liftBits : Nat → Nat → Nat
  | 0,_ => 0
  | d+1,u =>
    if u=0 then 0 else 2^(vertex pool u.log2) ||| liftBits d (u % 2^u.log2)

def lifted (u : Nat) := liftBits 4 u

private theorem lift_live (d u : Nat) (H : Family (Fin 8))
    (hm : ∀ i : Nat, u.testBit i = true → maskSet 8 (vertex pool i) ∈ H)
    (b : Nat) (hb : (liftBits d u).testBit b = true) : maskSet 8 b ∈ H := by
  induction d generalizing u with
  | zero => simp [liftBits] at hb
  | succ d ih =>
    by_cases hu : u=0
    · simp [liftBits,hu] at hb
    · rw [liftBits,ite_eq_right hu,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
        decide_eq_true_eq] at hb
      rcases hb with rfl | h
      · exact hm _ (Nat.testBit_log2 hu)
      · apply ih (u % 2^u.log2) _ h
        intro i hi
        exact hm i (Bool.and_eq_true_iff.mp (Nat.testBit_mod_two_pow .. ▸ hi)).2

theorem supply {H : Family (Fin 8)} {base : List Nat} {u : Nat}
    (ho : ∀ a ∈ base, maskSet 8 a ∈ H)
    (hm : ∀ i : Nat, u.testBit i = true → maskSet 8 (vertex pool i) ∈ H)
    {b : Nat} (h : (bits base ||| lifted u).testBit b = true) : maskSet 8 b ∈ H := by
  rcases Bool.or_eq_true_iff.mp (Nat.testBit_or .. ▸ h) with h | h
  · exact ho _ ((bits_mem _ _).mp h)
  · exact lift_live 4 u H hm _ h

def inSource (source w : Nat) (row : List Nat) : Bool :=
  let t := action 7 w (bits row)
  decide (t &&& source = t)

theorem hits_packed {H : Family (Fin 8)} {row : List Nat} {packed source w : Nat}
    (hmatch : ∀ i : Fin 256, packed.testBit i.val = true ↔ i.val ∈ row)
    (small : ∀ a ∈ row, a < 256)
    (provided : ∀ b : Fin 256, source.testBit b.val = true → maskSet 8 b.val ∈ H)
    (chk : action 7 w packed &&& source = action 7 w packed) :
    ∃ e : Equiv.Perm (Fin 8), unpack 8 row ⊆ rename e H := by
  have init' : Realizes row packed := by
    refine ⟨Equiv.refl _,fun a ha => ⟨⟨a,small a ha⟩,(hmatch ⟨a,small a ha⟩).mpr ha,?_⟩⟩
    simp
  obtain ⟨e,he⟩ := realizes_action 7 w _ init'
  refine ⟨e,?_⟩
  intro g hg
  obtain ⟨a,ha,rfl⟩ := mem_maskFamily.mp hg
  obtain ⟨b,hb,hy⟩ := he a ha
  have hh := congrArg (fun x : Nat => x.testBit b.val) chk
  simp only [Nat.testBit_and,hb,Bool.true_and] at hh
  exact Finset.mem_map.mpr ⟨_,provided b hh,hy⟩

theorem hit {H : Family (Fin 8)} {base row : List Nat} {u w : Nat}
    (ho : ∀ a ∈ base, maskSet 8 a ∈ H)
    (hm : ∀ i : Nat, u.testBit i = true → maskSet 8 (vertex pool i) ∈ H)
    (small : ∀ a ∈ row, a < 256) (h : inSource (bits base ||| lifted u) w row) :
    ∃ e : Equiv.Perm (Fin 8), unpack 8 row ⊆ rename e H := by
  let t := action 7 w (bits row)
  have hsub : t &&& (bits base ||| lifted u) = t := of_decide_eq_true h
  obtain ⟨e,he⟩ := realizes_action 7 w _ (init small)
  refine ⟨e,?_⟩
  intro g hg
  obtain ⟨a,ha,rfl⟩ := mem_maskFamily.mp hg
  obtain ⟨b,hb,hy⟩ := he a ha
  have hb' := congrArg (fun x : Nat => x.testBit b.val) hsub
  change t.testBit b.val = true at hb
  simp only [Nat.testBit_and,hb,Bool.true_and] at hb'
  exact Finset.mem_map.mpr ⟨_,supply ho hm hb',hy⟩


def words : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,w => w % 18014398509481984 :: words n (w >>> 54)

def acceptsFast (base : List Nat) (u w : Nat) : Bool :=
  let src := bits base ||| lifted u
  let i := (w >>> 2) % 1024
  let word := w >>> 12
  if w % 4 = 0 then Seven.positive[i]?.any (inSource src word)
  else if w % 4 = 1 then Eight.positive[i]?.any (inSource src word)
  else Eight.keep9[i]?.any (inSource src word)

private theorem widths (rows : Array (List Nat)) (limit : Nat)
    (checked : rows.toList.all (fun r => r.all (fun a => decide (a<limit)))) :
    ∀ row ∈ rows, ∀ a ∈ row, a < limit := by
  intro row hr a ha
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp checked row (by simpa using hr)) a ha)

private theorem width7 : ∀ r ∈ Seven.positive, ∀ a ∈ r, a<128 := widths _ _ (by decide +kernel)
private theorem width8 : ∀ r ∈ Eight.positive, ∀ a ∈ r, a<256 := widths _ _ (by decide +kernel)
private theorem widthK : ∀ r ∈ Eight.keep9, ∀ a ∈ r, a<256 := widths _ _ (by decide +kernel)
private theorem countK : ∀ r ∈ Eight.keep9, (unpack 8 r).card = 9 := by
  have chk : Eight.keep9.toList.all (fun r => decide ((unpack 8 r).card=9)) := by decide +kernel
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp chk _ (by simpa using hr))

private theorem opt_hit {α : Type} {x : Option α} {f : α → Bool} (h : x.any f) :
    ∃ a, x = some a ∧ f a := by cases x with
  | none => simp at h
  | some a => exact ⟨a,rfl,h⟩

theorem acceptsFast_sound {base : List Nat} {u w : Nat} (b7 : Bad7) (b8 : Bad8)
    (H : Family (Fin 8)) (size : H.card = 9) (bad : HasDeficientExtension H)
    (old : ∀ b ∈ base, maskSet 8 b ∈ H)
    (marks : ∀ i : Nat, u.testBit i = true → maskSet 8 (vertex pool i) ∈ H)
    (hw : acceptsFast base u w) : Covered H Eight.keep9.toList := by
  unfold acceptsFast at hw
  split at hw
  · obtain ⟨r,hr,h⟩ := opt_hit hw
    have hm := Array.mem_of_getElem? hr
    obtain ⟨p,hp⟩ := hit old marks (fun _ ha => (width7 r hm _ ha).trans (by decide)) h
    exact False.elim ((lift_positive (width7 r hm) (b7 r hm))
      (deficient_subset hp (deficient_rename p bad)))
  · split at hw
    · obtain ⟨r,hr,h⟩ := opt_hit hw
      have hm := Array.mem_of_getElem? hr
      obtain ⟨p,hp⟩ := hit old marks (width8 r hm) h
      exact False.elim (b8 r hm (deficient_subset hp (deficient_rename p bad)))
    · obtain ⟨r,hr,h⟩ := opt_hit hw
      have hm := Array.mem_of_getElem? hr
      obtain ⟨p,hp⟩ := hit old marks (widthK r hm) h
      exact ⟨r,by simpa using hm,p,(Finset.eq_of_subset_of_card_le hp
        (by rw [rename,Finset.card_map,size,countK r hm])).symm⟩

theorem checked_fast {base : List Nat} {d : Nat} (t : Table) (b7 : Bad7) (b8 : Bad8)
    (cert : t.cells.toList.all (genericCheckCell (acceptsFast base))) (ok : scan t d 0 [0]) :
    RowCovered base d := by
  intro H size bad old L hL hlen hmarks
  by_contra h
  exact scan_covered t d _ cert ok (fun i => maskSet 8 (vertex pool i) ∈ H)
    (fun _ _ hw hbits => h (acceptsFast_sound b7 b8 H size bad old hbits hw))
    L hL hlen hmarks

theorem empty_fast {base : List Nat} {w : Nat} (b7 : Bad7) (b8 : Bad8)
    (ok : acceptsFast base 0 w) : RowCovered base 0 := by
  intro H hs hb ho _ _ _ _
  exact acceptsFast_sound b7 b8 H hs hb ho (by intro i h; simp at h) ok

end ThreeProblems.FCSeedEight.Fast
